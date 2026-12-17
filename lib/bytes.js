'use strict';
// Matching on UTF-8 bytes. The bytes travel in a "carrier": a string with one unit per byte (latin1).
// A pattern is rewritten so that its characters are sequences of bytes, after which the ordinary engine
// handles it. As in RE2, bytes that are not valid UTF-8 match no character, only \C.
const { isAnyArrayBuffer } = require('node:util').types;
const { LIT, CLASS, ALT, CAT, BYTE, classNode, tree } = require('./ast.js');
const { MAXCP, norm } = require('./ranges.js');

const LEAD = [0, 0, 0xc0, 0xe0, 0xf0];
const byteAt = (c, i, len) =>
  i === 0 ? LEAD[len] | (c >> (6 * (len - 1))) : 0x80 | ((c >> (6 * (len - 1 - i))) & 63);

const ANY_BYTE = classNode([0, 255]);

// Adds the byte sequences of the code points lo..hi to out (Compiler::AddRuneRangeUTF8 in compile.cc). A
// sequence is a list of [lo, hi] pairs.
function addRange(lo, hi, out) {
  if (lo > hi) return;
  if (lo === 0x80 && hi === MAXCP) {
    // RE2 is sloppy here on purpose: "any character" also takes overlong and too large encodings.
    const next = [0x80, 0xbf];
    out.push([[0xc2, 0xdf], next], [[0xe0, 0xef], next, next], [[0xf0, 0xf4], next, next, next]);
    return;
  }
  for (const max of [0x7f, 0x7ff, 0xffff])
    if (lo <= max && max < hi) {
      addRange(lo, max, out);
      addRange(max + 1, hi, out);
      return;
    }
  if (hi < 0x80) {
    out.push([[lo, hi]]);
    return;
  }
  const len = hi < 0x800 ? 2 : hi < 0x10000 ? 3 : 4;
  for (let i = 1; i < len; i++) {
    const m = (1 << (6 * i)) - 1; // the last i bytes
    if ((lo & ~m) !== (hi & ~m)) {
      if (lo & m) {
        addRange(lo, lo | m, out);
        addRange((lo | m) + 1, hi, out);
        return;
      }
      if ((hi & m) !== m) {
        addRange(lo, (hi & ~m) - 1, out);
        addRange(hi & ~m, hi, out);
        return;
      }
    }
  }
  const seq = [];
  for (let i = 0; i < len; i++) seq.push([byteAt(lo, i, len), byteAt(hi, i, len)]);
  out.push(seq);
}

// The smallest tree for sequences of equal length: those that begin alike share their first byte, and first
// bytes that go on alike become one class. Sequences arrive in ascending order.
function sequences(list, at, pool) {
  const merged = new Map(); // what follows -> the first bytes it follows
  for (let i = 0; i < list.length;) {
    const [lo, hi] = list[i][at];
    let j = i + 1;
    while (j < list.length && list[j][at][0] === lo && list[j][at][1] === hi) j++;
    const rest = at + 1 < list[i].length ? sequences(list.slice(i, j), at + 1, pool) : null;
    const firsts = merged.get(rest);
    if (firsts === undefined) merged.set(rest, [lo, hi]);
    else firsts.push(lo, hi);
    i = j;
  }
  const alts = [];
  for (const [rest, firsts] of merged) {
    const key = norm(firsts);
    const first = shared(pool, key.join(), () => classNode(key));
    if (rest === null) alts.push(first);
    else
      alts.push(
        shared(pool, [first, rest], () =>
          tree(CAT, 0, [first, ...(rest.op === CAT ? rest.subs : [rest])]),
        ),
      );
  }
  return alts.length === 1 ? alts[0] : shared(pool, alts, () => tree(ALT, 0, alts));
}

// Equal parts are the same node, which keeps alphabets small and lets `merged` compare by identity. The
// key is a string or a list of nodes from the pool.
function shared(pool, key, make) {
  if (typeof key !== 'string') key = key.map((node) => pool.get(node)).join('|');
  let node = pool.get(key);
  if (node === undefined) {
    node = make();
    pool.set(key, node);
    pool.set(node, '#' + pool.size);
  }
  return node;
}

function classToBytes(cc, pool) {
  const lengths = [[], [], [], []];
  for (let i = 0; i < cc.length; i += 2) {
    const all = [];
    addRange(cc[i], cc[i + 1], all);
    for (const seq of all) lengths[seq.length - 1].push(seq);
  }
  const out = lengths.filter((l) => l.length > 0).map((l) => sequences(l, 0, pool));
  return out.length === 1 ? out[0] : tree(ALT, 0, out);
}

/** The same pattern over bytes. pool: nodes to reuse between several patterns. */
function toBytePattern(re, pool = new Map()) {
  switch (re.op) {
    case BYTE:
      return ANY_BYTE;
    case LIT:
    case CLASS: {
      if (re.op === LIT ? re.cp < 0x80 : re.cc[re.cc.length - 1] < 0x80) return re;
      const key = re.cc ?? re.cp;
      let r = pool.get(key);
      if (r === undefined) pool.set(key, (r = classToBytes(re.cc ?? [re.cp, re.cp], pool)));
      return r;
    }
  }
  if (re.subs === null) return re;
  let subs = []; // no map() here, because it takes three times as much of the stack
  for (const x of re.subs) subs.push(toBytePattern(x, pool));
  if (re.op === CAT) subs = subs.flatMap((x) => (x.op === CAT ? x.subs : [x]));
  return tree(re.op, re.fl, subs, re.min, re.max);
}

/**
 * The carrier for a Buffer, TypedArray, DataView, ArrayBuffer or SharedArrayBuffer, or null for anything
 * else.
 */
function binaryCarrier(v) {
  const buffer = bufferOver(v);
  return buffer === null ? null : buffer.latin1Slice(0, buffer.length);
}

// Longer binary texts never become a string as a whole. The longest string there can be has twice as many units.
const MAX_CARRIER = 1 << 28;

/** A Buffer over the same memory, or null. */
function bufferOver(v) {
  const view = ArrayBuffer.isView(v);
  if (!view && !isAnyArrayBuffer(v)) return null;
  if (Buffer.isBuffer(v)) return v;
  const buffer = view ? v.buffer : v;
  if (buffer.byteLength === 0) return NO_BYTES; // empty or detached
  return Buffer.from(buffer, view ? v.byteOffset : 0, v.byteLength);
}

/** The carrier for a string's UTF-8 form. A lone surrogate becomes U+FFFD. */
function textCarrier(s) {
  const b = Buffer.from(s, 'utf8');
  return b.length === s.length ? s : b.toString('latin1');
}

// How many bytes getUtf16Length takes for the character that begins with byte c.
const utf16Width = (c) => (c < 0x80 ? 1 : c < 0xe0 ? 2 : c < 0xf0 ? 3 : 4);

/**
 * UTF-16 length of the carrier's bytes [from, to), counted as node-re2 does (getUtf16Length), partial characters
 * included.
 */
function utf16Length(b, from, to) {
  let n = 0;
  while (from < to) {
    const width = utf16Width(b.charCodeAt(from));
    from += width;
    n += width === 4 ? 2 : 1;
  }
  return n;
}

/**
 * The position in carrier b that is i UTF-16 units behind position at. When that is inside a surrogate pair it is
 * the position behind the pair.
 */
function byteIndex(b, i, at = 0) {
  while (i > 0 && at < b.length) {
    const c = b.charCodeAt(at);
    const width = c < 0xc0 ? 1 : c < 0xe0 ? 2 : c < 0xf0 ? 3 : 4;
    at += width;
    i -= width === 4 ? 2 : 1;
  }
  return Math.min(at, b.length);
}

/** The same for a string: p, or p + 1 inside a surrogate pair. */
const align = (s, p) =>
  p > 0 &&
  p < s.length &&
  (s.charCodeAt(p) & 0xfc00) === 0xdc00 &&
  (s.charCodeAt(p - 1) & 0xfc00) === 0xd800
    ? p + 1
    : p;

const NO_BYTES = Buffer.alloc(0);

const INVALID = '\udbff\udbff'; // never part of a surrogate pair

/**
 * Decodes the bytes of a pattern given as binary. RE2 takes encoded surrogates but nothing else that is not
 * UTF-8. INVALID is put in front of the first invalid byte, so that the parser complains when it gets there,
 * unless it finds another mistake before.
 */
function decodePattern(b) {
  let out = '';
  for (let i = 0; i < b.length;) {
    const c = b.charCodeAt(i);
    const len = c < 0x80 ? 1 : c < 0xc2 ? 0 : c < 0xe0 ? 2 : c < 0xf0 ? 3 : c < 0xf5 ? 4 : 0;
    let cp = len === 1 ? c : c & (0x7f >> len);
    let ok = len > 0 && i + len <= b.length;
    for (let j = 1; ok && j < len; j++) {
      const d = b.charCodeAt(i + j);
      ok = (d & 0xc0) === 0x80;
      cp = (cp << 6) | (d & 63);
    }
    if (!ok || cp > MAXCP || (len === 3 && cp < 0x800) || (len === 4 && cp < 0x10000))
      return out + INVALID + Buffer.from(b.slice(i), 'latin1').toString();
    out += String.fromCodePoint(cp);
    i += len;
  }
  return out;
}

module.exports = {
  MAX_CARRIER,
  toBytePattern,
  binaryCarrier,
  bufferOver,
  textCarrier,
  utf16Length,
  utf16Width,
  byteIndex,
  align,
  decodePattern,
  INVALID,
};
