'use strict';
// What a match must look like, worked out from the syntax tree: required text, a literal prefix, and a
// Boyer-Moore-Horspool style skip over sets of code units.
const {
  NOMATCH,
  EMPTY,
  LIT,
  CLASS,
  CAT,
  ALT,
  STAR,
  PLUS,
  QUEST,
  REPEAT,
  CAP,
  BYTE,
  leaf,
  tree,
} = require('./ast.js');
const { hasCp, norm } = require('./ranges.js');
const { I_ALT, I_SET, I_EMPTY, I_CAP, I_MATCH } = require('./prog.js');

// Rough text frequencies (per mille) to rank characters; only speed depends on them.
const FREQ = new Float64Array(512).fill(0.3);
{
  const en = 'etaoinshrdlcumwfgypbvkjxqz',
    f = [
      92, 66, 60, 56, 53, 52, 46, 44, 44, 31, 30, 21, 20, 18, 17, 16, 15, 14, 14, 11, 7, 6, 2, 2, 1,
      1,
    ];
  FREQ.fill(1, 0, 128);
  for (let i = 0; i < 26; i++) {
    FREQ[en.charCodeAt(i)] = f[i];
    FREQ[en.charCodeAt(i) - 32] = 2 + f[i] / 20;
  }
  FREQ[32] = 150;
  for (let c = 48; c < 58; c++) FREQ[c] = 12;
  for (const c of '.,-/"=():;') FREQ[c.charCodeAt(0)] = 12;
  FREQ[10] = 10;
}
const IDX = (c) => (c < 256 ? c : 256 | (c & 255));
const rarity = (s) => {
  let m = Infinity;
  for (let i = 0; i < s.length; i++) m = Math.min(m, FREQ[IDX(s.charCodeAt(i))]);
  return m;
};
const better = (a, b) =>
  b === '' || a.length > 1 === b.length > 1
    ? rarity(a) < rarity(b) || (rarity(a) === rarity(b) && a.length > b.length) || b === ''
    : a.length > b.length;

// All the runs of text that every match contains. Only case-sensitive literals are LIT nodes, so an exact
// indexOf is always sound. U+FFFD is left out: lone surrogates match it.
function requiredTexts(re) {
  const out = [];
  let run = '';
  const flush = () => {
    if (run !== '') out.push(run);
    run = '';
  };
  const walk = (re) => {
    switch (re.op) {
      case LIT:
        if (re.cp === 0xfffd || (re.cp >= 0xd800 && re.cp < 0xe000)) flush();
        else run += String.fromCodePoint(re.cp);
        return;
      case CAT:
        for (let i = 0; i < re.subs.length; i++) walk(re.subs[i]);
        return;
      case CAP:
        walk(re.subs[0]);
        return;
      case PLUS:
        flush();
        walk(re.subs[0]);
        flush();
        return;
      case REPEAT:
        flush();
        if (re.min > 0) {
          walk(re.subs[0]);
          flush();
        }
        return;
      case NOMATCH:
      case CLASS:
      case ALT:
      case STAR:
      case QUEST:
      case BYTE:
        flush();
        return;
    } // assertions and empty nodes do not separate the text around them
  };
  walk(re);
  flush();
  return out;
}
// The best of them, or ''.
const required = (re) =>
  requiredTexts(re).reduce((best, run) => (best === '' || better(run, best) ? run : best), '');

// A small set of literals of which every match contains at least one, or null.
function requiredAny(re) {
  if (re.op === CAP || re.op === PLUS || (re.op === REPEAT && re.min > 0))
    return requiredAny(re.subs[0]);
  if (re.op === CAT) {
    let best = null;
    for (const s of re.subs) {
      const r = requiredAny(s);
      if (r && (!best || r.length < best.length)) best = r;
    }
    return best;
  }
  if (re.op === CLASS) {
    let k = 0;
    const out = [];
    for (let i = 0; i < re.cc.length; i += 2) {
      k += re.cc[i + 1] - re.cc[i] + 1;
      if (k > 3) return null;
      for (let c = re.cc[i]; c <= re.cc[i + 1]; c++)
        if (c === 0xfffd || (c >= 0xd800 && c < 0xe000)) return null;
        else out.push(String.fromCodePoint(c));
    }
    return out;
  }
  if (re.op === ALT) {
    const out = [];
    for (const s of re.subs) {
      const r = required(s);
      if (r) out.push(r);
      else {
        const a = requiredAny(s);
        if (!a) return null;
        out.push(...a);
      }
      if (out.length > 4) return null;
    }
    return out;
  }
  return null;
}
// For test() only whether a match exists matters, so optional repetitions at either end of the pattern can
// go: "x*abc+" has a match exactly where "abc" has one.
function trim(re, left = true, right = true) {
  switch (re.op) {
    case STAR:
    case QUEST:
      return leaf(EMPTY, 0);
    case PLUS:
      return trim(re.subs[0], left, right); // one round is enough, next to whichever end is open
    case REPEAT: {
      const { min } = re,
        x = re.subs[0];
      return min === 0
        ? leaf(EMPTY, 0)
        : min === 1
          ? trim(x, left, right)
          : min === re.max
            ? re
            : tree(REPEAT, re.fl, re.subs, min, min);
    }
    case CAP:
      return trim(re.subs[0], left, right);
    case ALT: {
      const q = re.subs.map((s) => trim(s, left, right));
      return tree(ALT, 0, q);
    }
    case CAT: {
      let q = re.subs;
      if (left) {
        let i = 0;
        for (; i < q.length; i++) {
          const t = trim(q[i], true, right && i === q.length - 1);
          if (t.op !== EMPTY) {
            if (i > 0 || t !== q[0]) q = [t, ...q.slice(i + 1)];
            break;
          }
        }
        if (i === q.length && q === re.subs) return leaf(EMPTY, 0);
      }
      if (right) {
        let i = q.length - 1;
        for (; i >= 0; i--) {
          const t = trim(q[i], left && i === 0, true);
          if (t.op !== EMPTY) {
            if (i < q.length - 1 || t !== q[i]) q = [...q.slice(0, i), t];
            break;
          }
        }
        if (i < 0) return leaf(EMPTY, 0);
      }
      if (q === re.subs) return re;
      q = q.flatMap((s) => (s.op === CAT ? s.subs : [s]));
      return q.length === 1 ? q[0] : tree(CAT, 0, q);
    }
  }
  return re;
}
// The text a pattern stands for when it is nothing but text, else null.
function literal(re) {
  let out = '';
  const walk = (re) => {
    if (re.op === CAT || re.op === CAP) return re.subs.every(walk);
    if (re.op !== LIT || re.cp === 0xfffd || (re.cp >= 0xd800 && re.cp < 0xe000)) return false;
    out += String.fromCodePoint(re.cp);
    return true;
  };
  return walk(re) ? out : null;
}
// Literal text every match starts with.
function prefix(re) {
  let run = '';
  const walk = (re) => {
    // true = keep going
    if (re.op === LIT && re.cp !== 0xfffd && !(re.cp >= 0xd800 && re.cp < 0xe000)) {
      run += String.fromCodePoint(re.cp);
      return true;
    }
    if (re.op === CAT) return re.subs.every(walk);
    if (re.op === CAP) return walk(re.subs[0]);
    return re.op === EMPTY;
  };
  walk(re);
  return run;
}

const strip = (cc) => {
  // drop surrogates, which never occur in well-formed text
  const o = [];
  for (let i = 0; i < cc.length; i += 2) {
    const a = cc[i],
      b = cc[i + 1];
    if (b < 0xd800 || a > 0xdfff) o.push(a, b);
    else {
      if (a < 0xd800) o.push(a, 0xd7ff);
      if (b > 0xdfff) o.push(0xe000, b);
    }
  }
  return o;
};
// Sets of UTF-16 units possible at each offset from the start of a match, up to its minimum length. null
// when a match can be empty.
const MAXM = 12;
function unitSets(prog, effort = 4000) {
  const { op, x, y } = prog;
  const sets = prog.A.sets;
  const S = []; // what has been collected for each offset
  const fronts = [new Set([prog.start])]; // instructions reachable at each offset
  let wide = 0; // how many offsets in a row take most characters; nothing useful is left behind three of them
  const at = (a, j, make) => (a[j] ??= make());
  const cut = (j) => {
    S.length = Math.min(j, MAXM, S.length);
    return S.length > 0 ? S.map(norm) : null;
  };
  for (let j = 0; j < MAXM; j++) {
    const todo = fronts[j] === undefined ? [] : [...fronts[j]];
    const units = at(S, j, () => []);
    if (todo.length === 0 && units.length === 0) return cut(j);
    const seen = new Set();
    const next = at(fronts, j + 1, () => new Set());
    let ascii = 0;
    while (todo.length > 0) {
      const id = todo.pop();
      if (seen.has(id)) continue;
      seen.add(id);
      if (--effort < 0) return cut(j);
      const o = op[id];
      if (o === I_MATCH) return cut(j);
      if (o === I_ALT) todo.push(x[id], y[id]);
      else if (o === I_EMPTY || o === I_CAP) todo.push(x[id]);
      else if (o === I_SET) {
        const cc = sets[y[id]];
        effort -= cc.length >> 3;
        next.add(x[id]);
        for (let i = 0; i < cc.length && cc[i] < 0x10000; i += 2) {
          units.push(cc[i], Math.min(cc[i + 1], 0xffff));
          if (cc[i] < 128) ascii += Math.min(cc[i + 1], 127) - cc[i] + 1;
        }
        if (hasCp(cc, 0xfffd)) units.push(0xd800, 0xdfff); // lone surrogates
        const top = cc[cc.length - 1];
        if (top > 0xffff) {
          // pairs: the first halves here, the second halves at the next offset
          for (let i = 0; i < cc.length; i += 2)
            if (cc[i + 1] > 0xffff)
              units.push(highHalf(Math.max(cc[i], 0x10000)), highHalf(cc[i + 1]));
          at(S, j + 1, () => []).push(0xdc00, 0xdfff);
          at(fronts, j + 2, () => new Set()).add(x[id]);
        }
      }
    }
    wide = ascii > 50 ? wide + 1 : 0;
    if (wide === 3) return cut(j + 1);
  }
  return cut(MAXM);
}
const highHalf = (cp) => 0xd800 + ((cp - 0x10000) >> 10);
// Weights for choosing a window: ASCII, and one slot for everything above Latin-1.
const WIDE = 128;
const WEIGHT = FREQ.slice(0, WIDE + 1);
WEIGHT[WIDE] = 20;
const TOTAL = WEIGHT.reduce((a, b) => a + b, 0);

/**
 * Picks the window of offsets [from, to) whose table gives the longest expected skip.
 * shift[IDX(unit)] = 0 means "a match may have this unit at offset `off`"; otherwise no match that starts
 * less than that many units further on can.
 */
function horspool(sets) {
  if (sets === null || sets.length === 0) return null;
  // The table slots of each offset; null for offsets that take nearly everything, where no window is any use.
  const members = sets.map((r) => {
    let ascii = 0;
    for (let i = 0; i < r.length && r[i] < WIDE; i += 2)
      ascii += Math.min(r[i + 1], WIDE - 1) - r[i] + 1;
    if (ascii > 90) return null;
    const list = [];
    for (let i = 0; i < r.length; i += 2) {
      const hi = r[i + 1];
      let c = r[i];
      for (; c <= hi && c < 256; c++) list.push(c);
      for (let k = 0; c <= hi && k < 256; c++, k++) list.push(IDX(c));
    }
    return list;
  });
  let best = 0;
  let from = 0;
  let to = 1;
  const last = new Int32Array(WIDE + 1); // the last offset of the window that takes a character
  for (let a = 0; a < sets.length; a++) {
    last.fill(a - 1);
    let sum = 0; // of the shifts, weighted
    for (let j = a; j < sets.length && members[j] !== null; j++) {
      const list = members[j];
      const before = sum;
      sum += TOTAL;
      for (let i = 0; i < list.length && list[i] < WIDE; i++) {
        const c = list[i];
        sum -= WEIGHT[c] * (j - last[c]);
        last[c] = j;
      }
      if (list[list.length - 1] > 255) {
        sum -= WEIGHT[WIDE] * (j - last[WIDE]);
        last[WIDE] = j;
      }
      if (sum < before) break; // a wide set only makes it worse
      if (sum / TOTAL > best + 1e-9) {
        best = sum / TOTAL;
        from = a;
        to = j + 1;
      }
    }
  }
  if (best === 0) return null;
  const shift = new Uint8Array(512).fill(to - from);
  for (let j = from; j < to; j++) for (const c of members[j]) shift[c] = to - 1 - j;
  return { skip: best, off: to - 1, shift, wide: sets.some((r) => r[r.length - 1] > 255) };
}
/**
 * A function (s, p) => s.indexOf(text, p) that is faster in long texts and for more than six characters. V8 looks for
 * the first character and compares from there, or prepares a skip table from seven characters on. Looking for a few
 * characters from the rarest on is several times faster than both. Three at least, as a single one may be frequent in
 * this text after all.
 */
function finder(text) {
  const { at, key } = rarePart(text, Math.min(text.length, 3));
  if (key === text) return (s, p) => s.indexOf(text, p);
  return (s, p) => {
    let q = p + at;
    for (let tries = 0; tries < 1000; tries++) {
      q = s.indexOf(key, q);
      if (q < 0) return -1;
      if (s.startsWith(text, q - at)) return q - at;
      q++;
    }
    return s.indexOf(text, q - at);
  };
}

/** The same for Buffers. A native call costs as much as looking through some 64 bytes here, or more for long texts. */
function byteFinder(text) {
  const { at, key } = rarePart(text, Math.min(text.length, 3));
  const size = text.length;
  const last = size - 1;
  const bytes = Uint8Array.from(text, (c) => c.charCodeAt(0));
  const shift = new Uint8Array(256).fill(Math.min(size, 255));
  for (let i = Math.max(0, size - 255); i < size; i++) shift[bytes[i]] = last - i;
  return (b, p) => {
    const n = b.length;
    if (n - p > 64 * size) {
      let q = p + at;
      for (let tries = 0; tries < 1000; tries++) {
        q = b.indexOf(key, q, 'latin1');
        if (q < 0 || (at === 0 && key === text)) return q;
        let i = 0;
        while (i < size && b[q - at + i] === bytes[i]) i++;
        if (i === size) return q - at;
        q++;
      }
      return b.indexOf(text, q - at, 'latin1');
    }
    for (let q = p + last; q < n;) {
      const move = shift[b[q]];
      if (move > 0) q += move;
      else {
        let i = last - 1;
        while (i >= 0 && b[q - last + i] === bytes[i]) i--;
        if (i < 0) return q - last;
        q++;
      }
    }
    return -1;
  };
}

/** Up to six characters of a text from the rarest on, at least `least` of them, and where they begin. */
function rarePart(text, least = 1) {
  let at = 0;
  for (let i = 1; i <= text.length - least; i++)
    if (FREQ[IDX(text.charCodeAt(i))] < FREQ[IDX(text.charCodeAt(at))]) at = i;
  return { at, key: text.slice(at, at + 6) };
}

/**
 * Two functions (s, i) => the next possible start of a match from i on, or -1: `text` for strings and `bytes` for
 * Buffers. null when reading every character is as good.
 * pre: text that every match starts with, or ''; hs: the result of horspool().
 */
function makeScan(pre, hs) {
  if (pre.length > 1 || (pre !== '' && !(hs && hs.skip > 3)))
    return { text: finder(pre), bytes: byteFinder(pre) };
  if (!hs || hs.skip < 1.2) return null;
  const { shift, off } = hs;
  return {
    text(s, i) {
      const n = s.length;
      for (let q = i + off; q < n;) {
        const c = s.charCodeAt(q);
        const d = shift[c < 256 ? c : 256 | (c & 255)];
        if (d === 0) return q - off;
        q += d;
      }
      return -1;
    },
    bytes(b, i) {
      const n = b.length;
      for (let q = i + off; q < n;) {
        const d = shift[b[q]];
        if (d === 0) return q - off;
        q += d;
      }
      return -1;
    },
  };
}

/** The same for patterns that match at the beginning of a line only. */
const LINES = {
  text: (s, i) => (i === 0 || s.charCodeAt(i - 1) === 10 ? i : s.indexOf('\n', i) + 1 || -1),
  bytes: (b, i) => (i === 0 || b[i - 1] === 10 ? i : b.indexOf(10, i) + 1 || -1),
};

module.exports = {
  LINES,
  FREQ,
  requiredTexts,
  required,
  requiredAny,
  trim,
  literal,
  prefix,
  strip,
  unitSets,
  horspool,
  finder,
  byteFinder,
  rarePart,
  makeScan,
};
