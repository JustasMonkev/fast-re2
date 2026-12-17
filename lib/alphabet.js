'use strict';
// Maps text to character classes: code points that no part of a pattern tells apart share a class.
// Texts are JavaScript strings. A surrogate pair is one character; a lone surrogate counts as U+FFFD.
// Byte carriers (see bytes.js) only hold units below 256, so the same code serves both.
const { MAXCP, WORD } = require('./ranges.js');

// Empty-width conditions, as bits because an alphabet records which of them a pattern uses.
const E_BOL = 1; // (?m)^
const E_EOL = 2; // (?m)$
const E_BOT = 4; // \A
const E_EOT = 8; // \z
const E_WB = 16; // \b
const E_NWB = 32; // \B

// What precedes a position. C_NL and C_WORD are also the flags of a character class.
const C_BOT = 1; // nothing
const C_NL = 2; // a newline
const C_WORD = 4; // a word character
const AT_END = -2; // used for "what follows" when nothing does

const FFFD = 0xfffd;
const NEWLINE = [10, 10];

class Alphabet {
  constructor() {
    this.sets = [];
    this.ids = new Map();
    this.empties = 0; // E_ bits used by the programs over this alphabet
    this.K = 0; // number of classes
    this.lat = null; // unit < 256 -> class; null until build()
    this.member = null; // member[set * K + class] = 1 when the class is in the set
    this.kflags = null; // class -> C_NL | C_WORD
    this.starts = null; // sorted interval starts, and the class of each interval
    this.kinds = null;
    this.pages = null; // two-level table for units >= 256, filled on demand
    this.blocks = null;
    this.nblocks = 1;
  }

  /** Registers a range list and returns its number. Lists are told apart by identity. */
  add(cc) {
    let id = this.ids.get(cc);
    if (id === undefined) {
      if (this.lat !== null) throw new Error('alphabet is closed');
      id = this.sets.length;
      this.sets.push(cc);
      this.ids.set(cc, id);
    }
    return id;
  }

  /** Works out the classes. No set can be added afterwards. */
  build() {
    if (this.lat !== null) return;
    const W = this.empties & (E_WB | E_NWB) ? this.add(WORD) : -1;
    const L = this.empties & (E_BOL | E_EOL) ? this.add(NEWLINE) : -1;
    const sets = this.sets;
    const S = sets.length;
    let pts = [0];
    for (let j = 0; j < S; j++) {
      const cc = sets[j];
      for (let i = 0; i < cc.length; i += 2) pts.push(cc[i], cc[i + 1] + 1);
    }
    if (pts.length < 64) insertionSort(pts);
    else pts = Int32Array.from(pts).sort();

    // Every stretch between two boundaries belongs to the same sets.
    let size = 0;
    for (let i = 0; i < pts.length && pts[i] <= MAXCP; i++)
      if (i === 0 || pts[i] !== pts[size - 1]) pts[size++] = pts[i];
    const starts = pts.slice(0, size);

    // All stretches start in one class. Each set splits the classes it only covers a part of.
    const kinds = new Array(size).fill(0);
    const splitBy = [-1]; // per class: the set that split it last, and the class its members went to
    const splitTo = [0];
    for (let j = 0; j < S; j++) {
      const cc = sets[j];
      for (let r = 0, i = 0; r < cc.length; r += 2) {
        while (i < size && starts[i] < cc[r]) i++;
        for (; i < size && starts[i] <= cc[r + 1]; i++) {
          const k = kinds[i];
          if (splitBy[k] !== j) {
            splitBy[k] = j;
            splitTo[k] = splitBy.length;
            splitBy.push(-1);
            splitTo.push(0);
          }
          kinds[i] = splitTo[k];
        }
      }
    }
    // Classes that lost all members leave gaps in the numbers.
    const numbers = splitTo.fill(-1);
    let K = 0;
    for (let i = 0; i < size; i++) {
      const k = kinds[i];
      if (numbers[k] < 0) numbers[k] = K++;
      kinds[i] = numbers[k];
    }
    this.K = K;
    this.starts = starts;
    this.kinds = kinds;

    const member = (this.member = new Uint8Array(K * S));
    for (let j = 0; j < S; j++) {
      const cc = sets[j];
      for (let r = 0, i = 0; r < cc.length; r += 2) {
        while (i < size && starts[i] < cc[r]) i++;
        for (; i < size && starts[i] <= cc[r + 1]; i++) member[j * K + kinds[i]] = 1;
      }
    }
    this.kflags = new Uint8Array(K + 1);
    for (let k = 0; k < K; k++)
      this.kflags[k] =
        (W >= 0 && member[W * K + k] ? C_WORD : 0) | (L >= 0 && member[L * K + k] ? C_NL : 0);
    const lat = new Uint16Array(256);
    for (let c = 0, j = 0; c < 256; c++) {
      if (j + 1 < size && starts[j + 1] === c) j++;
      lat[c] = kinds[j];
    }
    this.lat = lat;
  }

  /** Class of a code point >= 256. */
  wide(c) {
    if (this.pages === null) {
      this.blocks = new Uint16Array(256 * 4);
      this.pages = new Uint16Array(0x1100); // last, in case the timeout of node:vm strikes in between
    }
    let page = this.pages[c >> 8];
    if (page === 0) page = this.fillPage(c >> 8); // may replace this.blocks
    return this.blocks[(page << 8) + (c & 255)];
  }

  fillPage(page) {
    const b = this.nblocks++;
    if ((b + 1) * 256 > this.blocks.length) {
      const bigger = new Uint16Array(this.blocks.length * 2);
      bigger.set(this.blocks);
      this.blocks = bigger;
    }
    const st = this.starts;
    const base = page << 8;
    let lo = 0;
    let hi = st.length;
    while (lo < hi) {
      const m = (lo + hi) >> 1;
      if (st[m] <= base) lo = m + 1;
      else hi = m;
    }
    lo--;
    for (let j = 0; j < 256; j++) {
      while (lo + 1 < st.length && st[lo + 1] <= base + j) lo++;
      this.blocks[b * 256 + j] = this.kinds[lo];
    }
    this.pages[page] = b;
    return b;
  }
}

function insertionSort(a) {
  for (let i = 1; i < a.length; i++) {
    const v = a[i];
    let j = i - 1;
    for (; j >= 0 && a[j] > v; j--) a[j + 1] = a[j];
    a[j + 1] = v;
  }
}

const PAIR = 0x10000; // set in the result of kindFwd and kindBwd when the character took two units
/** Class of the unit c >= 256 at s[i], reading left to right. */
function kindFwd(A, s, i, n, c) {
  if (c >= 0xd800 && c < 0xe000) {
    if (c < 0xdc00 && i + 1 < n) {
      const d = s.charCodeAt(i + 1);
      if (d >= 0xdc00 && d < 0xe000)
        return A.wide((c - 0xd800) * 1024 + d - 0xdc00 + 0x10000) | PAIR;
    }
    return A.wide(FFFD);
  }
  return A.wide(c);
}
/** Class of the unit c >= 256 at s[i], reading right to left. */
function kindBwd(A, s, i, c) {
  if (c >= 0xd800 && c < 0xe000) {
    if (c >= 0xdc00 && i > 0) {
      const d = s.charCodeAt(i - 1);
      if (d >= 0xd800 && d < 0xdc00)
        return A.wide((d - 0xd800) * 1024 + c - 0xdc00 + 0x10000) | PAIR;
    }
    return A.wide(FFFD);
  }
  return A.wide(c);
}

const isWord = (c) =>
  (c >= 97 && c <= 122) || (c >= 65 && c <= 90) || (c >= 48 && c <= 57) || c === 95;
const ctxOf = (c) => (isWord(c) ? C_WORD : c === 10 ? C_NL : 0);
/** What precedes index i, reading left to right. */
const ctxFwd = (s, i) => (i === 0 ? C_BOT : ctxOf(s.charCodeAt(i - 1)));
/** The same for a right-to-left walk: what comes after index i. */
const ctxBwd = (s, i, n) => (i === n ? C_BOT : ctxOf(s.charCodeAt(i)));

/** Does condition e hold between ctx (what precedes) and nx (class flags of what follows, or AT_END)? */
function holds(e, ctx, nx) {
  switch (e) {
    case E_BOL:
      return (ctx & (C_BOT | C_NL)) !== 0;
    case E_BOT:
      return (ctx & C_BOT) !== 0;
    case E_EOL:
      return nx === AT_END || (nx & C_NL) !== 0;
    case E_EOT:
      return nx === AT_END;
  }
  const before = (ctx & C_WORD) !== 0;
  const after = nx !== AT_END && (nx & C_WORD) !== 0;
  return (before !== after) === (e === E_WB);
}

module.exports = {
  Alphabet,
  E_BOL,
  E_EOL,
  E_BOT,
  E_EOT,
  E_WB,
  E_NWB,
  C_BOT,
  C_NL,
  C_WORD,
  AT_END,
  kindFwd,
  kindBwd,
  ctxOf,
  ctxFwd,
  ctxBwd,
  holds,
};
