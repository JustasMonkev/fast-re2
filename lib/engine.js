'use strict';

const { isRegExp } = require('node:util').types;
const {
  MAX_CODE_POINT,
  WORD_RANGES,
  isWordChar,
  translateJsPattern,
  escapeSource,
  prepareStringPattern,
  OP_NO_MATCH,
  OP_EMPTY,
  OP_LITERAL,
  OP_CLASS,
  OP_CONCAT,
  OP_ALTERNATE,
  OP_STAR,
  OP_PLUS,
  OP_QUEST,
  OP_REPEAT,
  OP_CAPTURE,
  OP_BEGIN_LINE,
  OP_END_LINE,
  OP_BEGIN_TEXT,
  OP_END_TEXT,
  OP_WORD_BOUNDARY,
  OP_NO_WORD_BOUNDARY,
  OP_ANY_BYTE,
  OP_MATCH,
  NON_GREEDY,
  NEVER_CAPTURE,
  RegexpNode,
  leaf,
  tree,
  canBeEmpty,
  containsOp,
  anchoredAtStart,
  anchoredAtEnd,
  alternate,
  coalesce,
  simplify,
  parse,
  setTooLarge,
  MAX_CARRIER,
  toBytePattern,
  textCarrier,
  bufferOver,
} = require('./parse.js');

const fromCharCode = String.fromCharCode;

const ASSERT_BEGIN_LINE = 1,
  ASSERT_END_LINE = 2,
  ASSERT_BEGIN_TEXT = 4,
  ASSERT_END_TEXT = 8,
  ASSERT_WORD_BOUNDARY = 16,
  ASSERT_NOT_WORD_BOUNDARY = 32;

const CONTEXT_EDGE = 1,
  CONTEXT_NEWLINE = 2,
  CONTEXT_WORD = 4,
  AT_END = -2,
  AFTER_UNKNOWN = -1;
const NEWLINE = [10, 10],
  ANY_CHAR = [0, MAX_CODE_POINT],
  WIDE_UTF8_CP = MAX_CODE_POINT + 1,
  INVALID_CP = MAX_CODE_POINT + 2,
  ANY_UTF8_UNIT = [0, INVALID_CP];

const PAIR_BIT = 0x10000,
  CLASS_MASK = 0xffff,
  UTF8_W1 = 0x10000,
  UTF8_W2 = 0x20000,
  UTF8_W3 = 0x30000,
  UTF8_W4 = 0x40000;

const grow = (array, Type = Int32Array) => {
  const bigger = new Type(array.length * 2);
  bigger.set(array);
  return bigger;
};

class Alphabet {
  constructor(utf8 = 0) {
    this.sets = [];
    this.setIndex = new Map();
    this.utf8 = utf8;

    this.assertions = this.classCount = this.wideClass = this.invalidClass = 0;
    this.latin1Class = this.membership = this.classContext = null;
    this.starts = this.intervalClass = this.pageBlock = this.blockClasses = null;
    this.blockCount = 1;
  }

  add(ranges) {
    let index = this.setIndex.get(ranges);
    if (index === undefined) {
      if (this.latin1Class) throw new Error('alphabet is closed');
      index = this.sets.length;
      let stored = ranges;
      if (
        this.utf8 &&
        ranges.length >= 2 &&
        ranges[ranges.length - 1] === MAX_CODE_POINT &&
        ranges[ranges.length - 2] <= 0x80
      ) {
        stored = ranges.slice();
        stored[stored.length - 1] = WIDE_UTF8_CP;
      }
      this.sets.push(stored);
      this.setIndex.set(ranges, index);
    }
    return index;
  }
  build() {
    if (this.latin1Class) return;
    const assertions = this.assertions,
      wordSet =
        assertions & (ASSERT_WORD_BOUNDARY | ASSERT_NOT_WORD_BOUNDARY) ? this.add(WORD_RANGES) : -1,
      newlineSet = assertions & (ASSERT_BEGIN_LINE | ASSERT_END_LINE) ? this.add(NEWLINE) : -1,
      sets = this.sets,
      starts = intervalStarts(sets, this.utf8),
      intervalClass = new Array(starts.length).fill(0);
    const K = classifyIntervals(sets, starts, intervalClass);
    this.classCount = K;
    if (this.utf8) {
      this.wideClass = intervalClass[starts.length - 2];
      this.invalidClass = intervalClass[starts.length - 1];
    }
    this.starts = starts;
    this.intervalClass = intervalClass;

    const membership = (this.membership = new Uint8Array(K * sets.length));
    for (let set = 0; set < sets.length; set++)
      eachInterval(sets[set], starts, (i) => (membership[set * K + intervalClass[i]] = 1));
    this.classContext = new Uint8Array(K + 1);
    for (let k = 0; k < K; k++)
      this.classContext[k] =
        (wordSet >= 0 && membership[wordSet * K + k] ? CONTEXT_WORD : 0) |
        (newlineSet >= 0 && membership[newlineSet * K + k] ? CONTEXT_NEWLINE : 0);
    const latin1Class = new Uint16Array(256);
    for (let c = 0, i = 0; c < 256; c++) {
      if (i + 1 < starts.length && starts[i + 1] === c) i++;
      latin1Class[c] = intervalClass[i];
    }
    this.latin1Class = latin1Class;
  }

  classOf(c) {
    if (!this.pageBlock) {
      this.blockClasses = new Uint16Array(1024);
      this.pageBlock = new Uint16Array(0x1100);
    }
    let block = this.pageBlock[c >> 8];
    if (!block) block = this.fillPage(c >> 8);
    return this.blockClasses[(block << 8) + (c & 255)];
  }
  fillPage(page) {
    const block = this.blockCount++;
    if ((block + 1) * 256 > this.blockClasses.length)
      this.blockClasses = grow(this.blockClasses, Uint16Array);
    const starts = this.starts,
      first = page << 8;
    let lo = 0,
      hi = starts.length;
    while (lo < hi) {
      const mid = (lo + hi) >> 1;
      if (starts[mid] <= first) lo = mid + 1;
      else hi = mid;
    }
    let interval = lo - 1;
    for (let j = 0; j < 256; j++) {
      while (interval + 1 < starts.length && starts[interval + 1] <= first + j) interval++;
      this.blockClasses[block * 256 + j] = this.intervalClass[interval];
    }
    return (this.pageBlock[page] = block);
  }
}

function intervalStarts(sets, utf8 = 0) {
  let cuts = utf8 ? [0, WIDE_UTF8_CP, INVALID_CP] : [0];
  const maxPoint = utf8 ? INVALID_CP : MAX_CODE_POINT;
  for (const ranges of sets)
    for (let i = 0; i < ranges.length; i += 2) cuts.push(ranges[i], ranges[i + 1] + 1);
  cuts = Int32Array.from(cuts).sort();
  let count = 0;
  for (let i = 0; i < cuts.length && cuts[i] <= maxPoint; i++)
    if (!i || cuts[i] !== cuts[count - 1]) cuts[count++] = cuts[i];
  return cuts.slice(0, count);
}

function eachInterval(ranges, starts, visit) {
  for (let r = 0, i = 0; r < ranges.length; r += 2) {
    while (i < starts.length && starts[i] < ranges[r]) i++;
    for (; i < starts.length && starts[i] <= ranges[r + 1]; i++) visit(i);
  }
}

function classifyIntervals(sets, starts, intervalClass) {
  const splitBy = [-1],
    splitInto = [0];
  for (let set = 0; set < sets.length; set++)
    eachInterval(sets[set], starts, (i) => {
      const old = intervalClass[i];
      if (splitBy[old] !== set) {
        splitBy[old] = set;
        splitInto[old] = splitBy.length;
        splitBy.push(-1);
        splitInto.push(0);
      }
      intervalClass[i] = splitInto[old];
    });
  const renumbered = splitInto.fill(-1);
  let count = 0;
  for (let i = 0; i < starts.length; i++) {
    const old = intervalClass[i];
    if (renumbered[old] < 0) renumbered[old] = count++;
    intervalClass[i] = renumbered[old];
  }
  return count;
}

const classAt = (alphabet, s, i, n, c) =>
  c >= 0xd800 && c < 0xe000
    ? c < 0xdc00 && i + 1 < n && s.charCodeAt(i + 1) >= 0xdc00 && s.charCodeAt(i + 1) < 0xe000
      ? alphabet.classOf((c - 0xd800) * 1024 + s.charCodeAt(i + 1) - 0xdc00 + 0x10000) | PAIR_BIT
      : alphabet.classOf(0xfffd)
    : alphabet.pageBlock && alphabet.pageBlock[c >> 8]
      ? alphabet.blockClasses[(alphabet.pageBlock[c >> 8] << 8) + (c & 255)]
      : alphabet.classOf(c);

const classBefore = (alphabet, s, i, c) =>
  c >= 0xd800 && c < 0xe000
    ? c >= 0xdc00 && i > 0 && s.charCodeAt(i - 1) >= 0xd800 && s.charCodeAt(i - 1) < 0xdc00
      ? alphabet.classOf((s.charCodeAt(i - 1) - 0xd800) * 1024 + c - 0xdc00 + 0x10000) | PAIR_BIT
      : alphabet.classOf(0xfffd)
    : alphabet.classOf(c);

const cpClass = (alphabet, c) =>
  c < 256
    ? alphabet.latin1Class[c]
    : alphabet.pageBlock && alphabet.pageBlock[c >> 8]
      ? alphabet.blockClasses[(alphabet.pageBlock[c >> 8] << 8) + (c & 255)]
      : alphabet.classOf(c);

function utf8ClassAtBytes(alphabet, text, pos, end, b0) {
  if (b0 < 0xc2) return UTF8_W1 | alphabet.invalidClass;
  if (b0 < 0xe0) {
    if (pos + 1 >= end) return UTF8_W1 | alphabet.invalidClass;
    const b1 = text[pos + 1];
    if ((b1 & 0xc0) !== 0x80) return UTF8_W1 | alphabet.invalidClass;
    return UTF8_W2 | cpClass(alphabet, ((b0 & 0x1f) << 6) | (b1 & 0x3f));
  }
  if (b0 < 0xf0) {
    if (pos + 2 >= end) return UTF8_W1 | alphabet.invalidClass;
    const b1 = text[pos + 1],
      b2 = text[pos + 2];
    if ((b1 & 0xc0) !== 0x80 || (b2 & 0xc0) !== 0x80) return UTF8_W1 | alphabet.invalidClass;
    if (b0 === 0xe0 && b1 < 0xa0) return UTF8_W3 | alphabet.wideClass;
    return UTF8_W3 | cpClass(alphabet, ((b0 & 0x0f) << 12) | ((b1 & 0x3f) << 6) | (b2 & 0x3f));
  }
  if (b0 <= 0xf4) {
    if (pos + 3 >= end) return UTF8_W1 | alphabet.invalidClass;
    const b1 = text[pos + 1],
      b2 = text[pos + 2],
      b3 = text[pos + 3];
    if ((b1 & 0xc0) !== 0x80 || (b2 & 0xc0) !== 0x80 || (b3 & 0xc0) !== 0x80)
      return UTF8_W1 | alphabet.invalidClass;
    if ((b0 === 0xf0 && b1 < 0x90) || (b0 === 0xf4 && b1 >= 0x90))
      return UTF8_W4 | alphabet.wideClass;
    return (
      UTF8_W4 |
      cpClass(
        alphabet,
        ((b0 & 0x07) << 18) | ((b1 & 0x3f) << 12) | ((b2 & 0x3f) << 6) | (b3 & 0x3f),
      )
    );
  }
  return UTF8_W1 | alphabet.invalidClass;
}

function utf8ClassAtString(alphabet, text, pos, end, b0) {
  if (b0 < 0xc2) return UTF8_W1 | alphabet.invalidClass;
  if (b0 < 0xe0) {
    if (pos + 1 >= end) return UTF8_W1 | alphabet.invalidClass;
    const b1 = text.charCodeAt(pos + 1);
    if ((b1 & 0xc0) !== 0x80) return UTF8_W1 | alphabet.invalidClass;
    return UTF8_W2 | cpClass(alphabet, ((b0 & 0x1f) << 6) | (b1 & 0x3f));
  }
  if (b0 < 0xf0) {
    if (pos + 2 >= end) return UTF8_W1 | alphabet.invalidClass;
    const b1 = text.charCodeAt(pos + 1),
      b2 = text.charCodeAt(pos + 2);
    if ((b1 & 0xc0) !== 0x80 || (b2 & 0xc0) !== 0x80) return UTF8_W1 | alphabet.invalidClass;
    if (b0 === 0xe0 && b1 < 0xa0) return UTF8_W3 | alphabet.wideClass;
    return UTF8_W3 | cpClass(alphabet, ((b0 & 0x0f) << 12) | ((b1 & 0x3f) << 6) | (b2 & 0x3f));
  }
  if (b0 <= 0xf4) {
    if (pos + 3 >= end) return UTF8_W1 | alphabet.invalidClass;
    const b1 = text.charCodeAt(pos + 1),
      b2 = text.charCodeAt(pos + 2),
      b3 = text.charCodeAt(pos + 3);
    if ((b1 & 0xc0) !== 0x80 || (b2 & 0xc0) !== 0x80 || (b3 & 0xc0) !== 0x80)
      return UTF8_W1 | alphabet.invalidClass;
    if ((b0 === 0xf0 && b1 < 0x90) || (b0 === 0xf4 && b1 >= 0x90))
      return UTF8_W4 | alphabet.wideClass;
    return (
      UTF8_W4 |
      cpClass(
        alphabet,
        ((b0 & 0x07) << 18) | ((b1 & 0x3f) << 12) | ((b2 & 0x3f) << 6) | (b3 & 0x3f),
      )
    );
  }
  return UTF8_W1 | alphabet.invalidClass;
}

function utf8ClassBeforeBytes(alphabet, text, pos, limit, lastByte) {
  if ((lastByte & 0xc0) !== 0x80 || pos - 2 < limit) return UTF8_W1 | alphabet.invalidClass;
  let b0 = text[pos - 2];
  if (b0 >= 0xc2 && b0 < 0xe0)
    return UTF8_W2 | cpClass(alphabet, ((b0 & 0x1f) << 6) | (lastByte & 0x3f));
  if ((b0 & 0xc0) !== 0x80 || pos - 3 < limit) return UTF8_W1 | alphabet.invalidClass;
  const b2 = b0;
  b0 = text[pos - 3];
  if (b0 >= 0xe0 && b0 < 0xf0) {
    if (b0 === 0xe0 && b2 < 0xa0) return UTF8_W3 | alphabet.wideClass;
    return (
      UTF8_W3 | cpClass(alphabet, ((b0 & 0x0f) << 12) | ((b2 & 0x3f) << 6) | (lastByte & 0x3f))
    );
  }
  if ((b0 & 0xc0) !== 0x80 || pos - 4 < limit) return UTF8_W1 | alphabet.invalidClass;
  const b1 = b0;
  b0 = text[pos - 4];
  if (b0 >= 0xf0 && b0 <= 0xf4) {
    if ((b0 === 0xf0 && b1 < 0x90) || (b0 === 0xf4 && b1 >= 0x90))
      return UTF8_W4 | alphabet.wideClass;
    return (
      UTF8_W4 |
      cpClass(
        alphabet,
        ((b0 & 0x07) << 18) | ((b1 & 0x3f) << 12) | ((b2 & 0x3f) << 6) | (lastByte & 0x3f),
      )
    );
  }
  return UTF8_W1 | alphabet.invalidClass;
}

function utf8ClassBeforeString(alphabet, text, pos, limit, lastByte) {
  if ((lastByte & 0xc0) !== 0x80 || pos - 2 < limit) return UTF8_W1 | alphabet.invalidClass;
  let b0 = text.charCodeAt(pos - 2);
  if (b0 >= 0xc2 && b0 < 0xe0)
    return UTF8_W2 | cpClass(alphabet, ((b0 & 0x1f) << 6) | (lastByte & 0x3f));
  if ((b0 & 0xc0) !== 0x80 || pos - 3 < limit) return UTF8_W1 | alphabet.invalidClass;
  const b2 = b0;
  b0 = text.charCodeAt(pos - 3);
  if (b0 >= 0xe0 && b0 < 0xf0) {
    if (b0 === 0xe0 && b2 < 0xa0) return UTF8_W3 | alphabet.wideClass;
    return (
      UTF8_W3 | cpClass(alphabet, ((b0 & 0x0f) << 12) | ((b2 & 0x3f) << 6) | (lastByte & 0x3f))
    );
  }
  if ((b0 & 0xc0) !== 0x80 || pos - 4 < limit) return UTF8_W1 | alphabet.invalidClass;
  const b1 = b0;
  b0 = text.charCodeAt(pos - 4);
  if (b0 >= 0xf0 && b0 <= 0xf4) {
    if ((b0 === 0xf0 && b1 < 0x90) || (b0 === 0xf4 && b1 >= 0x90))
      return UTF8_W4 | alphabet.wideClass;
    return (
      UTF8_W4 |
      cpClass(
        alphabet,
        ((b0 & 0x07) << 18) | ((b1 & 0x3f) << 12) | ((b2 & 0x3f) << 6) | (lastByte & 0x3f),
      )
    );
  }
  return UTF8_W1 | alphabet.invalidClass;
}
const contextOf = (c) => (isWordChar(c) ? CONTEXT_WORD : c === 10 ? CONTEXT_NEWLINE : 0),
  contextBefore = (s, i) => (i ? contextOf(s.charCodeAt(i - 1)) : CONTEXT_EDGE),
  contextAt = (s, i, n) => (i === n ? CONTEXT_EDGE : contextOf(s.charCodeAt(i)));
function assertionHolds(assertion, before, after) {
  if (assertion === ASSERT_BEGIN_LINE) return (before & (CONTEXT_EDGE | CONTEXT_NEWLINE)) !== 0;
  if (assertion === ASSERT_BEGIN_TEXT) return (before & CONTEXT_EDGE) !== 0;
  if (assertion === ASSERT_END_LINE) return after === AT_END || (after & CONTEXT_NEWLINE) !== 0;
  if (assertion === ASSERT_END_TEXT) return after === AT_END;
  const wordBefore = (before & CONTEXT_WORD) !== 0,
    wordAfter = after !== AT_END && (after & CONTEXT_WORD) !== 0;
  return (wordBefore !== wordAfter) === (assertion === ASSERT_WORD_BOUNDARY);
}

const INST_FAIL = 0,
  INST_SPLIT = 1,
  INST_CHAR = 2,
  INST_ASSERT = 3,
  INST_CAPTURE = 4,
  INST_MATCH = 5;

const PROG_REVERSED = 1,
  PROG_CAPTURES = 2,
  PROG_UNANCHORED = 4,
  PROG_SET = 8,
  PROG_UTF8 = 16;

const literalRanges = new Map();
const rangesOf = (node) => {
  if (node.ranges) return node.ranges;
  let ranges = literalRanges.get(node.codePoint);
  if (!ranges) {
    ranges = [node.codePoint, node.codePoint];
    if (literalRanges.size < 1024) literalRanges.set(node.codePoint, ranges);
  }
  return (node.ranges = ranges);
};
const FORWARD_ASSERTION = [],
  REVERSED_ASSERTION = [];
FORWARD_ASSERTION[OP_BEGIN_LINE] = ASSERT_BEGIN_LINE;
FORWARD_ASSERTION[OP_END_LINE] = ASSERT_END_LINE;
FORWARD_ASSERTION[OP_BEGIN_TEXT] = ASSERT_BEGIN_TEXT;
FORWARD_ASSERTION[OP_END_TEXT] = ASSERT_END_TEXT;
FORWARD_ASSERTION[OP_WORD_BOUNDARY] = ASSERT_WORD_BOUNDARY;
FORWARD_ASSERTION[OP_NO_WORD_BOUNDARY] = ASSERT_NOT_WORD_BOUNDARY;
REVERSED_ASSERTION[OP_BEGIN_LINE] = ASSERT_END_LINE;
REVERSED_ASSERTION[OP_END_LINE] = ASSERT_BEGIN_LINE;
REVERSED_ASSERTION[OP_BEGIN_TEXT] = ASSERT_END_TEXT;
REVERSED_ASSERTION[OP_END_TEXT] = ASSERT_BEGIN_TEXT;
REVERSED_ASSERTION[OP_WORD_BOUNDARY] = ASSERT_WORD_BOUNDARY;
REVERSED_ASSERTION[OP_NO_WORD_BOUNDARY] = ASSERT_NOT_WORD_BOUNDARY;

class Prog {
  constructor(re, alphabet, flags = 0) {
    this.op = [INST_FAIL];
    this.next = [0];
    this.arg = [0];
    this.alphabet = alphabet;
    this.reversed = flags & PROG_REVERSED;
    this.captures = flags & PROG_CAPTURES;
    this.utf8 = flags & PROG_UTF8;
    this.unanchoredStart = 0;
    this.start = this.compile(re, flags & PROG_SET ? 0 : this.emit(INST_MATCH, 0, 0));
    if (flags & PROG_UNANCHORED) {
      const loop = this.emit(INST_SPLIT, this.start, 0);
      this.arg[loop] = this.emit(
        INST_CHAR,
        loop,
        alphabet.add(this.utf8 ? ANY_UTF8_UNIT : ANY_CHAR),
      );
      this.unanchoredStart = loop;
    }
    this.size = this.op.length;
    this.op = Uint8Array.from(this.op);
    this.next = Int32Array.from(this.next);
    this.arg = Int32Array.from(this.arg);
  }
  emit(op, next, arg) {
    this.op.push(op);
    this.next.push(next);
    this.arg.push(arg);
    return this.op.length - 1;
  }

  emitSplit(lazy, preferred, other) {
    return lazy ? this.emit(INST_SPLIT, other, preferred) : this.emit(INST_SPLIT, preferred, other);
  }

  compile(node, next) {
    const subs = node.subs,
      lazy = (node.flags & NON_GREEDY) !== 0;
    switch (node.op) {
      case OP_NO_MATCH:
        return 0;
      case OP_EMPTY:
        return next;
      case OP_LITERAL:
      case OP_CLASS:
        return this.emit(INST_CHAR, next, this.alphabet.add(rangesOf(node)));
      case OP_CONCAT:
        if (this.reversed) for (let i = 0; i < subs.length; i++) next = this.compile(subs[i], next);
        else for (let i = subs.length - 1; i >= 0; i--) next = this.compile(subs[i], next);
        return next;
      case OP_ALTERNATE: {
        let rest = this.compile(subs[subs.length - 1], next);
        for (let i = subs.length - 2; i >= 0; i--)
          rest = this.emit(INST_SPLIT, this.compile(subs[i], next), rest);
        return rest;
      }
      case OP_QUEST:
        return this.emitSplit(lazy, this.compile(subs[0], next), next);
      case OP_REPEAT: {
        if (!this.reversed) {
          let rest = this.compile(subs[1], next);
          for (let i = 1; i < node.max; i++)
            rest = this.emitSplit(lazy, this.compile(subs[0], rest), next);
          return rest;
        }
        const chains = [next];
        for (let i = 1; i < node.max; i++) chains.push(this.compile(subs[0], chains[i - 1]));
        let rest = this.compile(subs[1], chains.pop());
        while (chains.length) rest = this.emitSplit(lazy, rest, chains.pop());
        return rest;
      }
      case OP_PLUS:
      case OP_STAR: {
        const loop = this.emit(INST_SPLIT, next, next),
          body = this.compile(subs[0], loop);
        if (lazy) this.arg[loop] = body;
        else this.next[loop] = body;
        if (node.op === OP_PLUS) return body;

        return canBeEmpty(subs[0]) ? this.emitSplit(lazy, body, next) : loop;
      }
      case OP_CAPTURE:
        if (!this.captures) return this.compile(subs[0], next);
        return this.emit(
          INST_CAPTURE,
          this.compile(subs[0], this.emit(INST_CAPTURE, next, 2 * node.min + 1)),
          2 * node.min,
        );
      case OP_MATCH:
        return this.emit(INST_MATCH, 0, node.min);
    }
    const assertion = (this.reversed ? REVERSED_ASSERTION : FORWARD_ASSERTION)[node.op];
    this.alphabet.assertions |= assertion;
    return this.emit(INST_ASSERT, next, assertion);
  }
}

const TRANSITION_DEAD = 1,
  TRANSITION_MATCHED = 2;

const KEY_HOLDS_ROOTS = 8;
const DFA_MAX_CELLS = 1 << 18,
  DFA_MAX_KEY_CHARS = 1 << 21,
  BACKTRACK_MAX_STEPS = 1 << 25,
  SHARED_VISITED_MAX_BITS = 1 << 20,
  BACKTRACK_MAX_STACK = 1 << 21;

let keyUnits = new Uint16Array(1024),
  keyBytes = Buffer.from(keyUnits.buffer);
const LITTLE_ENDIAN = new Uint8Array(Uint16Array.of(1).buffer)[0] === 1;
function stateKey(context, ids, count = ids.length) {
  if (keyUnits.length < 3 * count + 1) {
    keyUnits = new Uint16Array(4 * count);
    keyBytes = Buffer.from(keyUnits.buffer);
  }
  let length = 0;
  keyUnits[length++] = context;
  for (let i = 0; i < count; i++) {
    const id = ids[i];
    if (id < 0xffff) keyUnits[length++] = id;
    else {
      keyUnits[length++] = 0xffff;
      keyUnits[length++] = id >>> 16;
      keyUnits[length++] = id & 0xffff;
    }
  }
  if (LITTLE_ENDIAN) return keyBytes.toString('utf16le', 0, 2 * length);
  let key = '';
  for (let i = 0; i < length; i++) key += fromCharCode(keyUnits[i]);
  return key;
}

const readStateKey = (key, ids) => {
  let count = 0;
  for (let i = 1; i < key.length; i++) {
    let id = key.charCodeAt(i);
    if (id === 0xffff) id = key.charCodeAt(++i) * 0x10000 + key.charCodeAt(++i);
    ids[count++] = id;
  }
  return count;
};

class ClosureScratch {
  constructor(size) {
    this.seen = new Uint32Array(size);
    this.generation = 0;
    this.stack = new Int32Array(size + 1);
    this.ids = new Int32Array(size + 1);
    this.roots = new Int32Array(size + 1);
    this.out = new Int32Array(size + 1);
  }
  nextGeneration() {
    if (++this.generation > 0xfffffff0) {
      this.seen.fill(0);
      this.generation = 1;
    }
    return this.generation;
  }
}

// The instructions that wait for a character (or for the next one, to settle an assertion)
// when the search stands at `roots`. Only for programs compiled without captures.
function closure(prog, scratch, roots, count, before, after) {
  const { op, next, arg } = prog,
    { seen, stack, out } = scratch,
    generation = scratch.nextGeneration();
  let found = 0;
  for (let r = 0; r < count; r++) {
    let depth = 0;
    stack[depth++] = roots[r];
    while (depth > 0) {
      let id = stack[--depth];
      while (seen[id] !== generation) {
        seen[id] = generation;
        const code = op[id];
        if (code === INST_CHAR) {
          out[found++] = id;
          break;
        }
        if (code === INST_SPLIT) {
          stack[depth++] = arg[id];
          id = next[id];
        } else if (code === INST_ASSERT) {
          if (
            after === AFTER_UNKNOWN &&
            arg[id] !== ASSERT_BEGIN_LINE &&
            arg[id] !== ASSERT_BEGIN_TEXT
          ) {
            out[found++] = id;
            break;
          }
          if (!assertionHolds(arg[id], before, after)) break;
          id = next[id];
        } else {
          if (code !== INST_FAIL) out[found++] = id;
          break;
        }
      }
    }
  }
  return found;
}

class DFA {
  constructor(prog, longest) {
    const alphabet = prog.alphabet;
    alphabet.build();
    this.prog = prog;
    this.alphabet = alphabet;
    this.longest = longest;
    this.utf8 = prog.utf8;

    this.updating = 1;
    this.stride = alphabet.classCount + 1;
    this.maxCells = Math.max(DFA_MAX_CELLS, this.stride * 8);
    this.scratch = new ClosureScratch(prog.size);
    this.loadedCount = this.resets = 0;
    this.table = null;
    this.reset();
  }
  reset() {
    this.updating = 1;
    this.table = new Int32Array(Math.max(this.stride * 8, 64));
    this.nextState = this.stride;
    this.keyChars = 0;
    this.keys = [''];
    this.contextMatches = [0];
    this.stateByKey = new Map();
    this.startStates = [0, 0, 0, 0, 0];
    this.resets++;
    this.skipTable = undefined;
    this.updating = 0;
  }

  buildSkipTable() {
    const start = this.startState(0),
      alphabet = this.alphabet,
      latin1Class = alphabet.latin1Class,
      resets = this.resets,
      skip = new Uint8Array(256);
    let count = 0;
    this.skipTable = null;
    if (alphabet.assertions || this.longest || !start) return;
    if (!this.utf8) {
      for (let c = 0; c < 256; c++) {
        const next =
          this.table[start + latin1Class[c]] || this.computeTransition(start, latin1Class[c]);
        if (this.resets !== resets) return;
        if (next === start) {
          skip[c] = 1;
          count++;
        }
      }
      if (count >= 64) this.skipTable = skip;
      return;
    }
    const stay = new Int8Array(alphabet.classCount);
    const stays = (cls) => {
      let cached = stay[cls];
      if (!cached) {
        const next = this.table[start + cls] || this.computeTransition(start, cls);
        if (this.resets !== resets) return -2;
        cached = stay[cls] = next === start ? 1 : -1;
      }
      return cached;
    };
    for (let c = 0; c < 128; c++) {
      const ok = stays(latin1Class[c]);
      if (ok === -2) return;
      if (ok > 0) {
        skip[c] = 1;
        count++;
      }
    }
    const invalidOk = stays(alphabet.invalidClass);
    if (invalidOk === -2) return;
    if (invalidOk > 0) {
      skip.fill(1, 0x80, 0xc2);
      skip.fill(1, 0xf5, 256);
      count += 77;
      const wideOk = stays(alphabet.wideClass);
      if (wideOk === -2) return;
      const { starts, intervalClass } = alphabet,
        nStarts = starts.length;
      let idx = 0;
      for (let b0 = 0xc2; b0 <= 0xf4; b0++) {
        let lo, hi, needsWide;
        if (b0 < 0xe0) {
          lo = (b0 & 0x1f) << 6;
          hi = lo | 0x3f;
          needsWide = 0;
        } else if (b0 < 0xf0) {
          lo = b0 === 0xe0 ? 0x800 : (b0 & 0x0f) << 12;
          hi = ((b0 & 0x0f) << 12) | 0xfff;
          needsWide = b0 === 0xe0;
        } else {
          lo = b0 === 0xf0 ? 0x10000 : (b0 & 0x07) << 18;
          hi = Math.min(MAX_CODE_POINT, ((b0 & 0x07) << 18) | 0x3ffff);
          needsWide = b0 === 0xf0 || b0 === 0xf4;
        }
        while (idx + 1 < nStarts && starts[idx + 1] <= lo) idx++;
        if (needsWide && wideOk < 0) continue;
        let allStay = 1;
        for (let j = idx; j < nStarts && starts[j] <= hi; j++) {
          const ok = stays(intervalClass[j]);
          if (ok === -2) return;
          if (ok < 0) {
            allStay = 0;
            break;
          }
        }
        if (allStay) {
          skip[b0] = 1;
          count++;
        }
      }
    }
    if (count >= 64) this.skipTable = skip;
  }

  stateFor(roots, count, before) {
    const scratch = this.scratch,
      { out: ids, seen } = scratch;
    let found = closure(this.prog, scratch, roots, count, before, AFTER_UNKNOWN);
    if (!found) return 0;
    let waitsForNext = false;
    if (this.alphabet.assertions) {
      const op = this.prog.op;
      for (let i = 0; i < found && !waitsForNext; i++) waitsForNext = op[ids[i]] === INST_ASSERT;
    }
    let context = before;
    if (waitsForNext) {
      const generation = scratch.nextGeneration();
      found = 0;
      for (let i = 0; i < count; i++)
        if (seen[roots[i]] !== generation) {
          seen[roots[i]] = generation;
          ids[found++] = roots[i];
        }
      context |= KEY_HOLDS_ROOTS;
    } else context = 0;
    if (this.longest) ids.subarray(0, found).sort();
    const key = stateKey(context, ids, found);
    let state = this.stateByKey.get(key);
    if (state !== undefined) return state;
    this.updating = 1;
    state = this.nextState;
    this.nextState += this.stride;
    this.keyChars += key.length;
    if (this.nextState > this.table.length) this.table = grow(this.table);
    this.stateByKey.set(key, state);
    this.keys.push(key);
    this.contextMatches.push(0);
    this.updating = 0;
    return state;
  }
  startState(context) {
    let state = this.startStates[context];
    if (!state)
      state = this.startStates[context] = this.stateFor(
        [this.prog.unanchoredStart || this.prog.start],
        1,
        context,
      );
    return state;
  }

  loadIds(state, after) {
    const key = this.keys[state / this.stride],
      context = state ? key.charCodeAt(0) : 0,
      { ids, out } = this.scratch;
    this.loadedCount = readStateKey(key, ids);
    if (!(context & KEY_HOLDS_ROOTS)) return ids;
    this.loadedCount = closure(this.prog, this.scratch, ids, this.loadedCount, context, after);
    return out;
  }

  computeTransition(state, cls) {
    const { op, next, arg } = this.prog,
      { classCount: K, classContext, membership } = this.alphabet,
      after = cls === K ? AT_END : classContext[cls],
      ids = this.loadIds(state, after),
      roots = this.scratch.roots;
    let count = 0,
      matched = 0;
    for (let i = 0; i < this.loadedCount; i++) {
      const id = ids[i];
      if (op[id] === INST_MATCH) {
        matched = 1;
        if (!this.longest) break;
      } else if (cls !== K && membership[arg[id] * K + cls] === 1) roots[count++] = next[id];
    }
    const full = this.nextState + this.stride > this.maxCells || this.keyChars > DFA_MAX_KEY_CHARS;
    if (full) this.reset();
    const target = count ? this.stateFor(roots, count, after) : 0,
      value = matched ? -(target * 4 + TRANSITION_MATCHED) : target || -TRANSITION_DEAD;
    if (!full) this.table[state + cls] = value;
    return value;
  }

  matchesBefore(state, context) {
    const index = state / this.stride;
    let answer = (this.contextMatches[index] >> context) & 3;
    if (!answer) {
      const ids = this.loadIds(state, context);
      answer = 1;
      for (let j = 0; j < this.loadedCount; j++)
        if (this.prog.op[ids[j]] === INST_MATCH) {
          answer = 2;
          break;
        }
      this.contextMatches[index] |= answer << context;
    }
    return answer === 2;
  }

  // Previous searches on this string found no further match from up to eight
  // recent (pos, state) checkpoints. Follow each path up to the new position;
  // if any agrees on state, determinism rules out the entire remaining suffix.
  joinsFailedTail(text, pos, state, tail) {
    if (tail.table !== this.table || !tail.count) return false;
    const { alphabet, table, utf8 } = this,
      isString = typeof text === 'string',
      length = text.length,
      latin1Class = alphabet.latin1Class,
      positions = tail.pos,
      states = tail.state,
      count = tail.count,
      last = tail.next - 1;
    let budget = 64;
    for (let k = 0; k < count && budget > 0; k++) {
      const slot = (last - k) & 7,
        startPos = positions[slot],
        gap = pos - startPos;
      if (gap < 0 || gap > budget) continue;
      let prev = states[slot],
        i = startPos;
      if (utf8) {
        while (i < pos) {
          const b = isString ? text.charCodeAt(i) : text[i];
          if (b < 128) {
            prev = table[prev + latin1Class[b]];
            i++;
          } else {
            const cls = isString
              ? utf8ClassAtString(alphabet, text, i, length, b)
              : utf8ClassAtBytes(alphabet, text, i, length, b);
            prev = table[prev + (cls & CLASS_MASK)];
            i += cls >>> 16;
          }
          budget--;
          if (prev <= 0) break;
        }
      } else {
        while (i < pos) {
          const c = isString ? text.charCodeAt(i) : text[i],
            cls = c < 256 ? latin1Class[c] : classAt(alphabet, text, i, length, c);
          prev = table[prev + (cls & CLASS_MASK)];
          budget--;
          if (prev <= 0) break;
          i += cls >= PAIR_BIT ? 2 : 1;
        }
      }
      if (i === pos && prev === state) return true;
    }
    return false;
  }

  searchForward(text, pos, wantEnd, tail) {
    if (this.utf8) return this.searchForwardUtf8(text, pos, wantEnd, tail);
    if (this.updating) this.reset();
    const isString = typeof text === 'string',
      length = text.length,
      alphabet = this.alphabet,
      latin1Class = alphabet.latin1Class;
    let lastEnd = -1,
      tailPos = 0,
      tailState = 0,
      tailTable = null;
    if (!isString && this.skipTable === undefined) this.buildSkipTable();
    let state = this.startState(
        isString ? contextBefore(text, pos) : pos ? contextOf(text[pos - 1]) : CONTEXT_EDGE,
      ),
      table = this.table,
      skip = this.skipTable,
      start = this.startStates[0];
    while (pos < length) {
      let c = 0,
        cls = 0,
        value = 0,
        charStart = 0;
      if (isString) {
        for (;;) {
          c = text.charCodeAt(pos);
          if (c > 255) break;
          value = table[state + latin1Class[c]];
          if (value <= 0) break;
          state = value;
          if (++pos === length) break;
        }
        if (pos === length) break;
        if (c > 255 && alphabet.pageBlock) {
          const pageBlock = alphabet.pageBlock,
            blockClasses = alphabet.blockClasses;
          for (;;) {
            if (c < 256) value = table[state + latin1Class[c]];
            else if (c < 0xd800 || c >= 0xe000) {
              const block = pageBlock[c >> 8];
              if (!block) break;
              value = table[state + blockClasses[(block << 8) + (c & 255)]];
            } else break;
            if (value <= 0) break;
            state = value;
            if (++pos === length) break;
            c = text.charCodeAt(pos);
          }
          if (pos === length) break;
        }
        charStart = pos++;
        if (c < 256) cls = latin1Class[c];
        else {
          cls = classAt(alphabet, text, charStart, length, c);
          if (cls >= PAIR_BIT) {
            cls &= CLASS_MASK;
            pos++;
          }
        }
        value = table[state + cls];
        if (value > 0) {
          state = value;
          continue;
        }
      } else {
        if (skip && state === start) {
          while (pos < length && skip[text[pos]]) pos++;
          if (pos === length) break;
        }
        do {
          cls = latin1Class[text[pos]];
          value = table[state + cls];
          if (value <= 0) break;
          state = value;
        } while (++pos < length && !(skip && state === start));
        if (pos === length) break;
        if (value > 0) continue;
        charStart = pos++;
      }
      if (!value) {
        value = this.computeTransition(state, cls);
        table = this.table;
        if (!this.skipTable) skip = null;
        if (value > 0) {
          state = value;
          continue;
        }
      }
      value = -value;
      state = value >> 2;
      if ((value & 3) === TRANSITION_MATCHED) {
        if (!wantEnd) return 0;
        lastEnd = charStart;
        if (!state) return lastEnd;
        if (tail) {
          tailPos = pos;
          tailState = state;
          tailTable = table;
          if (this.joinsFailedTail(text, pos, state, tail)) break;
        }
      }
      if (!state) break;
    }
    if (state && pos === length) {
      let value = table[state + alphabet.classCount];
      if (!value) value = this.computeTransition(state, alphabet.classCount);
      if ((-value & 3) === TRANSITION_MATCHED && value < 0) return length;
    }
    // Only the continuation of the last match is known to have failed.
    // A table reset or resize invalidates the checkpoints by identity.
    if (tailTable) {
      if (tail.table !== tailTable) {
        tail.table = tailTable;
        tail.count = tail.next = 0;
        tail.pos ??= new Int32Array(8);
        tail.state ??= new Int32Array(8);
      }
      const slot = tail.next;
      tail.pos[slot] = tailPos;
      tail.state[slot] = tailState;
      tail.next = (slot + 1) & 7;
      if (tail.count < 8) tail.count++;
    }
    return lastEnd;
  }

  searchForwardUtf8(text, pos, wantEnd, tail) {
    if (typeof text === 'string') return this.searchForwardUtf8String(text, pos, wantEnd, tail);
    if (this.updating) this.reset();
    const length = text.length,
      alphabet = this.alphabet,
      latin1Class = alphabet.latin1Class;
    let lastEnd = -1,
      tailPos = 0,
      tailState = 0,
      tailTable = null;
    if (this.skipTable === undefined) this.buildSkipTable();
    let state = this.startState(pos ? contextOf(text[pos - 1]) : CONTEXT_EDGE),
      table = this.table,
      skip = this.skipTable,
      start = this.startStates[0],
      pageBlock = alphabet.pageBlock,
      blockClasses = alphabet.blockClasses;
    while (pos < length) {
      if (skip && state === start) {
        while (pos < length && skip[text[pos]]) pos++;
        if (pos === length) break;
      }
      let cls = 0,
        value = 0,
        charStart = 0;
      for (;;) {
        const b0 = text[pos];
        if (b0 < 128) {
          cls = latin1Class[b0];
          value = table[state + cls];
          if (value <= 0) {
            charStart = pos++;
            break;
          }
          state = value;
          if (++pos === length || (skip && state === start)) break;
        } else if (b0 >= 0xc2 && b0 < 0xe0 && pos + 1 < length) {
          const b1 = text[pos + 1];
          if ((b1 & 0xc0) === 0x80) {
            const cp = ((b0 & 0x1f) << 6) | (b1 & 0x3f);
            if (cp < 256) cls = latin1Class[cp];
            else {
              const block = pageBlock ? pageBlock[cp >> 8] : 0;
              if (block) cls = blockClasses[(block << 8) + (cp & 255)];
              else {
                cls = alphabet.classOf(cp);
                pageBlock = alphabet.pageBlock;
                blockClasses = alphabet.blockClasses;
              }
            }
            value = table[state + cls];
            if (value <= 0) {
              charStart = pos;
              pos += 2;
              break;
            }
            state = value;
            pos += 2;
            if (pos === length || (skip && state === start)) break;
            continue;
          }
          cls = alphabet.invalidClass;
          value = table[state + cls];
          if (value <= 0) {
            charStart = pos++;
            break;
          }
          state = value;
          if (++pos === length || (skip && state === start)) break;
        } else if (b0 >= 0xe0 && b0 < 0xf0 && pos + 2 < length) {
          const b1 = text[pos + 1],
            b2 = text[pos + 2];
          if ((b1 & 0xc0) === 0x80 && (b2 & 0xc0) === 0x80) {
            if (b0 === 0xe0 && b1 < 0xa0) cls = alphabet.wideClass;
            else {
              const cp = ((b0 & 0x0f) << 12) | ((b1 & 0x3f) << 6) | (b2 & 0x3f);
              const block = pageBlock ? pageBlock[cp >> 8] : 0;
              if (block) cls = blockClasses[(block << 8) + (cp & 255)];
              else {
                cls = alphabet.classOf(cp);
                pageBlock = alphabet.pageBlock;
                blockClasses = alphabet.blockClasses;
              }
            }
            value = table[state + cls];
            if (value <= 0) {
              charStart = pos;
              pos += 3;
              break;
            }
            state = value;
            pos += 3;
            if (pos === length || (skip && state === start)) break;
            continue;
          }
          cls = alphabet.invalidClass;
          value = table[state + cls];
          if (value <= 0) {
            charStart = pos++;
            break;
          }
          state = value;
          if (++pos === length || (skip && state === start)) break;
        } else {
          const packed = utf8ClassAtBytes(alphabet, text, pos, length, b0);
          pageBlock = alphabet.pageBlock;
          blockClasses = alphabet.blockClasses;
          cls = packed & CLASS_MASK;
          const step = packed >>> 16;
          value = table[state + cls];
          if (value <= 0) {
            charStart = pos;
            pos += step;
            break;
          }
          state = value;
          pos += step;
          if (pos === length || (skip && state === start)) break;
        }
      }
      if (value > 0) continue;
      if (!value) {
        value = this.computeTransition(state, cls);
        table = this.table;
        if (!this.skipTable) skip = null;
        if (value > 0) {
          state = value;
          continue;
        }
      }
      value = -value;
      state = value >> 2;
      if ((value & 3) === TRANSITION_MATCHED) {
        if (!wantEnd) return 0;
        lastEnd = charStart;
        if (!state) return lastEnd;
        if (tail) {
          tailPos = pos;
          tailState = state;
          tailTable = table;
          if (this.joinsFailedTail(text, pos, state, tail)) break;
        }
      }
      if (!state) break;
    }
    if (state && pos === length) {
      let value = table[state + alphabet.classCount];
      if (!value) value = this.computeTransition(state, alphabet.classCount);
      if ((-value & 3) === TRANSITION_MATCHED && value < 0) return length;
    }
    if (tailTable) {
      if (tail.table !== tailTable) {
        tail.table = tailTable;
        tail.count = tail.next = 0;
        tail.pos ??= new Int32Array(8);
        tail.state ??= new Int32Array(8);
      }
      const slot = tail.next;
      tail.pos[slot] = tailPos;
      tail.state[slot] = tailState;
      tail.next = (slot + 1) & 7;
      if (tail.count < 8) tail.count++;
    }
    return lastEnd;
  }

  searchForwardUtf8String(text, pos, wantEnd, tail) {
    if (this.updating) this.reset();
    const length = text.length,
      alphabet = this.alphabet,
      latin1Class = alphabet.latin1Class;
    let lastEnd = -1,
      tailPos = 0,
      tailState = 0,
      tailTable = null,
      state = this.startState(contextBefore(text, pos)),
      table = this.table;
    while (pos < length) {
      let cls = 0,
        value = 0,
        charStart = 0;
      for (;;) {
        const b0 = text.charCodeAt(pos);
        if (b0 < 128) {
          cls = latin1Class[b0];
          value = table[state + cls];
          if (value <= 0) {
            charStart = pos++;
            break;
          }
          state = value;
          if (++pos === length) break;
        } else {
          const packed = utf8ClassAtString(alphabet, text, pos, length, b0);
          cls = packed & CLASS_MASK;
          const step = packed >>> 16;
          value = table[state + cls];
          if (value <= 0) {
            charStart = pos;
            pos += step;
            break;
          }
          state = value;
          pos += step;
          if (pos === length) break;
        }
      }
      if (value > 0) continue;
      if (!value) {
        value = this.computeTransition(state, cls);
        table = this.table;
        if (value > 0) {
          state = value;
          continue;
        }
      }
      value = -value;
      state = value >> 2;
      if ((value & 3) === TRANSITION_MATCHED) {
        if (!wantEnd) return 0;
        lastEnd = charStart;
        if (!state) return lastEnd;
        if (tail) {
          tailPos = pos;
          tailState = state;
          tailTable = table;
          if (this.joinsFailedTail(text, pos, state, tail)) break;
        }
      }
      if (!state) break;
    }
    if (state && pos === length) {
      let value = table[state + alphabet.classCount];
      if (!value) value = this.computeTransition(state, alphabet.classCount);
      if ((-value & 3) === TRANSITION_MATCHED && value < 0) return length;
    }
    if (tailTable) {
      if (tail.table !== tailTable) {
        tail.table = tailTable;
        tail.count = tail.next = 0;
        tail.pos ??= new Int32Array(8);
        tail.state ??= new Int32Array(8);
      }
      const slot = tail.next;
      tail.pos[slot] = tailPos;
      tail.state[slot] = tailState;
      tail.next = (slot + 1) & 7;
      if (tail.count < 8) tail.count++;
    }
    return lastEnd;
  }

  searchBackward(text, end, limit, wantStart) {
    if (this.utf8) return this.searchBackwardUtf8(text, end, limit, wantStart);
    if (this.updating) this.reset();
    const isString = typeof text === 'string',
      alphabet = this.alphabet,
      latin1Class = alphabet.latin1Class,
      length = text.length;
    let pos = end,
      lastStart = -1,
      state = this.startState(
        isString
          ? contextAt(text, end, length)
          : end === length
            ? CONTEXT_EDGE
            : contextOf(text[end]),
      ),
      table = this.table;
    if (!state) return -1;
    while (pos > limit) {
      let c = 0,
        cls = 0,
        value = 0,
        charEnd = 0;
      if (isString) {
        for (;;) {
          c = text.charCodeAt(pos - 1);
          if (c > 255) break;
          value = table[state + latin1Class[c]];
          if (value <= 0) break;
          state = value;
          if (--pos === limit) break;
        }
        if (pos === limit) break;
        charEnd = pos--;
        if (c < 256) cls = latin1Class[c];
        else {
          cls = classBefore(alphabet, text, pos, c);
          if (cls >= PAIR_BIT) {
            cls &= CLASS_MASK;
            pos--;
          }
        }
        value = table[state + cls];
        if (value > 0) {
          state = value;
          continue;
        }
      } else {
        do {
          cls = latin1Class[text[pos - 1]];
          value = table[state + cls];
          if (value <= 0) break;
          state = value;
        } while (--pos > limit);
        if (pos === limit) break;
        charEnd = pos--;
      }
      if (!value) {
        value = this.computeTransition(state, cls);
        table = this.table;
        if (value > 0) {
          state = value;
          continue;
        }
      }
      value = -value;
      if ((value & 3) === TRANSITION_MATCHED) {
        if (!wantStart) return 0;
        lastStart = charEnd;
      }
      state = value >> 2;
      if (!state) return lastStart;
    }
    const before = limit
      ? contextOf(isString ? text.charCodeAt(limit - 1) : text[limit - 1])
      : CONTEXT_EDGE;
    if (before !== CONTEXT_EDGE) return this.matchesBefore(state, before) ? limit : lastStart;
    let value = this.table[state + alphabet.classCount];
    if (!value) value = this.computeTransition(state, alphabet.classCount);
    return value < 0 && (-value & 3) === TRANSITION_MATCHED ? 0 : lastStart;
  }

  searchBackwardUtf8(text, end, limit, wantStart) {
    if (this.updating) this.reset();
    const isString = typeof text === 'string',
      alphabet = this.alphabet,
      latin1Class = alphabet.latin1Class,
      length = text.length;
    let pos = end,
      lastStart = -1,
      state = this.startState(
        isString
          ? contextAt(text, end, length)
          : end === length
            ? CONTEXT_EDGE
            : contextOf(text[end]),
      ),
      table = this.table;
    if (!state) return -1;
    while (pos > limit) {
      let cls = 0,
        value = 0,
        charEnd = 0;
      if (isString) {
        for (;;) {
          const b = text.charCodeAt(pos - 1);
          if (b < 128) {
            cls = latin1Class[b];
            value = table[state + cls];
            if (value <= 0) {
              charEnd = pos--;
              break;
            }
            state = value;
            if (--pos === limit) break;
          } else {
            const packed = utf8ClassBeforeString(alphabet, text, pos, limit, b);
            cls = packed & CLASS_MASK;
            const step = packed >>> 16;
            value = table[state + cls];
            if (value <= 0) {
              charEnd = pos;
              pos -= step;
              break;
            }
            state = value;
            pos -= step;
            if (pos === limit) break;
          }
        }
      } else {
        for (;;) {
          const b = text[pos - 1];
          if (b < 128) {
            cls = latin1Class[b];
            value = table[state + cls];
            if (value <= 0) {
              charEnd = pos--;
              break;
            }
            state = value;
            if (--pos === limit) break;
          } else {
            const packed = utf8ClassBeforeBytes(alphabet, text, pos, limit, b);
            cls = packed & CLASS_MASK;
            const step = packed >>> 16;
            value = table[state + cls];
            if (value <= 0) {
              charEnd = pos;
              pos -= step;
              break;
            }
            state = value;
            pos -= step;
            if (pos === limit) break;
          }
        }
      }
      if (value > 0) continue;
      if (!value) {
        value = this.computeTransition(state, cls);
        table = this.table;
        if (value > 0) {
          state = value;
          continue;
        }
      }
      value = -value;
      if ((value & 3) === TRANSITION_MATCHED) {
        if (!wantStart) return 0;
        lastStart = charEnd;
      }
      state = value >> 2;
      if (!state) return lastStart;
    }
    const before = limit
      ? contextOf(isString ? text.charCodeAt(limit - 1) : text[limit - 1])
      : CONTEXT_EDGE;
    if (before !== CONTEXT_EDGE) return this.matchesBefore(state, before) ? limit : lastStart;
    let value = this.table[state + alphabet.classCount];
    if (!value) value = this.computeTransition(state, alphabet.classCount);
    return value < 0 && (-value & 3) === TRANSITION_MATCHED ? 0 : lastStart;
  }
}

let visited = new Uint32Array(2048),
  work = new Int32Array(256);
const unitAt = (text, i) => (typeof text === 'string' ? text.charCodeAt(i) : text[i]);

function addCapture(slot, pos, prev, slotCount) {
  let length = prev ? prev.length + 1 : 1;
  if (length > 4 * slotCount + 64) {
    const seen = new Uint8Array(slotCount),
      kept = [];
    for (let c = prev; c; c = c.prev)
      if (!seen[c.slot]) {
        seen[c.slot] = 1;
        kept.push(c);
      }
    prev = null;
    length = kept.length + 1;
    for (let i = kept.length - 1; i >= 0; i--)
      prev = { slot: kept[i].slot, pos: kept[i].pos, prev, length: kept.length - i };
  }
  return { slot, pos, prev, length };
}

// Set on a backtracker step that more than one instruction leads to.
const STEP_JOIN = 8;

class Captures {
  constructor(prog, groupCount) {
    prog.alphabet.build();
    this.prog = prog;
    this.alphabet = prog.alphabet;
    this.utf8 = prog.utf8;
    this.slotCount = 2 * groupCount + 2;

    // The backtracker must not explore an (instruction, position) pair twice. Every other
    // instruction has one predecessor, so it is reached twice only if a join before it was:
    // marking the joins alone keeps the search linear, with a much smaller visited set.
    const { op, next, arg, size } = prog,
      entries = new Uint8Array(size);
    entries[prog.start] = 1;
    for (let id = 0; id < size; id++) {
      const code = op[id];
      if (code === INST_FAIL || code === INST_MATCH) continue;
      if (entries[next[id]] < 2) entries[next[id]]++;
      if (code === INST_SPLIT && entries[arg[id]] < 2) entries[arg[id]]++;
    }
    this.steps = Uint8Array.from(op);
    this.joinIndex = new Int32Array(size);
    this.joinCount = 0;
    for (let id = 0; id < size; id++)
      if (entries[id] === 2) {
        this.steps[id] |= STEP_JOIN;
        this.joinIndex[id] = this.joinCount++;
      }
  }

  run(text, start, end, preferFirst = false) {
    const steps = this.prog.size * (end - start + 1);
    return (
      (steps <= BACKTRACK_MAX_STEPS ? this.backtrack(text, start, end, preferFirst) : null) ??
      this.pike(text, start, end)
    );
  }
  assertionAt(id, text, pos) {
    return assertionHolds(
      this.prog.arg[id],
      pos ? contextOf(unitAt(text, pos - 1)) : CONTEXT_EDGE,
      pos === text.length ? AT_END : contextOf(unitAt(text, pos)),
    );
  }

  backtrack(text, start, end, preferFirst) {
    const { next, arg, start: first } = this.prog,
      { steps, joinIndex, joinCount } = this,
      alphabet = this.alphabet,
      { latin1Class, membership, classCount: K } = alphabet,
      length = text.length,
      slots = new Array(this.slotCount).fill(-1),
      bits = joinCount * (end - start + 1),
      words = (bits + 31) >>> 5;
    let seen = visited;
    if (bits > SHARED_VISITED_MAX_BITS) seen = new Uint32Array(words);
    else if (visited.length < words) seen = visited = new Uint32Array(words * 2);
    else visited.fill(0, 0, words);

    // Pairs of (instruction, position); a negative instruction restores a capture slot.
    let stack = work,
      top = 0;
    stack[top++] = first;
    stack[top++] = start;
    while (top > 0) {
      let pos = stack[--top],
        id = stack[--top];
      if (id < 0) {
        slots[~id] = pos;
        continue;
      }
      for (;;) {
        let code = steps[id];
        if (code >= STEP_JOIN) {
          const bit = (pos - start) * joinCount + joinIndex[id],
            word = bit >>> 5,
            mask = 1 << (bit & 31),
            marks = seen[word];
          if (marks & mask) break;
          seen[word] = marks | mask;
          code -= STEP_JOIN;
        }
        if (code === INST_CHAR) {
          if (pos >= end) break;
          const c = text.charCodeAt(pos);
          if (this.utf8) {
            if (c < 128) {
              if (!membership[arg[id] * K + latin1Class[c]]) break;
              pos++;
            } else {
              const cls = utf8ClassAtString(alphabet, text, pos, end, c);
              if (!membership[arg[id] * K + (cls & CLASS_MASK)]) break;
              pos += cls >>> 16;
            }
          } else {
            const cls = c < 256 ? latin1Class[c] : classAt(alphabet, text, pos, length, c);
            if (!membership[arg[id] * K + (cls & CLASS_MASK)]) break;
            pos += cls >= PAIR_BIT ? 2 : 1;
          }
        } else if (code === INST_SPLIT || code === INST_CAPTURE) {
          if (top + 2 > stack.length) {
            if (stack.length >= BACKTRACK_MAX_STACK) {
              work = new Int32Array(256);
              return null;
            }
            stack = work = grow(stack);
          }
          if (code === INST_SPLIT) {
            stack[top++] = arg[id];
            stack[top++] = pos;
          } else {
            const slot = arg[id];
            stack[top++] = ~slot;
            stack[top++] = slots[slot];
            slots[slot] = pos;
          }
        } else if (code === INST_ASSERT) {
          if (
            !assertionHolds(
              arg[id],
              pos ? contextOf(text.charCodeAt(pos - 1)) : CONTEXT_EDGE,
              pos === length ? AT_END : contextOf(text.charCodeAt(pos)),
            )
          )
            break;
        } else {
          if (code !== INST_MATCH || (!preferFirst && pos !== end)) break;
          slots[0] = start;
          slots[1] = pos;
          return slots;
        }
        id = next[id];
      }
    }
    return null;
  }

  pike(text, start, end) {
    const { op, next, arg, size, start: first } = this.prog,
      { latin1Class, membership, classCount: K } = this.alphabet,
      isString = typeof text === 'string',
      utf8 = this.utf8,
      length = text.length,
      lastAdded = new Int32Array(size).fill(-1),
      stack = [];
    let best = null,
      bestEnd = -1,
      current = [],
      upcoming = [];

    const addThread = (list, id, captures, pos) => {
      stack.push(id, captures);
      while (stack.length) {
        captures = stack.pop();
        id = stack.pop();
        while (lastAdded[id] !== pos) {
          lastAdded[id] = pos;
          const code = op[id];
          if (code === INST_SPLIT) stack.push(arg[id], captures);
          else if (code === INST_CAPTURE)
            captures = addCapture(arg[id], pos, captures, this.slotCount);
          else if (code === INST_ASSERT) {
            if (!this.assertionAt(id, text, pos)) break;
          } else {
            if (code !== INST_FAIL) list.push(id, captures);
            break;
          }
          id = next[id];
        }
      }
    };
    addThread(current, first, { slot: 0, pos: start, prev: null, length: 1 }, start);
    for (let pos = start; current.length;) {
      let cls = -1,
        step = 1;
      if (pos < end) {
        const c = isString ? text.charCodeAt(pos) : text[pos];
        if (utf8) {
          if (c < 128) cls = latin1Class[c];
          else {
            const packed = isString
              ? utf8ClassAtString(this.alphabet, text, pos, end, c)
              : utf8ClassAtBytes(this.alphabet, text, pos, end, c);
            cls = packed & CLASS_MASK;
            step = packed >>> 16;
          }
        } else {
          cls = c < 256 ? latin1Class[c] : classAt(this.alphabet, text, pos, length, c);
          if (cls >= PAIR_BIT) {
            cls &= CLASS_MASK;
            step = 2;
          }
        }
      }
      const after = pos + step;
      for (let j = 0; j < current.length; j += 2) {
        const id = current[j];
        if (op[id] === INST_MATCH) {
          best = current[j + 1];
          bestEnd = pos;
          break;
        }
        if (cls < 0) continue;
        if (membership[arg[id] * K + cls] === 1)
          addThread(upcoming, next[id], current[j + 1], after);
      }
      if (cls < 0) break;
      pos = after;
      const done = current;
      current = upcoming;
      upcoming = done;
      upcoming.length = 0;
    }
    if (!best) return null;
    const slots = new Array(this.slotCount).fill(-1);
    for (let c = best; c; c = c.prev) if (slots[c.slot] < 0) slots[c.slot] = c.pos;
    slots[1] = bestEnd;
    return slots;
  }
}

const hasAssertion = (node) =>
  (node.op >= OP_BEGIN_LINE && node.op <= OP_NO_WORD_BOUNDARY) ||
  (node.subs !== null && node.subs.some(hasAssertion));

function collapseNullableRepeats(node) {
  if (!node.subs) return node;
  if (
    node.op === OP_REPEAT &&
    node.max < 0 &&
    node.min >= 2 &&
    !(node.flags & NON_GREEDY) &&
    canBeEmpty(node.subs[0]) &&
    !hasAssertion(node.subs[0])
  )
    return tree(OP_STAR, node.flags, [collapseNullableRepeats(node.subs[0])]);
  let copy = null;
  for (let i = 0; i < node.subs.length; i++) {
    const sub = collapseNullableRepeats(node.subs[i]);
    if (sub !== node.subs[i]) (copy ??= node.subs.slice())[i] = sub;
  }
  return copy ? tree(node.op, node.flags, copy, node.min, node.max) : node;
}

class Machine {
  constructor(tree, groupCount, utf8 = 0) {
    this.groupCount = groupCount;
    this.utf8 = utf8 ? PROG_UTF8 : 0;
    const coalesced = coalesce(tree),
      collapsed = collapseNullableRepeats(coalesced);
    this.exactTree = coalesced === collapsed ? null : coalesced;
    this.tree = simplify(collapsed);
    this.alphabet = new Alphabet(this.utf8);
    this.anchored = anchoredAtStart(tree);
    if (!this.anchored) this.alphabet.add(this.utf8 ? ANY_UTF8_UNIT : ANY_CHAR);
    this.anchoredEndOnly = !this.anchored && anchoredAtEnd(tree);
    this.anchoredBothEnds = this.anchored && anchoredAtEnd(tree);
    this.forwardProg = this.cachedSearchDFA = this.cachedAnchoredDFA = null;
    this.cachedBackDFA = this.cachedCaptureProg = this.cachedCaptures = null;
    this.lastEnd = 0;
  }
  mainProg() {
    return (this.forwardProg ??= new Prog(
      this.tree,
      this.alphabet,
      (this.anchored ? 0 : PROG_UNANCHORED) | this.utf8,
    ));
  }
  captureProg() {
    return (this.cachedCaptureProg ??= new Prog(
      this.exactTree ? simplify(this.exactTree) : this.tree,
      this.alphabet,
      PROG_CAPTURES | this.utf8,
    ));
  }
  searchDFA() {
    return (this.cachedSearchDFA ??= new DFA(this.mainProg(), 0));
  }
  anchoredDFA() {
    return (this.cachedAnchoredDFA ??= new DFA(
      this.anchored ? this.mainProg() : new Prog(this.tree, this.alphabet, this.utf8),
      0,
    ));
  }
  backDFA() {
    if (!this.cachedBackDFA) {
      this.mainProg();
      this.cachedBackDFA = new DFA(
        new Prog(this.tree, this.alphabet, PROG_REVERSED | this.utf8),
        1,
      );
    }
    return this.cachedBackDFA;
  }
  captures() {
    return (this.cachedCaptures ??= new Captures(this.captureProg(), this.groupCount));
  }
  test(text, pos, sticky) {
    return sticky
      ? this.anchoredDFA().searchForward(text, pos, 0) >= 0
      : this.anchoredEndOnly || (this.anchoredBothEnds && !pos && text.length > 32)
        ? this.backDFA().searchBackward(text, text.length, pos, 0) >= 0
        : this.searchDFA().searchForward(text, pos, 0) >= 0;
  }

  matchEnd(text, pos, sticky, tail) {
    return sticky
      ? this.anchoredDFA().searchForward(text, pos, 1, tail)
      : this.anchoredEndOnly
        ? text.length
        : this.searchDFA().searchForward(text, pos, 1, tail);
  }
  walkBack(text, end, pos) {
    return this.backDFA().searchBackward(text, end, pos, 1);
  }
  locate(text, pos, sticky, tail) {
    const end = this.matchEnd(text, pos, sticky, tail);
    if (end < 0) return -1;
    this.lastEnd = end;
    return sticky || this.anchored ? pos : this.walkBack(text, end, pos);
  }
  exactMatch(text, start) {
    // Collapsing nullable counted repeats preserves the leftmost start, not
    // the priority of possible ends. Let the original program choose the end.
    return typeof text === 'string'
      ? this.captures().run(text, start, text.length, true)
      : this.captures().pike(text, start, text.length);
  }
  find(text, pos, sticky, tail) {
    const start = this.locate(text, pos, sticky, tail);
    if (start >= 0 && this.exactTree) {
      const slots = this.exactMatch(text, start);
      if (!slots) return -1;
      this.lastEnd = slots[1];
    }
    return start;
  }
  exec(text, pos, sticky, tail) {
    if (this.anchoredBothEnds && !pos && typeof text === 'string' && text.length <= 256)
      return this.captures().run(text, 0, text.length);
    pos = this.locate(text, pos, sticky, tail);
    if (pos < 0) return null;
    if (this.exactTree) return this.exactMatch(text, pos);
    const end = this.lastEnd;
    if (!this.groupCount) return [pos, end];
    if (typeof text === 'string') return this.captures().run(text, pos, end);
    if (end - pos > MAX_CARRIER) return this.captures().pike(text, pos, end);

    const from = pos ? pos - 1 : 0,
      slots = this.captures().run(
        text.latin1Slice(from, Math.min(end + 1, text.length)),
        pos - from,
        end - from,
      );
    if (slots) for (let i = 0; i < slots.length; i++) if (slots[i] >= 0) slots[i] += from;
    return slots;
  }
}

// A SetDFA transition is the next state, SET_DEAD, or SET_DEAD - 1 - k for entry k of the
// transitions that report matches (hitLists and hitTargets).
const SET_DEAD = -1,
  NO_RESULTS = [],
  SOME_RESULT = [-1],
  SET_DONE = -1,
  NOT_ITERABLE = 'Expected an iterable of patterns as the 1st argument.',
  ANCHORS = ['unanchored', 'start', 'both'],
  DEFAULT_MAX_MEM = 8 << 20;

const FLAG_IGNORE_CASE = 4,
  FLAG_MULTILINE = 8,
  FLAG_DOT_ALL = 16,
  FLAG_UNICODE = 32,
  SET_FLAGS = 60;

const sortNumbers = (list) => {
  if (list.length > 32) return list.sort((a, b) => a - b);
  for (let i = 1; i < list.length; i++) {
    const value = list[i];
    let j = i;
    for (; j > 0 && list[j - 1] > value; j--) list[j] = list[j - 1];
    list[j] = value;
  }
  return list;
};
const isAscii = (s) => {
  for (let i = 0; i < s.length; i++) if (s.charCodeAt(i) >= 128) return 0;
  return 1;
};
let literalScanSawSlash = 0;

function requiredLiteral(source, ignoreCase, syntax) {
  const n = source.length;
  if (!n || n > 256) return null;
  let depth = 0,
    quantifiable = 0,
    best = '',
    run = '';
  literalScanSawSlash = 0;
  const endRun = () => {
    if (run.length > best.length) best = run;
    run = '';
  };
  const quantifiedNext = (i) =>
    i < n && (source.charCodeAt(i) === 42 || source.charCodeAt(i) === 63);
  for (let i = 0; i < n;) {
    const c = source.charCodeAt(i);
    if (c < 32 || c >= 127 || c === 123 || c === 125) return null;
    if (c === 92) {
      if (i + 1 >= n) return null;
      const escaped = source.charCodeAt(i + 1);
      i += 2;
      if (escaped === 46 || escaped === 45 || escaped === 95) {
        if (!depth) {
          if (quantifiedNext(i)) endRun();
          else run += fromCharCode(escaped);
        }
        quantifiable = 1;
      } else if (escaped === 100 || escaped === 119 || escaped === 115) {
        endRun();
        quantifiable = 1;
      } else if (escaped === 98 || escaped === 66) quantifiable = 0;
      else return null;
    } else if (c === 91) {
      endRun();
      i++;
      if (i >= n || source.charCodeAt(i) === 94 || source.charCodeAt(i) === 93) return null;
      while (i < n && source.charCodeAt(i) !== 93) {
        const d = source.charCodeAt(i++);
        if (d < 32 || d >= 127 || d === 92 || d === 91 || d === 45) return null;
      }
      if (i >= n) return null;
      i++;
      quantifiable = 1;
    } else if (c === 40) {
      if (i + 1 < n && source.charCodeAt(i + 1) === 63) return null;
      endRun();
      if (++depth > 4) return null;
      i++;
      quantifiable = 0;
    } else if (c === 41) {
      if (--depth < 0) return null;
      endRun();
      i++;
      quantifiable = 1;
    } else if (c === 124) {
      if (!depth) return null;
      endRun();
      i++;
      quantifiable = 0;
    } else if (c === 42 || c === 43 || c === 63) {
      const d = source.charCodeAt(i + 1);
      if (!quantifiable || (i + 1 < n && (d === 42 || d === 43 || d === 63))) return null;
      if (c === 43) {
        const last = run.slice(-1);
        endRun();
        run = last;
      } else endRun();
      i++;
      quantifiable = 0;
    } else if (c === 94 || c === 36) {
      i++;
      quantifiable = 0;
    } else if (c === 46) {
      endRun();
      i++;
      quantifiable = 1;
    } else {
      const start = i;
      let d = c;
      do {
        if (d === 47) literalScanSawSlash = 1;
        if (++i === n) break;
        d = source.charCodeAt(i);
      } while (d >= 32 && d < 127 && !syntax[d]);
      if (!depth) {
        // A quantifier applies only to the last character of the span.
        const optional = quantifiedNext(i);
        run += source.slice(start, optional ? i - 1 : i);
        if (optional) endRun();
      }
      quantifiable = 1;
    }
  }
  if (depth) return null;
  endRun();
  if (!best) return null;
  return ignoreCase ? best.toLowerCase() : best;
}

class SetDFA {
  constructor(prog, patternCount, unanchored, memoryLimit) {
    prog.alphabet.build();
    this.prog = prog;
    this.alphabet = prog.alphabet;
    this.stride = prog.alphabet.classCount + 1;
    this.scratch = new ClosureScratch(prog.size);
    this.unanchored = unanchored;
    this.memoryLimit = Math.max(memoryLimit, this.stride * 32);
    this.startInfos = [];
    this.startSteps = new Map();
    this.foundIn = new Float64Array(patternCount);
    this.runCount = this.resultsCopied = this.updating = 0;
    this.results = NO_RESULTS;
    this.reset();
  }
  reset() {
    this.updating = 1;
    this.table = new Int32Array(Math.max(this.stride * 8, 256));
    this.hitLists = [];
    this.hitTargets = [];
    this.nextState = this.stride;
    this.memoryUsed = 0;
    this.keys = [stateKey(0, [])];
    this.stateByKey = new Map();
    this.startStates = [];
    this.startHits = [];
    this.beginState = -1;
    this.updating = 0;
  }

  closeOver(roots, before, after, hits) {
    const count = closure(this.prog, this.scratch, roots, roots.length, before, after),
      out = this.scratch.out,
      { op, arg } = this.prog,
      ids = [];
    for (let i = 0; i < count; i++) {
      const id = out[i];
      if (op[id] === INST_MATCH) hits.push(arg[id]);
      else ids.push(id);
    }
    return ids;
  }

  startInfo(context) {
    if (this.startInfos[context]) return this.startInfos[context];
    const hits = [],
      ids = this.closeOver([this.prog.start], context, AFTER_UNKNOWN, hits),
      contains = new Uint8Array(this.prog.size);
    for (const id of ids) contains[id] = 1;
    const plain = context ? this.startInfo(0) : null,
      contextMatters =
        ids.some((id) => this.prog.op[id] === INST_ASSERT) ||
        (plain !== null &&
          (hits.length !== plain.hits.length ||
            ids.length !== plain.ids.length ||
            ids.some((id) => !plain.contains[id])));
    return (this.startInfos[context] = { ids, hits, contains, contextMatters });
  }

  advance(ids, before, cls, hits) {
    const { op, next, arg } = this.prog,
      { classCount: K, membership, classContext } = this.alphabet;
    if (ids.some((id) => op[id] === INST_ASSERT))
      ids = this.closeOver(ids, before, cls === K ? AT_END : classContext[cls], hits);
    const roots = [];
    if (cls !== K)
      for (let i = 0; i < ids.length; i++)
        if (membership[arg[ids[i]] * K + cls] === 1) roots.push(next[ids[i]]);
    return roots;
  }
  startStep(context, cls) {
    const key = context * this.stride + cls;
    let step = this.startSteps.get(key);
    if (!step) {
      const hits = [];
      step = { roots: this.advance(this.startInfo(context).ids, context, cls, hits), hits };
      this.startSteps.set(key, step);
    }
    return step;
  }
  stateFor(ids, context) {
    if (!ids.length && !this.unanchored) return 0;
    const op = this.prog.op;
    let keepContext = this.unanchored && this.startInfo(context).contextMatters;
    for (let i = 0; i < ids.length && !keepContext; i++) keepContext = op[ids[i]] === INST_ASSERT;
    if (!keepContext) context = 0;
    ids.sort((a, b) => a - b);
    const key = stateKey(context, ids);
    let state = this.stateByKey.get(key);
    if (state !== undefined) return state;
    this.updating = 1;
    state = this.nextState;
    this.nextState += this.stride;
    this.memoryUsed += key.length;
    if (this.nextState > this.table.length) this.table = grow(this.table);
    this.stateByKey.set(key, state);
    this.keys.push(key);
    this.updating = 0;
    return state;
  }
  startState(context) {
    const state = this.startStates[context];
    if (state >= 0) return state;
    const hits = [],
      ids = this.unanchored ? [] : this.closeOver([this.prog.start], context, AFTER_UNKNOWN, hits);
    this.startHits[context] = sortNumbers([
      ...new Set(this.unanchored ? this.startInfo(context).hits : hits),
    ]);
    return (this.startStates[context] = this.stateFor(ids, context));
  }

  computeTransition(state, cls) {
    const key = this.keys[(state / this.stride) | 0],
      context = key.charCodeAt(0),
      ids = [];
    readStateKey(key, ids);
    let hits = [],
      roots = this.advance(ids, context, cls, hits);
    if (this.unanchored) {
      const step = this.startStep(context, cls);
      roots = roots.concat(step.roots);
      hits.push(...step.hits);
    }
    const full = (this.nextState + this.stride) * 4 + this.memoryUsed * 2 > this.memoryLimit;
    if (full) this.reset();
    let target = 0;
    if (cls !== this.alphabet.classCount) {
      const after = this.alphabet.classContext[cls];
      let nextIds = this.closeOver(roots, after, AFTER_UNKNOWN, hits);
      if (this.unanchored) {
        const start = this.startInfo(after);
        hits.push(...start.hits);
        nextIds = nextIds.filter((id) => !start.contains[id]);
      }
      target = this.stateFor(nextIds, after);
    }
    let value = target || SET_DEAD;
    if (hits.length) {
      if (hits.length > 1) hits = sortNumbers([...new Set(hits)]);
      value = SET_DEAD - 1 - this.hitLists.length;
      this.hitLists.push(hits);
      this.hitTargets.push(target);
      if (!full) this.memoryUsed += hits.length;
    }
    if (!full) this.table[state + cls] = value;
    return value;
  }

  match(text, all, ids) {
    if (this.updating) this.reset();
    if (this.beginState < 0) this.beginState = this.startState(CONTEXT_EDGE);
    let state = this.beginState;
    const startHits = this.startHits[CONTEXT_EDGE];
    this.results = NO_RESULTS;
    this.resultsCopied = 0;
    this.runCount++;
    if (startHits.length) {
      if (!all) return true;
      if (this.collect(startHits)) state = SET_DONE;
    }
    if (state > 0) state = this.scan(text, state, all);
    if (state > 0) {
      const atEnd = state + this.alphabet.classCount;
      let value = this.table[atEnd];
      if (!value) value = this.computeTransition(state, this.alphabet.classCount);
      if (value < SET_DEAD) {
        if (!all) return true;
        this.collect(this.hitLists[SET_DEAD - 1 - value]);
      }
    }
    if (!all) return this.results !== NO_RESULTS;
    const found = this.resultsCopied ? sortNumbers(this.results) : this.results,
      out = new Array(found.length);
    for (let k = 0; k < found.length; k++) out[k] = ids[found[k]];
    return out;
  }

  scan(text, state, all) {
    const length = text.length,
      bytes = typeof text !== 'string',
      alphabet = this.alphabet,
      latin1Class = alphabet.latin1Class;
    let table = this.table;
    for (let pos = 0, c = 0, value = 0; pos < length;) {
      if (bytes) {
        for (;;) {
          c = text[pos];
          value = table[state + latin1Class[c]];
          if (value <= 0) break;
          state = value;
          if (++pos === length) return state;
        }
      } else {
        for (;;) {
          c = text.charCodeAt(pos);
          if (c > 255) break;
          value = table[state + latin1Class[c]];
          if (value <= 0) break;
          state = value;
          if (++pos === length) return state;
        }
      }
      // Here value is the transition on c, unless c is beyond Latin-1.
      let cls = 0;
      if (c > 255) {
        cls = classAt(alphabet, text, pos, length, c);
        if (cls >= PAIR_BIT) {
          cls &= CLASS_MASK;
          pos++;
        }
        value = table[state + cls];
      } else if (!value) cls = latin1Class[c];
      pos++;
      if (!value) {
        value = this.computeTransition(state, cls);
        table = this.table;
      }
      if (value > 0) {
        state = value;
        continue;
      }
      if (value === SET_DEAD) return SET_DONE;
      if (!all) {
        this.results = SOME_RESULT;
        return SET_DONE;
      }
      const entry = SET_DEAD - 1 - value;
      if (this.collect(this.hitLists[entry])) return SET_DONE;
      state = this.hitTargets[entry];
      if (!state) return SET_DONE;
    }
    return state;
  }

  collect(hits) {
    const foundIn = this.foundIn,
      run = this.runCount;
    // A cached transition can fire on every byte. Merge its list only once per search.
    if (hits.length > 1) {
      if (hits.run === run) return false;
      hits.run = run;
    }
    if (this.results === NO_RESULTS) {
      this.results = hits;
      return hits.length === foundIn.length;
    }
    if (!this.resultsCopied) {
      this.resultsCopied = 1;
      this.results = this.results.slice();
      for (const i of this.results) foundIn[i] = run;
    }
    for (const i of hits)
      if (foundIn[i] !== run) {
        foundIn[i] = run;
        this.results.push(i);
      }
    return this.results.length === foundIn.length;
  }
}

function joinPatterns(sources, trees) {
  const order = sources.map((_, i) => i).sort((a, b) => (sources[a] < sources[b] ? -1 : 1));
  const branches = order.map((i) => {
    const ast = trees[i];
    return tree(OP_CONCAT, 0, [
      ...(ast.op === OP_CONCAT ? ast.subs : [ast]),
      new RegexpNode(OP_MATCH, 0, -1, null, null, i, 0),
    ]);
  });
  return branches.length === 1
    ? branches[0]
    : (alternate(branches) ?? tree(OP_ALTERNATE, 0, branches));
}

function buildPrefilter(literals, ignoreCase) {
  if (literals.length < 6) return null;
  for (let mode = 0; mode < 2; mode++) {
    const first = new Uint8Array(128),
      second = new Uint8Array(128),
      third = new Uint8Array(128);
    let ok = 1;
    for (let i = 0; i < literals.length; i++) {
      const literal = literals[i];
      if (!literal || literal.length < 3) {
        ok = 0;
        break;
      }
      let end = mode ? 2 : -1;
      if (!mode)
        for (let k = 2; k < literal.length; k++)
          if (((literal.charCodeAt(k) | 32) - 97) >>> 0 > 25) {
            end = k;
            break;
          }
      if (end < 2) {
        ok = 0;
        break;
      }
      const c0 = literal.charCodeAt(end - 2),
        c1 = literal.charCodeAt(end - 1),
        c2 = literal.charCodeAt(end);
      if ((c0 | c1 | c2) >= 128) {
        ok = 0;
        break;
      }
      first[c0] = 1;
      second[c1] = 1;
      third[c2] = 1;
    }
    if (!ok) continue;
    let n0 = 0,
      n1 = 0,
      n2 = 0,
      disjoint01 = 1,
      disjoint12 = 1;
    for (let c = 0; c < 128; c++) {
      if (first[c]) n0++;
      if (second[c]) n1++;
      if (third[c]) n2++;
      if (first[c] && second[c]) disjoint01 = 0;
      if (second[c] && third[c]) disjoint12 = 0;
    }
    if (!((n2 <= 12 && disjoint12) || (n0 <= 12 && disjoint01) || n0 + n1 + n2 <= 32)) continue;
    const s0 = classSource(first, ignoreCase),
      s1 = classSource(second, ignoreCase),
      s2 = classSource(third, ignoreCase);
    return new RegExp((s0 === s1 ? s0 + '{2}' : s0 + s1) + s2);
  }
  return null;
}
const escapeInClass = (c) =>
  c === 92 || c === 93 || c === 45 || c === 94 ? '\\' + fromCharCode(c) : fromCharCode(c);

function classSource(table, ignoreCase) {
  let lower = 0,
    other = 0;
  for (let c = 0; c < 128; c++)
    if (table[c]) {
      if (c >= 97 && c <= 122) lower++;
      else other++;
    }

  if (!other && lower >= 18) table.fill(1, 97, 123);
  if (ignoreCase) for (let c = 97; c < 123; c++) table[c] = table[c - 32] |= table[c];

  let source = ignoreCase ? (table[115] ? '\u017f' : '') + (table[107] ? '\u212a' : '') : '';
  for (let lo = 0; lo < 128;) {
    if (!table[lo]) {
      lo++;
      continue;
    }
    let hi = lo;
    while (hi + 1 < 128 && table[hi + 1]) hi++;
    source +=
      hi === lo
        ? escapeInClass(lo)
        : hi === lo + 1
          ? escapeInClass(lo) + escapeInClass(hi)
          : escapeInClass(lo) + '-' + escapeInClass(hi);
    lo = hi + 1;
  }
  return `[${source}]`;
}

function installPrefilter(prefilter, run, none, install) {
  if (!prefilter) return install(run);
  let calls = 0,
    passed = 0;
  return install((text) => {
    const ok = prefilter.test(text);
    if (++calls === 32) install(passed > 24 ? run : (x) => (prefilter.test(x) ? run(x) : none()));
    if (!ok) return none();
    passed++;
    return run(text);
  });
}

function defineSet(re2, fast) {
  const {
    IS_SYNTAX_CHAR,
    isRE2,
    flagsOf,
    sourceOf,
    isObject,
    isBinary,
    isPatternInput,
    patternText,
    parseFlags,
    regExpFlagBits,
    flagsString,
    warnMissingUnicode,
  } = re2;
  const { Matcher, flagBits, hugeAlphabet, trim } = fast;
  const isMissing = (v) => v === undefined || v === null,
    orTypeError = (message, get) => {
      try {
        return get();
      } catch {
        throw new TypeError(message);
      }
    };
  const toPatternList = (iterable) =>
    orTypeError(NOT_ITERABLE, () =>
      Array.isArray(iterable) && iterable[Symbol.iterator] === Array.prototype[Symbol.iterator]
        ? iterable
        : [...iterable],
    );
  const buildSetDFA = (inputs, trees, unanchored, memoryLimit, convert) =>
    new SetDFA(
      new Prog(
        simplify(
          coalesce(
            convert(
              joinPatterns(
                inputs,
                trees.map((tree) => trim(tree, unanchored, 1)),
              ),
            ),
          ),
        ),
        new Alphabet(),
        PROG_SET,
      ),
      trees.length,
      unanchored,
      memoryLimit,
    );

  class SetMatcher {
    constructor(patterns, convert) {
      this.patterns = patterns;
      this.unanchored = patterns.unanchored;
      this.memoryLimit = patterns.memoryLimit;
      this.convert = convert;
      this.ignoreCase = patterns.ignoreCase;
      this.alwaysMatch = [];
      this.ids = [];
      this.inputs = [];
      this.trees = [];
      this.converted = [];
      this.literals = [];
      for (let i = 0; i < patterns.inputs.length; i++) {
        const tree = patterns.trees[i];
        if (tree) {
          if (
            (tree.op === OP_EMPTY || (this.unanchored && canBeEmpty(tree))) &&
            trim(tree, this.unanchored, 1).op === OP_EMPTY
          ) {
            this.alwaysMatch.push(i);
            continue;
          }
          if (tree.op === OP_NO_MATCH) continue;
        }
        this.ids.push(i);
        this.inputs.push(patterns.inputs[i]);
        this.trees.push(tree);
        this.converted.push(tree ? convert(tree) : null);
        this.literals.push(patterns.literals[i]);
      }
      this.dfa = this.matchers = null;
      this.coldCalls = 0;
    }
    tree(i) {
      return (this.trees[i] ??= this.patterns.tree(this.ids[i]));
    }
    convertedTree(i) {
      return (this.converted[i] ??= this.convert(this.tree(i)));
    }
    getDFA() {
      if (!this.dfa) {
        for (let i = 0; i < this.trees.length; i++) if (!this.trees[i]) this.tree(i);
        this.dfa = buildSetDFA(
          this.inputs,
          this.trees,
          this.unanchored,
          this.memoryLimit,
          this.convert,
        );
      }
      return this.dfa;
    }
    match(text, all) {
      const { alwaysMatch, ids } = this;
      if (!all && alwaysMatch.length) return true;
      if (!ids.length) return all ? alwaysMatch.slice() : false;
      // Limit repeated literal scans on cold sets. The DFA reads Buffers directly
      // so an early hit never requires a copy of the entire subject.
      const found =
        typeof text === 'string' &&
        !this.dfa &&
        this.patterns.lazy &&
        text.length * ids.length <= 1 << 20 &&
        ++this.coldCalls <= 2
          ? this.matchEach(text, all)
          : this.getDFA().match(text, all, ids);
      return !all ? found : alwaysMatch.length ? sortNumbers(found.concat(alwaysMatch)) : found;
    }

    matchEach(text, all) {
      const ids = this.ids,
        ascii = !this.ignoreCase || isAscii(text),
        haystack = this.ignoreCase ? text.toLowerCase() : text,
        matchers = (this.matchers ??= new Array(ids.length)),
        found = all ? [] : null;
      for (let i = 0; i < ids.length; i++) {
        const literal = this.literals[i];
        if (
          (ascii || (!literal.includes('s') && !literal.includes('k'))) &&
          !haystack.includes(literal)
        )
          continue;
        const matcher = (matchers[i] ??= new Matcher(this.convertedTree(i), 0)),
          hit = this.unanchored ? matcher.test(text, 0) : matcher.testAt(text, 0);
        if (hit) {
          if (!all) return true;
          found.push(ids[i]);
        }
      }
      return all ? found : false;
    }
  }

  class PatternSet {
    constructor(inputs, options, anchor, maxMem, literals = null, allSimple = 0, totalLength = 0) {
      const flags = flagBits(options) | NEVER_CAPTURE,
        count = inputs.length;
      this.inputs = inputs;
      this.flags = flags;
      this.anchor = anchor;
      this.ignoreCase = !!options.ignoreCase;
      this.unanchored = anchor === 'unanchored';
      this.memoryLimit = Math.min(Math.max(maxMem, 1 << 19), 1 << 25);
      this.trees = new Array(count).fill(null);
      this.literals = literals && allSimple ? literals : new Array(count).fill(null);

      if (allSimple && count > 0 && 8 + totalLength * 2 + count * 4 <= (maxMem - 42116) / 108) {
        this.lazy = 1;
        this.skipAlphabetCheck = totalLength < 30000;
      } else {
        this.lazy = this.skipAlphabetCheck = 0;
        for (let i = 0; i < count; i++) this.trees[i] = parse(inputs[i], flags).re;
        if (setTooLarge(inputs, this.trees, anchor, maxMem, Alphabet))
          throw new Error('RE2.Set could not be compiled.');
        if (anchor === 'both')
          for (let i = 0; i < count; i++)
            this.trees[i] = tree(OP_CONCAT, 0, [this.trees[i], leaf(OP_END_TEXT, 0)]);
      }
      this.cachedText = this.cachedBytes = null;
    }
    tree(i) {
      let ast = this.trees[i];
      if (!ast) {
        ast = parse(this.inputs[i], this.flags).re;
        if (this.anchor === 'both') ast = tree(OP_CONCAT, 0, [ast, leaf(OP_END_TEXT, 0)]);
        this.trees[i] = ast;
      }
      return ast;
    }

    get textMatcher() {
      if (!this.cachedText) {
        let needsBytes = 0;
        for (const tree of this.trees)
          if (
            tree &&
            (containsOp(tree, OP_ANY_BYTE) ||
              (containsOp(tree, OP_NO_WORD_BOUNDARY) && canBeEmpty(tree)))
          ) {
            needsBytes = 1;
            break;
          }
        if (!needsBytes && !this.skipAlphabetCheck) {
          for (let i = 0; i < this.trees.length; i++) this.tree(i);
          needsBytes = hugeAlphabet(tree(OP_ALTERNATE, 0, this.trees));
        }
        this.cachedText = needsBytes
          ? { match: (text, all) => this.bytesMatcher.match(textCarrier(text), all) }
          : new SetMatcher(this, (tree) => tree);
      }
      return this.cachedText;
    }
    get bytesMatcher() {
      if (!this.cachedBytes) {
        const shared = new Map();
        this.cachedBytes = new SetMatcher(this, (tree) => toBytePattern(coalesce(tree), shared));
      }
      return this.cachedBytes;
    }
  }

  function parseSetOptions(args) {
    const hasFlags = args.length >= 2 && !(isObject(args[1]) && !isBinary(args[1]));
    let flags = -1;
    if (hasFlags) {
      const invalid = () => {
        throw new TypeError('Invalid flags for RE2.Set.');
      };
      flags = parseFlags(args[1], invalid);
      if (flags < 0) invalid();
    }
    const options = args[hasFlags ? 2 : 1],
      badAnchor = 'Invalid anchor option for RE2.Set.';
    let anchor = 'unanchored',
      maxMem = DEFAULT_MAX_MEM;
    if (!isMissing(options)) {
      const value = isObject(options) ? orTypeError(badAnchor, () => options.anchor) : options;
      if (!isMissing(value)) {
        if (!ANCHORS.includes(value)) throw new TypeError(badAnchor);
        anchor = value;
      }
    }
    if (isObject(options)) {
      const badMaxMem = 'Invalid maxMem option for RE2.Set: must be a positive integer.',
        value = orTypeError(badMaxMem, () => options.maxMem);
      if (!isMissing(value)) {
        if (!Number.isSafeInteger(value) || value < 1) throw new TypeError(badMaxMem);
        maxMem = value;
      }
    }
    return { flags, anchor, maxMem };
  }

  function commonFlags(patterns) {
    let common = -1;
    for (const pattern of patterns) {
      const own = isRegExp(pattern)
        ? regExpFlagBits(pattern)
        : isRE2(pattern)
          ? flagsOf(pattern) | FLAG_UNICODE
          : -1;
      if (own < 0) continue;
      if (common < 0) common = own;
      else if ((common & SET_FLAGS) !== (own & SET_FLAGS))
        throw new TypeError('All patterns in RE2.Set must use the same flags.');
    }
    return common < 0 ? 0 : common;
  }

  let isSet;
  class SetObject {
    #patterns;
    #source;
    #flags;
    #textMatcher = null;
    #fastTest = null;
    #fastMatch = null;
    maxMem;
    anchor;
    size;
    source;
    sources;
    flags;
    static {
      isSet = (v) => isObject(v) && #patterns in v;
    }
    constructor(args) {
      if (!args.length) throw new TypeError(NOT_ITERABLE);
      const options = parseSetOptions(args),
        patterns = toPatternList(args[0]),
        { anchor, maxMem } = options,
        flags = options.flags < 0 ? commonFlags(patterns) : options.flags;
      if (!(flags & FLAG_UNICODE)) warnMissingUnicode(1);
      const multiline = (flags & FLAG_MULTILINE) !== 0,
        ignoreCase = (flags & FLAG_IGNORE_CASE) !== 0,
        regexOptions = { ignoreCase, dotAll: (flags & FLAG_DOT_ALL) !== 0 },
        count = patterns.length,
        inputs = new Array(count),
        sources = new Array(count);
      const findLiterals = maxMem >= 4 << 20 && count <= 2000,
        literals = findLiterals ? new Array(count).fill(null) : null;
      let prepared = 0,
        allSimple = findLiterals && count > 0,
        totalLength = 0;
      try {
        for (let i = 0; i < count; i++) {
          const pattern = patterns[i];
          if (typeof pattern === 'string') {
            const literal = findLiterals
              ? requiredLiteral(pattern, ignoreCase, IS_SYNTAX_CHAR)
              : null;
            if (literal !== null) {
              const source = literalScanSawSlash ? pattern.replaceAll('/', '\\/') : pattern;
              sources[i] = source;
              inputs[i] = multiline ? '(?m)' + source : source;
              literals[i] = literal;
              totalLength += inputs[i].length;
              prepared++;
              continue;
            }
            allSimple = 0;
            const prep = prepareStringPattern(pattern, multiline);
            sources[i] = prep.source;
            inputs[i] = prep.internal;
          } else if (isRE2(pattern)) {
            allSimple = 0;
            const source = sourceOf(pattern);
            sources[i] = source;
            inputs[i] = translateJsPattern(source, multiline);
          } else if (isPatternInput(pattern)) {
            allSimple = 0;
            const text = patternText(pattern);
            sources[i] = escapeSource(text);
            inputs[i] = translateJsPattern(text, multiline);
          } else
            throw new TypeError(
              'Expected a string, Buffer, TypedArray, DataView, ArrayBuffer, SharedArrayBuffer, RegExp, or RE2 instance in the pattern list.',
            );
          prepared++;
        }
      } catch (error) {
        try {
          new PatternSet(inputs.slice(0, prepared), regexOptions, anchor, maxMem);
        } catch (e) {
          if (e instanceof SyntaxError) throw e;
        }
        throw error;
      }
      this.#patterns = new PatternSet(
        inputs,
        regexOptions,
        anchor,
        maxMem,
        literals,
        allSimple,
        totalLength,
      );
      this.sources = sources;
      this.#source = sources.length ? sources.join('|') : '(?:)';
      this.#flags = flagsString(flags);
      this.maxMem = maxMem;
      this.anchor = anchor;
      this.size = sources.length;
      this.source = this.#source;
      this.flags = this.#flags;
    }
    #run(input, all) {
      if (typeof input === 'string') {
        const matcher = (this.#textMatcher ??= this.#patterns.textMatcher),
          result = matcher.match(input, all);

        const dfa = matcher.dfa;
        if (dfa && !matcher.alwaysMatch.length) {
          const prefilter = buildPrefilter(matcher.literals, matcher.ignoreCase);
          if (all)
            installPrefilter(
              prefilter,
              (text) => dfa.match(text, 1, matcher.ids),
              () => [],
              (f) => (this.#fastMatch = f),
            );
          else
            installPrefilter(
              prefilter,
              (text) => dfa.match(text, 0),
              () => false,
              (f) => (this.#fastTest = f),
            );
        }
        return result;
      }
      const bytes = bufferOver(input);
      return bytes
        ? this.#patterns.bytesMatcher.match(bytes, all)
        : (this.#textMatcher ??= this.#patterns.textMatcher).match(`${input}`, all);
    }
    test(input = undefined) {
      let fast;
      try {
        fast = this.#fastTest;
      } catch {
        throw new TypeError('Illegal invocation');
      }
      return typeof input === 'string' && fast ? fast(input) : this.#run(input, 0);
    }
    match(input = undefined) {
      let fast;
      try {
        fast = this.#fastMatch;
      } catch {
        throw new TypeError('Illegal invocation');
      }
      return typeof input === 'string' && fast ? fast(input) : this.#run(input, 1);
    }
    toString() {
      if (!isSet(this)) throw new TypeError('Illegal invocation');
      return `/${this.#source}/${this.#flags}`;
    }
  }
  function RE2Set(...args) {
    return !new.target || new.target === RE2Set
      ? new SetObject(args)
      : Reflect.construct(SetObject, [args], new.target);
  }
  RE2Set.prototype = SetObject.prototype;
  for (const name of ['test', 'match', 'toString'])
    Object.defineProperty(RE2Set.prototype, name, { enumerable: true });
  Object.defineProperty(RE2Set.prototype, 'constructor', { value: RE2Set });
  return RE2Set;
}

module.exports = { Machine, defineSet };
