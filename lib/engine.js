'use strict';

// The native one, also after a program has set globalThis.RegExp to RE2.
const { constructor: RegExp } = /./;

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
  convertAll,
  coalesce,
  groupAlternatives,
  simplify,
  parse,
  patternOrder,
  sameRanges,
  setTooLarge,
  MAX_CARRIER,
  utf8Length,
  utf8Byte,
  toBytePattern,
  textCarrier,
  bufferOver,
} = require('./parse.js');

// How a pattern of the parser is searched for:
//   Alphabet   groups the characters that no part of the pattern tells apart into classes.
//   Prog       is the pattern as instructions for a machine with threads.
//   DFA        finds where a match ends and, with the reversed program, where it starts. It builds
//              its states, which stand for sets of threads, when a search first needs them.
//   Captures   finds the groups of a match whose bounds are known.
//   Machine    combines them. All of its searches take time linear in the length of the text.
//   SetDFA     finds which of many patterns match, for RE2.Set at the end of the file.
//
// The characters of a text are its UTF-16 units or surrogate pairs. The bytes of a Buffer, or of the
// Latin-1 string of one, are either characters themselves, for a pattern of bytes, or UTF-8 that is
// decoded here (Alphabet.isUtf8). The latter is slower for each character but keeps a large pattern
// small.

const fromCharCode = String.fromCharCode;

// Assertions are bits, so that Alphabet.assertions can hold those that a pattern uses.
const ASSERT_BEGIN_LINE = 1,
  ASSERT_END_LINE = 2,
  ASSERT_BEGIN_TEXT = 4,
  ASSERT_END_TEXT = 8,
  ASSERT_WORD_BOUNDARY = 16,
  ASSERT_NOT_WORD_BOUNDARY = 32,
  // The assertions that the character before settles.
  ASSERT_LOOKS_BEHIND = ASSERT_BEGIN_LINE | ASSERT_BEGIN_TEXT;

// What assertions need to know of a neighbour of a position: whether it is the end of the text, a
// newline or a word character. AT_END and AFTER_UNKNOWN stand for the next one only.
const CONTEXT_EDGE = 1,
  CONTEXT_NEWLINE = 2,
  CONTEXT_WORD = 4,
  AT_END = -2,
  AFTER_UNKNOWN = -1;
const isAsciiLetter = (c) => ((c | 32) - 97) >>> 0 <= 25;
const LOWER_A = 97,
  LOWER_Z = 122;
const NEWLINE = [10, 10],
  ANY_CHAR = [0, MAX_CODE_POINT],
  // What else there is in UTF-8: a sequence that has the right form but stands for no code point, as
  // it is overlong or too high, and a byte that is not part of any sequence.
  WIDE_SEQUENCE = MAX_CODE_POINT + 1,
  INVALID_BYTE = MAX_CODE_POINT + 2,
  ANY_IN_UTF8 = [0, INVALID_BYTE];

// classAt() and classBefore() return the class of a character and, from bit WIDTH_SHIFT on, how many
// units it takes besides one: PAIR_BIT is set if it takes two UTF-16 units.
const CLASS_MASK = 0xffff,
  WIDTH_SHIFT = 16,
  PAIR_BIT = 1 << WIDTH_SHIFT;
const REPLACEMENT_CHARACTER = 0xfffd;

const grow = (array) => {
  const bigger = new array.constructor(array.length * 2);
  bigger.set(array);
  return bigger;
};

// The value of Alphabet.pageBlock until a text needs a page. All alphabets share it, so it stays empty.
const NO_PAGES = new Uint16Array(0x1100);

/**
 * The sets of characters of a pattern, and the classes they divide the characters into: two
 * characters are in the same class if every set has both or neither. A DFA then needs a transition
 * for each class only.
 */
class Alphabet {
  /** isUtf8: whether the texts are bytes that have to be decoded. */
  constructor(isUtf8 = false) {
    this.isUtf8 = isUtf8;
    this.anyChar = isUtf8 ? ANY_IN_UTF8 : ANY_CHAR;
    // A unit below this is a character by itself, whose class is in latin1Class.
    this.singleUnits = isUtf8 ? 0x80 : 0x100;
    this.sets = [];
    this.setIndex = new Map();
    this.assertions = 0;

    // Set by build(). membership[set * classCount + class] tells whether the set has the class.
    this.classCount = 0;
    this.latin1Class = this.membership = this.classContext = null;
    this.wideClass = this.invalidClass = 0;
    // Code points from starts[i] up to starts[i + 1] have the class intervalClass[i].
    this.starts = this.intervalClass = null;
    // The classes of the other characters, for the pages of 256 that a text has used. Page p is
    // block pageBlock[p] of blockClasses. Block 0 means that the page is still missing.
    this.pageBlock = NO_PAGES;
    this.blockClasses = null;
    this.blockCount = 1;
  }

  /** The index of the set, which is added if it is new. */
  add(ranges) {
    let index = this.setIndex.get(ranges);
    if (index === undefined) {
      if (this.latin1Class) throw new Error('alphabet is closed');
      index = this.sets.length;
      this.sets.push(this.isUtf8 ? withWideSequences(ranges) : ranges);
      this.setIndex.set(ranges, index);
    }
    return index;
  }
  /** Divides the characters into classes. No set can be added after that. */
  build() {
    if (this.latin1Class) return;
    const assertions = this.assertions,
      wordSet =
        assertions & (ASSERT_WORD_BOUNDARY | ASSERT_NOT_WORD_BOUNDARY) ? this.add(WORD_RANGES) : -1,
      newlineSet = assertions & (ASSERT_BEGIN_LINE | ASSERT_END_LINE) ? this.add(NEWLINE) : -1,
      sets = this.sets,
      starts = intervalStarts(sets, this.isUtf8),
      intervalClass = new Array(starts.length).fill(0);
    const K = classifyIntervals(sets, starts, intervalClass);
    this.classCount = K;
    this.starts = starts;
    this.intervalClass = intervalClass;
    if (this.isUtf8) [this.wideClass, this.invalidClass] = intervalClass.slice(-2);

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

  /** The class of a code point. */
  classOf(c) {
    const block = this.pageBlock[c >> 8] || this.fillPage(c >> 8);
    return this.blockClasses[(block << 8) + (c & 255)];
  }
  /** Looks up the classes of a page. Returns its block. */
  fillPage(page) {
    if (this.pageBlock === NO_PAGES) {
      this.blockClasses = new Uint16Array(1024);
      this.pageBlock = new Uint16Array(0x1100);
    }
    const block = this.blockCount++;
    if ((block + 1) * 256 > this.blockClasses.length) this.blockClasses = grow(this.blockClasses);
    const starts = this.starts,
      first = page << 8;
    let interval = intervalAt(starts, first);
    for (let j = 0; j < 256; j++) {
      while (interval + 1 < starts.length && starts[interval + 1] <= first + j) interval++;
      this.blockClasses[block * 256 + j] = this.intervalClass[interval];
    }
    return (this.pageBlock[page] = block);
  }
}

/** A set with everything outside ASCII also has the wide sequences: RE2 does not check those. */
function withWideSequences(ranges) {
  const last = ranges.length - 1;
  return ranges[last] === MAX_CODE_POINT && ranges[last - 1] <= 0x80
    ? ranges.with(last, WIDE_SEQUENCE)
    : ranges;
}

/**
 * Where the code points divide so that within an interval all are in the same sets. For UTF-8 the
 * last two intervals are WIDE_SEQUENCE and INVALID_BYTE.
 */
function intervalStarts(sets, isUtf8) {
  const last = isUtf8 ? INVALID_BYTE : MAX_CODE_POINT;
  let cuts = isUtf8 ? [0, WIDE_SEQUENCE, INVALID_BYTE] : [0];
  for (const ranges of sets)
    for (let i = 0; i < ranges.length; i += 2) cuts.push(ranges[i], ranges[i + 1] + 1);
  cuts = new Int32Array(cuts).sort();
  let count = 0;
  for (let i = 0; i < cuts.length && cuts[i] <= last; i++)
    if (!i || cuts[i] !== cuts[count - 1]) cuts[count++] = cuts[i];
  return cuts.slice(0, count);
}

/** The interval that holds the code point c. */
function intervalAt(starts, c) {
  let lo = 0,
    hi = starts.length;
  while (lo < hi) {
    const mid = (lo + hi) >> 1;
    if (starts[mid] <= c) lo = mid + 1;
    else hi = mid;
  }
  return lo - 1;
}

/** Calls visit(i) for each interval i that the ranges cover. */
function eachInterval(ranges, starts, visit) {
  // Most sets are one character, so do not walk to the first range.
  let i = intervalAt(starts, ranges[0]);
  for (let r = 0; r < ranges.length; r += 2) {
    while (i < starts.length && starts[i] < ranges[r]) i++;
    for (; i < starts.length && starts[i] <= ranges[r + 1]; i++) visit(i);
  }
}

/**
 * Sets the class of each interval and returns the number of classes. All start in one class. Each
 * set in turn splits the classes that it only has a part of.
 */
function classifyIntervals(sets, starts, intervalClass) {
  // For each class the last set that split it, and the class its members in that set moved to.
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
  // Number the classes that are left in the order of their first interval.
  const renumbered = splitInto.fill(-1);
  let count = 0;
  for (let i = 0; i < starts.length; i++) {
    const old = intervalClass[i];
    if (renumbered[old] < 0) renumbered[old] = count++;
    intervalClass[i] = renumbered[old];
  }
  return count;
}

const isSurrogate = (unit) => (unit & 0xf800) === 0xd800,
  isHighSurrogate = (unit) => (unit & 0xfc00) === 0xd800,
  isLowSurrogate = (unit) => (unit & 0xfc00) === 0xdc00,
  codePointOf = (high, low) => (high - 0xd800) * 1024 + low - 0xdc00 + 0x10000;
/** Whether the units at i and i + 1 form one character. */
const isPairAt = (text, i) =>
  isHighSurrogate(text.charCodeAt(i)) && isLowSurrogate(text.charCodeAt(i + 1));

const unitAt = (text, i) => (typeof text === 'string' ? text.charCodeAt(i) : text[i]),
  isContinuation = (byte) => (byte & 0xc0) === 0x80,
  leadByte = (c) => utf8Byte(c, 0, utf8Length(c)),
  // How many bytes follow the first one of a sequence, 0 for a byte that cannot be the first.
  bytesAfter = (lead) => (lead < 0xc2 || lead > 0xf4 ? 0 : lead < 0xe0 ? 1 : lead < 0xf0 ? 2 : 3);

/**
 * The class of the UTF-8 sequence whose first byte is `lead`, at i. It has to end before `end`. A
 * byte that begins no complete sequence is invalid by itself, whatever follows it. That divides a
 * text into the same sequences from both ends, and from any position between two of them.
 */
function utf8ClassAt(alphabet, text, i, end, lead) {
  // Written out for each length: a loop, or a shared last step, takes up to 40 % longer.
  if (lead < 0xc2 || lead > 0xf4 || i + 1 >= end) return alphabet.invalidClass;
  const second = unitAt(text, i + 1);
  if (!isContinuation(second)) return alphabet.invalidClass;
  if (lead < 0xe0) return (1 << WIDTH_SHIFT) | alphabet.classOf(((lead & 31) << 6) | (second & 63));

  if (i + 2 >= end) return alphabet.invalidClass;
  const third = unitAt(text, i + 2);
  if (!isContinuation(third)) return alphabet.invalidClass;
  if (lead < 0xf0) {
    const c = ((lead & 15) << 12) | ((second & 63) << 6) | (third & 63);
    return (2 << WIDTH_SHIFT) | (c < 0x800 ? alphabet.wideClass : alphabet.classOf(c));
  }

  if (i + 3 >= end) return alphabet.invalidClass;
  const fourth = unitAt(text, i + 3);
  if (!isContinuation(fourth)) return alphabet.invalidClass;
  const c = ((lead & 7) << 18) | ((second & 63) << 12) | ((third & 63) << 6) | (fourth & 63),
    isWide = c < 0x10000 || c > MAX_CODE_POINT;
  return (3 << WIDTH_SHIFT) | (isWide ? alphabet.wideClass : alphabet.classOf(c));
}

/** utf8ClassAt() for the last byte, at i. The sequence must not begin before limit. */
function utf8ClassBefore(alphabet, text, i, limit, last) {
  let c = 0,
    start = i,
    byte = last;
  for (let shift = 0; isContinuation(byte); shift += 6) {
    if (start === limit || shift === 18) return alphabet.invalidClass;
    c |= (byte & 63) << shift;
    byte = unitAt(text, --start);
  }
  const more = i - start;
  if (more === 0 || bytesAfter(byte) !== more) return alphabet.invalidClass;
  c |= (byte & (0x3f >> more)) << (6 * more);
  const isWide = utf8Length(c) <= more || c > MAX_CODE_POINT;
  return (more << WIDTH_SHIFT) | (isWide ? alphabet.wideClass : alphabet.classOf(c));
}

/**
 * The class of the character whose first unit is `unit`, at i. Half a surrogate pair counts as U+FFFD.
 * A UTF-8 sequence has to end before `end`.
 */
function classAt(alphabet, text, i, end, unit) {
  if (alphabet.isUtf8) return utf8ClassAt(alphabet, text, i, end, unit);
  if (isHighSurrogate(unit) && i + 1 < text.length) {
    const low = text.charCodeAt(i + 1);
    if (isLowSurrogate(low)) return alphabet.classOf(codePointOf(unit, low)) | PAIR_BIT;
  }
  return alphabet.classOf(isSurrogate(unit) ? REPLACEMENT_CHARACTER : unit);
}
/** classAt() for the last unit, at i. A UTF-8 sequence must not begin before limit. */
function classBefore(alphabet, text, i, limit, unit) {
  if (alphabet.isUtf8) return utf8ClassBefore(alphabet, text, i, limit, unit);
  if (isLowSurrogate(unit) && i > 0) {
    const high = text.charCodeAt(i - 1);
    if (isHighSurrogate(high)) return alphabet.classOf(codePointOf(high, unit)) | PAIR_BIT;
  }
  return alphabet.classOf(isSurrogate(unit) ? REPLACEMENT_CHARACTER : unit);
}

/** i, or the end of the character that i is inside of. */
function characterEnd(alphabet, text, i) {
  if (!alphabet.isUtf8) return typeof text === 'string' && isPairAt(text, i - 1) ? i + 1 : i;
  let end = i;
  while (end < i + 3 && isContinuation(unitAt(text, end))) end++;
  return end;
}

const contextOf = (c) => (isWordChar(c) ? CONTEXT_WORD : c === 10 ? CONTEXT_NEWLINE : 0),
  contextBefore = (text, i) => (i ? contextOf(unitAt(text, i - 1)) : CONTEXT_EDGE),
  contextAt = (text, i) => (i === text.length ? CONTEXT_EDGE : contextOf(unitAt(text, i)));

/** Whether an assertion holds between characters with these contexts. */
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
  PROG_SET = 8;

const literalRanges = new Map();
/** The set of a literal or class. The same literal gets the same array, so Alphabet adds it once. */
const rangesOf = (node) => {
  if (node.ranges) return node.ranges;
  let ranges = literalRanges.get(node.codePoint);
  if (!ranges) {
    ranges = [node.codePoint, node.codePoint];
    if (literalRanges.size < 1024) literalRanges.set(node.codePoint, ranges);
  }
  return (node.ranges = ranges);
};

// The assertion of a node, for a program that reads forward and for one that reads backward.
const ASSERTIONS = new Map([
  [OP_BEGIN_LINE, [ASSERT_BEGIN_LINE, ASSERT_END_LINE]],
  [OP_END_LINE, [ASSERT_END_LINE, ASSERT_BEGIN_LINE]],
  [OP_BEGIN_TEXT, [ASSERT_BEGIN_TEXT, ASSERT_END_TEXT]],
  [OP_END_TEXT, [ASSERT_END_TEXT, ASSERT_BEGIN_TEXT]],
  [OP_WORD_BOUNDARY, [ASSERT_WORD_BOUNDARY, ASSERT_WORD_BOUNDARY]],
  [OP_NO_WORD_BOUNDARY, [ASSERT_NOT_WORD_BOUNDARY, ASSERT_NOT_WORD_BOUNDARY]],
]);

/**
 * A pattern as a program for threads. Instruction i has the operation op[i], and next[i] is where
 * a thread goes on. arg[i] is, for a split, the other place to go on, with a lower priority; for a
 * character, the index of its set; for an assertion or a capture, which one; for a match, the
 * number of the pattern. Instruction 0 fails.
 */
class Prog {
  constructor(re, alphabet, flags = 0) {
    this.op = [INST_FAIL];
    this.next = [0];
    this.arg = [0];
    this.alphabet = alphabet;
    this.reversed = flags & PROG_REVERSED;
    this.captures = flags & PROG_CAPTURES;
    this.unanchoredStart = 0;
    // The tree of a set has its own match nodes.
    this.start = this.compile(re, flags & PROG_SET ? 0 : this.emit(INST_MATCH, 0, 0));
    if (flags & PROG_UNANCHORED) {
      // Try to match here, or else skip a character: a lazy .* in front of the pattern.
      const loop = this.emit(INST_SPLIT, this.start, 0);
      this.arg[loop] = this.emit(INST_CHAR, loop, alphabet.add(alphabet.anyChar));
      this.unanchoredStart = loop;
    }
    this.size = this.op.length;
    this.op = new Uint8Array(this.op);
    this.next = new Int32Array(this.next);
    this.arg = new Int32Array(this.arg);
  }
  emit(op, next, arg) {
    this.op.push(op);
    this.next.push(next);
    this.arg.push(arg);
    return this.op.length - 1;
  }

  /** A choice between a repetition's body, which a greedy one prefers, and what follows. */
  emitSplit(lazy, body, rest) {
    return lazy ? this.emit(INST_SPLIT, rest, body) : this.emit(INST_SPLIT, body, rest);
  }

  /** Adds the instructions of a node that is followed by `next`. Returns the first of them. */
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
        // simplify() has left (x(x(x)?)?)? as [x, x?] and the number of copies.
        if (!this.reversed) {
          let rest = this.compile(subs[1], next);
          for (let i = 1; i < node.max; i++)
            rest = this.emitSplit(lazy, this.compile(subs[0], rest), next);
          return rest;
        }
        // Backward, a thread has to choose first how many copies there are: chains[i] is i copies.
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
        // If the body can be empty, x* is (x+)?, which gives an empty iteration its priority.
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
    const assertion = ASSERTIONS.get(node.op)[this.reversed ? 1 : 0];
    this.alphabet.assertions |= assertion;
    return this.emit(INST_ASSERT, next, assertion);
  }
}

// A transition of a DFA is 0 if not computed yet, the next state if positive, DEAD if no match can
// follow, or matchCode(next state) if the pattern matches before the character. matchCode() is its
// own inverse.
const DEAD = -1,
  matchCode = (number) => DEAD - 1 - number,
  isMatch = (transition) => transition < DEAD;

// A long text can be searched with a table of the bytes that leave the start state as it is. The
// search stops using it after some skips that were too short to be worth it.
const SKIP_MIN_BYTES = 64,
  SHORT_SKIP = 4,
  MAX_SHORT_SKIPS = 16,
  // A text has to be longer than this for a call of findStart. Then what one call costs in
  // characters, and how much the calls of all searches may cost more than they save. After that the
  // DFA reads 16 times as much before the next call.
  MIN_START_TEXT = 128,
  START_COST = 64,
  MAX_START_CREDIT = 16 * START_COST;

// A search that went on for less than this after its last match does not count as wasted: to repeat
// that at every match still takes linear time.
const MIN_WASTED = 64,
  // How many units LiveSuffixes keeps the states of, or more in a very long text.
  LIVE_BLOCK = 1024,
  // To build a state of a LiveDFA takes as long as to read this many characters, per instruction.
  LIVE_STEP_COST = 4,
  // How often a loop reads the rest of a Buffer in vain before it takes another copy of the rest.
  CHANGED_PASSES = 16,
  // About how many numbers the states of a LiveDFA may take up.
  LIVE_MAX_CELLS = 1 << 18;

// A DFA starts over with an empty cache when its table or the lists of its states reach a limit.
const DFA_MAX_CELLS = 1 << 18,
  DFA_MAX_ID_BYTES = 1 << 22;
// Set in the context of a state whose list holds the roots of a closure, not its result.
const HOLDS_ROOTS = 8;

/**
 * The states of a lazy DFA. A state is a context and a list of instruction ids. The lists are
 * stored back to back, each of them once: a hash table finds the state with a given list.
 * Index 0 is the dead state, whose list is empty.
 */
class StateStore {
  /** ordered: whether lists of the same ids in another order are different states. */
  constructor(programSize, scratch, ordered) {
    this.scratch = scratch;
    this.ordered = ordered;
    this.ids = new (programSize <= 0x10000 ? Uint16Array : Int32Array)(64);
    this.slots = new Int32Array(16);
    this.clear();
  }
  clear() {
    this.count = 1;
    this.starts = [0, 0];
    this.contexts = [0];
    this.hashes = [0];
    this.slots.fill(0);
  }

  idBytes() {
    return this.starts[this.count] * this.ids.BYTES_PER_ELEMENT;
  }

  hash(context, ids, count) {
    let hash = context;
    if (this.ordered)
      for (let i = 0; i < count; i++) {
        hash = Math.imul(hash ^ ids[i], 0x9e3779b1);
        hash ^= hash >>> 15;
      }
    else
      // A sum does not depend on the order. Mix the ids well, or {1, 4} and {2, 3} collide.
      for (let i = 0; i < count; i++) {
        let mixed = Math.imul(ids[i] + 1, 0x9e3779b1);
        mixed = Math.imul(mixed ^ (mixed >>> 15), 0x85ebca6b);
        hash = (hash + (mixed ^ (mixed >>> 13))) | 0;
      }
    return hash;
  }
  holds(index, context, ids, count) {
    const start = this.starts[index],
      stored = this.ids;
    if (this.contexts[index] !== context || this.starts[index + 1] - start !== count) return false;
    if (this.ordered) {
      for (let i = 0; i < count; i++) if (stored[start + i] !== ids[i]) return false;
      return true;
    }
    // Neither list repeats an id, so two lists of the same length are equal as sets if one
    // holds all ids of the other.
    const seen = this.scratch.seen,
      generation = this.scratch.nextGeneration();
    for (let i = 0; i < count; i++) seen[ids[i]] = generation;
    for (let i = 0; i < count; i++) if (seen[stored[start + i]] !== generation) return false;
    return true;
  }

  /** The index of the state, which is added if it is new. */
  intern(context, ids, count) {
    const hash = this.hash(context, ids, count);
    let mask = this.slots.length - 1,
      slot = hash & mask;
    for (let index; (index = this.slots[slot]) !== 0; slot = (slot + 1) & mask)
      if (this.hashes[index] === hash && this.holds(index, context, ids, count)) return index;

    const index = this.count++,
      start = this.starts[index];
    while (start + count > this.ids.length) this.ids = grow(this.ids);
    for (let i = 0; i < count; i++) this.ids[start + i] = ids[i];
    this.starts.push(start + count);
    this.contexts.push(context);
    this.hashes.push(hash);
    this.slots[slot] = index;
    if (2 * this.count > this.slots.length) this.growSlots();
    return index;
  }
  growSlots() {
    const slots = new Int32Array(2 * this.slots.length),
      mask = slots.length - 1;
    for (let index = 1; index < this.count; index++) {
      let slot = this.hashes[index] & mask;
      while (slots[slot] !== 0) slot = (slot + 1) & mask;
      slots[slot] = index;
    }
    this.slots = slots;
  }
}

/** What closure() and its callers work with, reused from call to call. */
class ClosureScratch {
  constructor(size) {
    this.seen = new Uint32Array(size);
    this.generation = 0;
    this.stack = new Int32Array(size + 1);
    this.roots = new Int32Array(2 * size);
    this.out = new Int32Array(size + 1);
  }
  /** A number that no entry of seen has. */
  nextGeneration() {
    if (++this.generation > 0xfffffff0) {
      this.seen.fill(0);
      this.generation = 1;
    }
    return this.generation;
  }
}
// Programs of a usual size share one scratch. It is only in use while a transition is computed.
const SHARED_SCRATCH_SIZE = 1024;
let sharedScratch = null;
const scratchFor = (size) =>
  size > SHARED_SCRATCH_SIZE
    ? new ClosureScratch(size)
    : (sharedScratch ??= new ClosureScratch(SHARED_SCRATCH_SIZE));

// Where closure() stops early: at a match, because what follows has a lower priority, or at an
// assertion that the next character has to settle.
const STOP_AT_MATCH = 1,
  STOP_AT_WAIT = 2,
  WAITS = -1;

/**
 * Writes to scratch.out, in order of priority, the instructions that wait for a character when the
 * search stands at `roots`, and matches; if the next character is unknown, also assertions that
 * wait for it. Returns how many there are, or WAITS. Only for programs without captures.
 */
function closure(prog, scratch, roots, count, before, after, stop) {
  const { op, next, arg } = prog,
    { seen, stack, out } = scratch,
    generation = scratch.nextGeneration();
  let found = 0;
  for (let r = 0; r < count; r++) {
    let depth = 0,
      id = roots[r];
    for (;;) {
      while (seen[id] !== generation) {
        seen[id] = generation;
        const code = op[id];
        if (code === INST_CHAR) {
          out[found++] = id;
          break;
        }
        if (code === INST_SPLIT) stack[depth++] = arg[id];
        else if (code === INST_ASSERT) {
          const assertion = arg[id];
          if (after === AFTER_UNKNOWN && (assertion & ASSERT_LOOKS_BEHIND) === 0) {
            if (stop & STOP_AT_WAIT) return WAITS;
            out[found++] = id;
            break;
          }
          if (!assertionHolds(assertion, before, after)) break;
        } else {
          if (code === INST_MATCH) {
            out[found++] = id;
            if (stop & STOP_AT_MATCH) return found;
          }
          break;
        }
        id = next[id];
      }
      if (depth === 0) break;
      id = stack[--depth];
    }
  }
  return found;
}

// A DFA that builds a state for every few characters costs more than following all threads at once.
// After a reset that shows it, a BitNFA takes over for BIT_ROUNDS times as many characters, and for
// four times as many each time that the DFA then does no better, up to MAX_BIT_ROUNDS.
const THRASH_CHARS_PER_STATE = 8,
  BIT_ROUNDS = 16,
  MAX_BIT_ROUNDS = 1024,
  BIT_SAMPLE_INTERVAL = 4096,
  // The words that a step may read, and the size of the table of classes.
  MAX_BIT_WORK = 128,
  MAX_BIT_CELLS = 1 << 18;

/**
 * All threads of an unanchored search as a set of bits, one for each character instruction. It only
 * tells whether there is a match, as a set has no priorities. A step takes the same time for every
 * set. Most threads go on to the next bit or stay where they are; the others share a few jumps.
 */
class BitNFA {
  /** Returns null for a program that it cannot run or that would take too long. */
  static create(prog, scratch) {
    const { op, next, arg, size, alphabet } = prog,
      { classCount: K, membership } = alphabet,
      // The .*? in front is always active, so it is not a thread but a part of every step.
      loop = arg[prog.unanchoredStart],
      ids = [],
      bitOf = new Int32Array(size).fill(-1);
    // The compiler emits what comes next first.
    for (let id = size - 1; id > 0; id--)
      if (op[id] === INST_CHAR && id !== loop) bitOf[id] = ids.push(id) - 1;
    const W = (ids.length + 31) >>> 5;
    if (W > MAX_BIT_WORK || W * K > MAX_BIT_CELLS) return null;

    const nfa = new BitNFA();
    nfa.prog = prog;
    nfa.words = W;
    nfa.pos = 0;
    nfa.ids = ids;
    nfa.bitOf = bitOf;
    nfa.threads = new Int32Array(W);
    nfa.sample = new Int32Array(W);
    nfa.moved = new Int32Array(W);
    nfa.starts = new Int32Array(W);
    nfa.accepts = new Int32Array(W);
    nfa.advances = new Int32Array(W);
    nfa.stays = new Int32Array(W);
    nfa.takes = new Int32Array(W * K);
    nfa.jumps = [];
    const { out } = scratch,
      add = (words, bit, offset = 0) => (words[offset + (bit >>> 5)] |= 1 << (bit & 31)),
      follow = (id) => closure(prog, scratch, [id], 1, 0, AFTER_UNKNOWN, 0);
    for (let i = follow(prog.start); i-- > 0;) {
      if (op[out[i]] === INST_MATCH) return null;
      add(nfa.starts, bitOf[out[i]]);
    }
    const jumpTo = new Map();
    let work = W;
    for (let bit = 0; bit < ids.length; bit++) {
      const id = ids[bit],
        targets = [];
      for (let k = 0; k < K; k++) if (membership[arg[id] * K + k]) add(nfa.takes, bit, k * W);
      for (let i = follow(next[id]); i-- > 0;) {
        const target = bitOf[out[i]];
        if (target < 0) add(nfa.accepts, bit);
        else if (target === bit) add(nfa.stays, bit);
        else if (target === bit + 1) add(nfa.advances, bit);
        else targets.push(target);
      }
      if (!targets.length) continue;
      const key = targets.join(),
        word = bit >>> 5;
      let jump = jumpTo.get(key);
      if (!jump) {
        const to = new Int32Array(W);
        for (const target of targets) add(to, target);
        // The words of `to` that are not empty.
        const toWords = Array.from(to.keys()).filter((i) => to[i] !== 0);
        jump = { first: word, last: word, from: new Int32Array(W), to, toWords };
        jumpTo.set(key, jump);
        nfa.jumps.push(jump);
        work += 1 + toWords.length;
      }
      work += word - jump.last;
      jump.last = word;
      add(jump.from, bit);
      if (work > MAX_BIT_WORK) return null;
    }
    return nfa;
  }

  /** Puts a thread at each of the instructions from first to last. Whether none of them matches. */
  load(ids, first, last) {
    this.threads.fill(0);
    for (let i = first; i < last; i++) {
      const bit = this.bitOf[ids[i]];
      if (bit >= 0) this.threads[bit >>> 5] |= 1 << (bit & 31);
      else if (this.prog.op[ids[i]] === INST_MATCH) return false;
    }
    return true;
  }
  /** Writes the instructions of all threads to roots and returns how many there are. */
  store(roots) {
    let count = 0;
    for (let bit = 0; bit < this.ids.length; bit++)
      if (this.threads[bit >>> 5] & (1 << (bit & 31))) roots[count++] = this.ids[bit];
    roots[count++] = this.prog.unanchoredStart;
    return count;
  }

  /** Reads through the character just before limit, unless a match is found first. */
  run(text, pos, limit) {
    const { words, threads, moved, starts, accepts, advances, stays, takes, jumps } = this,
      { alphabet } = this.prog,
      { latin1Class, singleUnits } = alphabet,
      isString = typeof text === 'string',
      length = text.length;
    let matched = 0;
    while (pos < limit) {
      const c = isString ? text.charCodeAt(pos) : text[pos],
        cls = c < singleUnits ? latin1Class[c] : classAt(alphabet, text, pos, length, c),
        row = (cls & CLASS_MASK) * words;
      pos += 1 + (cls >> WIDTH_SHIFT);
      let carry = 0;
      for (let i = 0; i < words; i++) {
        const now = threads[i] & takes[row + i],
          advancing = now & advances[i];
        moved[i] = now;
        matched |= now & accepts[i];
        threads[i] = starts[i] | (now & stays[i]) | (advancing << 1) | carry;
        carry = advancing >>> 31;
      }
      if (matched !== 0) break;
      for (let j = 0; j < jumps.length; j++) {
        const { first, last, from, to, toWords } = jumps[j];
        for (let i = first; i <= last; i++)
          if ((moved[i] & from[i]) !== 0) {
            for (let k = 0; k < toWords.length; k++) threads[toWords[k]] |= to[toWords[k]];
            break;
          }
      }
    }
    this.pos = pos;
    return matched !== 0;
  }
}

/**
 * A deterministic automaton whose states are built when a search first needs them. A state is the
 * list of threads in order of priority, or without an order if the search is for the longest match,
 * as a backward search for the leftmost start is.
 */
class DFA {
  /** @param findStart see Machine; only for a forward search */
  constructor(prog, longest, findStart = null) {
    const alphabet = prog.alphabet;
    alphabet.build();
    this.prog = prog;
    this.alphabet = alphabet;
    this.longest = longest;
    this.findStart = findStart;
    this.startCredit = MAX_START_CREDIT;
    this.stop = longest ? 0 : STOP_AT_MATCH;

    // Set while the cache is changed. If an exception (such as a stack overflow) leaves it set, the
    // next search starts over.
    this.updating = true;
    // A state is the index of its row in the table: a column for each class and one for the end.
    this.stride = alphabet.classCount + 1;
    this.maxCells = Math.max(DFA_MAX_CELLS, this.stride * 8);
    this.scratch = scratchFor(prog.size);
    this.states = new StateStore(prog.size, this.scratch, !longest);
    this.loadedStart = this.loadedEnd = this.resets = this.statesDropped = 0;
    // Where the last searchForward() that looked for an end stopped reading.
    this.readTo = 0;
    this.reachedLimit = false;
    this.table = null;
    // Characters that searchForward() has read since the last reset, and that bits has yet to read.
    this.charsRead = this.bitChars = 0;
    this.bitRounds = BIT_ROUNDS;
    this.bits = longest || !prog.unanchoredStart || alphabet.assertions ? null : undefined;
    // Set if bits should take over but cannot be built.
    this.thrashes = false;
    this.reset();
  }
  reset() {
    this.updating = true;
    this.charsRead = 0;
    this.table = new Int32Array(Math.max(this.stride * 8, 64));
    this.statesDropped += this.states.count;
    this.states.clear();
    this.startStates = [0, 0, 0, 0, 0];
    this.lastStart = 0;
    this.resets++;
    this.skipTable = undefined;
    this.updating = false;
  }

  /** How many states have been built so far, also in vain. */
  statesBuilt() {
    return this.statesDropped + this.states.count;
  }

  /** Sets skipTable: 1 for each byte that leaves the start state as it is; null if few do. */
  buildSkipTable() {
    const { alphabet, resets } = this,
      start = this.startState(0),
      skip = new Uint8Array(256);
    this.skipTable = null;
    if (alphabet.assertions || this.longest || !start) return;
    const stays = (cls) =>
      (this.table[start + cls] || this.computeTransition(start, cls)) === start;
    for (let c = 0; c < alphabet.singleUnits; c++) skip[c] = stays(alphabet.latin1Class[c]) ? 1 : 0;
    if (alphabet.isUtf8) this.addSequencesToSkip(skip, stays);
    if (this.resets === resets && countOf(skip) >= SKIP_MIN_BYTES) this.skipTable = skip;
  }
  /** The part of buildSkipTable() for the bytes of UTF-8 sequences. */
  addSequencesToSkip(skip, stays) {
    const { starts, intervalClass, wideClass, invalidClass } = this.alphabet;
    // The search skips a sequence byte by byte, and any byte of one can also turn up by itself.
    if (!stays(invalidClass)) return;
    skip.fill(1, 0x80);
    // Then all is up to the first byte: every sequence that it begins has to stay.
    if (!stays(wideClass)) skip[0xe0] = skip[0xf0] = skip[0xf4] = 0;
    for (let i = intervalAt(starts, 0x80); starts[i] <= MAX_CODE_POINT; i++) {
      const first = leadByte(Math.max(starts[i], 0x80)),
        last = leadByte(starts[i + 1] - 1);
      // Do not build a state for every character of a large class: one is enough to rule out a byte.
      if (first === last && skip[first] === 0) continue;
      if (!stays(intervalClass[i])) skip.fill(0, first, last + 1);
    }
  }

  /** The state after a step to the first `count` roots, by a character with this context. */
  stateFor(roots, count, before) {
    const scratch = this.scratch,
      { out: ids, seen } = scratch,
      stop = this.stop | STOP_AT_WAIT;
    let context = 0,
      length = closure(this.prog, scratch, roots, count, before, AFTER_UNKNOWN, stop);
    if (!length) return 0;
    if (length === WAITS) {
      // The closure depends on the next character. Keep the roots, each of them once.
      context = before | HOLDS_ROOTS;
      length = 0;
      const generation = scratch.nextGeneration();
      for (let i = 0; i < count; i++)
        if (seen[roots[i]] !== generation) {
          seen[roots[i]] = generation;
          ids[length++] = roots[i];
        }
    }
    this.updating = true;
    const state = this.states.intern(context, ids, length) * this.stride;
    if (state + this.stride > this.table.length) this.table = grow(this.table);
    this.updating = false;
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

  /** Builds all start states and sets lastStart: a state up to that one is a start state. */
  addStartStates() {
    const contexts = this.alphabet.assertions
      ? [0, CONTEXT_EDGE, CONTEXT_NEWLINE, CONTEXT_WORD]
      : [0];
    this.lastStart = Math.max(...contexts.map((context) => this.startState(context)));
  }

  /**
   * The instructions of a state when `after` comes next: entries loadedStart to loadedEnd of the
   * array returned.
   */
  loadIds(state, after) {
    const { ids, starts, contexts } = this.states,
      index = state / this.stride,
      context = contexts[index];
    this.loadedStart = starts[index];
    this.loadedEnd = starts[index + 1];
    if (!(context & HOLDS_ROOTS)) return ids;
    const roots = ids.subarray(this.loadedStart, this.loadedEnd);
    this.loadedStart = 0;
    this.loadedEnd = closure(
      this.prog,
      this.scratch,
      roots,
      roots.length,
      context,
      after,
      this.stop,
    );
    return this.scratch.out;
  }

  computeTransition(state, cls) {
    const { op, next, arg } = this.prog,
      { classCount: K, classContext, membership } = this.alphabet,
      after = cls === K ? AT_END : classContext[cls],
      ids = this.loadIds(state, after),
      roots = this.scratch.roots;
    let count = 0,
      matched = 0;
    for (let i = this.loadedStart; i < this.loadedEnd; i++) {
      const id = ids[i];
      if (op[id] === INST_MATCH) matched = 1;
      else if (cls !== K && membership[arg[id] * K + cls] === 1) roots[count++] = next[id];
    }
    const cells = (this.states.count + 1) * this.stride,
      full = cells > this.maxCells || this.states.idBytes() > DFA_MAX_ID_BYTES;
    // After a reset the state that the transition starts from is gone.
    if (full) {
      if (this.bits !== null) this.checkThrashing();
      this.reset();
      // Where the start can be skipped to, the start states have to be the first ones.
      if (this.findStart) this.addStartStates();
      else if (!this.alphabet.assertions) this.startState(0);
    }
    const target = count ? this.stateFor(roots, count, after) : 0,
      value = matched ? matchCode(target) : target || DEAD;
    if (!full) this.table[state + cls] = value;
    return value;
  }

  /** Before a reset: decides whether bits takes over, and for how long. */
  checkThrashing() {
    if (this.charsRead > THRASH_CHARS_PER_STATE * this.states.count) {
      this.bitRounds = BIT_ROUNDS;
      return;
    }
    if (this.bits === undefined) this.bits = BitNFA.create(this.prog, this.scratch);
    if (!this.bits) {
      this.thrashes = true;
      return;
    }
    this.bitChars = this.bitRounds * this.charsRead;
    this.bitRounds = Math.min(4 * this.bitRounds, MAX_BIT_ROUNDS);
  }

  /**
   * Resume the DFA at bits.pos with the returned state, or stop with 0 for a match, -1 for a miss.
   */
  runBits(text, pos, state) {
    const { bits, scratch, states } = this,
      index = state / this.stride;
    if (!bits.load(states.ids, states.starts[index], states.starts[index + 1])) return 0;
    const { threads, sample } = bits;
    // A hard prefix can be followed by megabytes of easy text. If two samples of the active
    // threads agree, give the DFA a chance to use its cached transitions again.
    while (this.bitChars > 0) {
      const step = Math.min(BIT_SAMPLE_INTERVAL, this.bitChars, text.length - pos);
      if (step === BIT_SAMPLE_INTERVAL) sample.set(threads);
      const matched = bits.run(text, pos, pos + step);
      this.bitChars = Math.max(0, this.bitChars - (bits.pos - pos));
      if (matched) return 0;
      pos = bits.pos;
      // Do not intern a final state for each short input: no transition will check the cache size.
      if (pos === text.length) return -1;
      if (step === BIT_SAMPLE_INTERVAL && threads.every((word, i) => word === sample[i]))
        this.bitChars = 0;
    }
    return this.stateFor(scratch.roots, bits.store(scratch.roots), 0);
  }

  /**
   * Whether a match starts at pos; undefined if at most `limit` units of the text do not tell. For
   * the DFA of an anchored program.
   */
  startsMatch(text, pos, limit) {
    if (this.updating) this.reset();
    const { alphabet } = this,
      { latin1Class, singleUnits } = alphabet,
      isString = typeof text === 'string',
      { length } = text,
      end = Math.min(length, pos + limit);
    let state = this.startState(alphabet.assertions ? contextBefore(text, pos) : 0),
      { table } = this;
    while (state && pos < end) {
      const c = isString ? text.charCodeAt(pos) : text[pos],
        wide = c < singleUnits ? latin1Class[c] : classAt(alphabet, text, pos, length, c),
        cls = wide & CLASS_MASK;
      let value = table[state + cls];
      if (!value) {
        value = this.computeTransition(state, cls);
        table = this.table;
      }
      if (isMatch(value)) return true;
      state = value === DEAD ? 0 : value;
      pos += 1 + (wide >> WIDTH_SHIFT);
    }
    return state ? undefined : false;
  }

  /** Skips Latin-1 characters that no match starts with. For the DFA of an anchored program. */
  skipDead(text, pos) {
    const { alphabet } = this;
    if (alphabet.assertions || alphabet.isUtf8 || typeof text !== 'string') return pos;
    if (this.updating) this.reset();
    const state = this.startState(0);
    for (; pos < text.length; pos++) {
      const c = text.charCodeAt(pos);
      if (c > 255) break;
      const cls = alphabet.latin1Class[c];
      if ((this.table[state + cls] || this.computeTransition(state, cls)) !== DEAD) break;
    }
    return pos;
  }

  /**
   * The end of the leftmost match that starts at pos or later, 0 if only asked whether there is
   * one, or -1. A loop over the matches of one text passes the same tail to every search, an object
   * with wasted = 0, live = null and isNear = false (see Machine.locateNear); that keeps the
   * time for all searches together linear.
   * A nonzero from resumes a search in that DFA state.
   */
  searchForward(text, pos, wantEnd, tail, from = 0) {
    if (this.updating) this.reset();
    const isString = typeof text === 'string',
      length = text.length,
      alphabet = this.alphabet,
      { latin1Class, singleUnits, isUtf8 } = alphabet,
      isUtf16 = isString && !isUtf8;
    if (this.findStart && !this.lastStart) this.addStartStates();
    // That can reset the cache, and then the given state would be gone.
    if (!isString && !from && this.skipTable === undefined) this.buildSkipTable();
    let state = from || this.startState(alphabet.assertions ? contextBefore(text, pos) : 0),
      countedTo = pos,
      asksBits = true,
      table = this.table,
      lastEnd = -1,
      failedFrom = -1,
      shortSkips = 0;
    // The caller has looked for a start already.
    const searchStart = pos;
    if (!state) return -1;
    const skip = this.skipTable,
      tableFloor = !isString && skip && this.startStates[0] === this.stride ? this.stride : 0;
    let usesFindStart =
      this.findStart !== null &&
      this.startCredit > 0 &&
      length - pos > MIN_START_TEXT &&
      (isUtf16 || !isString);
    // The last of the start states while the search can skip from them, with findStart or the table,
    // else 0. They are the lowest, so `value > floor` is a move to a state that needs no attention.
    let floor = usesFindStart ? this.lastStart : tableFloor;
    while (pos < length) {
      if (this.bitChars > 0 && asksBits) {
        if (wantEnd) {
          // Only the DFA knows where the match ends, but most searches find none.
          asksBits = false;
          const ids = this.loadIds(state, 0).slice(this.loadedStart, this.loadedEnd);
          if (this.searchForward(text, pos, false, null, state) < 0) return -1;
          state = this.stateFor(ids, ids.length, 0);
        } else {
          state = this.runBits(text, pos, state);
          if (state <= 0) return state;
          pos = this.bits.pos;
        }
        countedTo = pos;
        table = this.table;
        if (this.skipTable !== skip && !usesFindStart) floor = 0;
      }
      let c = 0,
        cls = 0,
        value = 0;
      if (usesFindStart && state <= floor && pos > searchStart) {
        const from = pos;
        pos = this.findStart(text, pos);
        if (pos < 0) return lastEnd;
        if (pos > from && alphabet.assertions) state = this.startState(contextBefore(text, pos));
        this.startCredit = Math.min(this.startCredit + pos - from - START_COST, MAX_START_CREDIT);
        if (this.startCredit <= 0) {
          usesFindStart = false;
          floor = this.skipTable === skip ? tableFloor : 0;
          this.startCredit = -START_COST;
        }
      }
      if (isUtf16) {
        for (;;) {
          c = text.charCodeAt(pos);
          if (c > 255) break;
          value = table[state + latin1Class[c]];
          if (value <= floor) break;
          state = value;
          if (++pos === length) break;
        }
        if (pos === length) break;
        if (c > 255 && alphabet.blockClasses) {
          const { pageBlock, blockClasses } = alphabet;
          for (;;) {
            if (c < 256) value = table[state + latin1Class[c]];
            else if (c < 0xd800 || c >= 0xe000) {
              const block = pageBlock[c >> 8];
              if (!block) break;
              value = table[state + blockClasses[(block << 8) + (c & 255)]];
            } else break;
            if (value <= floor) break;
            state = value;
            if (++pos === length) break;
            c = text.charCodeAt(pos);
          }
          if (pos === length) break;
        }
        cls = c < 256 ? latin1Class[c] : classAt(alphabet, text, pos, length, c);
      } else {
        if (state === floor && !usesFindStart) {
          const from = pos;
          while (pos < length && skip[text[pos]] === 1) pos++;
          if (pos === length) break;
          if (pos - from < SHORT_SKIP && ++shortSkips === MAX_SHORT_SKIPS) floor = 0;
        }
        if (isUtf8)
          for (;;) {
            c = isString ? text.charCodeAt(pos) : text[pos];
            // With a loop of its own, ASCII takes half the time.
            while (c < 128) {
              cls = latin1Class[c];
              value = table[state + cls];
              if (value <= floor) break;
              state = value;
              if (++pos === length) break;
              c = isString ? text.charCodeAt(pos) : text[pos];
            }
            if (c < 128) break; // for one of the two reasons above
            cls = utf8ClassAt(alphabet, text, pos, length, c);
            value = table[state + (cls & CLASS_MASK)];
            if (value <= floor) break;
            state = value;
            pos += 1 + (cls >> WIDTH_SHIFT);
            if (pos === length) break;
          }
        else
          for (;;) {
            cls = latin1Class[text[pos]];
            value = table[state + cls];
            if (value <= floor) break;
            state = value;
            if (++pos === length) break;
          }
        if (pos === length) break;
      }

      const charStart = pos;
      pos += 1 + (cls >> WIDTH_SHIFT);
      cls &= CLASS_MASK;
      value = table[state + cls];
      if (!value) {
        this.charsRead += pos - countedTo;
        countedTo = pos;
        value = this.computeTransition(state, cls);
        if (table !== this.table) {
          table = this.table;
          if (this.skipTable !== skip && !usesFindStart) floor = 0;
        }
      }
      if (value > 0) {
        state = value;
        continue;
      }
      if (value === DEAD) {
        state = 0;
        break;
      }
      state = matchCode(value);
      if (!wantEnd) {
        this.charsRead += pos - countedTo;
        return 0;
      }
      asksBits = false;
      lastEnd = charStart;
      if (!state) break;
      // In a greedy loop that ends the pattern, every character is one more match. Where the loop
      // has an upper limit, each of them leads to another state.
      for (; pos < length; pos += 1 + (cls >> WIDTH_SHIFT)) {
        c = isString ? text.charCodeAt(pos) : text[pos];
        cls = c < singleUnits ? latin1Class[c] : classAt(alphabet, text, pos, length, c);
        value = table[state + (cls & CLASS_MASK)];
        if (value >= DEAD || !matchCode(value)) break;
        state = matchCode(value);
        lastEnd = pos;
      }
      if (tail) {
        if (tail.live?.dfa === this && !tail.live.canMatch(pos, state, tail.wasted)) {
          if (isString || tail.live.isCurrent(text, pos)) return lastEnd;
          // A loop that changes the bytes ahead of it again and again should lose little.
          tail.live = null;
          tail.wasted = -CHANGED_PASSES * (length - pos);
        }
        failedFrom = pos;
      }
    }
    this.charsRead += pos - countedTo;
    if (state && pos === length) {
      const cls = alphabet.classCount,
        value = table[state + cls] || this.computeTransition(state, cls);
      if (isMatch(value)) return length;
    }
    // What was read after the last match was in vain, and the next search may read it again.
    if (failedFrom >= 0 && pos - failedFrom >= MIN_WASTED) {
      tail.wasted += pos - failedFrom;
      // Once that adds up to the rest of the text, it pays to read the rest backward.
      const { live } = tail;
      if (tail.wasted >= length - failedFrom && !(live?.dfa === this && live.start <= failedFrom))
        tail.live = new LiveSuffixes(this, text, isString ? 0 : failedFrom);
    }
    this.readTo = pos;
    if (this.startCredit <= 0) this.startCredit += (pos - searchStart) >> 4;
    return lastEnd;
  }

  /**
   * The leftmost start, not before limit, of a match that ends at end, 0 if only asked whether
   * there is one, or -1. For a DFA of the reversed program. Sets reachedLimit: if it is false, the
   * answer would be the same with a lower limit.
   */
  searchBackward(text, end, limit, wantStart) {
    if (this.updating) this.reset();
    this.reachedLimit = false;
    const isString = typeof text === 'string',
      alphabet = this.alphabet,
      { latin1Class, singleUnits, isUtf8 } = alphabet;
    let pos = end,
      lastStart = -1,
      state = this.startState(alphabet.assertions ? contextAt(text, end) : 0),
      table = this.table;
    if (!state) return -1;
    while (pos > limit) {
      let c = 0,
        cls = 0,
        value = 0;
      if (isUtf8) {
        for (;;) {
          c = isString ? text.charCodeAt(pos - 1) : text[pos - 1];
          cls = c < 128 ? latin1Class[c] : utf8ClassBefore(alphabet, text, pos - 1, limit, c);
          value = table[state + (cls & CLASS_MASK)];
          if (value <= 0) break;
          state = value;
          pos -= 1 + (cls >> WIDTH_SHIFT);
          if (pos === limit) break;
        }
        if (pos === limit) break;
      } else if (isString) {
        for (;;) {
          c = text.charCodeAt(pos - 1);
          if (c > 255) break;
          value = table[state + latin1Class[c]];
          if (value <= 0) break;
          state = value;
          if (--pos === limit) break;
        }
        if (pos === limit) break;
        cls = c < 256 ? latin1Class[c] : classBefore(alphabet, text, pos - 1, limit, c);
      } else {
        for (;;) {
          cls = latin1Class[text[pos - 1]];
          value = table[state + cls];
          if (value <= 0) break;
          state = value;
          if (--pos === limit) break;
        }
        if (pos === limit) break;
      }

      const charEnd = pos;
      pos -= 1 + (cls >> WIDTH_SHIFT);
      cls &= CLASS_MASK;
      value = table[state + cls];
      if (!value) {
        value = this.computeTransition(state, cls);
        table = this.table;
      }
      if (value > 0) {
        state = value;
        continue;
      }
      if (value === DEAD) return lastStart;
      state = matchCode(value);
      if (!wantStart) return 0;
      lastStart = charEnd;
      if (!state) return lastStart;
      for (; pos > limit; pos -= 1 + (cls >> WIDTH_SHIFT)) {
        c = isString ? text.charCodeAt(pos - 1) : text[pos - 1];
        cls = c < singleUnits ? latin1Class[c] : classBefore(alphabet, text, pos - 1, limit, c);
        value = table[state + (cls & CLASS_MASK)];
        if (value >= DEAD || !matchCode(value)) break;
        state = matchCode(value);
        lastStart = pos;
      }
    }
    this.reachedLimit = true;
    // Whether the match can start right here depends on the character before.
    let cls = alphabet.classCount;
    if (limit) {
      const c = unitAt(text, limit - 1);
      cls = c < singleUnits ? latin1Class[c] : classBefore(alphabet, text, limit - 1, 0, c);
      cls &= CLASS_MASK;
    }
    const value = table[state + cls] || this.computeTransition(state, cls);
    return isMatch(value) ? limit : lastStart;
  }
}

const hasBit = (bits, id) => ((bits[id >> 4] >> (id & 15)) & 1) === 1;

/**
 * A lazy automaton that reads a text backward and tells which instructions of a forward program can
 * still get to a match. A state has these as bits, only those that wait for a character, and the
 * context of the character that it has just read.
 */
class LiveDFA {
  constructor(prog) {
    const { op, next, arg, size } = prog;
    this.prog = prog;
    // The instructions that lead to each instruction without a character.
    this.sources = Array.from({ length: size }, () => []);
    for (let id = 0; id < size; id++) {
      if (op[id] === INST_SPLIT || op[id] === INST_ASSERT) this.sources[next[id]].push(id);
      if (op[id] === INST_SPLIT) this.sources[arg[id]].push(id);
    }
    this.states = new Map();
    const cells = (size >> 4) + prog.alphabet.classCount + 16;
    this.maxStates = Math.max(16, Math.floor(LIVE_MAX_CELLS / cells));
    this.end = { bits: new Uint16Array((size >> 4) + 1), context: AT_END, next: null };
  }

  /** The state before a character of this class that the state comes after. */
  step(state, cls) {
    const { op, next, arg, size, alphabet } = this.prog,
      { classCount: K, membership, classContext, assertions } = alphabet,
      before = classContext[cls],
      seen = new Uint8Array(size),
      stack = [];
    for (let id = 0; id < size; id++)
      if (op[id] === INST_MATCH || hasBit(state.bits, id)) {
        seen[id] = 1;
        stack.push(id);
      }
    while (stack.length)
      for (const id of this.sources[stack.pop()])
        if (
          !seen[id] &&
          (op[id] === INST_SPLIT || assertionHolds(arg[id], before, state.context))
        ) {
          seen[id] = 1;
          stack.push(id);
        }

    const bits = new Uint16Array(state.bits.length);
    for (let id = 0; id < size; id++)
      if (op[id] === INST_CHAR && seen[next[id]] && membership[arg[id] * K + cls] === 1)
        bits[id >> 4] |= 1 << (id & 15);
    state.next ??= new Array(K).fill(null);
    return (state.next[cls] = this.intern(bits, assertions ? before : 0));
  }
  intern(bits, context) {
    const key = fromCharCode(context, ...bits);
    let state = this.states.get(key);
    if (!state) {
      if (this.states.size >= this.maxStates) {
        // Those that a LiveSuffixes still has must not keep the others.
        for (const old of this.states.values()) old.next = null;
        this.end.next = null;
        this.states.clear();
      }
      state = { bits, context, next: null };
      this.states.set(key, state);
    }
    return state;
  }
}

/**
 * Tells for every position of one text whether a search that stands there can find another match.
 * It keeps one state for each block of the text and all states of a single block. A loop only moves
 * forward, so it reads the text backward twice at most.
 *
 * Of a Buffer, which can change at any time, it works on a copy of what comes after `start`. Then
 * canMatch() is right about the Buffer if isCurrent() is true. That compares all bytes that are left,
 * so a loop over a Buffer still takes quadratic time, but only that of a native comparison.
 */
class LiveSuffixes {
  constructor(dfa, input, start) {
    const text = typeof input === 'string' ? input : Buffer.from(input.subarray(start));
    this.dfa = dfa;
    this.text = text;
    this.start = start;
    this.automaton = dfa.liveDFA ??= new LiveDFA(dfa.prog);
    this.blockSize = Math.max(LIVE_BLOCK, Math.ceil(Math.sqrt(text.length)));
    // marks[k] is where the block k starts, or the character that extends into it, and the state
    // there, for k from lowest on.
    this.lowest = Math.floor(text.length / this.blockSize) + 1;
    this.marks = new Array(this.lowest + 1);
    this.marks[this.lowest] = { pos: text.length, state: this.automaton.end };
    // In characters read: what it takes to build a state, and what the states so far took.
    this.stepCost = LIVE_STEP_COST * dfa.prog.size;
    this.cost = 0;
    // The block that states is for.
    this.block = -1;
    this.states = null;
  }

  /** Reads the block backward and returns its states, null inside a character. */
  readBlock(block) {
    const { automaton, text, blockSize } = this,
      { alphabet } = this.dfa,
      { latin1Class, singleUnits } = alphabet,
      start = block * blockSize,
      states = new Array(blockSize).fill(null);
    let { pos, state } = this.marks[block + 1];
    if (pos < start + blockSize) states[pos - start] = state;
    while (pos > start) {
      const c = unitAt(text, pos - 1),
        cls = c < singleUnits ? latin1Class[c] : classBefore(alphabet, text, pos - 1, 0, c);
      pos -= 1 + (cls >> WIDTH_SHIFT);
      const known = state.next?.[cls & CLASS_MASK];
      if (!known) this.cost += this.stepCost;
      state = known ?? automaton.step(state, cls & CLASS_MASK);
      if (pos >= start) states[pos - start] = state;
    }
    this.marks[block] = { pos, state };
    this.lowest = Math.min(this.lowest, block);
    return states;
  }

  /** Whether the Buffer still has the bytes of the copy from pos on. */
  isCurrent(input, pos) {
    return this.text.compare(input, pos, input.length, pos - this.start) === 0;
  }

  /**
   * Whether the DFA finds one more match if it is at pos in this state. Also true as long as to know
   * it could cost more than what the loop has wasted: a large program can need a new state for every
   * character.
   */
  canMatch(pos, dfaState, wasted) {
    pos -= this.start;
    if (pos < 0) return true;
    const block = Math.floor(pos / this.blockSize);
    while (block !== this.block) {
      if (wasted < this.cost + this.blockSize * this.stepCost) return true;
      const next = Math.max(block, this.lowest - 1),
        states = this.readBlock(next);
      if (next === block) {
        this.states = states;
        this.block = block;
      }
    }
    const live = this.states[pos - block * this.blockSize];
    if (live === null) return true;
    const { dfa } = this,
      { op } = dfa.prog,
      ids = dfa.loadIds(dfaState, live.context);
    for (let i = dfa.loadedStart; i < dfa.loadedEnd; i++)
      if (op[ids[i]] === INST_MATCH || hasBit(live.bits, ids[i])) return true;
    return false;
  }
}

// The visited pairs and the stack of the backtracker. A search that needs more visited bits than
// SHARED_VISITED_MAX_BITS gets an array of its own, one that would exceed a maximum uses pike().
const VISITED_MAX_BITS = 1 << 25,
  SHARED_VISITED_MAX_BITS = 1 << 20,
  BACKTRACK_MAX_STACK = 1 << 21;
let visited = new Uint32Array(2048),
  work = new Int32Array(256);

/**
 * Adds to the captures of a thread: a linked list, latest first, whose older part other threads
 * may share. Once it is long, only the latest capture of each slot is kept.
 */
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

/** Finds the groups of a match, by backtracking or, if that takes too much memory, by pike(). */
class Captures {
  constructor(prog, groupCount) {
    prog.alphabet.build();
    this.prog = prog;
    this.alphabet = prog.alphabet;
    this.slotCount = 2 * groupCount + 2;
    // Whether the last search met the limit `end`: more text could give another match.
    this.limitReached = false;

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
    this.steps = new Uint8Array(op);
    this.joinIndex = new Int32Array(size);
    this.joinCount = 0;
    for (let id = 0; id < size; id++)
      if (entries[id] === 2) {
        this.steps[id] |= STEP_JOIN;
        this.joinIndex[id] = this.joinCount++;
      }
  }

  /** Whether the backtracker can keep track of the visited pairs of a text of this length. */
  canBacktrack(length) {
    return this.joinCount * (length + 1) <= VISITED_MAX_BITS;
  }
  /**
   * The capture slots of the match from start to end; with preferFirst, of the match from start
   * that has priority, wherever it ends up to end. null if there is none. With lastStart, all
   * starts from start to lastStart are tried in turn, and the result is undefined if that takes too
   * much memory.
   */
  run(text, start, end, preferFirst = false, lastStart = start) {
    this.limitReached = false;
    const slots = this.canBacktrack(end - start)
      ? this.backtrack(text, start, end, preferFirst, lastStart)
      : undefined;
    return slots === undefined && lastStart === start ? this.pike(text, start, end) : slots;
  }
  assertionAt(id, text, pos) {
    return assertionHolds(
      this.prog.arg[id],
      contextBefore(text, pos),
      pos === text.length ? AT_END : contextOf(unitAt(text, pos)),
    );
  }

  /** run() by depth-first search; undefined if the stack would become too large. */
  backtrack(text, start, end, preferFirst, lastStart) {
    const { next, arg, start: first } = this.prog,
      { steps, joinIndex, joinCount } = this,
      alphabet = this.alphabet,
      { latin1Class, singleUnits, membership, classCount: K } = alphabet,
      length = text.length,
      slots = new Array(this.slotCount).fill(-1),
      bits = joinCount * (end - start + 1),
      words = (bits + 31) >>> 5;
    let seen = visited;
    if (bits > SHARED_VISITED_MAX_BITS) seen = new Uint32Array(words);
    else if (visited.length < words) seen = visited = new Uint32Array(words * 2);
    else visited.fill(0, 0, words);

    // Pairs of (instruction, position); a negative instruction restores a capture slot. What one
    // start has visited stays marked for the next ones: no match can be reached from there.
    let stack = work;
    for (let from = start; from <= lastStart; from++) {
      let top = 0;
      stack[top++] = first;
      stack[top++] = from;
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
            if (pos >= end) {
              this.limitReached = true;
              break;
            }
            const c = text.charCodeAt(pos),
              cls = c < singleUnits ? latin1Class[c] : classAt(alphabet, text, pos, end, c);
            if (!membership[arg[id] * K + (cls & CLASS_MASK)]) break;
            pos += 1 + (cls >> WIDTH_SHIFT);
          } else if (code === INST_SPLIT || code === INST_CAPTURE) {
            if (top + 2 > stack.length) {
              if (stack.length >= BACKTRACK_MAX_STACK) {
                work = new Int32Array(256);
                return undefined;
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
            // assertionAt(), written out: a call here costs up to 7 %.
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
            slots[0] = from;
            slots[1] = pos;
            return slots;
          }
          id = next[id];
        }
      }
      if (from < lastStart && isPairAt(text, from)) from++;
    }
    return null;
  }

  /**
   * run() by simulating all threads at once: slower than the backtracker, but the memory it takes
   * does not depend on the length of the text. The first thread that ends has the highest priority.
   */
  pike(text, start, end) {
    const { op, next, arg, size, start: first } = this.prog,
      alphabet = this.alphabet,
      { latin1Class, singleUnits, membership, classCount: K } = alphabet,
      lastAdded = new Int32Array(size).fill(-1),
      stack = [];
    // Pairs of an instruction and the captures of its thread, in order of priority.
    let current = [],
      upcoming = [],
      best = null,
      bestEnd = -1;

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
    addThread(current, first, addCapture(0, start, null, 0), start);
    for (let pos = start; current.length;) {
      let cls = -1;
      if (pos < end) {
        const c = unitAt(text, pos);
        cls = c < singleUnits ? latin1Class[c] : classAt(alphabet, text, pos, end, c);
      }
      const after = pos + 1 + (cls >> WIDTH_SHIFT);
      for (let j = 0; j < current.length; j += 2) {
        const id = current[j];
        if (op[id] === INST_MATCH) {
          best = current[j + 1];
          bestEnd = pos;
          break;
        }
        if (cls >= 0 && membership[arg[id] * K + (cls & CLASS_MASK)] === 1)
          addThread(upcoming, next[id], current[j + 1], after);
      }
      if (cls < 0) {
        this.limitReached = true;
        break;
      }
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

const isAssertion = (node) => node.op >= OP_BEGIN_LINE && node.op <= OP_NO_WORD_BOUNDARY,
  hasAssertion = (node) =>
    isAssertion(node) || (node.subs !== null && node.subs.some(hasAssertion));

const MAX_NULLABLE_COPIES = 256,
  // To read a shorter match backward is faster than to ask whether that could have been saved.
  MIN_NEAR_MATCH = 16,
  MIN_NEAR_BYTES = 64, // the same for a Buffer, which has to be copied for that
  MAX_NEAR_MISSES = 4; // attempts that failed, less those that did not

/** Roughly how many instructions a tree takes, with every repeat written out. */
const writtenSize = (node) => {
  if (!node.subs) return 1;
  let size = 1;
  for (const sub of node.subs) size += writtenSize(sub);
  return node.op === OP_REPEAT ? size * Math.max(node.min, node.max, 1) : size;
};

/**
 * Replaces x{n,} by x* where x can be empty and n copies of x would make a large program: both match
 * the same texts. The priority of the matches may change, see Machine.exactMatch(), and to find the
 * right one can take reading on to the end of the text for every match.
 */
function collapseNullableRepeats(node) {
  if (!node.subs) return node;
  const body = node.subs[0];
  if (
    node.op === OP_REPEAT &&
    node.max < 0 &&
    node.min >= 2 &&
    !(node.flags & NON_GREEDY) &&
    canBeEmpty(body) &&
    !hasAssertion(body) &&
    writtenSize(node) > MAX_NULLABLE_COPIES
  )
    return tree(OP_STAR, node.flags, [collapseNullableRepeats(body)]);
  const subs = convertAll(node.subs, collapseNullableRepeats);
  return subs === node.subs ? node : tree(node.op, node.flags, subs, node.min, node.max);
}

// A forward search that built more than one state for every so many characters is not repeated.
const MIN_CHARS_PER_STATE = 2;

/** All searches for one pattern. Programs and automata are built when they are first needed. */
class Machine {
  /**
   * @param isUtf8 see Alphabet. Then a pattern must not depend on single bytes, as \C does.
   * @param findStart (text, from) => the next place where a match may start, or -1
   */
  constructor(tree, groupCount, isUtf8 = false, findStart = null) {
    this.groupCount = groupCount;
    this.findStart = findStart;
    // Grouped first, because both trees below must have the same sets: see the alphabet.
    const coalesced = groupAlternatives(coalesce(tree)),
      collapsed = collapseNullableRepeats(coalesced);
    // Set if this.tree finds the start of a match but maybe not its end.
    this.exactTree = coalesced === collapsed ? null : coalesced;
    this.tree = simplify(collapsed);
    this.alphabet = new Alphabet(isUtf8);
    this.anchored = anchoredAtStart(tree);
    // All programs share the alphabet. It is closed when the first of them runs, so it must have
    // every set by then. Only the unanchored forward search adds this one.
    if (!this.anchored) this.alphabet.add(this.alphabet.anyChar);
    this.anchoredEndOnly = !this.anchored && anchoredAtEnd(tree);
    this.anchoredBothEnds = this.anchored && anchoredAtEnd(tree);
    this.cachedSearchDFA = this.cachedAnchoredDFA = null;
    this.cachedBackDFA = this.cachedCaptures = null;
    this.lastEnd = 0;
  }
  searchDFA() {
    return (this.cachedSearchDFA ??= new DFA(
      new Prog(this.tree, this.alphabet, this.anchored ? 0 : PROG_UNANCHORED),
      false,
      this.findStart,
    ));
  }
  anchoredDFA() {
    if (this.anchored) return this.searchDFA();
    return (this.cachedAnchoredDFA ??= new DFA(new Prog(this.tree, this.alphabet), false));
  }
  backDFA() {
    return (this.cachedBackDFA ??= new DFA(
      new Prog(this.tree, this.alphabet, PROG_REVERSED),
      true,
    ));
  }
  captures() {
    if (!this.cachedCaptures) {
      const tree = this.exactTree ? simplify(this.exactTree) : this.tree,
        prog = new Prog(tree, this.alphabet, PROG_CAPTURES);
      this.cachedCaptures = new Captures(prog, this.groupCount);
    }
    return this.cachedCaptures;
  }
  test(text, pos, sticky) {
    if (!sticky && (this.anchoredEndOnly || (this.anchoredBothEnds && !pos && text.length > 32)))
      return this.backDFA().searchBackward(text, text.length, pos, false) >= 0;
    const dfa = sticky ? this.anchoredDFA() : this.searchDFA();
    return dfa.searchForward(text, pos, false) >= 0;
  }

  /** The end of the leftmost match, or -1. */
  matchEnd(text, pos, sticky, tail) {
    if (sticky) return this.anchoredDFA().searchForward(text, pos, true, tail);
    // The search for the start will tell whether there is a match at all.
    if (this.anchoredEndOnly) return text.length;
    return this.searchDFA().searchForward(text, pos, true, tail);
  }
  /** The start of the leftmost match that ends at end, or -1. */
  matchStart(text, pos, end) {
    return this.backDFA().searchBackward(text, end, pos, true);
  }
  /** The first place from pos on where a match can start, as far as a quick look tells; or -1. */
  firstStart(text, pos) {
    return this.findStart ? this.findStart(text, pos) : this.anchoredDFA().skipDead(text, pos);
  }
  /**
   * Sets lastEnd and returns the start of the leftmost match if that is at firstStart(), or -1 to
   * search on. Where the last match of a loop began there, the next one may too, and then no
   * backward search is needed.
   */
  locateNear(text, pos, tail) {
    if (!tail?.isNear || this.anchored || this.anchoredEndOnly) return -1;
    const dfa = this.anchoredDFA(),
      start = dfa.resets > 1 ? -1 : this.firstStart(text, pos);
    if (start < 0) return -1;
    const near = (tail.near ??= { wasted: 0, live: null, misses: 0 });
    this.lastEnd = dfa.searchForward(text, start, true, near);
    if (this.lastEnd >= 0) {
      if (near.misses) near.misses--;
      return start;
    }
    // Only short attempts may fail now and then, or a loop would take quadratic time.
    tail.isNear = dfa.readTo - start > MIN_WASTED || ++near.misses > MAX_NEAR_MISSES ? null : false;
    return -1;
  }
  /** The start of the leftmost match that ends at end, or -1, for a search from pos. */
  locateStart(text, pos, end, tail) {
    const start = this.matchStart(text, pos, end);
    if (tail && tail.isNear !== null) {
      const least = typeof text === 'string' ? MIN_NEAR_MATCH : MIN_NEAR_BYTES;
      tail.isNear = end - start >= least && start === this.firstStart(text, pos);
    }
    return start;
  }
  /** The start of the leftmost match of this.tree, or -1. Its end is then in this.lastEnd. */
  locate(text, pos, sticky, tail) {
    const near = sticky ? -1 : this.locateNear(text, pos, tail);
    if (near >= 0) return near;
    const end = this.matchEnd(text, pos, sticky, tail);
    if (end < 0) return -1;
    this.lastEnd = end;
    return sticky || this.anchored ? pos : this.locateStart(text, pos, end, tail);
  }
  /** The start of the leftmost match, or -1. Its end is then in this.lastEnd. */
  find(text, pos, sticky, tail) {
    const start = this.locate(text, pos, sticky, tail);
    if (start < 0 || !this.exactTree) return start;
    const slots = this.exactMatch(text, start);
    if (!slots) return -1;
    this.lastEnd = slots[1];
    return start;
  }
  /** The bounds of the leftmost match and of its groups, or null. */
  exec(text, pos, sticky, tail) {
    if (this.anchoredBothEnds && !pos && typeof text === 'string' && text.length <= 256)
      return this.captures().run(text, 0, text.length);
    if (sticky || this.anchored || this.exactTree || !this.groupCount) {
      const start = this.locate(text, pos, sticky, tail);
      if (start < 0) return null;
      if (this.exactTree) return this.exactMatch(text, start);
      return this.groupCount ? this.capture(text, start, this.lastEnd) : [start, this.lastEnd];
    }
    const near = this.locateNear(text, pos, tail);
    if (near >= 0) return this.capture(text, near, this.lastEnd);
    const statesBefore = this.statesBuilt(),
      end = this.matchEnd(text, pos, false, tail);
    if (end < 0) return null;
    // If the forward search kept building states, a backward search would do so too. It is faster
    // to let the backtracker, which has to run anyway, try every start: it visits at most the
    // pairs of an instruction and a position that went into those states.
    if (end - pos < MIN_CHARS_PER_STATE * (this.statesBuilt() - statesBefore)) {
      const slots = this.capture(text, pos, end, false, end);
      if (slots !== undefined) return slots;
    }
    const start = this.locateStart(text, pos, end, tail);
    return start < 0 ? null : this.capture(text, start, end);
  }
  get thrashes() {
    return this.cachedSearchDFA !== null && this.cachedSearchDFA.thrashes;
  }
  statesBuilt() {
    return this.cachedSearchDFA ? this.cachedSearchDFA.statesBuilt() : 0;
  }

  /** Captures.run(), also for a Buffer. */
  capture(text, start, end, preferFirst = false, lastStart = start) {
    const captures = this.captures();
    if (typeof text === 'string') return captures.run(text, start, end, preferFirst, lastStart);
    if (end - start > MAX_CARRIER)
      return lastStart === start ? captures.pike(text, start, end) : undefined;
    // The part of the Buffer in question as a Latin-1 string, with the bytes next to it, which
    // assertions may ask for.
    const from = start ? start - 1 : 0,
      part = text.latin1Slice(from, Math.min(end + 1, text.length)),
      slots = captures.run(part, start - from, end - from, preferFirst, lastStart - from);
    if (slots) for (let i = 0; i < slots.length; i++) if (slots[i] >= 0) slots[i] += from;
    return slots;
  }
  /**
   * The captures of the match at start that has priority. Collapsing nullable counted repeats
   * preserves the leftmost start, but not the priority of possible ends. Let the original program
   * choose the end.
   */
  exactMatch(text, start) {
    const captures = this.captures(),
      length = text.length;
    // Keeping track of the visited pairs up to the end of a long text for each of many short
    // matches would take quadratic time. If the search did not get as far as to a nearer limit,
    // the limit made no difference.
    for (let size = 256; ; size *= 8) {
      const end = start + size < length ? characterEnd(this.alphabet, text, start + size) : length,
        slots = this.capture(text, start, end, true);
      if (end === length || !captures.limitReached) return slots;
    }
  }
}

const NO_RESULTS = [],
  SOME_RESULT = [-1];
/** What a transition with matches leads to: patterns, sorted, and the next state. */
const hitEntry = (hits, target) => ({
  hits: hits.length > 1 ? sortNumbers([...new Set(hits)]) : hits,
  target,
  run: 0,
});

const DEFAULT_MAX_MEM = 8 << 20,
  NOT_ITERABLE = 'Expected an iterable of patterns as the 1st argument.',
  ANCHORS = ['unanchored', 'start', 'both'];

const FLAG_IGNORE_CASE = 4,
  FLAG_MULTILINE = 8,
  FLAG_DOT_ALL = 16,
  FLAG_UNICODE = 32,
  SET_FLAGS = 60;

/** Sorts in place. Most lists are short, and then this is faster than sort(). */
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
  for (let i = 0; i < s.length; i++) if (s.charCodeAt(i) >= 128) return false;
  return true;
};

// Set patterns that requiredLiteral() looks at.
const MAX_SIMPLE_LENGTH = 256,
  MAX_SIMPLE_DEPTH = 4;
const isPrintable = (c) => c >= 32 && c < 127,
  isOptional = (c) => c === 42 || c === 63, // * ?
  isQuantifier = (c) => isOptional(c) || c === 43; // +

/**
 * A text that every match of the pattern contains, the longest of several, in lower case if the
 * case is ignored. A quick scan without a parser: null if there is none, or if the pattern has
 * anything but plain characters, the simplest escapes, classes, groups and quantifiers. A pattern
 * with a result is therefore valid.
 */
function requiredLiteral(source, ignoreCase, isSyntaxChar) {
  const length = source.length;
  if (length > MAX_SIMPLE_LENGTH) return null;
  let depth = 0,
    canRepeat = false, // whether a quantifier may follow
    best = '',
    run = ''; // the text just before i, outside groups, that must be there
  const endRun = () => {
    if (run.length > best.length) best = run;
    run = '';
  };
  // Past the end, charCodeAt() gives NaN, which no case and no comparison accepts.
  for (let i = 0; i < length;) {
    const c = source.charCodeAt(i++);
    switch (c) {
      case 92: // \
        switch (source.charCodeAt(i++)) {
          case 46: // \. \- \_
          case 45:
          case 95:
            if (isOptional(source.charCodeAt(i))) endRun();
            else if (!depth) run += source[i - 1];
            canRepeat = true;
            break;
          case 100: // \d \w \s
          case 119:
          case 115:
            endRun();
            canRepeat = true;
            break;
          case 98: // \b \B
          case 66:
            canRepeat = false;
            break;
          default:
            return null;
        }
        break;
      case 91: {
        // [ and only a list of plain characters.
        const start = i;
        for (; ; i++) {
          const d = source.charCodeAt(i);
          if (d === 93) break; // ]
          // node-re2 translates named group openings even inside a class.
          if (d === 40 && source.startsWith('(?<', i)) return null;
          if (!isPrintable(d) || d === 92 || d === 91 || d === 45) return null; // \ [ -
        }
        if (i === start || source.charCodeAt(start) === 94) return null; // ^
        i++;
        endRun();
        canRepeat = true;
        break;
      }
      case 40: // (
        if (source.charCodeAt(i) === 63 || ++depth > MAX_SIMPLE_DEPTH) return null; // ?
        endRun();
        canRepeat = false;
        break;
      case 41: // )
        if (--depth < 0) return null;
        endRun();
        canRepeat = true;
        break;
      case 124: // |
        if (!depth) return null;
        endRun();
        canRepeat = false;
        break;
      case 42: // * + ?
      case 43:
      case 63: {
        if (!canRepeat || isQuantifier(source.charCodeAt(i))) return null;
        // After x+ comes at least one x.
        const last = c === 43 ? run.slice(-1) : '';
        endRun();
        run = last;
        canRepeat = false;
        break;
      }
      case 123: // { }
      case 125:
        return null;
      case 94: // ^ $
      case 36:
        canRepeat = false;
        break;
      case 46: // .
        endRun();
        canRepeat = true;
        break;
      default: {
        if (!isPrintable(c)) return null;
        const start = i - 1;
        let d = source.charCodeAt(i);
        while (isPrintable(d) && !isSyntaxChar[d]) d = source.charCodeAt(++i);
        if (!depth) {
          // A quantifier applies only to the last character of the span.
          const optional = isOptional(d);
          run += source.slice(start, optional ? i - 1 : i);
          if (optional) endRun();
        }
        canRepeat = true;
      }
    }
  }
  if (depth) return null;
  endRun();
  if (!best) return null;
  return ignoreCase ? best.toLowerCase() : best;
}

/**
 * The DFA of an RE2.Set. It runs on after a match until all patterns are found or the text ends, so
 * it follows every thread, in no order. A state is as in StateStore, with two differences: matches
 * are reported by the transition that leads to them, and if a match may start anywhere, the
 * instructions at which every new match starts are left out, as they are part of every state.
 */
class SetDFA {
  constructor(prog, patternCount, unanchored, memoryLimit) {
    prog.alphabet.build();
    this.prog = prog;
    this.alphabet = prog.alphabet;
    this.stride = prog.alphabet.classCount + 1;
    this.scratch = scratchFor(prog.size);
    this.states = new StateStore(prog.size, this.scratch, false);
    this.unanchored = unanchored;
    this.memoryLimit = Math.max(memoryLimit, this.stride * 32);
    this.startInfos = [];
    this.startSteps = new Map();
    this.runCount = 0;
    // For each pattern the last run it was found in.
    this.foundIn = new Float64Array(patternCount);
    this.results = NO_RESULTS;
    this.resultsCopied = false;
    this.updating = true;
    this.reset();
  }
  reset() {
    this.updating = true;
    // A transition is as in DFA, but the number after a match is an index into hitEntries.
    this.table = new Int32Array(Math.max(this.stride * 8, 256));
    this.states.clear();
    this.hitEntries = [];
    this.hitCount = 0;
    this.begin = null;
    this.updating = false;
  }

  /** The closure of the roots without matches, which are added to hits. */
  closeOver(roots, before, after, hits) {
    const { op, arg } = this.prog,
      out = this.scratch.out,
      count = closure(this.prog, this.scratch, roots, roots.length, before, after, 0),
      ids = [];
    for (let i = 0; i < count; i++)
      if (op[out[i]] === INST_MATCH) hits.push(arg[out[i]]);
      else ids.push(out[i]);
    return ids;
  }

  /** Where a match starts if the character before has this context. */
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
  /** The roots after a match started with a character of this class, and what it matched before. */
  startStep(context, cls) {
    const key = context * this.stride + cls;
    let step = this.startSteps.get(key);
    if (!step) {
      const hits = [],
        roots = [],
        count = this.advance(this.startInfo(context).ids, context, cls, hits);
      for (let i = 0; i < count; i++) roots.push(this.scratch.roots[i]);
      this.startSteps.set(key, (step = { roots, hits }));
    }
    return step;
  }

  /**
   * Writes the roots after a character of this class to scratch.roots and returns how many there
   * are. An assertion that waited for the character may lead to hits.
   */
  advance(ids, before, cls, hits) {
    const { op, next, arg } = this.prog,
      { classCount: K, membership, classContext } = this.alphabet,
      roots = this.scratch.roots;
    let length = ids.length,
      count = 0;
    for (let i = 0; i < length; i++)
      if (op[ids[i]] === INST_ASSERT) {
        const after = cls === K ? AT_END : classContext[cls];
        length = closure(this.prog, this.scratch, ids, length, before, after, 0);
        ids = this.scratch.out;
        break;
      }
    for (let i = 0; i < length; i++) {
      const id = ids[i];
      if (op[id] === INST_MATCH) hits.push(arg[id]);
      else if (cls !== K && membership[arg[id] * K + cls] === 1) roots[count++] = next[id];
    }
    return count;
  }

  /** The state with the first `count` instructions of scratch.out. */
  stateFor(count, context) {
    if (!count && !this.unanchored) return 0;
    const op = this.prog.op,
      ids = this.scratch.out;
    let contextMatters = this.unanchored && this.startInfo(context).contextMatters;
    for (let i = 0; i < count && !contextMatters; i++) contextMatters = op[ids[i]] === INST_ASSERT;
    this.updating = true;
    const state = this.states.intern(contextMatters ? context : 0, ids, count) * this.stride;
    if (state + this.stride > this.table.length) this.table = grow(this.table);
    this.updating = false;
    return state;
  }

  computeTransition(state, cls) {
    const { op, arg } = this.prog,
      { ids, starts, contexts } = this.states,
      { roots, out } = this.scratch,
      index = state / this.stride,
      context = contexts[index],
      hits = [],
      firstStep = this.unanchored ? this.startStep(context, cls) : null,
      list = ids.subarray(starts[index], starts[index + 1]);
    let count = this.advance(list, context, cls, hits);
    if (firstStep !== null) {
      for (const root of firstStep.roots) roots[count++] = root;
      for (const hit of firstStep.hits) hits.push(hit);
    }
    const cells = (this.states.count + 1) * this.stride + this.hitCount,
      full = cells * 4 + this.states.idBytes() > this.memoryLimit;
    if (full) this.reset();

    let target = 0;
    if (cls !== this.alphabet.classCount) {
      const after = this.alphabet.classContext[cls],
        start = this.unanchored ? this.startInfo(after) : null,
        found = closure(this.prog, this.scratch, roots, count, after, AFTER_UNKNOWN, 0);
      let kept = 0;
      for (let i = 0; i < found; i++) {
        const id = out[i];
        if (op[id] === INST_MATCH) hits.push(arg[id]);
        else if (start === null || !start.contains[id]) out[kept++] = id;
      }
      if (start !== null) for (const hit of start.hits) hits.push(hit);
      target = this.stateFor(kept, after);
    }
    let value = target || DEAD;
    if (hits.length) {
      value = matchCode(this.hitEntries.length);
      const entry = hitEntry(hits, target);
      this.hitEntries.push(entry);
      this.hitCount += entry.hits.length;
    }
    if (!full) this.table[state + cls] = value;
    return value;
  }

  /** What a search begins with: the state, and the patterns that match before the first character. */
  firstEntry() {
    const hits = [],
      first = this.closeOver([this.prog.start], CONTEXT_EDGE, AFTER_UNKNOWN, hits);
    let count = 0;
    if (!this.unanchored) for (const id of first) this.scratch.out[count++] = id;
    return hitEntry(hits, this.stateFor(count, CONTEXT_EDGE));
  }

  /** Whether a pattern matches, or if `all`, the ids (ids[i] for pattern i) of those that do. */
  match(text, all, ids) {
    if (this.updating) this.reset();
    this.runCount++;
    this.results = NO_RESULTS;
    this.resultsCopied = false;
    const begin = (this.begin ??= this.firstEntry());
    let state = begin.target;
    if (begin.hits.length) {
      if (!all) return true;
      if (this.collect(begin)) state = 0;
    }
    if (state) state = this.scan(text, state, all);
    if (state) {
      const cls = this.alphabet.classCount,
        value = this.table[state + cls] || this.computeTransition(state, cls);
      if (isMatch(value)) {
        if (!all) return true;
        this.collect(this.hitEntries[matchCode(value)]);
      }
    }
    if (!all) return this.results !== NO_RESULTS;
    const found = this.resultsCopied ? sortNumbers(this.results) : this.results,
      out = new Array(found.length);
    for (let k = 0; k < found.length; k++) out[k] = ids[found[k]];
    return out;
  }

  /** The state at the end of the text, or 0 if the answer was complete before. */
  scan(text, state, all) {
    const length = text.length,
      isString = typeof text === 'string',
      alphabet = this.alphabet,
      latin1Class = alphabet.latin1Class;
    let table = this.table;
    for (let pos = 0, c = 0, cls = 0, value = 0; pos < length;) {
      if (isString) {
        for (;;) {
          c = text.charCodeAt(pos);
          if (c > 255) break;
          value = table[state + latin1Class[c]];
          if (value <= 0) break;
          state = value;
          if (++pos === length) return state;
        }
        cls = c < 256 ? latin1Class[c] : classAt(alphabet, text, pos, length, c);
      } else {
        for (;;) {
          cls = latin1Class[text[pos]];
          value = table[state + cls];
          if (value <= 0) break;
          state = value;
          if (++pos === length) return state;
        }
      }
      pos++;
      if (cls >= PAIR_BIT) {
        cls &= CLASS_MASK;
        pos++;
      }
      value = table[state + cls];
      if (!value) {
        value = this.computeTransition(state, cls);
        table = this.table;
      }
      if (value > 0) {
        state = value;
        continue;
      }
      if (value === DEAD) return 0;
      if (!all) {
        this.results = SOME_RESULT;
        return 0;
      }
      const entry = this.hitEntries[matchCode(value)];
      if (this.collect(entry)) return 0;
      state = entry.target;
      if (!state) return 0;
    }
    return state;
  }

  /** Adds the hits of the entry to the results. Returns whether all patterns are found. */
  collect(entry) {
    const { foundIn, runCount: run } = this,
      hits = entry.hits;
    // A cached transition can fire on every byte. Merge its list only once per search.
    if (entry.run === run) return false;
    entry.run = run;
    if (this.results === NO_RESULTS) {
      this.results = hits;
      return hits.length === foundIn.length;
    }
    if (!this.resultsCopied) {
      this.resultsCopied = true;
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

/** One tree for all patterns, each with its number at the end. Sorted, so that they share prefixes. */
function joinPatterns(sources, trees) {
  const branches = patternOrder(sources).map((i) => {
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

/** Whether two trees match the same because they are equal. Greed makes no difference in a set. */
const sameTree = (a, b) =>
  a === b ||
  (a.op === b.op &&
    a.codePoint === b.codePoint &&
    a.min === b.min &&
    a.max === b.max &&
    // rangesOf() also adds ranges to a literal, once it has been compiled.
    (a.op !== OP_CLASS || sameRanges(a.ranges, b.ranges)) &&
    (a.subs === b.subs ||
      (a.subs.length === b.subs.length && a.subs.every((sub, i) => sameTree(sub, b.subs[i])))));

const MAX_SHARED_PREFIXES = 100;

/**
 * A tree of joinPatterns() in which neighbours share all that they begin with. alternate() leaves
 * loops alone, as they matter for which match comes first, but a set follows every thread anyway.
 * With the same loop in front of each pattern, a state would hold all of these loops, and texts
 * would keep leading to new states. Characters converted to bytes share their first bytes as well.
 */
function sharePrefixes(node, depth = 0) {
  const items = itemsOf(node),
    last = items[items.length - 1];
  // Only the match node of a single pattern or an alternation of patterns can be last.
  if (last.op !== OP_ALTERNATE || depth === MAX_SHARED_PREFIXES) return node;
  const branches = last.subs.map(itemsOf),
    joined = [];
  for (let i = 0; i < branches.length;) {
    const first = branches[i];
    let end = i + 1,
      shared = first.length;
    for (; end < branches.length; end++) {
      let count = 0;
      while (count < shared && sameTree(first[count], branches[end][count])) count++;
      if (!count) break;
      shared = count;
    }
    let branch = first;
    if (end > i + 1) {
      const rests = branches.slice(i, end).map((x) => tree(OP_CONCAT, 0, x.slice(shared)));
      branch = [...first.slice(0, shared), tree(OP_ALTERNATE, 0, rests)];
    }
    joined.push(sharePrefixes(tree(OP_CONCAT, 0, branch), depth + 1));
    i = end;
  }
  const rest = joined.length === 1 ? joined[0] : tree(OP_ALTERNATE, 0, joined);
  return tree(OP_CONCAT, 0, [...items.slice(0, -1), rest]);
}

/** What a tree is a concatenation of. */
function itemsOf(node) {
  if (node.op !== OP_CONCAT) return [node];
  return node.subs.some((sub) => sub.op === OP_CONCAT) ? node.subs.flatMap(itemsOf) : node.subs;
}

/**
 * A native RegExp for texts that one of many patterns may match, given a literal of each pattern:
 * three sets of characters in a row, with three neighbouring characters of every literal. null if
 * that would let too much through, or if a pattern has no literal.
 */
function buildPrefilter(literals, ignoreCase) {
  if (literals.length < 6 || literals.some((literal) => !literal || literal.length < 3))
    return null;
  // Characters that are not letters are the most telling ones: take the first one that has two
  // characters before it. If a literal has none, take the beginning of all of them.
  return (
    prefilterAt(literals, ignoreCase, (literal) => {
      for (let i = 2; i < literal.length; i++)
        if (!isAsciiLetter(literal.charCodeAt(i))) return i - 2;
      return -1;
    }) ?? prefilterAt(literals, ignoreCase, () => 0)
  );
}

function countOf(set) {
  let count = 0;
  for (let c = 0; c < set.length; c++) count += set[c];
  return count;
}

/** The prefilter with the characters of each literal from startOf(literal) on. */
function prefilterAt(literals, ignoreCase, startOf) {
  const sets = [new Uint8Array(128), new Uint8Array(128), new Uint8Array(128)];
  for (const literal of literals) {
    const start = startOf(literal);
    if (start < 0) return null;
    for (let k = 0; k < 3; k++) sets[k][literal.charCodeAt(start + k)] = 1;
  }
  const [size0, size1, size2] = sets.map(countOf),
    disjoint = (a, b) => a.every((bit, c) => !(bit && b[c])),
    selective =
      (size2 <= 12 && disjoint(sets[1], sets[2])) ||
      (size0 <= 12 && disjoint(sets[0], sets[1])) ||
      size0 + size1 + size2 <= 32;
  if (!selective) return null;
  const [first, second, third] = sets.map((set) => classSource(set, ignoreCase));
  return new RegExp((first === second ? first + '{2}' : first + second) + third);
}

/** The RegExp source of a set of ASCII characters. Changes the set. */
function classSource(set, ignoreCase) {
  // With most lower case letters and nothing else, a plain range is faster and lets little more in.
  const lower = countOf(set.subarray(LOWER_A, LOWER_Z + 1));
  if (lower >= 18 && lower === countOf(set)) set.fill(1, LOWER_A, LOWER_Z + 1);

  let source = '';
  if (ignoreCase) {
    for (let c = LOWER_A; c <= LOWER_Z; c++) set[c] = set[c - 32] |= set[c];
    // The two characters outside ASCII that fold to a letter.
    if (set[115]) source += '\u017f';
    if (set[107]) source += '\u212a';
  }
  const escaped = (c) => {
    const char = fromCharCode(c);
    return '\\]-^'.includes(char) ? '\\' + char : char;
  };
  for (let lo = 0; lo < 128; lo++) {
    if (!set[lo]) continue;
    let hi = lo;
    while (hi + 1 < 128 && set[hi + 1]) hi++;
    source += escaped(lo);
    if (hi > lo) source += (hi > lo + 1 ? '-' : '') + escaped(hi);
    lo = hi;
  }
  return `[${source}]`;
}

/**
 * Installs a search that asks the prefilter first. After 32 calls it is replaced by one that no
 * longer counts, without the prefilter if that let most texts pass.
 */
function installPrefilter(matcher, run, none, install) {
  const prefilter = buildPrefilter(matcher.literals, matcher.ignoreCase);
  if (!prefilter) return install(run);
  // Don't scan a long text for a literal when the DFA can only read a short prefix. On short
  // texts the prefilter can still be cheaper, especially if many leading characters match.
  const installSearch = matcher.shortAnchored
    ? (search) => install((text) => (text.length > 1024 ? run(text) : search(text)))
    : install;
  let calls = 0,
    passed = 0;
  return installSearch((text) => {
    const ok = prefilter.test(text);
    if (++calls === 32) {
      if (passed > 24) install(run);
      else installSearch((x) => (prefilter.test(x) ? run(x) : none()));
    }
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
  const { Matcher, flagBits, hugeAlphabet, maxLength, trim } = fast;
  const isMissing = (v) => v === undefined || v === null,
    orTypeError = (message, get) => {
      try {
        return get();
      } catch {
        throw new TypeError(message);
      }
    };
  const toPatternList = (iterable) =>
    orTypeError(NOT_ITERABLE, () => {
      if (!Array.isArray(iterable)) return [...iterable];
      const iterator = iterable[Symbol.iterator];
      if (iterator !== Array.prototype[Symbol.iterator])
        return [...{ [Symbol.iterator]: () => Reflect.apply(iterator, iterable, []) }];
      // Getters may change the array. Read its original entries once, before inferring flags.
      const patterns = new Array(iterable.length);
      for (let i = 0; i < patterns.length; i++) patterns[i] = iterable[i];
      return patterns;
    });
  /**
   * Searches for the patterns of a set, in strings or, with trees converted to bytes, in Buffers.
   * Entry i of the lists stands for pattern ids[i]. Patterns that always or never match have none.
   */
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
        this.literals.push(patterns.literals[i]);
      }
      this.dfa = this.matchers = null;
      this.shortAnchored = false;
      this.coldCalls = 0;
    }
    getDFA() {
      if (!this.dfa) {
        const trees = this.ids.map((id) => trim(this.patterns.tree(id), this.unanchored, 1)),
          joined = sharePrefixes(this.convert(joinPatterns(this.inputs, trees))),
          prog = new Prog(simplify(coalesce(joined)), new Alphabet(), PROG_SET);
        // No later start is possible if every pattern begins with a text anchor (not multiline ^).
        const unanchored = this.unanchored && !trees.every(anchoredAtStart);
        this.dfa = new SetDFA(prog, trees.length, unanchored, this.memoryLimit);
        this.shortAnchored = !unanchored && maxLength(joined) <= MAX_SIMPLE_LENGTH;
        this.matchers = null;
      }
      return this.dfa;
    }
    /** Whether a pattern matches or, if `all`, the ids of all that do, in ascending order. */
    match(text, all) {
      const { alwaysMatch, ids } = this;
      if (!all && alwaysMatch.length) return true;
      if (!ids.length) return all ? alwaysMatch.slice() : false;
      // The first calls look for the literal of each pattern, which is cheaper than building the
      // DFA for a set that is only used once. The DFA reads Buffers directly, so an early hit never
      // requires a copy of the entire subject.
      const eachInTurn =
          typeof text === 'string' &&
          !this.dfa &&
          this.patterns.lazy &&
          text.length * ids.length <= 1 << 20 &&
          ++this.coldCalls <= 2,
        found = eachInTurn ? this.matchEach(text, all) : this.getDFA().match(text, all, ids);
      return all && alwaysMatch.length ? sortNumbers(found.concat(alwaysMatch)) : found;
    }

    /** match() for patterns with a literal: only searches for those whose literal is there. */
    matchEach(text, all) {
      // Characters outside ASCII that match s or k may still be there after toLowerCase().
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
        const matcher = (matchers[i] ??= new Matcher(this.convert(this.patterns.tree(ids[i])), 0)),
          hit = this.unanchored ? matcher.test(text, 0) : matcher.testAt(text, 0);
        if (hit) {
          if (!all) return true;
          found.push(ids[i]);
        }
      }
      return all ? found : false;
    }
  }

  /**
   * The patterns of a set and their two matchers. If all of them have a literal, see
   * requiredLiteral(), they are only parsed when needed.
   */
  class PatternSet {
    constructor(inputs, options, anchor, maxMem, literals = null, totalLength = 0) {
      const flags = flagBits(options) | NEVER_CAPTURE,
        count = inputs.length;
      this.inputs = inputs;
      this.flags = flags;
      this.anchor = anchor;
      this.ignoreCase = !!options.ignoreCase;
      this.unanchored = anchor === 'unanchored';
      this.memoryLimit = Math.min(Math.max(maxMem, 1 << 19), 1 << 25);
      this.trees = new Array(count).fill(null);
      this.literals = literals ?? new Array(count).fill(null);

      // The memory that setTooLarge() would find at most, from the length of simple patterns.
      const instBound = 8 + totalLength * 2 + count * 4;
      this.lazy = literals !== null && 42116 + 108 * instBound <= maxMem;
      this.skipAlphabetCheck = this.lazy && totalLength < 30000;
      if (!this.lazy) {
        const trees = inputs.map((input) => parse(input, flags).re);
        if (setTooLarge(inputs, trees, anchor, maxMem, Alphabet))
          throw new Error('RE2.Set could not be compiled.');
        this.trees = trees.map((ast) => this.withEnd(ast));
      }
      this.cachedBytes = null;
    }
    withEnd(ast) {
      return this.anchor === 'both' ? tree(OP_CONCAT, 0, [ast, leaf(OP_END_TEXT, 0)]) : ast;
    }
    tree(i) {
      return (this.trees[i] ??= this.withEnd(parse(this.inputs[i], this.flags).re));
    }

    get textMatcher() {
      // Some patterns only the bytes of a text can answer: \C, and \B between two of them.
      let needsBytes = this.trees.some(
        (tree) =>
          tree &&
          (containsOp(tree, OP_ANY_BYTE) ||
            (containsOp(tree, OP_NO_WORD_BOUNDARY) && canBeEmpty(tree))),
      );
      if (!needsBytes && !this.skipAlphabetCheck) {
        for (let i = 0; i < this.trees.length; i++) this.tree(i);
        needsBytes = hugeAlphabet(tree(OP_ALTERNATE, 0, this.trees));
      }
      return needsBytes
        ? { match: (text, all) => this.bytesMatcher.match(textCarrier(text), all) }
        : new SetMatcher(this, (tree) => tree);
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
    constructor(...args) {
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
              // No "/" is escaped yet: requiredLiteral() gives null for that.
              const source = pattern.includes('/') ? pattern.replaceAll('/', '\\/') : pattern;
              sources[i] = source;
              inputs[i] = multiline ? '(?m)' + source : source;
              literals[i] = literal;
              totalLength += inputs[i].length;
              prepared++;
              continue;
            }
            allSimple = false;
            const prep = prepareStringPattern(pattern, multiline);
            sources[i] = prep.source;
            inputs[i] = prep.internal;
          } else if (isRE2(pattern)) {
            allSimple = false;
            const source = sourceOf(pattern);
            sources[i] = source;
            inputs[i] = translateJsPattern(source, multiline);
          } else if (isPatternInput(pattern)) {
            allSimple = false;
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
          // A syntax error in a pattern before this one comes first.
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
        allSimple ? literals : null,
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
          if (all)
            installPrefilter(
              matcher,
              (text) => dfa.match(text, 1, matcher.ids),
              () => [],
              (f) => (this.#fastMatch = f),
            );
          else
            installPrefilter(
              matcher,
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
      if (!isObject(this) || !(#patterns in this)) throw new TypeError('Illegal invocation');
      return `/${this.#source}/${this.#flags}`;
    }
  }
  for (const name of ['test', 'match', 'toString'])
    Object.defineProperty(SetObject.prototype, name, { enumerable: true });
  return SetObject;
}

module.exports = { Machine, defineSet };
