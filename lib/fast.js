'use strict';

// The native one, also after a program has set globalThis.RegExp to RE2.
const { constructor: RegExp } = /./;

const { isUtf8 } = require('node:buffer');
const {
  MAX_CODE_POINT,
  KELVIN_SIGN,
  LONG_S,
  WORD_RANGES,
  SPACE_RANGES,
  isWordChar,
  normalizeRanges,
  negateRanges,
  intersectRanges,
  subtractRanges,
  hasCodePoint,
  sameRanges,
  unionRanges,
  unionOfAll,
  rangesIntersect,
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
  FOLD_CASE,
  DOT_NL,
  ONE_LINE,
  NON_GREEDY,
  leaf,
  tree,
  repeatBounds,
  canBeEmpty,
  containsOp,
  anchoredAtStart,
  anchoredAtEnd,
  startsWithBeginLine,
  coalesce,
  parse,
  quickExec,
  progSize,
  progSizeBound,
  tooLarge,
  MAX_CARRIER,
  toBytePattern,
  textCarrier,
  binaryCarrier,
  bufferOver,
  bytesOf,
  copyOf,
  utf8Width,
  utf16Width,
  utf16Length,
  byteIndex,
} = require('./parse.js');
const { rememberText } = require('./memo.js');

// engine.js is loaded on first need. An interrupted load can leave a half-built module in the
// cache, one whose exports lack Machine: drop that one and load again.
let engineModule;
function loadEngine() {
  if (engineModule) return engineModule;
  let loaded = require('./engine.js');
  if (!('Machine' in loaded)) {
    delete require.cache[require.resolve('./engine.js')];
    loaded = require('./engine.js');
  }
  return (engineModule = loaded);
}

// In the sets of first() and last(), one more than any character: the end of the text (or its start).
const END = MAX_CODE_POINT + 1,
  ANY_CHAR = [0, END],
  NOT_WORD = negateRanges(WORD_RANGES, END),
  NEWLINE_OR_END = [10, 10, END, END],
  SURROGATES = [0xd800, 0xdfff];

const fromCharCode = String.fromCharCode,
  charCodeAt = (s, i) => s.charCodeAt(i),
  isLowerCaseLetter = (code) => code >= 97 && code <= 122;

// Positions count UTF-16 units, and no match may start or end inside a surrogate pair.
const splitsPair = (text, pos) =>
  pos > 0 &&
  (charCodeAt(text, pos) & 0xfc00) === 0xdc00 &&
  (charCodeAt(text, pos - 1) & 0xfc00) === 0xd800;

/** pos, or the start of the surrogate pair that it is in the middle of. */
const pairStart = (text, pos) => (splitsPair(text, pos) ? pos - 1 : pos);

/** The code point that ends at pos; a lone surrogate counts as U+FFFD. */
const codePointBefore = (text, pos) => {
  const code = text.charCodeAt(pos - 1);
  if ((code & 0xf800) !== 0xd800) return code;
  return splitsPair(text, pos - 1) ? text.codePointAt(pos - 2) : 0xfffd;
};

/** Units of the code point at pos: the step past an empty match. */
const codePointUnits = (text, pos) => (text.codePointAt(pos) > 0xffff ? 2 : 1);

const uncapture = (node) => {
  while (node.op === OP_CAPTURE) node = node.subs[0];
  return node;
};

const isSubclass = (inner, outer) => !rangesIntersect(inner, negateRanges(outer)),
  isOneChar = (node) => node.op === OP_LITERAL || node.op === OP_CLASS,
  classOfNode = (node) => (node.op === OP_LITERAL ? [node.codePoint, node.codePoint] : node.ranges);

// Shapes of trees and classes that the fast paths look for. Each test is exact: what only
// resembles the shape must not take a shortcut written for it.

const isNonGreedy = (node) => (node.flags & NON_GREEDY) !== 0,
  isGreedyLoop = (node) => (node.op === OP_STAR || node.op === OP_PLUS) && !isNonGreedy(node);

/** The class C of a loop C+ (with OP_PLUS) or C* (with OP_STAR), or null. */
const classOfLoop = (node, op) =>
  node.op === op && node.subs[0].op === OP_CLASS ? node.subs[0].ranges : null;

const isAllBut = (cls, code) =>
  cls.length === 4 &&
  !cls[0] &&
  cls[1] === code - 1 &&
  cls[2] === code + 1 &&
  cls[3] === MAX_CODE_POINT;

const isNotNewlineClass = (node) => node.op === OP_CLASS && isAllBut(node.ranges, 10);

/** The lower-case letter of a class that is one ASCII letter in both cases, else -1. */
const bothCasesOf = (cls) =>
  cls.length === 4 &&
  cls[0] === cls[1] &&
  cls[2] === cls[3] &&
  cls[0] >= 65 &&
  cls[0] <= 90 &&
  cls[2] === cls[0] + 32
    ? cls[2]
    : -1;

/** The letter of a class that is k or s with everything that folds to it, else -1. */
function threeWayFoldOf(cls) {
  if (cls.length !== 6 || cls[0] !== cls[1] || cls[2] !== cls[3] || cls[4] !== cls[5]) return -1;
  if (cls[0] === 75 && cls[2] === 107 && cls[4] === KELVIN_SIGN) return 107;
  if (cls[0] === 83 && cls[2] === 115 && cls[4] === LONG_S) return 115;
  return -1;
}

// ---- generated code -----------------------------------------------------------------------------
//
// What goes into the source of a generated function: fixed text, numbers from the parsed pattern,
// and strings through JSON.stringify. Tables and helpers are passed as values, by name.

const codegenEnabled = () => process.env.FAST_RE2_CODEGEN !== '0';

/** The function, or null where the process does not allow generated code. */
function compileFunction(params, body, names = [], values = []) {
  if (!codegenEnabled()) return null;
  try {
    return new Function(...names, `return function(${params}){${body}};`)(...values);
  } catch {
    return null;
  }
}

function withoutSurrogates(cls) {
  if (!rangesIntersect(cls, SURROGATES)) return cls;
  return subtractRanges(cls, SURROGATES);
}

// ---- literals -----------------------------------------------------------------------------------
//
// Searches begin with the literal text that a match must contain, and with its rarest part.

// Roughly how often a character occurs in logs, URLs, markup and prose.
const CHAR_FREQUENCY = new Uint8Array(128).fill(10);
for (let c = 48; c <= 57; c++) CHAR_FREQUENCY[c] = 35;
for (const entry of ' 99,e90,t75,a70,o65,i62,n60,s58,r55,h50,l42,d38,c34,u32,m30,f28,p26,g25,w20,y19,b18,v14,k12,x8,j6,q5,z4,/30,-28,.26,:22,_20,"14,<18,=15,[12,]12,>9,@5'.split(
  ',',
)) {
  const code = charCodeAt(entry, 0),
    freq = +entry.slice(1);
  CHAR_FREQUENCY[code] = freq;
  if (code >= 97 && code <= 122) CHAR_FREQUENCY[code - 32] = Math.max(4, freq >> 1);
}
const charFrequency = (c) => (c < 128 ? CHAR_FREQUENCY[c] : 1);

/** Where the rarest character is. */
function rarestCharAt(text) {
  let at = 0,
    rarest = 255;
  for (let i = 0; i < text.length; i++) {
    const freq = charFrequency(charCodeAt(text, i));
    if (freq < rarest) {
      rarest = freq;
      at = i;
    }
  }
  return at;
}

const rarestFrequency = (text) => charFrequency(charCodeAt(text, rarestCharAt(text)));

/** Whether a is the better text to look for before anything else. */
function betterNeedle(a, b) {
  if (!b) return true;
  const longA = a.length >= 3,
    longB = b.length >= 3;
  if (longA !== longB) return longA;
  const rarityA = rarestFrequency(a),
    rarityB = rarestFrequency(b);
  return rarityA !== rarityB ? rarityA < rarityB : a.length > b.length;
}

/** Whether a is the better literal to match around; a single character has to be a rare one. */
function betterPivot(a, b) {
  if (!b) return true;
  const rarityA = rarestFrequency(a),
    rarityB = rarestFrequency(b);
  if (a.length === 1 && b.length > 1) return rarityA < rarityB && rarityA <= 10;
  if (b.length === 1 && a.length > 1) return !(rarityB < rarityA && rarityB <= 10);
  return rarityA !== rarityB ? rarityA < rarityB : a.length > b.length;
}

// A native search for one character costs as much as reading this many. Where vain ones cost more
// than they skip, by more than FREE_CALLS of them, the character is common in the text.
const CALL_COST = 128,
  FREE_CALLS = 16,
  FREE_COST = FREE_CALLS * CALL_COST,
  // A RegExp can compare all of a literal at each place, so only short ones are left to it.
  MAX_REGEXP_LITERAL = 32;

/**
 * A finder for a literal, given as its codes, by a RegExp; in any case if they are lower-case. The
 * RegExp is made of classes, as V8 looks for a mere text by its first character alone.
 */
function makeCodesFinder(codes, ignoreCase = false) {
  const escape = (code) => `\\u${code.toString(16).padStart(4, '0')}`,
    classes = codes.map((code) =>
      ignoreCase && isLowerCaseLetter(code)
        ? `[${escape(code - 32)}${escape(code)}]`
        : `[${escape(code)}]`,
    );
  return makeRegExpFinder(new RegExp(classes.join(''), 'g'), codes.length, codes.length);
}

// A finder looks for the rarest character of the literal and compares the rest where it occurs. Every
// KEY_CALLS vain calls tell how far apart most of these places are. Below MAX_KEY_GAP characters it is faster
// to look for some of the text that begins there: V8 then skips most of them. Below MIN_KEY_GAP, or
// where the text is common too, the next rarest character has its turn, and then a RegExp. What a
// finder learned is for MAX_LEARNED characters, as another text may be different.
const KEY_CALLS = 16,
  MAX_KEY_GAP = 512,
  MIN_KEY_GAP = 24,
  MIN_KEY_TEXT = 2,
  MAX_KEY_TEXT = 6, // V8 looks for the first character of a text up to this long
  MAX_LEARNED = 1 << 20,
  MIN_SAMPLED_TEXT = 2048,
  SAMPLES = 32;

/**
 * Whether many characters of a long text have the low byte of an ASCII character, as the Cyrillic
 * \u043e has that of ">". V8 looks for that byte alone, and would stop at each of them.
 */
function hasLookalikes(s, from, code) {
  if (s.length - from < MIN_SAMPLED_TEXT) return false;
  // An odd step does not keep in step with a text that repeats itself.
  const step = Math.floor((s.length - from) / SAMPLES) | 1;
  for (let i = from; i < s.length; i += step) {
    const c = charCodeAt(s, i);
    if (c > 255 && (c & 255) === code) return true;
  }
  return false;
}

/** What to look for, in turn: single characters, each before the text that begins with it. */
function keysOf(lit, isBytes) {
  const first = rarestCharAt(lit),
    frequency = (at) => charFrequency(charCodeAt(lit, at)),
    places = [first];
  let second = -1;
  for (let at = 0; at === 0 || at <= lit.length - MIN_KEY_TEXT; at++)
    if (lit[at] !== lit[first] && (second < 0 || frequency(at) < frequency(second))) second = at;
  if (second >= 0) places.push(second);
  return places.flatMap((at) => {
    const text = lit.slice(at, at + MAX_KEY_TEXT),
      key = { at, key: isBytes ? charCodeAt(lit, at) : lit[at], isText: false };
    if (text.length < MIN_KEY_TEXT) return [key];
    return [key, { at, key: isBytes ? Buffer.from(text, 'latin1') : text, isText: true }];
  });
}

/**
 * (text, from, isQuick) => where the literal is, or -1. With isQuick it gives up once the search
 * costs more than it can save, and returns a place where the literal may be.
 */
function makeFinder(lit, isBytes = false) {
  const len = lit.length,
    whole = isBytes ? Buffer.from(lit, 'latin1') : lit;
  if (len <= 1) {
    const code = lit ? charCodeAt(lit, 0) : 0,
      key = isBytes ? code : lit;
    return (s, p, isQuick = false) =>
      isQuick && !isBytes && hasLookalikes(s, p, code) ? p : s.indexOf(key, p);
  }
  const keys = keysOf(lit, isBytes);
  let keyIndex = 0,
    searches = 0,
    calls = 0,
    nearCalls = 0,
    denseCalls = 0,
    learned = 0,
    findByRegExp = null;
  const findCommon = (s, from) => {
      if (len > MAX_REGEXP_LITERAL) return s.indexOf(whole, from);
      findByRegExp ??= makeCodesFinder(Array.from({ length: len }, (_, i) => charCodeAt(lit, i)));
      return findByRegExp(s, from);
    },
    isAt = isBytes
      ? (buf, at) => {
          let i = 0;
          while (i < len && buf[at + i] === whole[i]) i++;
          return i === len;
        }
      : (s, at) => s.startsWith(lit, at),
    forget = (searched) => {
      learned += searched;
      if (learned > MAX_LEARNED) keyIndex = calls = nearCalls = denseCalls = learned = 0;
    },
    skipKey = () => {
      keyIndex += keys[keyIndex + 1]?.isText ? 2 : 1;
    };
  return (s, from, isQuick = false) => {
    let start = from;
    if (!isBytes && searches++ % KEY_CALLS === 0)
      while (keyIndex < keys.length && !keys[keyIndex].isText) {
        if (!hasLookalikes(s, from, charCodeAt(lit, keys[keyIndex].at))) break;
        skipKey();
      }
    while (keyIndex < keys.length && !(isQuick && keys[keyIndex].isText)) {
      const key = keys[keyIndex],
        hit = s.indexOf(key.key, start + key.at),
        at = hit < 0 ? -1 : hit - key.at;
      if (hit < 0 || isAt(s, at)) {
        if (keyIndex) forget((hit < 0 ? s.length : at) - from);
        return at;
      }
      const gap = at - start,
        hasText = !key.isText && keys[keyIndex + 1]?.isText;
      if (gap < MIN_KEY_GAP) denseCalls++;
      if (gap < (hasText ? MAX_KEY_GAP : CALL_COST)) nearCalls++;
      start = at + 1;
      if (++calls === KEY_CALLS) {
        if (hasText && denseCalls > KEY_CALLS / 2) skipKey();
        else if (nearCalls > KEY_CALLS / 2) keyIndex++;
        calls = nearCalls = denseCalls = 0;
      }
    }
    const at = isQuick ? start : findCommon(s, start);
    forget((at < 0 || isQuick ? s.length : at) - from);
    return at;
  };
}

/** makeFinder for bytes. */
const makeByteFinder = (lit) => makeFinder(lit, true);

const classTable = (cls, size = 256) => {
  const table = new Uint8Array(size);
  for (let i = 0; i < cls.length; i += 2)
    for (let c = cls[i], e = Math.min(cls[i + 1], size - 1); c <= e; c++) table[c] = 1;
  return table;
};

// Lone surrogates in a text count as U+FFFD, so that one cannot be searched for as it is.
const isPlainCp = (cp) => cp !== 0xfffd && (cp < 0xd800 || cp >= 0xe000);

/** The exact literal or null; in prefix mode, the literal text every match begins with. */
function literalOf(re, prefix = false) {
  let out = '';
  const append = (node) => {
    if (node.op === OP_CONCAT || node.op === OP_CAPTURE) return node.subs.every(append);
    if (node.op !== OP_LITERAL || !isPlainCp(node.codePoint)) return prefix && node.op === OP_EMPTY;
    out += String.fromCodePoint(node.codePoint);
    return true;
  };
  return append(re) || prefix ? out : null;
}

// A search goes back to what a match can begin with only where few characters can, going by
// CHAR_FREQUENCY, and the RegExp for it stays small.
const MAX_LEAD_SHARE = 0.12,
  MAX_LEAD_LENGTH = 8,
  // How many characters V8 may read at one place for all alternatives, and how many on average.
  MAX_LEAD_CHARS = 16,
  MAX_LEAD_READS = 1.7,
  MAX_LEAD_SOURCE = 128;
let asciiFrequency = 0;

/** Roughly how much of a text the ASCII characters of a class make up, from 0 to 1. */
function shareOfClass(cls) {
  asciiFrequency ||= CHAR_FREQUENCY.subarray(32).reduce((sum, freq) => sum + freq, 0);
  let sum = 0;
  for (let i = 0; i < cls.length; i += 2)
    for (let c = Math.max(cls[i], 32); c <= cls[i + 1] && c < 128; c++) sum += CHAR_FREQUENCY[c];
  return sum / asciiFrequency;
}

/**
 * What every match of a tree begins with: the source of a RegExp, its length or -1 if that differs,
 * its share of the places in a text, what V8 reads at a place, and whether more may follow it. Null if that is nothing. V8 can
 * go back in an alternation, so that ends a lead: several of them would take exponential time.
 */
function leadOf(node, maxChars = MAX_LEAD_CHARS) {
  node = uncapture(node);
  const most = Math.min(MAX_LEAD_LENGTH, maxChars);
  if (isOneChar(node)) {
    const cls = classOfNode(node);
    // Without the flag u a class could match half of a surrogate pair.
    if (!cls.length || cls.at(-1) > 0xffff || hasCodePoint(cls, 0xfffd)) return null;
    return {
      source: classSource(cls, false, false),
      length: 1,
      longest: 1,
      share: shareOfClass(cls),
      reads: 1,
      isAll: true,
    };
  }
  if (node.op === OP_PLUS || (node.op === OP_REPEAT && node.min >= 1)) {
    const lead = leadOf(node.subs[0], maxChars),
      min = repeatBounds(node)[0];
    if (!lead?.isAll) return lead;
    let rounds = 1,
      { share, reads } = lead;
    for (; rounds < min && share > 0 && (rounds + 1) * lead.length <= most; rounds++) {
      reads += share * lead.reads;
      share *= lead.share;
    }
    return {
      source: rounds > 1 ? `(?:${lead.source}){${rounds}}` : lead.source,
      length: rounds * lead.length,
      longest: rounds * lead.length,
      share,
      reads,
      isAll: rounds === node.max,
    };
  }
  if (node.op === OP_ALTERNATE) {
    const charsOfEach = Math.max(1, Math.floor(maxChars / node.subs.length)),
      leads = node.subs.map((sub) => leadOf(sub, charsOfEach));
    if (leads.includes(null)) return null;
    return {
      source: `(?:${leads.map((lead) => lead.source).join('|')})`,
      length: leads.every((lead) => lead.length === leads[0].length) ? leads[0].length : -1,
      longest: Math.max(...leads.map((lead) => lead.longest)),
      share: leads.reduce((sum, lead) => sum + lead.share, 0),
      // All of them look at the same first character.
      reads: leads.reduce((sum, lead) => sum + lead.reads - 1, 1),
      isAll: false,
    };
  }
  if (node.op !== OP_CONCAT) return null;
  const out = { source: '', length: 0, longest: 0, share: 1, reads: 0, isAll: true };
  for (const part of node.subs) {
    if (part.op === OP_WORD_BOUNDARY || part.op === OP_BEGIN_LINE) continue;
    const room = most - out.longest,
      lead = room > 0 && out.share ? leadOf(part, room) : null;
    if (lead) {
      out.source += lead.source;
      out.length = out.length < 0 || lead.length < 0 ? -1 : out.length + lead.length;
      out.longest += lead.longest;
      out.reads += out.share * lead.reads;
      out.share *= lead.share;
    }
    if (!lead?.isAll) {
      out.isAll = false;
      break;
    }
  }
  return out.source ? out : null;
}

// A Buffer is copied to strings of this many bytes, more each time, for a RegExp to search them.
const MIN_CHUNK = 256,
  MAX_CHUNK = 65536;

/**
 * (text, from) => where the RegExp, which has the flag g, matches next, or -1.
 * @param length of its matches, or -1 if that differs
 * @param longest the length of the longest match
 */
function makeRegExpFinder(rx, length, longest) {
  const find = (text, from) => {
    rx.lastIndex = from;
    if (length < 0) return rx.exec(text)?.index ?? -1;
    return rx.test(text) ? rx.lastIndex - length : -1;
  };
  return (text, from) => {
    if (typeof text === 'string') return find(text, from);
    for (let size = MIN_CHUNK; from < text.length; size = Math.min(size * 4, MAX_CHUNK)) {
      const end = Math.min(from + size + longest - 1, text.length),
        at = find(text.latin1Slice(from, end), 0);
      // An earlier match can be cut off where one that starts behind this part is not.
      if (at >= 0 && at < size) return from + at;
      from += size;
    }
    return -1;
  };
}

/** (text, from) => the next place where a match of the tree may start, or -1; null if that is slow. */
function makeStartFinder(re, prefix, isBytes) {
  const lead = leadOf(re);
  if (
    lead &&
    // The DFA skips single bytes faster, with a table.
    !(isBytes && lead.longest === 1) &&
    (lead.length < 0 || lead.length > prefix.length) &&
    lead.share <= MAX_LEAD_SHARE &&
    lead.reads <= MAX_LEAD_READS &&
    lead.source.length <= MAX_LEAD_SOURCE
  )
    return makeRegExpFinder(new RegExp(lead.source, 'g'), lead.length, lead.longest);
  return prefix ? makeTextFinder(prefix) : null;
}

/** makeFinder() and makeByteFinder() in one. */
function makeTextFinder(lit) {
  const find = makeFinder(lit);
  let findBytes = null;
  return (text, from) =>
    typeof text === 'string' ? find(text, from) : (findBytes ??= makeByteFinder(lit))(text, from);
}

/** The code of an ASCII character that matches in any case (its lower-case letter), else -1. */
function foldedAsciiChar(node, specialFolds) {
  if (node.op === OP_LITERAL)
    return node.codePoint < 128 && !isLowerCaseLetter(node.codePoint | 32) ? node.codePoint : -1;
  if (node.op !== OP_CLASS) return -1;
  const letter = bothCasesOf(node.ranges);
  return letter >= 0 || !specialFolds ? letter : threeWayFoldOf(node.ranges);
}

/** The lower-case codes of a tree that is ASCII text in any case, or null. */
function caseInsensitiveLiteral(re) {
  const codes = [];
  const append = (node) => {
    if (node.op === OP_CONCAT || node.op === OP_CAPTURE) return node.subs.every(append);
    const code = foldedAsciiChar(node, false);
    if (code >= 0) codes.push(code);
    return code >= 0;
  };
  return append(re) && codes.some(isLowerCaseLetter) ? codes : null;
}

// The scanner below looks at every occurrence of one letter. Once that does not pay off, a RegExp
// takes over, or for a long literal Knuth-Morris-Pratt.

/** Finds ASCII text in any case, given as its lower-case codes. */
function makeCaseInsensitiveScanner(codes) {
  const len = codes.length,
    anchorAt = rarestCharAt(codes.map((code) => fromCharCode(code)).join('')),
    anchor = codes[anchorAt],
    anchorIsLetter = isLowerCaseLetter(anchor),
    anchorLower = fromCharCode(anchor),
    anchorUpper = anchorIsLetter ? fromCharCode(anchor - 32) : '',
    anchorUpperCode = anchorIsLetter ? anchor - 32 : anchor;

  // For every beginning of the literal, the length of its longest proper prefix that is a suffix.
  let borders = null;
  const makeBorders = () => {
    const table = new Int32Array(len);
    for (let i = 1, k = 0; i < len; i++) {
      while (k > 0 && codes[k] !== codes[i]) k = table[k - 1];
      if (codes[k] === codes[i]) k++;
      table[i] = k;
    }
    return table;
  };
  const scanKmp = (text, from, isString) => {
    const textLen = text.length;
    if (textLen - from < len) return -1;
    borders ??= makeBorders();
    for (let i = from, j = 0; i < textLen; i++) {
      let code = isString ? text.charCodeAt(i) : text[i];
      if (code >= 65 && code <= 90) code |= 32;
      while (j > 0 && codes[j] !== code) j = borders[j - 1];
      if (codes[j] === code && ++j === len) return i - len + 1;
    }
    return -1;
  };

  let findByRegExp = null;
  const scanCommon = (text, from, isString) => {
    if (len > MAX_REGEXP_LITERAL) return scanKmp(text, from, isString);
    return (findByRegExp ??= makeCodesFinder(codes, true))(text, from);
  };

  // Two cursors, one for each case of the anchor, are merged. Each moves only forward.
  const scan = (text, from, isString) => {
    const textLen = text.length;
    if (textLen - from < len) return -1;
    let at = from + anchorAt,
      nextLower = text.indexOf(isString ? anchorLower : anchor, at),
      nextUpper = anchorIsLetter ? text.indexOf(isString ? anchorUpper : anchorUpperCode, at) : -1,
      cost = 0;
    while (nextLower >= 0 || nextUpper >= 0) {
      const isLower = nextLower >= 0 && (nextUpper < 0 || nextLower < nextUpper),
        hit = isLower ? nextLower : nextUpper,
        start = hit - anchorAt;
      if (start + len > textLen) return -1;
      let j = 0;
      for (; j < len; j++) {
        const code = isString ? text.charCodeAt(start + j) : text[start + j],
          want = codes[j];
        if (code !== want && (want < 97 || want > 122 || (code | 32) !== want)) break;
      }
      if (j === len) return start;
      cost += CALL_COST + j;
      if (cost - FREE_COST > start - from) return scanCommon(text, start + 1, isString);
      at = hit + 1;
      if (isLower) nextLower = text.indexOf(isString ? anchorLower : anchor, at);
      else nextUpper = text.indexOf(isString ? anchorUpper : anchorUpperCode, at);
    }
    return -1;
  };
  const scanShortBytes = len <= 16 ? compileFoldedByteScan(codes) : null;
  return {
    find: (s, p) => scan(s, p, true),
    findBytes: (b, p) =>
      b.length - p <= 512 && scanShortBytes ? scanShortBytes(b, p) : scan(b, p, false),
  };
}

/**
 * Boyer-Moore-Horspool for a short literal in a short buffer. It looks at the byte under the last
 * character: unless that is a match, the byte tells how far the literal can move on. The time is
 * the product of both lengths at worst, so both have to be small.
 */
function compileFoldedByteScan(codes) {
  const len = codes.length,
    lastAt = len - 1,
    last = codes[lastAt],
    shift = new Uint8Array(256).fill(len);
  for (let i = 0; i < lastAt; i++) {
    shift[codes[i]] = lastAt - i;
    if (isLowerCaseLetter(codes[i])) shift[codes[i] - 32] = lastAt - i;
  }
  const testOf = (expr, code) =>
      isLowerCaseLetter(code) ? `(${expr}|32)===${code}` : `${expr}===${code}`,
    checks = [];
  for (let k = lastAt - 1; k >= 0; k--) checks.push(testOf(`b[i-${lastAt - k}]`, codes[k]));
  // A few comparisons are faster than the table.
  const others = [...new Set(codes.slice(0, lastAt))].filter((code) => code !== last),
    usesTable = others.length > 4,
    shiftCode = usesTable
      ? 'else i+=sh[c];'
      : others.map((code) => `else if(${testOf('c', code)})i+=${shift[code]};`).join('') +
        `else i+=${len};`;
  return compileFunction(
    'b,p',
    `const n=b.length;for(let i=p+${lastAt};i<n;){const c=b[i];if(${testOf('c', last)}){if(${checks.join('&&') || '1'})return i-${lastAt};i+=${shift[last]};}${shiftCode}}return -1;`,
    usesTable ? ['sh'] : [],
    usesTable ? [shift] : [],
  );
}

// ---- facts about a tree -------------------------------------------------------------------------

/** The fewest characters of a match. */
function minLength(node) {
  switch (node.op) {
    case OP_LITERAL:
    case OP_CLASS:
    case OP_ANY_BYTE:
      return 1;
    case OP_CONCAT: {
      let sum = 0;
      for (const sub of node.subs) sum += minLength(sub);
      return sum;
    }
    case OP_ALTERNATE: {
      let least = Infinity;
      for (const sub of node.subs) least = Math.min(least, minLength(sub));
      return least;
    }
    case OP_PLUS:
    case OP_CAPTURE:
      return minLength(node.subs[0]);
    case OP_REPEAT:
      return node.min * minLength(node.subs[0]);
    default:
      return 0;
  }
}

/** The most characters of a match, or Infinity. Only the required rounds of safeLoops count. */
function maxLength(node, safeLoops = null) {
  if (safeLoops?.has(node)) {
    const [min] = repeatBounds(node);
    return min && min * maxLength(node.subs[0]);
  }
  switch (node.op) {
    case OP_LITERAL:
    case OP_CLASS:
    case OP_ANY_BYTE:
      return 1;
    case OP_CONCAT: {
      let sum = 0;
      for (const sub of node.subs) {
        sum += maxLength(sub, safeLoops);
        if (sum > 1e6) return Infinity;
      }
      return sum;
    }
    case OP_ALTERNATE: {
      let most = 0;
      for (const sub of node.subs) most = Math.max(most, maxLength(sub, safeLoops));
      return most;
    }
    case OP_CAPTURE:
      return maxLength(node.subs[0], safeLoops);
    case OP_STAR:
    case OP_PLUS:
    case OP_QUEST:
    case OP_REPEAT: {
      const once = maxLength(node.subs[0], safeLoops),
        max = repeatBounds(node)[1];
      return !once || !max ? 0 : max < 0 ? Infinity : max * once;
    }
    default:
      return 0;
  }
}

/** The runs of literal text in every match, each with the least offset it can have. */
function requiredLiterals(re) {
  const out = [];
  let run = '',
    runAt = 0,
    offset = 0;
  const flush = () => {
    if (run) out.push({ text: run, at: runAt });
    run = '';
  };
  const walk = (node) => {
    const { op, subs } = node;
    if (op === OP_LITERAL && isPlainCp(node.codePoint)) {
      if (!run) runAt = offset;
      run += String.fromCodePoint(node.codePoint);
      offset += node.codePoint > 0xffff ? 2 : 1;
    } else if (op === OP_LITERAL || op === OP_CLASS || op === OP_ANY_BYTE) {
      flush();
      offset++;
    } else if (op === OP_CONCAT) for (const sub of subs) walk(sub);
    else if (op === OP_CAPTURE) walk(subs[0]);
    else if (op === OP_PLUS || (op === OP_REPEAT && node.min > 0)) {
      // The text of the first round. More rounds only move what follows.
      flush();
      walk(subs[0]);
      flush();
      if (node.min > 1) offset += (node.min - 1) * minLength(subs[0]);
    } else if (op === OP_ALTERNATE) {
      flush();
      offset += minLength(node);
    } else if (op === OP_NO_MATCH || op === OP_STAR || op === OP_QUEST || op === OP_REPEAT) flush();
  };
  walk(re);
  flush();
  return out;
}

/** Whether every match ends with a word character: 1 yes, 0 none does, -1 unknown. */
function trailingWordKind(node) {
  switch (node.op) {
    case OP_LITERAL:
      return hasCodePoint(WORD_RANGES, node.codePoint) ? 1 : 0;
    case OP_CLASS:
      if (!rangesIntersect(node.ranges, WORD_RANGES)) return 0;
      return isSubclass(node.ranges, WORD_RANGES) ? 1 : -1;
    case OP_CAPTURE:
    case OP_PLUS:
      return trailingWordKind(node.subs[0]);
    case OP_REPEAT:
      return node.min > 0 ? trailingWordKind(node.subs[0]) : -1;
    case OP_CONCAT:
      return trailingWordKind(node.subs[node.subs.length - 1]);
    default:
      return -1;
  }
}

/**
 * The characters a match of re can begin with (END for none: the end of the text), or a superset
 * of them. follow is the same for what comes after re, and prevWord the trailingWordKind of what
 * comes before it. The budget bounds the work; beyond it the answer is ANY_CHAR.
 */
function first(re, follow, prevWord, budget) {
  if (--budget.n < 0) return ANY_CHAR;
  const { op, subs } = re;
  switch (op) {
    case OP_NO_MATCH:
      return [];
    case OP_EMPTY:
    case OP_BEGIN_LINE:
    case OP_BEGIN_TEXT:
      return follow;
    case OP_LITERAL:
      return [re.codePoint, re.codePoint];
    case OP_CLASS:
      return re.ranges;
    case OP_END_TEXT:
      return intersectRanges(follow, [END, END]);
    case OP_END_LINE:
      return intersectRanges(follow, NEWLINE_OR_END);
    case OP_WORD_BOUNDARY:
    case OP_NO_WORD_BOUNDARY: {
      if (prevWord < 0) return follow;
      const isWordNext = (prevWord === 0) === (op === OP_WORD_BOUNDARY);
      return intersectRanges(follow, isWordNext ? WORD_RANGES : NOT_WORD);
    }
    case OP_CAPTURE:
    case OP_PLUS:
      return first(subs[0], follow, prevWord, budget);
    case OP_STAR:
    case OP_QUEST:
      return unionRanges(first(subs[0], follow, prevWord, budget), follow);
    case OP_REPEAT: {
      if (!re.max) return follow;
      const firsts = first(subs[0], follow, prevWord, budget);
      return re.min > 0 ? firsts : unionRanges(firsts, follow);
    }
    case OP_CONCAT: {
      let next = follow;
      for (let i = subs.length - 1; i >= 0; i--)
        next = first(subs[i], next, i ? trailingWordKind(subs[i - 1]) : prevWord, budget);
      return next;
    }
    case OP_ALTERNATE:
      return unionOfAll(subs.map((sub) => first(sub, follow, prevWord, budget)));
    default:
      return ANY_CHAR;
  }
}

/** The mirror image of first(): what a match can end with. Assertions count as if they held. */
function last(re, before, budget) {
  if (--budget.n < 0) return ANY_CHAR;
  const { op, subs } = re;
  switch (op) {
    case OP_NO_MATCH:
      return [];
    case OP_EMPTY:
    case OP_BEGIN_LINE:
    case OP_END_LINE:
    case OP_BEGIN_TEXT:
    case OP_END_TEXT:
    case OP_WORD_BOUNDARY:
    case OP_NO_WORD_BOUNDARY:
      return before;
    case OP_LITERAL:
      return [re.codePoint, re.codePoint];
    case OP_CLASS:
      return re.ranges;
    case OP_CAPTURE:
    case OP_PLUS:
      return last(subs[0], before, budget);
    case OP_STAR:
    case OP_QUEST:
      return unionRanges(last(subs[0], before, budget), before);
    case OP_REPEAT: {
      if (!re.max) return before;
      const lasts = last(subs[0], before, budget);
      return re.min > 0 ? lasts : unionRanges(lasts, before);
    }
    case OP_CONCAT: {
      let previous = before;
      for (const sub of subs) previous = last(sub, previous, budget);
      return previous;
    }
    case OP_ALTERNATE:
      return unionOfAll(subs.map((sub) => last(sub, before, budget)));
    default:
      return ANY_CHAR;
  }
}

/**
 * A simpler tree that matches in the same texts, for test(): groups are dropped, and what may be
 * left out at the ends is left out, as in a*b+ to b. The tree itself when nothing changes.
 */
function trim(re, left = true, right = true) {
  switch (re.op) {
    case OP_STAR:
    case OP_QUEST:
      return leaf(OP_EMPTY, 0);
    case OP_PLUS:
    case OP_CAPTURE:
      return trim(re.subs[0], left, right);
    case OP_REPEAT:
      if (!re.min) return leaf(OP_EMPTY, 0);
      if (re.min === 1) return trim(re.subs[0], left, right);
      return re.min === re.max ? re : tree(OP_REPEAT, re.flags, [re.subs[0]], re.min, re.min);
    case OP_ALTERNATE: {
      const branches = re.subs.map((sub) => trim(sub, left, right));
      return branches.every((branch, i) => branch === re.subs[i])
        ? re
        : tree(OP_ALTERNATE, 0, branches);
    }
    case OP_CONCAT:
      return trimConcat(re, left, right);
    default:
      return re;
  }
}

function trimConcat(re, left, right) {
  let parts = re.subs;
  if (left) {
    let i = 0,
      trimmed;
    for (; i < parts.length; i++) {
      trimmed = trim(parts[i], true, right && i === parts.length - 1);
      if (trimmed.op !== OP_EMPTY) break;
    }
    if (i === parts.length) return leaf(OP_EMPTY, 0);
    if (i > 0 || trimmed !== parts[0]) parts = [trimmed, ...parts.slice(i + 1)];
  }
  if (right) {
    if (endsWithNeedlessOption(parts)) parts = [...parts.slice(0, -2), parts[parts.length - 1]];
    let i = parts.length - 1,
      trimmed;
    for (; i >= 0; i--) {
      trimmed = trim(parts[i], left && i === 0, true);
      if (trimmed.op !== OP_EMPTY) break;
    }
    if (i < 0) return leaf(OP_EMPTY, 0);
    if (i < parts.length - 1 || trimmed !== parts[i]) parts = [...parts.slice(0, i), trimmed];
  }
  if (parts === re.subs) return re;
  parts = parts.flatMap((sub) => (sub.op === OP_CONCAT ? sub.subs : [sub]));
  return parts.length === 1 ? parts[0] : tree(OP_CONCAT, 0, parts);
}

/**
 * Whether the parts end as in \w(?:-x)?\b, with a word character, an option that begins with
 * another character, and a word boundary. Where the option matches, there is a boundary before it.
 */
function endsWithNeedlessOption(parts) {
  const at = parts.length - 2;
  if (at < 1 || parts[at + 1].op !== OP_WORD_BOUNDARY || parts[at].op !== OP_QUEST) return false;
  const option = parts[at].subs[0];
  return (
    trailingWordKind(parts[at - 1]) === 1 &&
    !canBeEmpty(option) &&
    !rangesIntersect(first(option, [], -1, { n: 200 }), WORD_RANGES)
  );
}

/** Every character that a match can contain. */
function alphabetOf(re) {
  // A set, because a pattern may use the same large class, such as \p{L}, many times.
  const found = new Set();
  const walk = (node) => {
    if (isOneChar(node)) found.add(classOfNode(node));
    else if (node.subs) for (const sub of node.subs) walk(sub);
  };
  walk(re);
  const classes = [...found];
  return classes.length === 1 ? classes[0] : normalizeRanges(classes.flat());
}

/** Whether a tree matches at every position, assertions aside. */
function alwaysMatches(node) {
  switch (node.op) {
    case OP_EMPTY:
    case OP_STAR:
    case OP_QUEST:
      return true;
    case OP_REPEAT:
      return !node.min;
    case OP_CONCAT:
      return node.subs.every(alwaysMatches);
    case OP_ALTERNATE:
      return node.subs.some(alwaysMatches);
    case OP_CAPTURE:
      return alwaysMatches(node.subs[0]);
    default:
      return false;
  }
}

// ---- the source of a native RegExp --------------------------------------------------------------

const isPlainBmpClass = (cls) =>
  !cls.length ||
  (cls[cls.length - 1] <= 0xffff &&
    !hasCodePoint(cls, 0xfffd) &&
    !rangesIntersect(cls, SURROGATES));

// What a RegExp without the flag u makes of a class, one unit at a time.
const PLAIN = 'plain', // the same
  ALL_BUT_PLAIN = 'all but plain', // it takes one half of a surrogate pair for a character
  MIXED = 'mixed'; // something else
const classKind = (cls) => {
  if (isPlainBmpClass(cls)) return PLAIN;
  return isPlainBmpClass(negateRanges(cls)) ? ALL_BUT_PLAIN : MIXED;
};

/** Whether a class is ASCII, not counting the two characters that k and s fold to. */
const isAsciiFoldClass = (cls) => {
  for (let i = 0; i < cls.length; i += 2)
    if (
      cls[i + 1] >= 128 &&
      (cls[i] !== cls[i + 1] || (cls[i] !== LONG_S && cls[i] !== KELVIN_SIGN))
    )
      return false;
  return true;
};

function needsUnicodeFlag(node, isGreedilyRepeated = false) {
  if (node.op === OP_NO_WORD_BOUNDARY) return true;
  if (node.op === OP_LITERAL) return node.codePoint > 0xffff || !isPlainCp(node.codePoint);
  if (node.op === OP_CLASS) {
    const kind = classKind(node.ranges);
    // A greedy run takes both halves of a pair, so it does not matter that they are counted twice.
    return kind === MIXED || (kind === ALL_BUT_PLAIN && !isGreedilyRepeated);
  }
  if (isGreedyLoop(node)) return needsUnicodeFlag(node.subs[0], node.subs[0].op === OP_CLASS);
  return node.subs !== null && node.subs.some((sub) => needsUnicodeFlag(sub));
}

/** Whether the flag i can stand for the classes that hold a letter in both cases. */
function canUseIgnoreCase(re) {
  let foldFound = false;
  const isCaseless = (node) => {
    if (node.op === OP_LITERAL)
      return node.codePoint < 128 && !isLowerCaseLetter(node.codePoint | 32);
    if (node.op !== OP_CLASS) return !node.subs || node.subs.every(isCaseless);
    if (foldedAsciiChar(node, true) >= 97) {
      foldFound = true;
      return true;
    }
    const cls = withoutSurrogates(node.ranges);
    for (let code = 65; code <= 90; code++)
      if (hasCodePoint(cls, code) !== hasCodePoint(cls, code + 32)) return false;
    return isAsciiFoldClass(cls) || isAsciiFoldClass(negateRanges(cls, 0xffff));
  };
  return isCaseless(re) && foldFound;
}

const JS_IDENTIFIER = /^[$_\p{ID_Start}][$\u200c\u200d\p{ID_Continue}]*$/u,
  classSourceCache = [new WeakMap(), new WeakMap(), new WeakMap()];

function escapeChar(cp, inClass) {
  if (cp === 10) return '\\n';
  if (cp === 13) return '\\r';
  if (cp === 9) return '\\t';
  if (cp === 12) return '\\f';
  if (cp < 32 || cp === 127) return '\\x' + cp.toString(16).padStart(2, '0');
  if (cp > 0xffff) return `\\u{${cp.toString(16)}}`;
  if ((cp >= 0xd800 && cp <= 0xdfff) || cp === 0x2028 || cp === 0x2029)
    return '\\u' + cp.toString(16).padStart(4, '0');
  const char = fromCharCode(cp);
  return (inClass ? '\\]-^' : '\\^$.*+?()[]{}|/').includes(char) ? '\\' + char : char;
}

function classSource(cls, unicode, ignoreCase) {
  if (!cls.length) return '(?!)';
  if (cls.length === 2 && !cls[0] && cls[1] === MAX_CODE_POINT) return '[\\s\\S]';
  if (isAllBut(cls, 10)) return '[^\\n]';
  if (cls.length === 2 && cls[0] === 48 && cls[1] === 57) return '\\d';
  if (sameRanges(cls, WORD_RANGES)) return '\\w';
  if (ignoreCase) {
    const letter = bothCasesOf(cls);
    if (letter >= 0) return fromCharCode(letter);
    const folded = threeWayFoldOf(cls);
    if (folded >= 0) return folded === 107 ? '[k\\u212a]' : '[s\\u017f]';
  }
  const cache = classSourceCache[unicode ? 1 : ignoreCase ? 2 : 0];
  let source = cache.get(cls);
  if (!source) cache.set(cls, (source = makeClassSource(cls, unicode, ignoreCase)));
  return source;
}

function makeClassSource(cls, unicode, ignoreCase) {
  let members = withoutSurrogates(cls);
  // A lone surrogate counts as U+FFFD.
  if (hasCodePoint(members, 0xfffd)) members = unionRanges(members, SURROGATES);
  const others = negateRanges(members, unicode ? MAX_CODE_POINT : 0xffff),
    useOthers =
      (!unicode && members.at(-1) > 0xffff) ||
      (others.length > 0 && others.length < members.length && others.at(-1) !== MAX_CODE_POINT - 1);
  let ranges = useOthers ? others : members;
  if (ignoreCase) {
    // The lower-case letters are there as well and are enough.
    const kept = [];
    for (let i = 0; i < ranges.length; i += 2)
      if (!(ranges[i] >= 65 && ranges[i + 1] <= 90)) kept.push(ranges[i], ranges[i + 1]);
    if (kept.length) ranges = kept;
  }
  let body = '';
  for (let i = 0; i < ranges.length; i += 2) {
    const lo = ranges[i],
      hi = ranges[i + 1];
    body += escapeChar(lo, true);
    if (hi > lo) body += (hi === lo + 1 ? '' : '-') + escapeChar(hi, true);
  }
  return (useOthers ? '[^' : '[') + body + ']';
}

// Where a piece of source goes, and so when it needs parentheses.
const ANYWHERE = 0,
  IN_CONCAT = 1, // not an alternative
  IN_LOOP = 2; // one atom, for a quantifier

const ONCE = 'once', // (x+)+ is as good as (x+)
  AT_MOST_ONCE = 'at most once'; // (x+)* is as good as (x+)?

// V8 skips ahead by the first characters of a match only where they are written out: [ab]{9} as
// [ab][ab]... How many copies of a class are, and the longest source of such a class.
const MAX_COPIES = 8,
  MAX_COPIED_SOURCE = 32;

/**
 * The RegExp source of a tree. options: unicode and ignoreCase say which flags it will get;
 * keepCaps, whether groups stay (with the names of groupNames, a map from their index); and
 * overrides, the loops whose repetition can go, see checkRepeat.
 */
function nodeSource(node, options, place = ANYWHERE) {
  const { unicode, keepCaps } = options,
    { op, subs } = node,
    inLoop = (source) => (place === IN_LOOP ? `(?:${source})` : source),
    override = options.overrides?.get(node);
  if (override === ONCE) return nodeSource(subs[0], options, place);
  if (override === AT_MOST_ONCE) return inLoop(`(?:${nodeSource(subs[0], options)})?`);
  switch (op) {
    case OP_NO_MATCH:
      return '(?!)';
    case OP_EMPTY:
      return '(?:)';
    case OP_LITERAL:
      // No text has this character. As \ud83d it would match, or join the next one to a pair.
      if (hasCodePoint(SURROGATES, node.codePoint)) return '[]';
      return unicode && node.codePoint === 0xfffd
        ? '[\\uFFFD\\uD800-\\uDFFF]'
        : escapeChar(node.codePoint, false);
    case OP_CLASS:
      return classSource(node.ranges, unicode, options.ignoreCase);
    case OP_BEGIN_TEXT:
      return inLoop('^');
    case OP_END_TEXT:
      return inLoop(unicode ? '(?=$)' : '$');
    case OP_BEGIN_LINE:
      return inLoop('(?:^|(?<=\\n))');
    case OP_END_LINE:
      return inLoop('(?:$|(?=\\n))');
    case OP_WORD_BOUNDARY:
      return inLoop('\\b');
    case OP_NO_WORD_BOUNDARY:
      return inLoop('\\B');
    case OP_CAPTURE: {
      if (!keepCaps) return nodeSource(subs[0], options, place);
      const name = options.groupNames?.get(node.min);
      return (name ? `(?<${name}>` : '(') + nodeSource(subs[0], options) + ')';
    }
    case OP_CONCAT:
      return inLoop(subs.map((sub) => nodeSource(sub, options, IN_CONCAT)).join(''));
    case OP_ALTERNATE: {
      const source = subs.map((sub) => nodeSource(sub, options)).join('|');
      return place === ANYWHERE ? source : `(?:${source})`;
    }
    case OP_STAR:
    case OP_PLUS:
    case OP_QUEST:
    case OP_REPEAT: {
      const [min, max] = repeatBounds(node);
      if (!max && !(keepCaps && containsOp(subs[0], OP_CAPTURE))) return '(?:)';
      const atom = nodeSource(subs[0], options, IN_LOOP);
      const lazy = isNonGreedy(node) ? '?' : '';
      // Let V8 check short fixed-width fields without a repetition counter.
      const isShortField = min === max && min <= MAX_COPIES && atom.length <= 8,
        isCopied = options.copyClasses && op === OP_REPEAT && atom.length <= MAX_COPIED_SOURCE;
      if (min > 1 && subs[0].op === OP_CLASS && (isShortField || isCopied)) {
        const copies = Math.min(min, MAX_COPIES),
          rest = max < 0 ? -1 : max - copies;
        return inLoop(
          atom.repeat(copies) + (rest ? atom + quantifierOf(op, min - copies, rest) + lazy : ''),
        );
      }
      return inLoop(atom + quantifierOf(op, min, max) + lazy);
    }
    default:
      return null;
  }
}

function quantifierOf(op, min, max) {
  if (op === OP_STAR) return '*';
  if (op === OP_PLUS) return '+';
  if (op === OP_QUEST) return '?';
  if (max < 0) return `{${min},}`;
  return min === max ? `{${min}}` : `{${min},${max}}`;
}

// ---- which patterns a native RegExp runs in linear time -----------------------------------------
//
// V8 backtracks. Two things keep that linear, and the analysis allows nothing that has neither:
//
// - From one start, every loop knows where to end: either whatever follows always matches, or no
//   character begins both another round and what follows, so that giving a round back fails at once.
//   Small choices may be open as long as all of them multiply to a few paths.
// - The starts of a search do not all read the same long run again. See searchPlan.

const MAX_PATHS = 16, // of all choices that are left open
  MAX_OPEN_BRANCH = 32, // characters in an alternative that can begin like another one
  MAX_OPEN_ROUND = 16, // characters in a round of a loop that has no certain end
  MAX_OPEN_ROUNDS = 4,
  MAX_FIXED_ROUNDS = 200,
  // Characters per start; beyond that the engine is faster. Runs of characters that few texts are
  // made of are short or rare, and then a native search is over quickly.
  MAX_REREAD = 12,
  MAX_REREAD_OF_RARE = 18,
  MIN_COMMON_SHARE = 0.5,
  // Most places of a run of characters begin a match that takes all of it, or about half of them if
  // other characters are not rare.
  ALL_SHARE = 0.995,
  MATCHED_PART = 0.5,
  TYPICAL_RUN = 5, // rounds of an open loop
  MAX_ESTIMATE_NODES = 10_000, // that the estimate looks at; the engine has to do for larger patterns
  MAX_RESTART = 64, // characters that every start of a search may read again
  // V8 compiles a RegExp recursively and overflows the stack at some 1500 loops or groups.
  MAX_NATIVE_LOOPS = 200,
  MAX_NATIVE_SOURCE = 32000;

/** The parts of a concatenation, without groups. */
function flattenedParts(node, out = []) {
  if (node.op === OP_CONCAT) for (const sub of node.subs) flattenedParts(sub, out);
  else if (node.op === OP_CAPTURE) flattenedParts(node.subs[0], out);
  else out.push(node);
  return out;
}

const sizeOfClass = (cls) => {
  let size = 0;
  for (let i = 0; i < cls.length; i += 2) size += cls[i + 1] - cls[i] + 1;
  return size;
};

/** Whether no two of the classes have a member in common. */
const areDisjoint = (classes) => {
  let sum = 0;
  for (const cls of classes) sum += sizeOfClass(cls);
  return sizeOfClass(unionOfAll(classes)) === sum;
};

/** Whether a tree is one character and then the rest of the line, as in ":.*". */
function isCharThenRestOfLine(node) {
  const parts = flattenedParts(node);
  return (
    parts.length === 2 &&
    isOneChar(parts[0]) &&
    isGreedyLoop(parts[1]) &&
    isNotNewlineClass(parts[1].subs[0])
  );
}

/**
 * The analysis of one start. check() says whether a node is fine where it stands, which is:
 *   follow             the characters that what comes after it can begin with
 *   restAlwaysMatches  whether what comes after it matches in any case
 *   inRepeat           inside of something with more than one round
 *   inBranch           inside of something that a match can leave out
 *   depth              how many unbounded loops are around it
 */
class LinearAnalysis {
  constructor(re, keepCaps) {
    this.keepCaps = keepCaps;
    this.isAnchored = anchoredAtStart(re);
    this.budget = { n: 20000 };
    this.paths = 1;
    this.loopCount = 0;
    this.loops = []; // the unbounded loops, without those behind which every match succeeds
    this.safeLoops = new Set(); // those, and bounded repeats in such a place
    this.overrides = null; // ONCE or AT_MOST_ONCE for loops around another loop
    this.hasNestedLoop = false;
    this.needsNoNewline = false; // whether the answers hold only for texts without a newline
  }

  /** Counts the ways that an open choice adds, and says whether there are too many now. */
  opensTooManyPaths(ways) {
    return (this.paths *= ways) > MAX_PATHS;
  }

  check(node, at) {
    if (--this.budget.n < 0) return false;
    switch (node.op) {
      case OP_CAPTURE:
        // RE2 keeps what a group matched in an earlier round, JavaScript forgets it.
        if (this.keepCaps && ((at.inRepeat && at.inBranch) || ++this.loopCount > MAX_NATIVE_LOOPS))
          return false;
        return this.check(node.subs[0], at);
      case OP_CONCAT:
        return this.checkConcat(node.subs, at);
      case OP_ALTERNATE:
        return this.checkAlternate(node.subs, at);
      case OP_STAR:
      case OP_PLUS:
      case OP_QUEST:
      case OP_REPEAT:
        return ++this.loopCount <= MAX_NATIVE_LOOPS && this.checkRepeat(node, at);
      default:
        return true;
    }
  }

  checkConcat(parts, at) {
    const count = parts.length,
      places = new Array(count);
    let { follow, restAlwaysMatches } = at,
      isLineEndNext = false;
    for (let j = count - 1; j >= 0; j--) {
      const part = parts[j],
        // The rest of a line is followed by its end.
        isRestOfLine = isLineEndNext && isGreedyLoop(part) && isNotNewlineClass(part.subs[0]);
      places[j] = { ...at, follow, restAlwaysMatches: restAlwaysMatches || isRestOfLine };
      isLineEndNext = part.op === OP_END_LINE && restAlwaysMatches;
      follow = first(part, follow, j ? trailingWordKind(parts[j - 1]) : -1, this.budget);
      restAlwaysMatches &&= alwaysMatches(part);
    }
    for (let j = 0; j < count; j++) {
      if (this.isRunBeforeOptions(parts, j, places, at)) {
        this.needsNoNewline = true;
        return true;
      }
      if (!this.check(parts[j], places[j])) return false;
    }
    return true;
  }

  /**
   * Whether the end of the pattern is like [^?]+(?:#x)?(?:!.*)?$, from part j on: a run, and options
   * that begin with something else, except that the last one may begin inside of the run and then
   * takes the rest of the line. In a text of one line, every place for that one gives a match.
   */
  isRunBeforeOptions(parts, j, places, at) {
    const end = parts.length - 1;
    if (
      !this.isAnchored ||
      at.inRepeat ||
      !at.restAlwaysMatches ||
      j + 1 >= end ||
      parts[end].op !== OP_END_TEXT
    )
      return false;
    const loop = parts[j].op === OP_CAPTURE ? parts[j].subs[0] : parts[j];
    if (!isGreedyLoop(loop)) return false;
    const round = loop.subs[0].op === OP_CAPTURE ? loop.subs[0].subs[0] : loop.subs[0];
    if (!isOneChar(round) || !rangesIntersect(classOfNode(round), places[j].follow)) return false;
    for (let k = j + 1; k < end; k++) {
      if (parts[k].op !== OP_QUEST) return false;
      const option = parts[k].subs[0];
      if (rangesIntersect(classOfNode(round), first(option, [], -1, this.budget)))
        return k === end - 1 && isCharThenRestOfLine(option);
      if (!this.check(option, { ...places[k], restAlwaysMatches: false, inBranch: true }))
        return false;
    }
    return false;
  }

  checkAlternate(branches, at) {
    if (
      !areDisjoint(branches.map((branch) => first(branch, at.follow, -1, this.budget))) &&
      (at.inRepeat ||
        branches.some((branch) => maxLength(branch) > MAX_OPEN_BRANCH) ||
        this.opensTooManyPaths(branches.length))
    )
      return false;
    return branches.every((branch) => this.check(branch, { ...at, inBranch: true }));
  }

  checkRepeat(node, at) {
    const { op } = node,
      { follow, restAlwaysMatches, inRepeat, inBranch, depth } = at,
      sub = node.subs[0],
      [min, max] = repeatBounds(node);
    if (canBeEmpty(sub)) return false;
    if (!max) return true;
    const endsForSure = !inRepeat && restAlwaysMatches;

    // (x+)+ and (x+)*: the inner loop takes everything in one round, so the outer one can go.
    const inner = sub.op === OP_CAPTURE ? sub.subs[0] : sub,
      losesGroup = this.keepCaps && inner !== sub && inRepeat && (inBranch || op === OP_STAR);
    if (
      isGreedyLoop(node) &&
      inner.op === OP_PLUS &&
      isGreedyLoop(inner) &&
      isOneChar(inner.subs[0]) &&
      !losesGroup &&
      (endsForSure || !rangesIntersect(classOfNode(inner.subs[0]), follow))
    ) {
      (this.overrides ??= new Map()).set(node, op === OP_PLUS ? ONCE : AT_MOST_ONCE);
      if (endsForSure) this.safeLoops.add(inner);
      else this.loops.push(inner);
      return true;
    }

    const subFirst = first(sub, [], -1, this.budget);
    if (min === max) {
      if (min === 1) return this.check(sub, at);
      return (
        min <= MAX_FIXED_ROUNDS &&
        this.check(sub, {
          follow: unionRanges(subFirst, follow),
          restAlwaysMatches: false,
          inRepeat: true,
          inBranch,
          depth,
        })
      );
    }
    if (
      !endsForSure &&
      rangesIntersect(subFirst, follow) &&
      (inRepeat ||
        max < 0 ||
        max - min > MAX_OPEN_ROUNDS ||
        maxLength(sub) > MAX_OPEN_ROUND ||
        this.opensTooManyPaths(max - min + 1))
    )
      return false;
    if (max > 0 && endsForSure) this.safeLoops.add(node);
    if (max === 1) return this.check(sub, { ...at, inBranch: true });
    const isUnbounded = max < 0;
    if (isUnbounded) {
      if (depth > 0) this.hasNestedLoop = true;
      if (endsForSure) this.safeLoops.add(node);
      else this.loops.push(node);
    }
    return this.check(sub, {
      follow: unionRanges(subFirst, follow),
      restAlwaysMatches: false,
      inRepeat: true,
      inBranch: inBranch || !min,
      depth: isUnbounded ? depth + 1 : depth,
    });
  }
}

/**
 * What to know for running a tree as a native RegExp, or null where that is not safe:
 *   source, unicode, ignoreCase  the RegExp and its flags
 *   unanchored  whether a search is linear too, not only a match at a given place (flag y)
 *   guard       a class that must not come before a match for that, or null; see searchPlan
 *   namesOk     whether JavaScript takes the names of the groups; if not, they are missing
 *   singleLine  whether the answers hold only for texts without a newline
 */
function analyzeLinear(re, keepCaps, groupNames) {
  if (containsOp(re, OP_ANY_BYTE)) return null;
  const analysis = new LinearAnalysis(re, keepCaps);
  if (
    !analysis.check(re, {
      follow: ANY_CHAR,
      restAlwaysMatches: true,
      inRepeat: false,
      inBranch: false,
      depth: 0,
    })
  )
    return null;
  const unicode = needsUnicodeFlag(re),
    ignoreCase = !unicode && canUseIgnoreCase(re),
    namesOk = !keepCaps || !groupNames || groupNames.every(([name]) => JS_IDENTIFIER.test(name)),
    options = {
      unicode,
      ignoreCase,
      keepCaps,
      groupNames:
        keepCaps && namesOk && groupNames
          ? new Map(groupNames.map(([name, index]) => [index, name]))
          : null,
      overrides: analysis.overrides,
      copyClasses: true,
    };
  let source = nodeSource(re, options);
  // The copies must not make a source so long that V8 is not used for it.
  if (source?.length > MAX_NATIVE_TEST_SOURCE)
    source = nodeSource(re, { ...options, copyClasses: false });
  if (!source || source.length > MAX_NATIVE_SOURCE) return null;
  return {
    source,
    unicode,
    ignoreCase,
    ...searchPlan(re, analysis),
    namesOk,
    singleLine: analysis.needsNoNewline,
  };
}

/** Whether a RegExp can search from every start, and with what guard. */
function searchPlan(re, analysis) {
  const { loops, safeLoops } = analysis;
  if (!analysis.isAnchored && rereadsTooMuch(re, safeLoops))
    return { unanchored: false, guard: null };
  if (analysis.isAnchored || (!loops.length && maxLength(re, safeLoops) <= MAX_RESTART))
    return { unanchored: true, guard: null };
  if (rereadsBoundedParts(re, safeLoops, MAX_RESTART * startDistance(re)))
    return { unanchored: false, guard: null };
  if (
    // The starts are the beginnings of lines, and no loop leaves its line.
    (startsWithBeginLine(re) &&
      loops.every((loop) => !hasCodePoint(alphabetOf(loop.subs[0]), 10))) ||
    (loops.length && loopsAreSeparated(re, loops))
  )
    return { unanchored: true, guard: null };

  // A match that begins with x+ need not be looked for inside of a run of x: whatever matches from
  // there matches from the start of the run too. So the only starts are those of runs, which \b or
  // the guard makes sure of. Each start then goes through a bounded number of runs, provided that
  // every other loop either stays inside of one or stays out of them.
  const no = { unanchored: false, guard: null };
  if (analysis.hasNestedLoop) return no;
  const parts = re.op === OP_CONCAT ? re.subs : [re],
    startsAtWordBoundary = parts[0].op === OP_WORD_BOUNDARY;
  let headAt = startsAtWordBoundary ? 1 : 0;
  if (startsAtWordBoundary && parts[headAt]?.op === OP_QUEST) {
    const option = parts[headAt].subs[0];
    if (isOneChar(option) && isSubclass(classOfNode(option), WORD_RANGES)) headAt++;
  }
  let head = parts[headAt] && uncapture(parts[headAt]);
  if (head && analysis.overrides?.get(head) === ONCE) head = uncapture(head.subs[0]);
  if (!head || (head.op !== OP_PLUS && !(head.op === OP_REPEAT && head.min >= 1 && head.max < 0)))
    return no;
  const headChar = uncapture(head.subs[0]);
  if (!isOneChar(headChar) || (headChar.op === OP_CLASS && classKind(headChar.ranges) !== PLAIN))
    return no;
  const headClass = classOfNode(headChar);
  if (startsAtWordBoundary && !isSubclass(headClass, WORD_RANGES)) return no;
  const staysInOrOut = (loop) => {
    const alphabet = alphabetOf(loop.subs[0]);
    return (
      !rangesIntersect(alphabet, headClass) ||
      (isOneChar(uncapture(loop.subs[0])) && isSubclass(alphabet, headClass))
    );
  };
  if (
    !loops.every((loop) => loop === head || staysInOrOut(loop)) &&
    !loopsAreSeparated(re, loops, head, headClass)
  )
    return no;
  return { unanchored: true, guard: startsAtWordBoundary ? null : headClass };
}

/** Collects classes that every match of a tree has to go through. */
function addWitnesses(node, into) {
  if (isOneChar(node)) into.push(classOfNode(node));
  else if (node.op === OP_CAPTURE) addWitnesses(node.subs[0], into);
  else if (node.op === OP_CONCAT) for (const sub of node.subs) addWitnesses(sub, into);
  else if (node.op === OP_REPEAT && node.min > 0 && node.min === node.max)
    addWitnesses(node.subs[0], into);
  else if (
    node.op === OP_ALTERNATE &&
    node.subs.every((sub) => !canBeEmpty(sub) && maxLength(sub) <= MAX_OPEN_BRANCH)
  ) {
    const firsts = first(node, [], -1, { n: 500 });
    if (firsts.length && !hasCodePoint(firsts, END)) into.push(firsts);
  }
}

const isAssertionOp = (op) => op >= OP_BEGIN_LINE && op <= OP_NO_WORD_BOUNDARY,
  isRepeatOp = (op) => op >= OP_STAR && op <= OP_REPEAT;

/** How much of a text made of the characters of `alphabet` a class makes up, from 0 to 1. */
function shareWithin(cls, alphabet) {
  const all = shareOfClass(alphabet);
  if (cls === alphabet) return 1;
  const common = intersectRanges(cls, alphabet);
  return all ? shareOfClass(common) / all : sizeOfClass(common) / sizeOfClass(alphabet);
}

/**
 * How many characters a start of a search reads on average before it fails, in a text made of the
 * characters of `alphabet`. V8 reads that many for each character, the engine only one. Of a loop
 * that ends the pattern or has no upper bound only the required rounds count: what comes after those
 * is part of the match, or searchPlan() sees to it. Inside of a repeat an open loop counts for
 * TYPICAL_RUN rounds. A repeat that every start reaches may be read to its end.
 */
function charactersPerStart(re, safeLoops, alphabet, budget) {
  const limit = 2 * MAX_RESTART;
  let total = 0,
    reach = 1, // the share of the starts that get as far as here
    loop = null; // the class of an open loop, which has left none of it for the next character
  const read = (node, isInRepeat) => {
    if (--budget.nodes < 0) total = Infinity;
    if (total > limit || reach < 0.01) return;
    if (node.op === OP_CAPTURE) read(node.subs[0], isInRepeat);
    else if (node.op === OP_CONCAT) for (const sub of node.subs) read(sub, isInRepeat);
    else if (node.op === OP_BEGIN_LINE) reach *= shareWithin([10, 10], alphabet);
    else if (node.op === OP_WORD_BOUNDARY) {
      // Within a word it separates the starts. Elsewhere there can be one at every other character.
      if (!rangesIntersect(alphabet, NOT_WORD)) reach = 0;
    } else if (isOneChar(node)) {
      total += reach;
      const next = loop ? intersectRanges(alphabet, negateRanges(loop)) : alphabet;
      reach *= shareWithin(classOfNode(node), next);
      loop = null;
    } else if (node.op === OP_ALTERNATE) {
      const before = reach,
        loopBefore = loop;
      let reachAfter = 0;
      for (const sub of node.subs) {
        reach = before;
        loop = loopBefore;
        // All alternatives look at the same first character.
        if (sub !== node.subs[0] && minLength(sub) > 0) total -= before;
        read(sub, isInRepeat);
        reachAfter += reach;
      }
      reach = Math.min(before, reachAfter);
      loop = null;
    } else if (isRepeatOp(node.op)) {
      const [min, max] = repeatBounds(node),
        [body] = node.subs,
        isOpen = max < 0,
        isReached = reach >= 1 && max !== 1,
        before = total,
        rounds =
          isOpen && isInRepeat
            ? Math.max(min, TYPICAL_RUN)
            : safeLoops.has(node)
              ? min
              : Math.max(min, max);
      let reachAfter = reach;
      for (let i = 0; i < rounds && total <= limit && reach >= 0.01; i++) {
        read(body, isInRepeat || max !== 1);
        if (i < min) reachAfter = reach;
      }
      // Not if none of the characters can be part of a round.
      const isRead = reach > 0;
      reach = reachAfter;
      if (isReached && isRead) {
        const length = maxLength(body);
        total = Math.max(total, before + rounds * (length === Infinity ? TYPICAL_RUN : length));
      }
      if (isOpen && isOneChar(uncapture(body))) loop = classOfNode(uncapture(body));
    }
  };
  read(re, false);
  if (total > limit) return total;
  // What a match takes is not read again.
  return total * (1 - reach * (shareOfClass(alphabet) >= ALL_SHARE ? 1 : MATCHED_PART));
}

/**
 * Whether the starts of a search read the same characters again so often that the engine is faster,
 * as those of [0-9a-f]{40} do in a run of digits. :[0-9a-f]{40} has few starts in such a run.
 */
function rereadsTooMuch(re, safeLoops) {
  const alphabets = new Set(),
    budget = { nodes: MAX_ESTIMATE_NODES },
    collect = (node) => {
      if (!node.subs) return;
      if (isRepeatOp(node.op) && repeatBounds(node)[1] !== 1) alphabets.add(alphabetOf(node));
      node.subs.forEach(collect);
    };
  collect(re);
  // An alternative can start at every character of a narrower alphabet. For example,
  // (?:ab|[a-z]q)[a-z]{50}! reaches the repeat at every q in a run of q's.
  const root = uncapture(re),
    head = root.op === OP_CONCAT && root.subs.length ? uncapture(root.subs[0]) : null;
  if (alphabets.size && head?.op === OP_ALTERNATE) {
    for (const branch of head.subs) {
      const parts = flattenedParts(branch);
      if (!parts.length || !parts.every(isOneChar)) continue;
      const common = parts.map(classOfNode).reduce(intersectRanges);
      if (common.length) alphabets.add(common);
    }
  }
  return [...alphabets].some(
    (alphabet) =>
      charactersPerStart(re, safeLoops, alphabet, budget) >
      (shareOfClass(alphabet) >= MIN_COMMON_SHARE ? MAX_REREAD : MAX_REREAD_OF_RARE),
  );
}

/** How far two starts of a search are apart at least: "function" cannot start in "unction". */
function startDistance(re) {
  const parts = flattenedParts(re).filter((part) => maxLength(part) > 0),
    end = parts.findIndex((part) => !isOneChar(part)),
    classes = parts.slice(0, end < 0 ? 32 : Math.min(end, 32)).map(classOfNode);
  let distance = 1;
  while (
    distance < classes.length &&
    !classes.slice(distance).every((cls, i) => rangesIntersect(cls, classes[i]))
  )
    distance++;
  return distance;
}

/**
 * Whether every start of a search can read more than `limit` characters of the parts without a
 * loop again, as those of /\d*[a-z/]{0,1000}\. do in a run of slashes. A part with a witness does
 * not count, see loopsAreSeparated. For what a start needs before it, that is a witness as well.
 * Nor does more than the required rounds of a safe loop: whatever gets there matches.
 */
function rereadsBoundedParts(re, safeLoops, limit, classesBefore = []) {
  const witnesses = [...classesBefore],
    parts = flattenedParts(re);
  let length = 0;
  for (const [i, part] of parts.entries()) {
    const max = maxLength(part, safeLoops),
      isRequiredLoop =
        max === Infinity &&
        (part.op === OP_PLUS || (part.op === OP_REPEAT && part.min >= 1)) &&
        isOneChar(uncapture(part.subs[0]));
    if (!i && !classesBefore.length) {
      if (part.op === OP_BEGIN_LINE) witnesses.push([10, 10]);
      else if (part.op === OP_WORD_BOUNDARY) witnesses.push(NOT_WORD);
      // The guard of searchPlan() keeps a search from starting inside of a run.
      else if (isRequiredLoop) witnesses.push(negateRanges(alphabetOf(part)));
    }
    if (max === Infinity) {
      if (part.subs.some((sub) => rereadsBoundedParts(sub, safeLoops, limit, witnesses)))
        return true;
    } else if (max > 0) {
      const alphabet = alphabetOf(part);
      if (witnesses.every((cls) => rangesIntersect(cls, alphabet)) && (length += max) > limit)
        return true;
    }
    if (isRequiredLoop) witnesses.push(alphabetOf(part));
    else addWitnesses(part, witnesses);
  }
  return false;
}

/**
 * Whether every loop has a witness: a class that has to match before the loop does, and that the
 * loop cannot contain. The witness of the first loop is at most MAX_RESTART characters from the start.
 *
 * Then a search is linear. Take two starts whose runs of the same loop have a character in common.
 * The witness of the later start is not in the earlier run, so it is before it, and where that run
 * begins the later start is in one of the loops between its witness and this loop. Runs of those
 * overlap a bounded number of times, by induction, and so do those of this loop: how often a
 * character is read depends on the pattern only.
 *
 * With a guard (see searchPlan) the first loop is guardHead and needs no witness, nor does a loop
 * that stays inside or outside of the runs of guardClass.
 */
function loopsAreSeparated(re, loops, guardHead = null, guardClass = null) {
  const loopSet = new Set(loops),
    hasLoop = (node) => loopSet.has(node) || (node.subs !== null && node.subs.some(hasLoop)),
    witnessesBefore = [], // the first loop
    witnessesAfter = [];
  let prefixLength = 0,
    isPastLoop = false,
    firstLoopIsOneChar = false;
  const hasWitness = (witnesses, alphabet) =>
    witnesses.some((cls) => !rangesIntersect(cls, alphabet));
  for (const part of flattenedParts(re)) {
    if (!hasLoop(part)) {
      if (!isPastLoop && (prefixLength += maxLength(part)) > MAX_RESTART) return false;
      addWitnesses(part, isPastLoop ? witnessesAfter : witnessesBefore);
      continue;
    }
    if (!isPastLoop && part === guardHead) {
      isPastLoop = firstLoopIsOneChar = true;
      continue;
    }
    if (!loopSet.has(part)) {
      // Loops somewhere inside, as in x(?:a*b)?, are fine if a witness of all comes first.
      if (
        isPastLoop ||
        !loops.every((loop) => hasWitness(witnessesBefore, alphabetOf(loop.subs[0])))
      )
        return false;
      isPastLoop = firstLoopIsOneChar = true;
      continue;
    }
    const alphabet = alphabetOf(part.subs[0]);
    if (!isPastLoop) {
      if (!hasWitness(witnessesBefore, alphabet)) return false;
      isPastLoop = true;
      firstLoopIsOneChar = isOneChar(part.subs[0]);
    } else if (
      !(
        guardClass &&
        (isSubclass(alphabet, guardClass) || !rangesIntersect(alphabet, guardClass))
      ) &&
      !hasWitness(witnessesBefore, alphabet) &&
      !(firstLoopIsOneChar && hasWitness(witnessesAfter, alphabet))
    )
      return false;
    if (firstLoopIsOneChar && repeatBounds(part)[0] >= 1) witnessesAfter.push(alphabet);
  }
  return isPastLoop;
}

/** The RegExp for what analyzeLinear returned, or null if V8 refuses it. */
function makeNative(info, flags) {
  const { source, guard, unicode, ignoreCase } = info,
    lookBehind =
      guard && !flags.includes('y') ? `(?<!${classSource(guard, unicode, ignoreCase)})` : '';
  try {
    return new RegExp(lookBehind + source, flags + (ignoreCase ? 'i' : '') + (unicode ? 'u' : ''));
  } catch {
    return null;
  }
}

const canSearchAnyText = (info) => info !== null && info.unanchored && !info.singleLine;

/**
 * A test for alternatives of which some are left.*right within a line, which no RegExp searches in
 * linear time, while it can search for left and for right. Null if any alternative is another case.
 */
function makeLineTester(node) {
  const linearBranches = [],
    gapTests = [];
  for (const branch of node.op === OP_ALTERNATE ? node.subs : [node]) {
    if (canSearchAnyText(analyzeLinear(branch, false, null))) linearBranches.push(branch);
    else {
      const test = makeGapTest(branch);
      if (!test) return null;
      gapTests.push(test);
    }
  }
  if (!gapTests.length) return null;
  const testGaps =
    gapTests.length === 1 ? gapTests[0] : (text) => gapTests.some((test) => test(text));
  if (!linearBranches.length) return testGaps;
  const info = analyzeLinear(
      linearBranches.length === 1 ? linearBranches[0] : tree(OP_ALTERNATE, 0, linearBranches),
      false,
      null,
    ),
    rx = canSearchAnyText(info) ? makeNative(info, '') : null;
  return rx && ((text) => rx.test(text) || testGaps(text));
}

/** (text) => whether left.*right (or .+) occurs in one of its lines; null for another pattern. */
function makeGapTest(node) {
  if (node.op !== OP_CONCAT) return null;
  const parts = node.subs,
    isGap = (part) =>
      (part.op === OP_STAR || part.op === OP_PLUS) && isNotNewlineClass(part.subs[0]),
    inner = parts.slice(1, -1),
    gapAt = 1 + inner.findIndex(isGap);
  if (!gapAt || inner.findLastIndex(isGap) !== gapAt - 1) return null;
  const concat = (list) => (list.length === 1 ? list[0] : tree(OP_CONCAT, 0, list)),
    prefix = concat(parts.slice(0, gapAt)),
    right = concat(parts.slice(gapAt + 1));
  if (hasCodePoint(alphabetOf(prefix), 10) || hasCodePoint(alphabetOf(right), 10)) return null;
  // The gap can absorb optional trailing characters of a newline-free prefix.
  // A fixed-width remainder guarantees that the first match ends earliest.
  const left = trim(prefix, false, true);
  if (minLength(left) !== maxLength(left)) return null;
  const [leftRx, rightRx] = [left, right].map((side) => {
    const info = analyzeLinear(side, false, null);
    return canSearchAnyText(info) && !info.guard ? makeNative(info, 'g') : null;
  });
  if (!leftRx || !rightRx) return null;
  const isGapRequired = parts[gapAt].op === OP_PLUS;
  return (text) => {
    for (let from = 0, len = text.length; from <= len;) {
      leftRx.lastIndex = from;
      if (!leftRx.test(text)) return false;
      let rightFrom = leftRx.lastIndex;
      if (isGapRequired) {
        if (text.charCodeAt(rightFrom) === 10) {
          from = rightFrom + 1;
          continue;
        }
        rightFrom += codePointUnits(text, rightFrom);
      }
      rightRx.lastIndex = rightFrom;
      const rightMatch = rightRx.exec(text);
      if (!rightMatch) return false;
      // The right side cannot consume LF. Skip every intervening line without a
      // right match instead of searching the same suffix from each left match.
      if (rightMatch.index === rightFrom) return true;
      from = text.lastIndexOf('\n', rightMatch.index - 1) + 1;
      if (from <= rightFrom) return true;
    }
    return false;
  };
}

// ---- generated scanners: tests of one character -------------------------------------------------
//
// The tests are expressions over the name of a variable that holds a code unit or a byte, never NaN.

const ALNUM = [48, 57, 65, 90, 97, 122],
  ALNUM_FOLDED = [...ALNUM, LONG_S, LONG_S, KELVIN_SIGN, KELVIN_SIGN],
  LETTERS_FOLDED = [65, 90, 97, 122, LONG_S, LONG_S, KELVIN_SIGN, KELVIN_SIGN],
  HEX_DIGITS = [48, 57, 65, 70, 97, 102],
  DECLARE_N = 'const n=s.length;',
  RETURN_FALSE = 'return false;',
  RETURN_NULL = 'return null;';

const alnumTest = (code) => `((((${code}|32)-97)>>>0)<=25||((${code}-48)>>>0)<=9)`,
  wordTest = (code) => `(${alnumTest(code)}||${code}===95)`,
  spaceTest = (code) => `(${code}===32||(((${code}-9)>>>0)<=4&&${code}!==11))`,
  // The same for an expression that should be evaluated only once.
  wordTestOf = (expr) => `(((_w=${expr})|32)-97>>>0)<=25||((_w-48)>>>0)<=9||_w===95`;

/** Whether the complement is ASCII apart from the two special folds. */
const isAllButAsciiFoldClass = (cls) => isAsciiFoldClass(negateRanges(cls));

/** Whether looking at one unit (or byte) at a time gives the runs of a class. */
const testableByUnit = (cls, isBytes) =>
  cls.length > 0 &&
  (isBytes ? cls[cls.length - 1] < 128 : isAsciiFoldClass(cls) || isAllButAsciiFoldClass(cls));

/** What generated functions can refer to by name, see compileFunction. */
class Environment {
  names = [];
  values = [];

  add(name, value) {
    this.names.push(name);
    this.values.push(value);
    return name;
  }
  addTable(table) {
    return this.add(`t${this.values.length}`, table);
  }
  compile(params, body) {
    return compileFunction(params, body, this.names, this.values);
  }
}

/**
 * An expression that tests the variable `code` for a class, or null for a class that has no short
 * one. It may add a table to env. Of bytes, only those below 128 are characters.
 */
function classTest(code, cls, isBytes, env) {
  if (!cls.length) return '0';
  const limit = isBytes ? 256 : 0xd800;
  if (cls.length === 2 && cls[1] < limit) return rangeTest(code, cls);
  if (!isBytes && sameRanges(cls, LETTERS_FOLDED))
    return `((((${code}|32)-97)>>>0)<=25||${code}===383||${code}===8490)`;
  if (bothCasesOf(cls) >= 0) return `(${code}|32)===${cls[2]}`;
  if (cls.length === 4 && cls[3] < limit)
    return `((((${code}-${cls[0]})>>>0)<=${cls[1] - cls[0]})||(((${code}-${cls[2]})>>>0)<=${cls[3] - cls[2]}))`;
  if (sameRanges(cls, HEX_DIGITS)) return `(((${code}-48)>>>0)<=9||(((${code}|32)-97)>>>0)<=5)`;
  if (sameRanges(cls, WORD_RANGES)) return wordTest(code);
  if (sameRanges(cls, SPACE_RANGES)) return spaceTest(code);
  if (isAsciiFoldClass(cls)) return tableTest(code, cls, isBytes, env);
  if (isBytes || !isAllButAsciiFoldClass(cls)) return null;

  const others = negateRanges(cls);
  if (others.length === 2 && others[1] < limit) return `!(${rangeTest(code, others)})`;
  if (sameRanges(others, ALNUM)) return `(!${alnumTest(code)})`;
  if (sameRanges(others, ALNUM_FOLDED))
    return `(!${alnumTest(code)}&&${code}!==383&&${code}!==8490)`;
  if (sameRanges(others, WORD_RANGES)) return `!${wordTest(code)}`;
  if (sameRanges(others, SPACE_RANGES)) return `!${spaceTest(code)}`;
  return tableTest(code, others, false, env, true);
}

function rangeTest(code, [lo, hi]) {
  if (lo === hi) return `${code}===${lo}`;
  return lo ? `((${code}-${lo})>>>0)<=${hi - lo}` : `${code}<=${hi}`;
}

/** The test by a table for ASCII. isNegated asks for what is not in the class. */
function tableTest(code, cls, isBytes, env, isNegated = false) {
  const table = env.addTable(classTable(cls, 128));
  if (isBytes) return `(${code}<128&&${table}[${code}]===1)`;
  const others = [LONG_S, KELVIN_SIGN]
      .filter((c) => hasCodePoint(cls, c))
      .map((c) => `${code}${isNegated ? '!==' : '==='}${c}`),
    otherTest = others.length > 1 ? `(${others.join(isNegated ? '&&' : '||')})` : others[0];
  return `(${code}<128?${table}[${code}]===${isNegated ? 0 : 1}:${otherTest ?? (isNegated ? 1 : 0)})`;
}

// ---- generated scanners: replace, split and match for a single class ----------------------------

// The buffer in which replacements are built. It never leaves a call, and nothing in between runs
// code of the user.
const MAX_SCRATCH = 1 << 20;
let scratchBuffer = Buffer.allocUnsafe(65536);
const getScratch = (size) =>
  scratchBuffer.length < size
    ? (scratchBuffer = Buffer.allocUnsafe(Math.min(size * 2, MAX_SCRATCH)))
    : scratchBuffer;

// What compileStringOps returns, by kind.
const OPS_TRIM_ENDS = 1, // { trimEnds }: ^class+|class+$
  OPS_OPTIONAL_CHAR = 2, // { optional, lit }: an optional character before a required one
  OPS_SPLIT = 3, // { split }: a character with optional runs around it
  OPS_BYTES = 4, // { matchAll, replaceConst, split } over a Buffer: a class or its runs
  OPS_REPLACE = 5; // { replaceWith, replaceFn } over a string: a class or its runs

function compileStringOps(node, isBytes) {
  if (!codegenEnabled()) return null;
  const isPlus = node.op === OP_PLUS && isGreedyLoop(node),
    atom = isPlus ? node.subs[0] : node;
  if (atom.op === OP_CLASS)
    return isBytes ? compileByteOps(atom.ranges, isPlus) : compileReplaceOps(atom.ranges, isPlus);
  if (isBytes) return null;
  if (node.op === OP_ALTERNATE) return compileTrimEnds(node.subs);
  if (node.op !== OP_CONCAT) return null;
  if (node.subs.length === 2) return optionalCharOps(node.subs);
  return node.subs.length === 3 ? compileDelimiterSplit(node.subs) : null;
}

/** ^class+|class+$, whose matches are cut off when they are replaced by nothing. */
function compileTrimEnds(branches) {
  if (branches.length !== 2 || branches.some((x) => x.op !== OP_CONCAT || x.subs.length !== 2))
    return null;
  const [[start, leading], [trailing, end]] = branches.map((branch) => branch.subs);
  if (start.op !== OP_BEGIN_TEXT || end.op !== OP_END_TEXT || isNonGreedy(leading)) return null;
  const cls = classOfLoop(leading, OP_PLUS),
    trailingCls = classOfLoop(trailing, OP_PLUS);
  if (!cls || !trailingCls || !sameRanges(cls, trailingCls)) return null;
  const env = new Environment(),
    test = classTest('c', cls, false, env),
    trimEnds =
      test &&
      env.compile(
        's',
        `${DECLARE_N}let a=0,b=n,c;while(a<b){c=s.charCodeAt(a);if(!(${test}))break;a++;}while(b>a){c=s.charCodeAt(b-1);if(!(${test}))break;b--;}return a===0&&b===n?s:s.slice(a,b);`,
      );
  return trimEnds && { kind: OPS_TRIM_ENDS, trimEnds };
}

/** \r?\n and the like. */
function optionalCharOps([option, required]) {
  const isAscii = (node) => node.op === OP_LITERAL && node.codePoint < 128;
  return option.op === OP_QUEST && isAscii(option.subs[0]) && isAscii(required)
    ? {
        kind: OPS_OPTIONAL_CHAR,
        optional: fromCharCode(option.subs[0].codePoint),
        lit: fromCharCode(required.codePoint),
      }
    : null;
}

/** \s*,\s* and the like: finds the delimiter and widens the match to both sides. */
function compileDelimiterSplit([left, delimiter, right]) {
  const leftCls = classOfLoop(left, OP_STAR),
    rightCls = classOfLoop(right, OP_STAR);
  if (
    !leftCls ||
    !rightCls ||
    isNonGreedy(right) ||
    delimiter.op !== OP_LITERAL ||
    delimiter.codePoint >= 128 ||
    hasCodePoint(leftCls, delimiter.codePoint) ||
    hasCodePoint(rightCls, delimiter.codePoint)
  )
    return null;
  const env = new Environment(),
    leftTest = classTest('c', leftCls, false, env),
    rightTest = classTest('c', rightCls, false, env),
    delimiterText = JSON.stringify(fromCharCode(delimiter.codePoint)),
    split =
      leftTest &&
      rightTest &&
      env.compile(
        's,m',
        `${DECLARE_N}const o=[];let a=0,c;while(a<n&&o.length<m){const k=s.indexOf(${delimiterText},a);if(k<0)break;let x=k;while(x>a){c=s.charCodeAt(x-1);if(!(${leftTest}))break;x--;}o.push(s.slice(a,x));let y=k+1;while(y<n){c=s.charCodeAt(y);if(!(${rightTest}))break;y++;}a=y;}if(o.length<m)o.push(s.slice(a));return o;`,
      );
  return split && { kind: OPS_SPLIT, split };
}

/** Every match of a class (or, with isPlus, of its runs) in a Buffer. */
function compileByteOps(cls, isPlus) {
  if (!testableByUnit(cls, true)) return null;
  const env = new Environment(),
    test = classTest('c', cls, true, env),
    skipMatch = isPlus ? `while(++i<n){c=b[i];if(!(${test}))break;}` : 'i++;';
  env.add('co', copyOf);
  env.add('gB', getScratch);
  const matchAll = env.compile(
      'b',
      `const n=b.length;let r=null,c;for(let i=0;i<n;){c=b[i];if(${test}){const a=i;${skipMatch}if(!r)r=[co(b,a,i)];else r.push(co(b,a,i));}else i++;}return r;`,
    ),
    // The caller sees to it that the longest possible result fits into the scratch buffer.
    replaceConst = env.compile(
      'b,rb',
      `const n=b.length,rl=rb.length;let c;const u=gB(rl<=1?n:n*rl);let w=0,h=0;const r0=rl>0?rb[0]:0;for(let i=0;i<n;){c=b[i];if(${test}){h=1;if(rl===1)u[w++]=r0;else for(let k=0;k<rl;k++)u[w++]=rb[k];${skipMatch}}else{u[w++]=c;i++;}}const o=Buffer.allocUnsafeSlow(h?w:n);if(h)u.copy(o,0,0,w);else b.copy(o);return o;`,
    ),
    split = env.compile(
      'b,m',
      `const n=b.length,o=[];let a=0,c,e=0;for(let i=0;i<n&&o.length<m;){c=b[i];if(${test}){o.push(co(b,a,i));e=1;${skipMatch}a=i;}else i++;}if(o.length<m&&(a<n||e))o.push(co(b,a,n));return o.length?o:[b];`,
    );
  return matchAll && replaceConst && split
    ? { kind: OPS_BYTES, matchAll, replaceConst, split }
    : null;
}

/** Replaces every match of a class (or, with isPlus, of its runs) in a string. */
function compileReplaceOps(cls, isPlus) {
  const isAscii = isAsciiFoldClass(cls);
  if (!testableByUnit(cls, false) || !(isPlus || isAscii))
    return isPlus && !hasCodePoint(cls, 0xfffd) && !rangesIntersect(cls, SURROGATES)
      ? { kind: OPS_REPLACE, replaceWith: makeWideReplace(cls), replaceFn: null }
      : null;
  const env = new Environment(),
    test = classTest('c', cls, false, env);
  if (!test) return null;
  const skipMatch = isPlus ? `while(++i<n){c=s.charCodeAt(i);if(!(${test}))break;}` : 'i++;',
    replaceFn = env.compile(
      's,fn,fR',
      `${DECLARE_N}let o='',l=0,c,h=0,y=0;for(let i=0;i<n;){c=s.charCodeAt(i);if(${test}){h=1;const a=i;${skipMatch}let r=Reflect.apply(fn,globalThis,[s.slice(a,i),a,s]),g=s.slice(l,a);${REPLACER_RESULT_CODE}o+=g+r;l=i;}else i++;}return h?${REPLACER_END_CODE}:s;`,
    ),
    replaceSlices =
      isAscii &&
      env.compile(
        's,rp',
        `${DECLARE_N}let c,o='',l=0;for(let i=0;i<n;){c=s.charCodeAt(i);if(${test}){o+=s.slice(l,i)+rp;${skipMatch}l=i;}else i++;}return l===0?s:o+s.slice(l);`,
      ),
    replaceWith = replaceSlices ? makeAsciiReplace(cls, isPlus, replaceSlices) : null;
  return replaceWith || replaceFn ? { kind: OPS_REPLACE, replaceWith, replaceFn } : null;
}

// For a string that V8 stores as one byte per character this regular expression fails at once.
const HAS_WIDE_CHAR = /[^\x00-\xff]/,
  REPLACE_CHUNK = 1 << 16;

/**
 * (replacement) => (text) => the text with every match replaced. A text without wide characters is
 * written into a buffer and compacted there, which is about twice as fast as to put it together
 * from slices.
 */
function makeAsciiReplace(cls, isPlus, replaceSlices) {
  const env = new Environment(),
    test = classTest('c', cls, true, env),
    // From u[i] to u[e] into the start of u. Returns the new length, or -1 if nothing matches.
    compact = env.compile(
      'u,i,e,rp',
      `const rl=rp.length,r0=rl>0?rp.charCodeAt(0):0;let w=0,h=0,c;while(i<e){c=u[i];if(${test}){h=1;if(rl===1)u[w++]=r0;else for(let k=0;k<rl;k++)u[w++]=rp.charCodeAt(k);${isPlus ? `while(++i<e){c=u[i];if(!(${test}))break;}` : 'i++;'}}else{u[w++]=c;i++;}}return h?w:-1;`,
    ),
    table = classTable(cls);
  return (replacement) => {
    if (!compact || replacement.length > 4 || HAS_WIDE_CHAR.test(replacement))
      return (text) => replaceSlices(text, replacement);
    const growth = Math.max(1, replacement.length),
      chunkSize = Math.floor(REPLACE_CHUNK / growth);
    return (text) => {
      const len = text.length;
      if (len < 24 || HAS_WIDE_CHAR.test(text)) return replaceSlices(text, replacement);
      let out = '',
        isInRun = false;
      for (let at = 0; at < len; at += chunkSize) {
        const chunk = len <= chunkSize ? text : text.slice(at, at + chunkSize),
          size = chunk.length,
          // Behind what the longest result needs, so that writing never overtakes reading.
          end = size * growth,
          start = end - size,
          buf = getScratch(end);
        buf.latin1Write(chunk, start, size);
        let from = start;
        if (isInRun) while (from < end && table[buf[from]]) from++;
        isInRun = isPlus && table[buf[end - 1]] === 1;
        const written = compact(buf, from, end, replacement);
        if (written >= 0) out += buf.latin1Slice(0, written);
        else out += from === start ? chunk : buf.latin1Slice(from, end);
      }
      return out;
    };
  };
}

/** (replacement) => (text) => the text with the runs of a class replaced; for any class. */
function makeWideReplace(cls) {
  // One table for each 256 code units that occur.
  const pages = new Array(256).fill(null),
    makePage = (page) => {
      const table = new Uint8Array(256);
      for (let i = 0; i < 256; i++) if (hasCodePoint(cls, (page << 8) + i)) table[i] = 1;
      return (pages[page] = table);
    },
    asciiPage = makePage(0);
  /** The units of the character at a position if it is in the class, else 0. */
  const unitsAt = (text, at, len) => {
    const code = text.charCodeAt(at);
    if (code < 256) return asciiPage[code];
    if (code < 0xd800 || code >= 0xe000)
      return (pages[code >> 8] ?? makePage(code >> 8))[code & 255];
    if (code < 0xdc00 && at + 1 < len) {
      const low = text.charCodeAt(at + 1);
      if (low >= 0xdc00 && low < 0xe000)
        return hasCodePoint(cls, ((code - 0xd800) << 10) + low - 0xdc00 + 0x10000) ? 2 : 0;
    }
    return 0;
  };
  return (replacement) => (text) => {
    const len = text.length;
    let out = '',
      copied = 0;
    for (let i = 0; i < len;) {
      let units = unitsAt(text, i, len);
      if (!units) {
        // The second half of a pair is never in the class, so it needs no step of its own.
        i++;
        continue;
      }
      out += text.slice(copied, i) + replacement;
      do i += units;
      while (i < len && (units = unitsAt(text, i, len)));
      copied = i;
    }
    return copied === 0 ? text : out + text.slice(copied);
  };
}

// A native RegExp reads the rest of a run again from every start in it. For runs of at least this
// length the scanner is faster also where there are many matches.
const LONG_RUN = 8;

// ---- generated scanners: a run of one class -----------------------------------------------------

/** The parts of \b?class{min,max}\b? with min >= 2, and the capture group around it or 0; or null. */
function repeatRun(node) {
  const parts = node.op === OP_CONCAT ? node.subs : [node],
    wordLeft = parts[0]?.op === OP_WORD_BOUNDARY,
    from = wordLeft ? 1 : 0,
    wordRight = parts.length > from && parts.at(-1).op === OP_WORD_BOUNDARY;
  if (parts.length - (wordRight ? 1 : 0) !== from + 1) return null;
  const group = parts[from].op === OP_CAPTURE ? parts[from].min : 0,
    repeat = group ? parts[from].subs[0] : parts[from];
  if (repeat.op !== OP_REPEAT || repeat.min < 2) return null;
  const { min, max } = repeat,
    [sub] = repeat.subs;
  if (sub.op !== OP_CLASS && sub.op !== OP_LITERAL) return null;
  const cls = classOfNode(sub),
    hasBoundary = wordLeft || wordRight,
    isLazy = isNonGreedy(repeat);
  // To leap over a text pays only from four characters on, but for a class with all of Unicode
  // the other ways are so slow that it always does.
  if (
    min < 4 &&
    (hasBoundary || isAsciiFoldClass(cls) || !testableByUnit(cls, false) || max >= 0 || isLazy)
  )
    return null;
  if (hasBoundary && !isSubclass(cls, WORD_RANGES)) return null;
  return { cls, min, max, wordLeft, wordRight, isLazy, group };
}

const countCodePoints = (text, from, to) => {
  let count = 0;
  for (let k = from; k < to; k++) {
    count++;
    if (k + 1 < to && splitsPair(text, k + 1)) k++;
  }
  return count;
};

/** (text) => whether a line has at least min characters. */
const makeLongLineTest = (min) => (text) => {
  // A character has one or two units, so they need counting only between min and 2 * min.
  const isLongLine = (from, to) =>
    to - from >= min && (to - from >= min * 2 || countCodePoints(text, from, to) >= min);
  let lineStart = 0,
    lineEnd;
  while ((lineEnd = text.indexOf('\n', lineStart)) >= 0) {
    if (isLongLine(lineStart, lineEnd)) return true;
    lineStart = lineEnd + 1;
  }
  return isLongLine(lineStart, text.length);
};

/**
 * A run scanner returns [start, end] or null from find and findBytes. A group,
 * if present, spans the match. Some scanners also collect or replace all matches directly.
 * Returns { test, testOnly } for a test alone, or null if no scanner applies.
 */
function makeRunScanner(run) {
  const { cls, wordLeft, wordRight } = run;
  if (isAllBut(cls, 10) && !wordLeft && !wordRight)
    return { test: makeLongLineTest(run.min), testOnly: true };
  const isAsciiFold = isAsciiFoldClass(cls),
    // Every character outside of ASCII is in the class, except maybe U+017F and U+212A.
    isWide = !isAsciiFold && testableByUnit(cls, false);
  if (!isWide && cls.at(-1) >= 256) return null;
  const find = compileRunScanner(run, isWide, false, false);
  if (!find) return null;
  const open =
    run.max < 0 && !run.isLazy && !wordLeft && !wordRight && cls.at(-1) < 128 && run.min >= LONG_RUN
      ? makeOpenRun(run, find)
      : null;
  return {
    find: open?.find ?? find,
    matchAll: open?.matchAll,
    replaceAll: open?.replaceAll,
    test: compileRunScanner(run, isWide, false, true),
    findBytes: !isWide && cls.at(-1) < 128 ? compileRunScanner(run, isWide, true, false) : null,
    testOnly: false,
    group: run.group,
    min: run.min,
  };
}

// When runs are dense, check the minimum, extend the run and take its padding in
// one sticky match. Checking classes in blocks avoids a counter per character
// without asking V8 to compile hundreds of copies for a large minimum.
function makeOpenRun({ cls, min, tail }, find) {
  const atom = classSource(cls, false, false),
    block = 32,
    blocks = Math.floor(min / block),
    required =
      blocks < 2
        ? atom.repeat(min)
        : `(?:${atom.repeat(block)}){${blocks}}${atom.repeat(min % block)}`,
    padding = tail ? `${escapeChar(tail.code, false)}{0,${tail.max}}` : '',
    rx = new RegExp(required + atom + '*' + padding, 'y'),
    table = classTable(cls, 128);

  // Collect or replace in the scan itself, without allocating bounds per match.
  function scan(s, from, matches, replacement) {
    let out = '',
      p = from;
    while (p + min <= s.length) {
      // A miss at the end of the first window rules out every start through it.
      const q = p + min - 1;
      let a = p,
        b;
      if (table[s.charCodeAt(q)] === 1) {
        // Try the next run immediately or after a single separator.
        if (table[s.charCodeAt(a)] !== 1) a++;
        rx.lastIndex = a;
        if (rx.test(s)) b = rx.lastIndex;
      } else a = q;
      // Never restart the RegExp at each character of a short run.
      if (b === undefined) {
        const bounds = find(s, a + 1);
        if (!bounds) break;
        a = bounds[0];
        b = bounds[1];
      }
      if (matches) matches.push(s.slice(a, b));
      else if (replacement !== undefined) out += s.slice(p, a) + replacement;
      else return [a, b];
      p = b;
    }
    if (replacement !== undefined) return p ? out + s.slice(p) : s;
    return matches;
  }
  return {
    find: tail ? (text, from = 0) => scan(text, from, null) : find,
    matchAll: (text) => scan(text, 0, []),
    replaceAll: (text, rep) => scan(text, 0, null, rep),
  };
}

/**
 * Looks at every min-th character only: a run of min characters cannot lie between two of them.
 * Where one is in the class, it looks backwards for the start of the run and then forwards.
 */
function compileRunScanner(run, isWide, isBytes, isTest) {
  const { cls, min, max, wordLeft, wordRight, isLazy } = run,
    env = new Environment(),
    test = classTest('c', cls, isBytes, env),
    read = (at) => (isBytes ? `s[${at}]` : `s.charCodeAt(${at})`);
  if (!test) return null;

  // q is the earliest possible last character of a run of min characters.
  const steps = min >= 8 ? 8 : 4;
  let leaps = `const nu=n-${min * (steps - 1)};for(;q<nu;){c=${read('q')};`;
  for (let k = 1; k < steps; k++) leaps += `if(!(${test})){c=${read(`q+${min * k}`)};`;
  leaps += `if(!(${test})){q+=${min * steps};continue;}q+=${min * (steps - 1)};`;
  for (let k = steps - 2; k >= 1; k--) leaps += `}else q+=${min * k};`;
  leaps += '}';

  // A miss at a-1 rules out every end before a+min-1. Only extend to the right after the window
  // passes. Wide classes still need to count code points.
  // OR is a cheap conservative check: a value below 0xd800 rules out every surrogate.
  const accumulate = isWide ? 'high|=c;' : '',
    backwards = `${isWide ? 'let high=c;' : ''}while(a>q-${min - 1}){c=${read('a-1')};if(!(${test}))break;${accumulate}a--;}if(a>q-${min - 1}){q=a+${min - 1};continue;}`;

  // Global searches resume at the end of the previous match. Do not scan the rest of a long run
  // again for every fixed-width or lazy match. For a test a full window is enough, unless the
  // boundary on the right still has to be checked.
  const isWindowEnough = isTest && !wordRight;
  let limit = isLazy || isWindowEnough ? min : max;
  if (wordRight) limit = -1;
  const onHit = isTest
    ? 'return true;'
    : `return[${wordRight && !wordLeft && max >= 0 ? `Math.max(a,b-${max})` : 'a'},b];`;

  let onCandidate = `let a=q,b=q+1;${backwards}`;
  if (wordLeft && limit >= 0)
    onCandidate += `if(a>0&&(${wordTestOf(read('a-1'))})){while(b<n){c=${read('b')};if(!(${test}))break;b++;}q=b+${min};continue;}`;
  if (!isWindowEnough || isWide) {
    if (!isWindowEnough) {
      const end = limit >= 0 ? `Math.min(n,a+${limit})` : 'n';
      onCandidate += `const stop=${end};while(b<stop){c=${read('b')};if(!(${test}))break;${accumulate}b++;}`;
    }
    if (isWide && limit >= 0) {
      // Only a surrogate pair can make a window of units too short, or put its end
      // inside a character. Recheck that run at its known start, in code points.
      env.add('wide', new RegExp(`${classSource(cls, true, false)}{${min},${limit}}`, 'yu'));
      onCandidate += `if(high>=0xd800){wide.lastIndex=a;if(!wide.test(s)){q=b+${min - 1};continue;}b=wide.lastIndex;}`;
    } else if (isWide) {
      env.add('count', countCodePoints);
      onCandidate += `if(high>=0xd800&&b-a<${min * 2}&&count(s,a,b)<${min}){q=b+${min};continue;}`;
    }
    const failures = [`b-a<${min}`];
    if (wordLeft && limit < 0) failures.push(`(a>0&&(${wordTestOf(read('a-1'))}))`);
    if (wordRight) failures.push(`(b<n&&(${wordTestOf(read('b'))}))`);
    if (wordRight && wordLeft && max >= 0) failures.push(`b-a>${max}`);
    onCandidate += `if(${failures.join('||')}){q=b+${min};continue;}`;
  }
  if (run.tail && !isTest) {
    const { code, max } = run.tail;
    onCandidate += `const end=Math.min(n,b+${max});while(b<end&&${read('b')}===${code})b++;`;
  }
  onCandidate += onHit;

  return env.compile(
    isTest ? 's' : 's,p=0',
    `${DECLARE_N}let c${wordLeft || wordRight ? ',_w' : ''}${isTest ? ',p=0' : ''},q=p+${min - 1};${leaps}${onCandidate}}for(;q<n;){c=${read('q')};if(!(${test})){q+=${min};continue;}${onCandidate}}return ${isTest ? 'false' : 'null'};`,
  );
}

// Shift-and keeps one bit per position of the pattern in a 32-bit integer.
const MAX_SHIFT_AND_WIDTH = 31,
  // A pattern with a character as rare as this is found faster by a search for that character.
  RARE_FREQUENCY = 30;

/** A scanner as from makeRunScanner for a short sequence of ASCII classes, like \d\d:\d\d. */
function makeShiftAndScanner(node) {
  const parts = node.op === OP_CONCAT ? node.subs : [node];
  let masks = null,
    width = 0,
    hasClass = false;
  for (const part of parts) {
    const isRepeated = part.op === OP_REPEAT && part.min === part.max,
      atom = isRepeated ? part.subs[0] : part;
    if (!isOneChar(atom)) return null;
    if (atom.op === OP_LITERAL && charFrequency(atom.codePoint) <= RARE_FREQUENCY) return null;
    const cls = classOfNode(atom);
    if (cls.at(-1) >= 128) return null;
    if (cls.length > 2 || cls[0] !== cls[1]) hasClass = true;
    masks ??= new Int32Array(128);
    for (let k = isRepeated ? part.min : 1; k > 0; k--, width++) {
      if (width >= MAX_SHIFT_AND_WIDTH) return null;
      for (let i = 0; i < cls.length; i += 2)
        for (let code = cls[i]; code <= cls[i + 1]; code++) masks[code] |= 1 << width;
    }
  }
  if (width < 2 || !hasClass || caseInsensitiveLiteral(node)) return null;
  const lastBit = 1 << (width - 1);
  const find = (text, from) => {
    let state = 0;
    for (let i = from, len = text.length; i < len; i++) {
      const code = text.charCodeAt(i);
      state = ((state << 1) | 1) & (code < 128 ? masks[code] : 0);
      if (state & lastBit) return [i - width + 1, i + 1];
    }
    return null;
  };
  return {
    find,
    test: (text) => find(text, 0) !== null,
    findBytes: null,
    testOnly: false,
    group: 0,
    min: 0,
  };
}

/** The shortest of runs of the same class, which decides whether any of them matches; or null. */
function shortestRunOf(branches) {
  let shortest = null;
  for (const branch of branches) {
    const run = repeatRun(branch);
    if (!run || run.wordLeft || run.wordRight || run.min < 4) return null;
    if (shortest && !sameRanges(shortest.cls, run.cls)) return null;
    if (!shortest || run.min < shortest.min) shortest = run;
  }
  return { ...shortest, max: -1, isLazy: false };
}

/** A greedy ASCII run never needs to give characters back to optional padding. */
function paddedRun(node) {
  if (node.op !== OP_CONCAT || node.subs.length !== 2) return null;
  const [head, tail] = node.subs;
  if (head.op !== OP_REPEAT || !isRepeatOp(tail.op) || isNonGreedy(tail)) return null;
  const [min, max] = repeatBounds(tail),
    atom = tail.subs[0];
  if (min || max <= 0 || atom.op !== OP_LITERAL || atom.codePoint >= 128) return null;
  const run = repeatRun(head);
  if (!run || run.min < LONG_RUN || run.max >= 0 || run.isLazy || run.cls.at(-1) >= 128)
    return null;
  return { ...run, tail: { code: atom.codePoint, max } };
}

// In a[ab]{40}, one short run rules out every a in it. For global match() find
// its end once, even if it holds many matches. A single exec must instead stop
// at the first complete window, since the caller may resume there.
function prefixedRun(node) {
  if (node.op !== OP_CONCAT || node.subs.length !== 2) return null;
  const [head, repeat] = node.subs;
  if (
    head.op !== OP_LITERAL ||
    repeat.op !== OP_REPEAT ||
    repeat.min !== repeat.max ||
    repeat.min < LONG_RUN ||
    !isOneChar(repeat.subs[0])
  )
    return null;
  const cls = classOfNode(repeat.subs[0]);
  if (cls.at(-1) >= 128 || !hasCodePoint(cls, head.codePoint)) return null;
  const first = fromCharCode(head.codePoint),
    width = repeat.min + 1,
    stop = new RegExp(classSource(negateRanges(cls), false, false), 'g'),
    rest = new RegExp(`${classSource(cls, false, false)}{0,${repeat.min}}`, 'y');
  const scan = (text, from = 0, out = null) => {
    let end = 0;
    for (let a = from; (a = text.indexOf(first, a)) >= 0;) {
      if (a >= end) {
        if (out) {
          stop.lastIndex = a + 1;
          end = stop.test(text) ? stop.lastIndex - 1 : text.length;
        } else {
          rest.lastIndex = a + 1;
          rest.test(text);
          end = rest.lastIndex;
        }
      }
      if (end - a < width) a = end + 1;
      else if (!out) return [a, a + width];
      else {
        out.push(text.slice(a, a + width));
        a += width;
      }
    }
    return out;
  };
  return {
    find: scan,
    matchAll: (text) => scan(text, 0, []),
    test: (text) => scan(text) !== null,
    findBytes: null,
    testOnly: false,
    group: 0,
    min: width,
  };
}

/** The scanner for a pattern that is one run, or a short sequence of classes; or null. */
function makeRunFinder(node, testOnly) {
  if (!testOnly) {
    const run = repeatRun(node) ?? paddedRun(node);
    if (!run) return prefixedRun(node) ?? makeShiftAndScanner(node);
    return run.group && run.min < LONG_RUN ? null : makeRunScanner(run);
  }
  const inner = uncapture(node),
    run = (inner.op === OP_ALTERNATE && shortestRunOf(inner.subs)) || repeatRun(inner);
  return run ? makeRunScanner(run) : null;
}

// ---- generated matchers -------------------------------------------------------------------------
//
// For a sequence of characters and greedy loops of classes, where every loop can take all it gets
// without going back. The matcher starts at the end of the text or at a required literal.

// In a list of nodes these stand for where a capture group begins and ends.
const OPEN_MARK = 90,
  CLOSE_MARK = 91;
const isMark = (token) => token.op === OPEN_MARK || token.op === CLOSE_MARK,
  withoutMarks = (tokens) => tokens.filter((token) => !isMark(token));

/** Adds the parts of a pattern to a flat list, with short repeats of a sequence written out. */
function tokenize(node, out, keepCaps) {
  if (node.op === OP_CONCAT) for (const sub of node.subs) tokenize(sub, out, keepCaps);
  else if (node.op === OP_CAPTURE) {
    if (keepCaps) out.push({ op: OPEN_MARK, min: node.min });
    tokenize(node.subs[0], out, keepCaps);
    if (keepCaps) out.push({ op: CLOSE_MARK, min: node.min });
  } else if (
    node.op === OP_REPEAT &&
    node.min === node.max &&
    node.min >= 2 &&
    node.min <= 4 &&
    node.subs[0].op === OP_CONCAT &&
    !containsOp(node.subs[0], OP_CAPTURE)
  ) {
    for (let k = 0; k < node.min; k++) tokenize(node.subs[0], out, keepCaps);
  } else out.push(node);
}

/** Group k is what lies between the variables ak and bk, which this code sets. */
const markCode = (token, value) => `${token.op === OPEN_MARK ? 'a' : 'b'}${token.min}=${value};`;

/** Returns the array that exec() gives its caller. */
const returnMatchCode = ({ groupCount, groupNames, isBytes }, start, end) => {
  const slice = (from, to) => (isBytes ? `co(s,${from},${to})` : `s.slice(${from},${to})`),
    items = [slice(start, end)];
  for (let k = 1; k <= groupCount; k++) items.push(slice(`a${k}`, `b${k}`));
  const properties = groupNames.map(([name, index]) => {
      // As a plain key __proto__ would set the prototype.
      const isPlainKey = name !== '__proto__' && JS_IDENTIFIER.test(name);
      return `${isPlainKey ? name : `[${JSON.stringify(name)}]`}:r[${index}]`;
    }),
    groups = groupNames.length ? `{__proto__:null,${properties.join(',')}}` : 'undefined';
  return `const r=[${items.join(',')}];r.index=${start};r.input=s;r.groups=${groups};return r;`;
};

/**
 * Writes code that moves a variable over tokens, to the right (at most to n) or, for tokens in
 * reverse order, to the left (at most to p). Nothing is ever given back, so write() fails for a
 * loop that could take what a later token needs.
 */
class SequenceWriter {
  /**
   * @param pos the name of the variable
   * @param onFail the code for a text that does not match
   * @param pivotCode the first unit of the literal from which the tokens start, or -1
   */
  constructor(spec, env, { pos, isBackward, onFail, pivotCode }) {
    this.isBytes = spec.isBytes;
    this.keepCaps = spec.groupCount > 0;
    this.env = env;
    this.pos = pos;
    this.isBackward = isBackward;
    this.onFail = onFail;
    this.pivotCode = pivotCode;
    this.hasPivot = pivotCode >= 0;

    this.code = '';
    this.minLen = 0;
    this.usesWordTemp = false;
    // The test for the first character, if there must be one.
    this.firstTest = null;
    this._openLoops = 0;
    this._previousClass = null;
  }

  read(at) {
    return this.isBytes ? `s[${at}]` : `s.charCodeAt(${at})`;
  }
  /** Moves over one character that passes a test. */
  step(test) {
    const { pos, onFail } = this;
    return this.isBackward
      ? `if(${pos}<=p){${onFail}}c=${this.read(pos + '-1')};if(!(${test})){${onFail}}${pos}--;`
      : `if(${pos}>=n){${onFail}}c=${this.read(pos)};if(!(${test})){${onFail}}${pos}++;`;
  }

  write(tokens) {
    return tokens.every((token, index) => {
      if (isMark(token)) {
        this.code += markCode(token, this.pos);
        return true;
      }
      const rest = withoutMarks(tokens.slice(index + 1));
      return (
        this.writeJumpToDelimiter(token, index, rest) ||
        this.writeChar(token, index) ||
        this.writeWordBoundary(token, rest) ||
        this.writeOptionalChar(token, index, rest) ||
        this.writeLoop(token, index, rest)
      );
    });
  }

  /** [^"]*" at the end of the pattern */
  writeJumpToDelimiter(token, index, rest) {
    if (
      this.isBackward ||
      this.isBytes ||
      !this.hasPivot ||
      token.op !== OP_STAR ||
      !isGreedyLoop(token) ||
      token.subs[0].op !== OP_CLASS ||
      rest.length !== 1 ||
      rest[0].op !== OP_LITERAL ||
      rest[0].codePoint >= 128 ||
      !isAllBut(token.subs[0].ranges, rest[0].codePoint)
    )
      return false;
    const { pos } = this,
      delimiter = JSON.stringify(fromCharCode(rest[0].codePoint));
    // A missing final delimiter rules out all later pivots, too.
    this.code += `const _d${index}=s.indexOf(${delimiter},${pos});if(_d${index}<0)break pivots;${pos}=_d${index};`;
    return true;
  }

  writeChar(token, index) {
    const { pos, isBackward, isBytes, onFail } = this;
    if (token.op === OP_LITERAL && token.codePoint < (isBytes ? 256 : 0xd800)) {
      this.code += isBackward
        ? `if(${pos}<=p||${this.read(pos + '-1')}!==${token.codePoint}){${onFail}}${pos}--;`
        : `if(${pos}>=n||${this.read(pos)}!==${token.codePoint}){${onFail}}${pos}++;`;
    } else if (
      token.op === OP_CLASS &&
      (isBytes ? token.ranges.at(-1) < 128 : isAsciiFoldClass(token.ranges))
    ) {
      const test = classTest('c', token.ranges, isBytes, this.env);
      if (!test) return false;
      if (!isBackward && !index) this.firstTest = test;
      this.code += this.step(test);
    } else return false;
    this._previousClass = classOfNode(token);
    this.minLen++;
    return true;
  }

  writeWordBoundary(token, rest) {
    if (token.op !== OP_WORD_BOUNDARY || !this.hasPivot || (this.isBackward && rest.length))
      return false;
    const { pos } = this;
    this.usesWordTemp = true;
    this.code += `if((${pos}>0&&(${wordTestOf(this.read(pos + '-1'))}))===(${pos}<n&&(${wordTestOf(this.read(pos))}))){${this.onFail}}`;
    return true;
  }

  /** s?:// or \bs?:// */
  writeOptionalChar(token, index, rest) {
    if (
      token.op !== OP_QUEST ||
      !this.hasPivot ||
      !this.isBackward ||
      token.subs[0].op !== OP_LITERAL ||
      token.subs[0].codePoint >= 128
    )
      return false;
    const { codePoint } = token.subs[0],
      // Between two word characters is no boundary: to leave the optional one out cannot help.
      isBeforeBoundary =
        rest.length === 1 &&
        rest[0].op === OP_WORD_BOUNDARY &&
        index === 0 &&
        isWordChar(this.pivotCode) &&
        isWordChar(codePoint);
    if (rest.length && !isBeforeBoundary) return false;
    const { pos } = this;
    this.code += `if(${pos}>p&&${this.read(pos + '-1')}===${codePoint})${pos}--;`;
    return true;
  }

  writeLoop(token, index, rest) {
    if (
      (token.op !== OP_PLUS && token.op !== OP_STAR && token.op !== OP_REPEAT) ||
      isNonGreedy(token)
    )
      return false;
    const { pos, isBackward, isBytes, hasPivot, onFail } = this,
      group = !hasPivot && isBackward && token.subs[0].op === OP_CAPTURE ? token.subs[0] : null,
      sub = group ? group.subs[0] : token.subs[0];
    if (!isOneChar(sub)) return false;
    const cls = classOfNode(sub),
      [min, max] = repeatBounds(token);
    if (!this.canTakeAll(token, cls, rest)) return false;
    // A character outside of ASCII may have two units, which count as one for a limit.
    if (!testableByUnit(cls, isBytes)) return false;
    if (!isBytes && (min > 1 || max > 0) && !isAsciiFoldClass(cls)) return false;
    const test = classTest('c', cls, isBytes, this.env);
    if (!test) return false;

    if (group && this.keepCaps) {
      // The last iteration must exist and occupy exactly one unit.
      if (!min || (!isBytes && !isAsciiFoldClass(cls))) return false;
      this.code += `b${group.min}=${pos};a${group.min}=${pos}-1;`;
    }
    if (!isBackward && !index && min >= 1) this.firstTest = test;

    if (min === max && min <= 6 && !group) {
      if (isBackward && hasPivot)
        this.code +=
          `if(${pos}-${min}<p){${onFail}}` +
          `c=${this.read('--' + pos)};if(!(${test})){${onFail}}`.repeat(min);
      else this.code += this.step(test).repeat(min);
    } else if (isBackward) {
      this.code += `const e${index}=${pos};while(${pos}>p${max > 0 ? `&&e${index}-${pos}<${max}` : ''}){c=${this.read(pos + '-1')};if(!(${test}))break;${pos}--;}`;
      if (min > 0) this.code += `if(e${index}-${pos}<${min}){${onFail}}`;
    } else {
      this.code += `let s${index}=${pos};while(${pos}<n${max > 0 ? `&&${pos}-s${index}<${max}` : ''}){c=${this.read(pos)};if(!(${test}))break;${pos}++;}`;
      if (min > 0) this.code += `if(${pos}-s${index}<${min}){${onFail}}`;
    }
    this._previousClass = cls;
    this.minLen += min;
    return true;
  }

  /** Whether a loop may take every character of cls that it finds, in a time that adds up to O(n). */
  canTakeAll(token, cls, rest) {
    const { isBackward, hasPivot } = this,
      [min, max] = repeatBounds(token);
    if (max < 0) this._openLoops++;
    if (isBackward) {
      // A shorter run may expose a word boundary that the longest run misses.
      if (
        min !== max &&
        rest.some((part) => part.op === OP_WORD_BOUNDARY) &&
        rest.every(canBeEmpty) &&
        (!min || trailingWordKind(token.subs[0]) < 0)
      )
        return false;
      if (hasPivot ? max < 0 && this._openLoops > 1 : this.touchesPrevious(cls)) return false;
    } else if (max < 0) {
      // Else each pivot inside a run would lead to a new look at the rest of the run.
      if (this._openLoops > 2 || (rest.length && hasCodePoint(cls, this.pivotCode))) return false;
    }
    if (!rest.length) return true;
    const budget = { n: 200 },
      next = isBackward
        ? last(tree(OP_CONCAT, 0, rest.toReversed()), [], budget)
        : first(tree(OP_CONCAT, 0, rest), ANY_CHAR, trailingWordKind(token), budget);
    return !rangesIntersect(cls, next);
  }
  touchesPrevious(cls) {
    return this._previousClass !== null && rangesIntersect(cls, this._previousClass);
  }
}

// What compileMatcherJS returns, by kind. A match is the array that exec() gives its caller.
const JS_FIND_AT_END = 1, // { test, find }: the pattern ends at $; find returns the start or -1
  JS_EXEC_AT_END = 2, // { exec }: the same with groups; exec returns a match or null
  JS_BOUNDS = 3, // { find }: find returns [start, end] or null
  JS_PIVOT = 4, // { test, find, replaceConst }: around a required literal; find as above
  JS_PIVOT_EXEC = 5, // { exec, makeReplace, replaceFn }: the same with groups; exec as above
  JS_TEST = 6; // { test }

// Avoid quadratic suffix analysis and giant generated functions for long patterns.
const MAX_TOKENS = 256;

/** @param spec { groupCount, groupNames, isBytes }; without groups only the bounds are wanted */
function compileMatcherJS(re, spec, withPivot) {
  if (
    !codegenEnabled() ||
    containsOp(re, OP_ANY_BYTE) ||
    containsOp(re, OP_BEGIN_LINE) ||
    containsOp(re, OP_END_LINE) ||
    containsOp(re, OP_NO_WORD_BOUNDARY)
  )
    return null;
  const keepCaps = spec.groupCount > 0,
    tokens = [];
  tokenize(re, tokens, keepCaps);
  if (tokens.length > MAX_TOKENS) return null;
  if (tokens.at(-1).op === OP_END_TEXT && tokens[0].op !== OP_BEGIN_TEXT) {
    const found = compileEndAnchored(tokens, spec);
    if (found) return found;
  }
  const isAnchored = anchoredAtStart(re) || anchoredAtEnd(re);
  if (!spec.isBytes && !keepCaps) {
    const found = compileTextShapes(tokens, isAnchored);
    if (found) return found;
  }
  return withPivot && !isAnchored ? compileAroundPivot(tokens, spec) : null;
}

/** The names that the code for a pattern with groups needs besides the tables of its classes. */
function environmentFor({ groupCount, isBytes }) {
  const env = new Environment();
  if (isBytes && groupCount > 0) env.add('co', copyOf);
  return env;
}

const declareGroupsCode = ({ groupCount }) =>
  groupCount
    ? `let ${Array.from({ length: groupCount }, (_, k) => `a${k + 1}=-1,b${k + 1}=-1`).join(',')};`
    : '';

/** Reads a pattern with $ at its end backwards from the end of the text. */
function compileEndAnchored(tokens, spec) {
  const keepCaps = spec.groupCount > 0,
    env = environmentFor(spec),
    writer = new SequenceWriter(spec, env, {
      pos: 'i',
      isBackward: true,
      onFail: keepCaps ? RETURN_NULL : 'return -1;',
      pivotCode: -1,
    });
  if (writer.write(tokens.slice(0, -1).reverse())) {
    if (keepCaps) {
      const exec = env.compile(
        's,p=0',
        `${DECLARE_N}let i=n,c;${declareGroupsCode(spec)}${writer.code}${returnMatchCode(spec, 'i', 'n')}`,
      );
      if (exec) return { kind: JS_EXEC_AT_END, exec };
    } else {
      const find = env.compile('s,p=0', `let i=s.length,c;${writer.code}return i;`);
      if (find)
        return { kind: JS_FIND_AT_END, test: (text, from = 0) => find(text, from) >= 0, find };
    }
  }
  return spec.isBytes || keepCaps ? null : compileCharBeforeRunAtEnd(tokens);
}

/** A test for [a-z][a-z0-9]+$: one of the first class anywhere in the run at the end. */
function compileCharBeforeRunAtEnd(tokens) {
  if (tokens.length !== 3 || tokens[0].op !== OP_CLASS) return null;
  const [{ ranges: cls }, loop] = tokens,
    loopCls = classOfLoop(loop, OP_PLUS);
  if (!loopCls || !isAsciiFoldClass(cls) || !isAsciiFoldClass(loopCls) || !isSubclass(cls, loopCls))
    return null;
  const env = new Environment(),
    firstTest = classTest('c', cls, false, env),
    loopTest = classTest('c', loopCls, false, env),
    test = env.compile(
      's',
      `${DECLARE_N}if(n<2)${RETURN_FALSE}let c=s.charCodeAt(n-1);if(!(${loopTest}))${RETURN_FALSE}for(let i=n-2;i>=0;i--){c=s.charCodeAt(i);if(${firstTest})return true;if(!(${loopTest}))${RETURN_FALSE}}${RETURN_FALSE}`,
    );
  return test && { kind: JS_TEST, test };
}

/** Matchers for a few common shapes of patterns without groups; or null. */
function compileTextShapes(tokens, isAnchored) {
  if (tokens.length === 3) {
    const find = compileRunWithTail(tokens) ?? (isAnchored ? null : compileWordsBefore(tokens));
    if (find) return { kind: JS_BOUNDS, find };
  }
  if (isAnchored) return null;
  const test =
    (tokens.length === 2 && compilePairTest(tokens)) ||
    (tokens.length === 5 && compileTwoIslandsTest(tokens));
  return test ? { kind: JS_TEST, test } : null;
}

/**
 * [a-z.]+\.[a-z.]{3}: finds a whole run of the class and in it the last place for the rest. After
 * a match no other can start in the same run, so each run is read at most twice.
 */
function compileRunWithTail([lead, literal, tail]) {
  const cls = classOfLoop(lead, OP_PLUS) ?? classOfLoop(lead, OP_STAR);
  if (
    !cls ||
    !isGreedyLoop(lead) ||
    literal.op !== OP_LITERAL ||
    literal.codePoint >= 128 ||
    tail.op !== OP_REPEAT ||
    tail.min !== tail.max ||
    tail.min < 2 ||
    tail.min > 64 ||
    tail.subs[0].op !== OP_CLASS ||
    !sameRanges(cls, tail.subs[0].ranges) ||
    !hasCodePoint(cls, literal.codePoint) ||
    !isAsciiFoldClass(cls)
  )
    return null;
  const env = new Environment(),
    test = classTest('c', cls, false, env),
    restLen = tail.min + 1,
    leadMin = lead.op === OP_PLUS ? 1 : 0;
  return env.compile(
    's,p=0',
    `${DECLARE_N}const n4=n-3;let i=p,c;while(i<n){c=s.charCodeAt(i);if(!(${test})){i++;continue;}const r0=i;i++;while(i<n4){c=s.charCodeAt(i);if(!(${test}))break;c=s.charCodeAt(i+1);if(!(${test})){i++;break;}c=s.charCodeAt(i+2);if(!(${test})){i+=2;break;}c=s.charCodeAt(i+3);if(!(${test})){i+=3;break;}i+=4;}while(i<n){c=s.charCodeAt(i);if(!(${test}))break;i++;}for(let h=i-${restLen};h>=r0+${leadMin};h--)if(s.charCodeAt(h)===${literal.codePoint})return[r0,h+${restLen}];}${RETURN_NULL}`,
  );
}

/** (?:\w+\s+){2,4}\w+: finds the literal and counts the words before it. */
function compileWordsBefore([words, lastWord, literal]) {
  if (
    literal.op !== OP_LITERAL ||
    literal.codePoint >= 128 ||
    words.op !== OP_REPEAT ||
    words.min < 2 ||
    words.max < words.min ||
    words.subs[0].op !== OP_CONCAT ||
    words.subs[0].subs.length !== 2
  )
    return null;
  const [wordCls, gapCls] = words.subs[0].subs.map((part) => classOfLoop(part, OP_PLUS)),
    lastWordCls = classOfLoop(lastWord, OP_PLUS);
  if (
    !wordCls ||
    !gapCls ||
    !lastWordCls ||
    rangesIntersect(wordCls, gapCls) ||
    hasCodePoint(wordCls, literal.codePoint) ||
    hasCodePoint(gapCls, literal.codePoint) ||
    !sameRanges(wordCls, lastWordCls)
  )
    return null;
  const env = new Environment(),
    wordTest = classTest('c', wordCls, false, env),
    gapTest = classTest('c', gapCls, false, env),
    needle = JSON.stringify(fromCharCode(literal.codePoint));
  if (!wordTest || !gapTest) return null;
  return env.compile(
    's,p=0',
    `${DECLARE_N}let c;for(let d=p;(d=s.indexOf(${needle},d))>=0;d++){let q=d;while(q>p){c=s.charCodeAt(q-1);if(!(${wordTest}))break;q--;}if(q===d)continue;let ct=0;while(ct<${words.max}&&q>p){let sp=q;while(sp>p){c=s.charCodeAt(sp-1);if(!(${gapTest}))break;sp--;}if(sp===q)break;let wp=sp;while(wp>p){c=s.charCodeAt(wp-1);if(!(${wordTest}))break;wp--;}if(wp===sp)break;q=wp;ct++;}if(ct>=${words.min})return[q,d+1];}${RETURN_NULL}`,
  );
}

/** A test for [a-z ][0-9]: two classes without a common member, of which the second is small. */
function compilePairTest([left, right]) {
  if (left.op !== OP_CLASS || right.op !== OP_CLASS) return null;
  const [cls, smallCls] = [left.ranges, right.ranges];
  if (
    !isAsciiFoldClass(cls) ||
    !isAsciiFoldClass(smallCls) ||
    rangesIntersect(cls, smallCls) ||
    smallCls.length !== 2 ||
    smallCls[1] - smallCls[0] > 12 ||
    cls.length < 4
  )
    return null;
  // Every adjacent pair has one odd index. The classes are disjoint,
  // so the odd character tells us which neighbor (if any) to check.
  const env = new Environment(),
    leftTest = classTest('c', cls, false, env),
    rightTest = classTest('c', smallCls, false, env);
  return env.compile(
    's',
    `${DECLARE_N}let c;for(let i=1;i<n;i+=2){c=s.charCodeAt(i);if(${leftTest}){if(i+1===n)break;c=s.charCodeAt(i+1);if(${rightTest})return true;}else if(${rightTest}){c=s.charCodeAt(i-1);if(${leftTest})return true;}}${RETURN_FALSE}`,
  );
}

/** A test for \d[,.]\d+[,.]\d: a run between two single characters, and the same around those. */
function compileTwoIslandsTest([before, left, run, right, after]) {
  const outerCls = classOfLoop(run, OP_PLUS);
  if (
    !outerCls ||
    [before, left, right, after].some((token) => token.op !== OP_CLASS) ||
    !sameRanges(before.ranges, outerCls) ||
    !sameRanges(before.ranges, after.ranges) ||
    !sameRanges(left.ranges, right.ranges) ||
    rangesIntersect(outerCls, left.ranges) ||
    !isAsciiFoldClass(outerCls) ||
    !isAsciiFoldClass(left.ranges)
  )
    return null;
  const env = new Environment(),
    outerTest = classTest('c', outerCls, false, env),
    innerTest = classTest('c', left.ranges, false, env);
  return env.compile(
    's',
    `${DECLARE_N}const lm=n-3;let c;for(let i=1;i<lm;i++){c=s.charCodeAt(i);if(!(${innerTest}))continue;c=s.charCodeAt(i-1);if(!(${outerTest}))continue;c=s.charCodeAt(i+1);if(!(${outerTest}))continue;let j=i+2;while(j<n){c=s.charCodeAt(j);if(!(${outerTest}))break;j++;}if(j+1<n){c=s.charCodeAt(j);if(${innerTest}){c=s.charCodeAt(j+1);if(${outerTest})return true;}}i=j;}${RETURN_FALSE}`,
  );
}

/** The runs of literals in a list of tokens, the best one to search for first. */
function literalRuns(tokens, isBytes) {
  const limit = isBytes ? 256 : 0xd800,
    isUnit = (token) => token?.op === OP_LITERAL && token.codePoint < limit,
    runs = [];
  for (let i = 0; i < tokens.length;) {
    if (!isUnit(tokens[i])) {
      i++;
      continue;
    }
    const run = { text: '', start: i, end: i, marksCode: '' };
    // Groups may begin and end inside of a run.
    while (isUnit(tokens[i]) || (i < tokens.length && isMark(tokens[i]) && isUnit(tokens[i + 1]))) {
      if (isUnit(tokens[i])) run.text += fromCharCode(tokens[i].codePoint);
      else run.marksCode += markCode(tokens[i], `a+${run.text.length}`);
      i++;
    }
    run.end = i;
    runs.push(run);
  }
  return runs.sort((a, b) => (betterPivot(a.text, b.text) ? -1 : 1));
}

/** Searches for a literal of the pattern and reads the text on both sides of each hit. */
function compileAroundPivot(tokens, spec) {
  const { isBytes } = spec,
    keepCaps = spec.groupCount > 0;
  for (const pivot of literalRuns(tokens, isBytes)) {
    const before = tokens.slice(0, pivot.start),
      after = tokens.slice(pivot.end),
      beforePlain = withoutMarks(before),
      pivotCode = charCodeAt(pivot.text, 0);
    // Without anything before it a native search is as good.
    if (!beforePlain.length && (!keepCaps || !withoutMarks(after).length)) continue;
    // Else the tokens before a hit could reach over an earlier one, again and again.
    if (beforePlain.length && hasCodePoint(alphabetOf(tree(OP_CONCAT, 0, beforePlain)), pivotCode))
      continue;
    const env = environmentFor(spec),
      onFail = 'ok=0;break;',
      left = new SequenceWriter(spec, env, { pos: 'b', isBackward: true, onFail, pivotCode }),
      right = new SequenceWriter(spec, env, { pos: 'i', isBackward: false, onFail, pivotCode });
    if (left.write(before.toReversed()) && right.write(after))
      return compilePivotFunctions(pivot, left, right, env, spec);
  }
  return null;
}

/** The text around a match (or a group of it) that a part of a replacement stands for. */
function replacementPartCode(part) {
  if (typeof part === 'string') return JSON.stringify(part);
  if (part === BEFORE_MATCH) return 's.slice(0,b)';
  if (part === AFTER_MATCH) return 's.slice(i)';
  return part ? `s.slice(a${part},b${part})` : 's.slice(b,i)';
}

function compilePivotFunctions(pivot, left, right, env, spec) {
  const { groupCount, groupNames, isBytes } = spec,
    { minLen } = left,
    pivotLen = pivot.text.length,
    pivotCode = charCodeAt(pivot.text, 0);
  let search;
  if (isBytes)
    search =
      pivotLen === 1
        ? `s.indexOf(${pivotCode},a)`
        : `${env.add('fL', makeByteFinder(pivot.text))}(s,a)`;
  else {
    const needle = JSON.stringify(pivot.text);
    search =
      pivotLen === 1
        ? `s.charCodeAt(a)===${pivotCode}?a:s.indexOf(${needle},a+1)`
        : `s.indexOf(${needle},a)`;
  }
  const precheck =
      right.firstTest && pivotLen === 1
        ? `if(a+1>=n)break;c=${right.read('a+1')};if(!(${right.firstTest})){a++;continue;}`
        : '',
    // a is where the pivot is, and the match goes from b to i.
    loop = (declarations, onMatch, onEnd) =>
      `${DECLARE_N}let c${left.usesWordTemp || right.usesWordTemp ? ',_w' : ''}${declarations};pivots:for(let a=p+${minLen};a<n;){a=${search};if(a<0)break;${precheck}let ok=1,b=a,i=a+${pivotLen};${declareGroupsCode(spec)}${pivot.marksCode}do{${left.code}${right.code}}while(0);if(ok){${onMatch}}else a++;}${onEnd}`,
    // o is the result so far, which contains the text up to l.
    replaceLoop = (replacement, isGlobal) =>
      loop(
        ",o='',l=0,p=0",
        `o+=s.slice(l,b)+${replacement};l=i;if(!${isGlobal})return o+s.slice(l);p=i;a=i+${minLen};`,
        'return l===0?s:o+s.slice(l);',
      ),
    makeReplaceConst = () => (isBytes ? null : env.compile('s,rp,gl', replaceLoop('rp', 'gl')));

  if (!groupCount) {
    const test = env.compile('s', loop(',p=0', 'return true;', RETURN_FALSE)),
      find = env.compile('s,p=0', loop('', 'return[b,i];', RETURN_NULL)),
      replaceConst = makeReplaceConst();
    return test && find && { kind: JS_PIVOT, test, find, replaceConst };
  }

  const exec = env.compile('s,p=0', loop('', returnMatchCode(spec, 'b', 'i'), RETURN_NULL));
  if (!exec) return null;
  const replaceConst = makeReplaceConst(),
    makeReplace = (parts, isGlobal) =>
      env.compile('s', replaceLoop(parts.map(replacementPartCode).join('+'), isGlobal));
  let replaceFn = null;
  if (!isBytes && !groupNames.length) {
    const groups = Array.from({ length: groupCount }, (_, k) => `s.slice(a${k + 1},b${k + 1})`);
    replaceFn = env.compile(
      's,fn,gl,fR',
      loop(
        ",o='',l=0,p=0,h=0,y=0",
        `h=1;let r=Reflect.apply(fn,globalThis,[s.slice(b,i),${groups.join(',')},b,s]),g=s.slice(l,b);${REPLACER_RESULT_CODE}o+=g+r;l=i;if(!gl)return ${REPLACER_END_CODE};p=i;a=i+${minLen};`,
        `return h?${REPLACER_END_CODE}:s;`,
      ),
    );
  }
  return {
    kind: JS_PIVOT_EXEC,
    exec,
    replaceConst,
    makeReplace: isBytes ? null : makeReplace,
    replaceFn,
  };
}

// ---- generated tests: a choice of short literals at the start or the end ------------------------

const MAX_ALTERNATIVES = 16,
  MAX_ALTERNATIVE_LEN = 24;

/**
 * A node that matches one ASCII character, maybe in both cases (isLetter), and then for k and s
 * also the character `third` that folds to it; or null.
 */
function asciiCharOf(node) {
  if (node.op === OP_LITERAL && node.codePoint < 128)
    return { code: node.codePoint, isLetter: false, third: 0 };
  if (node.op !== OP_CLASS) return null;
  const letter = bothCasesOf(node.ranges);
  if (letter >= 0) return { code: letter, isLetter: true, third: 0 };
  const folded = threeWayFoldOf(node.ranges);
  if (folded < 0) return null;
  return { code: folded, isLetter: true, third: folded === 107 ? KELVIN_SIGN : LONG_S };
}

function charTestCode(expr, { code, isLetter, third }) {
  if (!isLetter) return `${expr}===${code}`;
  const eitherCase = `(${expr}|32)===${code}`;
  return third ? `(${eitherCase}||${expr}===${third})` : eitherCase;
}

const isSameChar = (a, b) => a.code === b.code && a.isLetter === b.isLetter && a.third === b.third;

/** All the texts that a node matches, as lists of asciiCharOf; or null if these are too many. */
function expandAlternatives(node) {
  if (node.op === OP_CAPTURE) return expandAlternatives(node.subs[0]);
  if (node.op === OP_EMPTY) return [[]];
  const char = asciiCharOf(node);
  if (char) return [[char]];
  if (node.op === OP_QUEST) {
    const options = expandAlternatives(node.subs[0]);
    return options && options.length <= MAX_ALTERNATIVES / 2 ? [[], ...options] : null;
  }
  if (node.op === OP_ALTERNATE) {
    const all = [];
    for (const branch of node.subs) {
      const options = expandAlternatives(branch);
      if (!options || all.length + options.length > MAX_ALTERNATIVES) return null;
      all.push(...options);
    }
    return all;
  }
  if (node.op !== OP_CONCAT) return null;
  let all = [[]];
  for (const part of node.subs) {
    const options = expandAlternatives(part);
    if (!options || all.length * options.length > MAX_ALTERNATIVES) return null;
    all = all.flatMap((head) => options.map((tail) => [...head, ...tail]));
    if (all.some((chars) => chars.length > MAX_ALTERNATIVE_LEN)) return null;
  }
  return all;
}

/** A test for ^(?:a|b) or (?:a|b)$, also with a loop between ^ and the choice; or null. */
function compileAnchoredAlternatives(re) {
  if (!codegenEnabled() || re.op !== OP_CONCAT) return null;
  const atStart = re.subs[0].op === OP_BEGIN_TEXT,
    atEnd = re.subs.at(-1).op === OP_END_TEXT;
  if (atStart === atEnd) return null;
  const parts = atStart ? re.subs.slice(1) : re.subs.slice(0, -1),
    env = new Environment();
  let skipLeading = '';
  if (atStart && parts.length > 1) {
    const leading = classOfLoop(parts[0], OP_STAR);
    if (leading && isAsciiFoldClass(leading)) {
      parts.shift();
      const next = first(tree(OP_CONCAT, 0, parts), [], -1, { n: 200 });
      if (rangesIntersect(leading, next)) return null;
      skipLeading = skipClassCode(leading, env);
    }
  }
  const choices = expandAlternatives(parts.length === 1 ? parts[0] : tree(OP_CONCAT, 0, parts));
  if (!choices || choices.length < 2 || choices.some((chars) => !chars.length)) return null;
  return atStart
    ? compileChoiceAtStart(choices, skipLeading, env)
    : compileChoiceAtEnd(choices, env);
}

/** Moves i over a class at the start of the text. */
function skipClassCode(cls, env) {
  const test = classTest('c', cls, false, env),
    skip = `while(i<n){c=s.charCodeAt(i);if(!(${test}))break;i++;}`,
    // Spaces first, which is right for any class that has the space as its last member.
    isSpaceClass = cls.length === 6 && cls[0] === 9 && cls[5] === 32;
  return isSpaceClass
    ? `while(i<n&&s.charCodeAt(i)===32)i++;if(i<n&&s.charCodeAt(i)<32)${skip}`
    : skip;
}

function compileChoiceAtStart(choices, skipLeading, env) {
  const minLen = Math.min(...choices.map((chars) => chars.length)),
    isShared = (at) => choices.every((chars) => isSameChar(chars[at], choices[0][at])),
    charAt = (at) => `s.charCodeAt(i+${at})`;
  let prefixLen = 0;
  while (prefixLen < minLen && isShared(prefixLen)) prefixLen++;
  if (prefixLen === minLen) return null;

  // Texts that are alike are told apart soonest by where they differ first, and by their end.
  let code = `${DECLARE_N}let i=0,c;${skipLeading}if(n-i<${minLen})${RETURN_FALSE}`,
    sharedLast = -1;
  if (
    minLen > prefixLen + 1 &&
    choices.every((chars) => chars.length === minLen) &&
    isShared(minLen - 1)
  ) {
    sharedLast = minLen - 1;
    code += `if(!(${charTestCode(charAt(sharedLast), choices[0][sharedLast])}))${RETURN_FALSE}`;
  }
  code += `c=${charAt(prefixLen)};`;
  const prefixChecks = choices[0]
    .slice(0, prefixLen)
    .map((char, at) => charTestCode(charAt(at), char));
  for (const chars of choices) {
    const checks = [charTestCode('c', chars[prefixLen])];
    if (chars.length > minLen) checks.push(`n-i>=${chars.length}`);
    checks.push(...prefixChecks);
    for (let at = prefixLen + 1; at < chars.length; at++)
      if (at !== sharedLast) checks.push(charTestCode(charAt(at), chars[at]));
    code += `if(${checks.join('&&')})return true;`;
  }
  return env.compile('s', code + RETURN_FALSE);
}

function compileChoiceAtEnd(choices, env) {
  const minLen = Math.min(...choices.map((chars) => chars.length));
  let code = `${DECLARE_N}if(n<${minLen})${RETURN_FALSE}const c=s.charCodeAt(n-1);`;
  for (const chars of choices) {
    const len = chars.length,
      checks = [charTestCode('c', chars[len - 1])];
    if (len > minLen) checks.push(`n>=${len}`);
    for (let at = len - 2; at >= 0; at--)
      checks.push(charTestCode(`s.charCodeAt(n-${len - at})`, chars[at]));
    code += `if(${checks.join('&&')})return true;`;
  }
  return env.compile('s', code + RETURN_FALSE);
}

// ---- cheap checks before a search ---------------------------------------------------------------

/** For a pattern with $ at its end: (text, from) => whether the last character is possible. */
function makeEndCheck(re) {
  const lastChars = last(re, [END, END], { n: 5000 });
  if (!lastChars.length || hasCodePoint(lastChars, END)) return null;
  if (lastChars.length === 2 && lastChars[0] === lastChars[1] && lastChars[0] < 0xd800) {
    const [code] = lastChars;
    return (text, from) => text.length > from && text.charCodeAt(text.length - 1) === code;
  }
  if (lastChars.at(-1) >= 128) return null;
  const table = classTable(lastChars, 128);
  return (text, from) => {
    if (text.length <= from) return false;
    const code = text.charCodeAt(text.length - 1);
    return code < 128 && table[code] === 1;
  };
}

/** For [a-z] or [a-z]+: whether a Buffer has a byte of that range. */
function makeByteRangeTest(re) {
  const node = uncapture(re),
    { op, ranges } = node.op === OP_PLUS ? node.subs[0] : node;
  if (op !== OP_CLASS || ranges.length !== 2 || ranges[1] >= 128) return null;
  const low = ranges[0],
    span = ranges[1] - low;
  return (buf) => {
    for (let i = 0, len = buf.length; i < len; i++) if ((buf[i] - low) >>> 0 <= span) return true;
    return false;
  };
}

// ---- pivots: a required literal that a search in a long text can look for first -----------------

// What findPivot returns, by kind: the literal `lit` (or a run) and what surrounds it. `find`
// searches for the literal.
const PIVOT_TO_LINE_END = 1, // { lit }: lit[^\n]*$
  PIVOT_RUN_AT_LINE_END = 2, // { table }: class+$
  PIVOT_LINE_START_CHOICE = 3, // { lits, groups }: ^ ... (lit|lit) ...
  PIVOT_IN_LINE = 4, // { lit, find, wholeLine, prefixTable, prefixNonEmpty, suffixDelim }: ^ ... lit
  PIVOT_AFTER_RUN = 5, // { lit, table, loopNonEmpty, litNewline }: class* lit
  PIVOT_WINDOW = 6; // lit inside a bounded prefix and an optional delimiter, see execPivot

function findPivot(re, keepCaps) {
  if (anchoredAtStart(re) || anchoredAtEnd(re)) return null;
  const parts = re.op === OP_CONCAT ? re.subs : [re],
    hasGroups = keepCaps || containsOp(re, OP_CAPTURE);
  return (
    (hasGroups ? null : pivotToLineEnd(parts)) ??
    pivotRunAtLineEnd(parts) ??
    (startsWithBeginLine(re) ? pivotLineStartChoice(parts) : null) ??
    pivotAtLiteral(re, parts, hasGroups)
  );
}

const isRestOfLineLoop = (node) => node?.op === OP_STAR && isNotNewlineClass(node.subs[0]),
  // Whether a table for Latin-1 is all there is to say about a class.
  fitsInTable = (cls) => cls.at(-1) < 256;

/** error.*$ */
function pivotToLineEnd(parts) {
  if (parts.length < 3 || parts.at(-1).op !== OP_END_LINE || !isRestOfLineLoop(parts.at(-2)))
    return null;
  const lit = literalOf(tree(OP_CONCAT, 0, parts.slice(0, -2)));
  return lit && lit.length >= 2 && !lit.includes('\n') ? { kind: PIVOT_TO_LINE_END, lit } : null;
}

/** [ \t]+$ */
function pivotRunAtLineEnd(parts) {
  if (parts.length !== 2 || parts[1].op !== OP_END_LINE) return null;
  const cls = classOfLoop(parts[0], OP_PLUS);
  return cls && fitsInTable(cls) && !hasCodePoint(cls, 10)
    ? { kind: PIVOT_RUN_AT_LINE_END, table: classTable(cls) }
    : null;
}

/** ^(\S+) (GET|POST) */
function pivotLineStartChoice(parts) {
  for (let i = 1; i < parts.length; i++) {
    const isGroup = parts[i].op === OP_CAPTURE,
      choice = isGroup ? parts[i].subs[0] : parts[i];
    if (choice.op !== OP_ALTERNATE || choice.subs.length > 4) continue;
    const lits = choice.subs.map((branch) => literalOf(branch));
    if (
      lits.every((lit) => lit && lit.length >= 3 && !lit.includes('\n')) &&
      !hasCodePoint(alphabetOf(tree(OP_CONCAT, 0, parts.slice(0, i))), 10)
    )
      return {
        kind: PIVOT_LINE_START_CHOICE,
        lits,
        groups:
          isWordThenChoice(parts, i) && !containsOp(choice, OP_CAPTURE)
            ? { wordGroup: parts[1].min, litGroup: isGroup ? parts[i].min : 0 }
            : null,
      };
  }
  return null;
}

/** Whether the pattern is ^(\S+) (GET|POST) with a space at its end, for matchAllAtLineStart. */
function isWordThenChoice(parts, choiceAt) {
  const isSpace = (node) => node.op === OP_LITERAL && node.codePoint === 32;
  if (
    choiceAt !== 3 ||
    parts.length !== 5 ||
    parts[0].op !== OP_BEGIN_LINE ||
    parts[1].op !== OP_CAPTURE ||
    !isSpace(parts[2]) ||
    !isSpace(parts[4])
  )
    return false;
  const word = classOfLoop(parts[1].subs[0], OP_PLUS);
  return word !== null && sameRanges(negateRanges(word), SPACE_RANGES);
}

/** The run of literals that is best to search for, but not one at the start: { text, start, end } */
function bestLiteralRun(parts) {
  const isPlainLiteral = (node) => node?.op === OP_LITERAL && isPlainCp(node.codePoint);
  let best = { text: '', start: -1, end: -1 };
  for (let i = 0; i < parts.length; i++) {
    const start = i;
    let text = '';
    while (isPlainLiteral(parts[i])) text += String.fromCodePoint(parts[i++].codePoint);
    if (start > 0 && text && betterPivot(text, best.text)) best = { text, start, end: i };
  }
  return best.text ? best : null;
}

function pivotAtLiteral(re, parts, hasGroups) {
  const run = bestLiteralRun(parts);
  if (!run || (run.text.length === 1 && rarestFrequency(run.text) >= 35)) return null;
  const lit = run.text,
    before = parts.slice(0, run.start),
    after = parts.slice(run.end),
    beforeNode = before.length === 1 ? before[0] : tree(OP_CONCAT, 0, before);
  if (startsWithBeginLine(beforeNode))
    return pivotInLine(lit, before, after, alphabetOf(beforeNode), hasGroups);
  return (
    (before.length === 1 ? pivotAfterRun(lit, uncapture(before[0]), after) : null) ??
    pivotWindow(re, lit, before, after, beforeNode, hasGroups)
  );
}

function pivotInLine(lit, before, after, beforeChars, hasGroups) {
  const isLineThenLit = before.length === 2 && before[0].op === OP_BEGIN_LINE;
  // The match starts in the line where the literal is.
  if (!hasCodePoint(beforeChars, 10))
    return {
      kind: PIVOT_IN_LINE,
      lit,
      find: makeFinder(lit),
      wholeLine:
        !hasGroups &&
        isLineThenLit &&
        isRestOfLineLoop(before[1]) &&
        after.length === 2 &&
        isRestOfLineLoop(after[0]) &&
        after[1].op === OP_END_LINE,
      prefixTable: null,
      prefixNonEmpty: false,
      suffixDelim: null,
    };
  if (!isLineThenLit) return null;
  const prefix = classOfLoop(before[1], OP_STAR) ?? classOfLoop(before[1], OP_PLUS);
  if (!prefix || !fitsInTable(prefix)) return null;
  // The loop may be in a group.
  const suffixDelim = delimiterAfterRun(after.map(uncapture));
  return {
    kind: PIVOT_IN_LINE,
    lit,
    find: makeFinder(lit),
    wholeLine: false,
    prefixTable: classTable(prefix),
    prefixNonEmpty: before[1].op === OP_PLUS,
    suffixDelim: suffixDelim < 0 ? null : fromCharCode(suffixDelim),
  };
}

/** The code of the quote in [^"]*", else -1. */
function delimiterAfterRun(parts) {
  if (parts.length !== 2 || parts[1].op !== OP_LITERAL || parts[1].codePoint >= 128) return -1;
  const run = classOfLoop(parts[0], OP_STAR);
  return run && isAllBut(run, parts[1].codePoint) ? parts[1].codePoint : -1;
}

/** [a-z]+ERROR */
function pivotAfterRun(lit, lead, after) {
  if ((lead.op !== OP_PLUS && lead.op !== OP_STAR) || !isOneChar(lead.subs[0])) return null;
  const cls = classOfNode(lead.subs[0]);
  if (!fitsInTable(cls) || hasCodePoint(cls, lit.codePointAt(0))) return null;
  const endsLine = after.length === 1 && after[0].op === OP_END_LINE && !lit.includes('\n');
  return {
    kind: PIVOT_AFTER_RUN,
    lit,
    table: classTable(cls),
    loopNonEmpty: lead.op === OP_PLUS,
    litNewline: endsLine ? lit + '\n' : null,
  };
}

/** Something without a certain character (or only Latin-1), then the literal, then maybe [^"]*" */
function pivotWindow(re, lit, before, after, beforeNode, hasGroups) {
  if (
    lit.length < 3 ||
    containsOp(re, OP_BEGIN_TEXT) ||
    containsOp(re, OP_END_TEXT) ||
    containsOp(re, OP_BEGIN_LINE) ||
    containsOp(re, OP_END_LINE)
  )
    return null;
  const wordAfter = after[0]?.op === OP_WORD_BOUNDARY,
    suffixDelim = delimiterAfterRun(wordAfter ? after.slice(1) : after);
  if (after.length && suffixDelim < 0) return null;
  const beforeChars = alphabetOf(beforeNode),
    hasWordBoundary = containsOp(re, OP_WORD_BOUNDARY) || containsOp(re, OP_NO_WORD_BOUNDARY);
  if (hasWordBoundary && !isSubclass(WORD_RANGES, beforeChars)) return null;

  const notBefore = negateRanges(beforeChars),
    prefixDelim =
      notBefore.length === 2 && notBefore[0] === notBefore[1] && notBefore[0] < 128
        ? notBefore[0]
        : -1,
    prefixTable = prefixDelim < 0 && fitsInTable(beforeChars) ? classTable(beforeChars) : null;
  if (prefixDelim < 0 && !prefixTable) return null;

  // A prefix that can absorb another pivot requires a greediness check. Leave fixed-width prefixes
  // and open-ended delimiter scans to the ordinary matcher rather than scanning beyond every
  // successful hit.
  const mayCross =
      (suffixDelim < 0 || hasCodePoint(beforeChars, suffixDelim)) &&
      [...lit].every((char) => hasCodePoint(beforeChars, char.codePointAt(0))),
    prefixMax = maxLength(beforeNode);
  if (mayCross && (prefixDelim >= 0 || prefixMax !== Infinity)) return null;
  const wordBefore = before.length === 2 && before[1].op === OP_WORD_BOUNDARY;
  return {
    kind: PIVOT_WINDOW,
    lit,
    find: makeFinder(lit),
    prefixDelim: prefixDelim < 0 ? null : fromCharCode(prefixDelim),
    prefixTable,
    prefixMax,
    suffixDelim: suffixDelim < 0 ? null : fromCharCode(suffixDelim),
    // [^"]*lit[^"]*", which needs no other matcher.
    delimited:
      !hasGroups &&
      !mayCross &&
      prefixDelim >= 0 &&
      suffixDelim >= 0 &&
      (before.length === 1 || wordBefore) &&
      classOfLoop(before[0], OP_STAR) !== null,
    wordBefore,
    wordAfter,
    mayCross,
  };
}

const skipBackInTable = (text, from, at, table) => {
  let start = at;
  while (start > from) {
    const code = text.charCodeAt(start - 1);
    if (code >= 256 || !table[code]) break;
    start--;
  }
  return start;
};

/** For class+$: the runs of the class (without the newline) before each newline and the end. */
function replaceRunsBeforeNewlines(table, text, replacement, isGlobal) {
  let out = '',
    copied = 0;
  for (let from = 0; from <= text.length;) {
    const newline = text.indexOf('\n', from),
      lineEnd = newline < 0 ? text.length : newline,
      start = skipBackInTable(text, from, lineEnd, table);
    if (start < lineEnd) {
      out += text.slice(copied, start) + replacement;
      copied = lineEnd;
      if (!isGlobal) break;
    }
    from = lineEnd + 1;
  }
  return copied === 0 ? text : out + text.slice(copied);
}

/** (text) => all matches, for the pivots that need no other matcher; or null. */
function makePivotMatchAll(pivot) {
  switch (pivot.kind) {
    case PIVOT_TO_LINE_END:
      return (text) => matchAllToLineEnd(pivot, text);
    case PIVOT_IN_LINE:
      if (pivot.wholeLine) return (text) => matchAllLinesWith(pivot, text);
      return pivot.suffixDelim && !pivot.prefixTable[pivot.lit.charCodeAt(0)]
        ? (text) => matchAllAfterLineStart(pivot, text)
        : null;
    case PIVOT_AFTER_RUN:
      return pivot.litNewline ? (text) => matchAllAtLineEnd(pivot, text) : null;
    case PIVOT_WINDOW:
      return pivot.delimited ? (text) => matchAllDelimited(pivot, text) : null;
    default:
      return null;
  }
}

function matchAllToLineEnd({ lit }, text) {
  const out = [];
  let from = 0,
    hit;
  while ((hit = text.indexOf(lit, from)) >= 0) {
    const newline = text.indexOf('\n', hit + lit.length);
    from = newline < 0 ? text.length : newline;
    out.push(text.slice(hit, from));
  }
  return out;
}

function matchAllLinesWith({ lit, find }, text) {
  const out = [];
  let from = 0,
    hit;
  while ((hit = find(text, from)) >= 0) {
    const lineStart = hit ? text.lastIndexOf('\n', hit - 1) + 1 : 0,
      newline = text.indexOf('\n', hit + lit.length);
    out.push(text.slice(lineStart, newline < 0 ? text.length : newline));
    if (newline < 0) break;
    // If the match ends with a newline, an empty line begins at the next one.
    from = text.charCodeAt(newline - 1) === 10 ? newline : newline + 1;
  }
  return out;
}

/** ^class*lit[^"]*", where the class contains the newline but not the first character of lit */
function matchAllAfterLineStart(pivot, text) {
  const { lit, find, prefixTable, prefixNonEmpty, suffixDelim } = pivot,
    out = [];
  let from = 0,
    hit;
  while ((hit = find(text, from)) >= 0) {
    let lineStart = skipBackInTable(text, from, hit, prefixTable);
    if (lineStart && text.charCodeAt(lineStart - 1) !== 10) {
      const newline = text.indexOf('\n', lineStart);
      if (newline < 0) break;
      lineStart = newline + 1;
      // No candidate on the rejected line can satisfy the start anchor.
      if (lineStart > hit) {
        from = lineStart;
        continue;
      }
    }
    if (prefixNonEmpty && lineStart === hit) {
      from = hit + 1;
      continue;
    }
    const delim = text.indexOf(suffixDelim, hit + lit.length);
    if (delim < 0) break;
    from = delim + 1;
    out.push(text.slice(lineStart, from));
  }
  return out;
}

/** class*lit$ */
function matchAllAtLineEnd({ lit, litNewline, table, loopNonEmpty }, text) {
  const out = [];
  for (let from = 0; from < text.length;) {
    let hit = text.indexOf(litNewline, from);
    if (hit < 0) {
      if (text.length - from < lit.length || !text.endsWith(lit)) break;
      hit = text.length - lit.length;
    }
    const start = skipBackInTable(text, from, hit, table);
    if (loopNonEmpty && start === hit) {
      from = hit + 1;
      continue;
    }
    // The newline itself may begin the next run.
    from = hit + lit.length;
    out.push(text.slice(start, from));
  }
  return out;
}

/** [^"]*lit[^"]*" */
function matchAllDelimited(pivot, text) {
  const { lit, find, prefixDelim, suffixDelim, wordBefore, wordAfter } = pivot,
    out = [];
  let from = 0,
    pos = 0,
    hit;
  while ((hit = find(text, pos)) >= 0) {
    const end = hit + lit.length;
    if (
      (wordBefore && isWordChar(text.charCodeAt(hit - 1)) === isWordChar(text.charCodeAt(hit))) ||
      (wordAfter && isWordChar(text.charCodeAt(end - 1)) === isWordChar(text.charCodeAt(end)))
    ) {
      pos = hit + 1;
      continue;
    }
    let start = hit;
    while (start > from && text[start - 1] !== prefixDelim) start--;
    const delim = text.indexOf(suffixDelim, end);
    if (delim < 0) break;
    from = pos = delim + 1;
    out.push(text.slice(start, from));
  }
  return out;
}

/** The matches of ^(\S+) (GET|POST) with a space at its end. */
function* matchAllAtLineStart({ lits, groups: { wordGroup, litGroup } }, text, from) {
  const len = text.length,
    // Where each literal is next, or -1 if there is no more of it. Made without a closure, since V8
    // reads variables that one captures much slower in a generator.
    nextHits = [];
  for (let i = 0; i < lits.length; i++) nextHits.push(text.indexOf(lits[i], from));
  for (let pos = from; ;) {
    let which = -1;
    for (let i = 0; i < lits.length; i++) {
      if (nextHits[i] >= 0 && nextHits[i] < pos) nextHits[i] = text.indexOf(lits[i], pos);
      if (nextHits[i] >= 0 && (which < 0 || nextHits[i] < nextHits[which])) which = i;
    }
    if (which < 0) return;
    const hit = nextHits[which],
      litEnd = hit + lits[which].length;
    if (
      hit > pos &&
      text.charCodeAt(hit - 1) === 32 &&
      litEnd < len &&
      text.charCodeAt(litEnd) === 32
    ) {
      let start = hit - 1;
      while (start > pos) {
        const code = text.charCodeAt(start - 1);
        if (code <= 32 && (code === 32 || (code >= 9 && code <= 13 && code !== 11))) break;
        start--;
      }
      if (start < hit - 1 && (!start || text.charCodeAt(start - 1) === 10)) {
        const match = new Array(Math.max(wordGroup, litGroup) + 1);
        match[0] = text.slice(start, litEnd + 1);
        match[wordGroup] = text.slice(start, hit - 1);
        if (litGroup) match[litGroup] = lits[which];
        asMatch(match, start, text, undefined);
        const newline = text.indexOf('\n', litEnd);
        pos = newline < 0 ? len + 1 : newline + 1;
        yield match;
        if (newline < 0) return;
        continue;
      }
    }
    // A rejected hit may be inside the first word. Keep the line start
    // and the other alternatives' candidates until a match is confirmed.
    nextHits[which] = text.indexOf(lits[which], hit + 1);
  }
}

// ---- long texts that are searched again and again -----------------------------------------------

// Up to this length a native RegExp needs no help: it is done before a search for a literal pays.
const SHORT_TEXT = 256,
  // A loop over a Buffer may keep a copy of it, but not of one that is longer than this.
  MAX_COPIED_BUFFER = 1 << 24;

// The same long text is often tested again, by one pattern after another or in a loop.
const rememberLastLongText = (test, literal = null, canCopy = true) => {
  let entry = null,
    lastResult = false;
  return (text) => {
    if (text.length <= SHORT_TEXT) return test(text);
    if (text === entry?.text) return lastResult;
    const result = test(text);
    entry = rememberText(text, entry, result ? test : literal, canCopy);
    lastResult = result;
    return result;
  };
};

// What the searches of one loop over an immutable string share, see DFA.searchForward().
// Never share across a nested replace callback, a different string, or a mutable byte view.
const newTail = () => ({ wasted: 0, live: null, isNear: false, near: null });
const failedTail = (text) =>
  typeof text === 'string' && text.length > SHORT_TEXT ? newTail() : null;

// The tail for consecutive global exec()/test() calls on one text. Resolved only when execution
// reaches the DFA, and stored only if a search went on in vain. It keeps the string, or a copy of the
// Buffer, alive until the loop ends, lastIndex is set to 0 or the DFA searches another text. For a
// Buffer the engine checks that the bytes are the same, so only the length has to agree here.
const tailKey = (text) => (typeof text === 'string' ? text : text.length);
const resolveTail = (state, text) => {
  if (state.tail && state.tailText === tailKey(text)) return state.tail;
  if (typeof text === 'string') return failedTail(text);
  return text.length > SHORT_TEXT && text.length <= MAX_COPIED_BUFFER ? newTail() : null;
};

const saveTail = (state, text, tail) => {
  if (tail && tail.wasted) {
    if (state.tail !== tail) {
      state.tailText = tailKey(text);
      state.tail = tail;
    }
  } else if (state.tail !== null) {
    state.tailText = state.tail = null;
  }
};

// ---- a pattern and the ways to match it ---------------------------------------------------------

/** The smallest ASCII class with at most maxSize members that every match contains, or null. */
function rarestAsciiClass(re, maxSize) {
  const node = uncapture(re);
  if (node.op !== OP_CONCAT) return null;
  let rarest = null,
    rarestSize = maxSize + 1;
  for (const sub of node.subs) {
    let part = uncapture(sub);
    if (part.op === OP_PLUS || (part.op === OP_REPEAT && part.min >= 1))
      part = uncapture(part.subs[0]);
    if (part.op !== OP_CLASS || !part.ranges.length || part.ranges.at(-1) >= 128) continue;
    const size = sizeOfClass(part.ranges);
    if (size < rarestSize) {
      rarestSize = size;
      rarest = part.ranges;
    }
  }
  return rarest;
}

/** For ^[^x]*$ and ^[^x]+$: a test for a text without that character. */
function absentCharTest(re) {
  if (re.op !== OP_CONCAT || re.subs.length !== 3) return null;
  const [start, loop, end] = re.subs,
    cls = classOfLoop(loop, OP_STAR) ?? classOfLoop(loop, OP_PLUS);
  if (start.op !== OP_BEGIN_TEXT || end.op !== OP_END_TEXT || !cls) return null;
  const others = negateRanges(cls);
  if (others.length !== 2 || others[0] !== others[1] || others[0] >= 0xd800) return null;
  const absent = fromCharCode(others[0]);
  return loop.op === OP_PLUS
    ? (text) => text.length > 0 && !text.includes(absent)
    : (text) => !text.includes(absent);
}

// To look for more than a few of the required literals takes longer than it saves.
const MAX_NEEDLES = 8;

/** The best of the required literals to look for, without those that others contain. */
function chooseNeedles(literals) {
  const chosen = [];
  for (const lit of literals.toSorted((a, b) => (betterNeedle(a.text, b.text) ? -1 : 1))) {
    if (chosen.some((other) => other.text.includes(lit.text) && other.at <= lit.at)) continue;
    chosen.push(lit);
    if (chosen.length === MAX_NEEDLES) break;
  }
  return chosen.filter(
    (lit, index) => !index || lit.at > 0 || lit.text.length >= 2 || rarestFrequency(lit.text) <= 14,
  );
}

// The first calls with a short text are answered by backtracking with a step limit, before
// anything is compiled.
const QUICK_CALLS = 10,
  MAX_QUICK_TEXT = 128,
  // A search for a pivot pays only in texts longer than this.
  MIN_PIVOT_TEXT = 64,
  // The class of a longer source is large, and V8 takes longer for these than the DFA.
  MAX_NATIVE_TEST_SOURCE = 512,
  // Where a match has to start at a position, this much text mostly shows whether one does.
  NEAR_TEXT = 1024,
  // A pattern whose DFA has more states is left to the search for the needles.
  MAX_NEAR_STATES = 1000;

const nativeFlags = (sticky, withIndices) => {
  if (sticky) return withIndices ? 'dy' : 'y';
  return withIndices ? 'dg' : 'g';
};

/** What analyzeLinear says about a pattern that is only a literal. */
const infoOfLiteral = (literal) => ({
  source: literal,
  unicode: false,
  ignoreCase: false,
  unanchored: true,
  guard: null,
  namesOk: true,
  singleLine: false,
});

// What a Matcher searches, and what the characters of its tree are.
const TEXT = 0, // strings; code points
  BYTES = 1, // UTF-8; bytes, see toBytePattern()
  UTF8 = 2; // UTF-8; code points, which the engine decodes

/**
 * One pattern, over strings or (isBytes) over UTF-8 bytes, and every way to match it: a search for
 * a literal, a generated scanner, a native RegExp where it takes linear time, and the engine. Each
 * is made when it is needed first; a field with undefined was not needed yet, null means that
 * there is no such way.
 */
class Matcher {
  constructor(re, groupCount, groupNames = [], plainLiteral = null, kind = TEXT) {
    this.re = re;
    this.groupCount = groupCount;
    this.groupNames = groupNames;
    this.isBytes = kind !== TEXT;
    this.isUtf8 = kind === UTF8;
    // Where the match ends that find() has found last.
    this.lastEnd = 0;
    // quickExec(), which is for the first calls, cannot decode UTF-8.
    this.slowCalls = this.isUtf8 ? QUICK_CALLS : 0;
    // Searches for a needle that prefilter() should not have made.
    this.farSearches = 0;

    this.literal = plainLiteral ?? (groupCount ? null : this.unitsOf(literalOf(re)));
    this.atStart = this.atEnd = this.whole = false;
    // needle is a literal that every match contains, at needleAt or later. needles has more of them.
    this.needleAt = 0;
    this.needles = this.endCheck = null;
    if (this.literal !== null) {
      this.needle = this.prefix = this.literal;
      this.minLen = this.maxLen = this.literal.length;
    } else this.analyze();
    this.findNeedle = this.needle || this.literal !== null ? makeFinder(this.needle) : null;
    // With $ at the end the search starts there.
    const hasPrefix = this.literal === null && !this.atEnd && this.prefix.length >= 2;
    this.findPrefix = hasPrefix ? makeTextFinder(this.prefix) : null;
    this._findStart = this.atStart || this.atEnd ? null : undefined;
    this.isNeedleInPrefix = hasPrefix && this.prefix.includes(this.needle);
    // In a fixed-width ASCII match a required literal anywhere is as useful as a
    // prefix. Jump to its only possible start instead of merely checking presence.
    if (
      !this.prefix &&
      this.needleAt &&
      !this.atStart &&
      !this.atEnd &&
      !this.isUtf8 &&
      this.minLen === this.maxLen &&
      alphabetOf(this.re).at(-1) < 128
    ) {
      const offset = this.needleAt;
      this.findPrefix = this._findStart = (text, from) => {
        const hit =
          typeof text === 'string'
            ? this.findNeedle(text, from + offset)
            : this.findNeedleBytes(text, from + offset);
        return hit < 0 ? -1 : hit - offset;
      };
      this.isNeedleInPrefix = true;
    }

    // The ways below take the characters of the tree for units of the text. With UTF8 only a search
    // for a literal and the engine are left.
    this._ready = false;
    this._scannersReady = this._pivotReady = this._fastTestBuilt = this.isUtf8;
    this._machine = this._trimmedMachine = this._findNeedleBytes = null;
    this._nativeRx = {};
    this.lacksNative = false;
    this._trimmed = undefined;
    this._nativeInfo =
      this._trimmedInfo =
      this._trimmedRx =
      this._jsTest =
      this._jsExec =
      this._jsPivot =
      this._stringOps =
        this.isUtf8 ? null : undefined;

    this.nativeTest =
      this.fastTest =
      this.caseInsensitiveScanner =
      this.scanner =
      this.testScanner =
      this.pivot =
        null;
  }

  analyze() {
    const { re } = this,
      isAtStart = anchoredAtStart(re),
      isAtEnd = anchoredAtEnd(re);
    this.atStart = isAtStart;
    this.atEnd = isAtEnd && !isAtStart;
    this.whole = isAtEnd && isAtStart;
    this.minLen = minLength(re);
    this.maxLen = maxLength(re);
    // A bounded, anchored match only needs the prefix. Don't scan the full input first.
    const literals = isAtStart && this.maxLen !== Infinity ? [] : requiredLiterals(re);
    for (const lit of literals) lit.text = this.unitsOf(lit.text);
    const needles = chooseNeedles(literals);
    for (const needle of needles) needle.find = makeFinder(needle.text);
    this.needle = needles.length ? needles[0].text : '';
    this.needleAt = needles.length ? needles[0].at : 0;
    this.needles = needles.length > 1 ? needles : null;
    this.endCheck = isAtEnd && !this.isUtf8 ? makeEndCheck(re) : null;
    this.prefix = isAtStart || startsWithBeginLine(re) ? '' : this.unitsOf(literalOf(re, true));
  }

  /** What a literal of the tree is in a text. */
  unitsOf(literal) {
    return literal !== null && this.isUtf8 ? textCarrier(literal) : literal;
  }

  findNeedleBytes(buf, from, isQuick) {
    return (this._findNeedleBytes ??= makeByteFinder(this.needle))(buf, from, isQuick);
  }

  /** The pattern without groups and what else does not matter for test(). */
  trimmed() {
    return this.re ? (this._trimmed ??= trim(this.re)) : null;
  }

  nativeInfo() {
    if (this._nativeInfo === undefined)
      this._nativeInfo = this.re
        ? analyzeLinear(this.re, this.groupCount > 0, this.groupNames)
        : infoOfLiteral(this.literal);
    return this._nativeInfo;
  }
  trimmedInfo() {
    if (this._trimmedInfo === undefined)
      this._trimmedInfo =
        !this.groupCount && this.trimmed() === this.re
          ? this.nativeInfo()
          : analyzeLinear(this.trimmed(), false, null);
    return this._trimmedInfo;
  }

  /** A native RegExp that takes linear time, or null. */
  nativeRx(flags) {
    const cached = this._nativeRx[flags];
    if (cached !== undefined) return cached;
    const info = this.nativeInfo(),
      canSearch = info && (info.unanchored || flags.includes('y'));
    return (this._nativeRx[flags] = canSearch ? makeNative(info, flags) : null);
  }
  trimmedRx() {
    if (this._trimmedRx === undefined) {
      const info = this.trimmedInfo();
      this._trimmedRx = info && info.unanchored ? makeNative(info, '') : null;
    }
    return this._trimmedRx;
  }

  /**
   * After an error of a native RegExp: does without them from now on, or throws the error if there
   * is another reason for it. V8 has 64 MB for the places that a RegExp can come back to, and a
   * loop such as (?:ab|c)+ needs some of it for each round, so a long text can take all of it.
   */
  dropNative(error, text) {
    if (!(error instanceof RangeError) || text.length <= SHORT_TEXT) throw error;
    this.lacksNative = true;
    this._nativeRx = {};
    this._nativeInfo = this._trimmedInfo = this._trimmedRx = null;
    this.nativeTest = this.fastTest = null;
    this._ready = this._fastTestBuilt = false;
  }

  /** The generated matcher for test(). Only the first call decides about withPivot. */
  jsTest(withPivot) {
    if (this._jsTest === undefined) {
      const spec = { groupCount: 0, groupNames: [], isBytes: this.isBytes };
      this._jsTest = this.re ? compileMatcherJS(this.trimmed(), spec, withPivot) : null;
    }
    return this._jsTest;
  }
  jsExec(withPivot) {
    if (!withPivot) {
      if (this._jsExec === undefined)
        this._jsExec = this.re ? compileMatcherJS(this.re, this, false) : null;
      return this._jsExec;
    }
    if (this._jsPivot === undefined)
      this._jsPivot = this._jsExec ?? (this.re ? compileMatcherJS(this.re, this, true) : null);
    return this._jsPivot;
  }

  stringOps() {
    if (this._stringOps === undefined)
      this._stringOps = this.re ? compileStringOps(this.re, this.isBytes) : null;
    return this._stringOps;
  }

  init() {
    if (this._ready) return;
    this._ready = true;
    if (this.literal !== null) {
      const find = this.findNeedle;
      this.fastTest = rememberLastLongText((text) => find(text, 0) >= 0, this.literal);
      return;
    }
    if (this.isUtf8) return;
    if (this.whole) this.fastTest = absentCharTest(this.re);
    const codes = this.fastTest || this.groupCount ? null : caseInsensitiveLiteral(this.re);
    if (codes) {
      const scanner = (this.caseInsensitiveScanner = makeCaseInsensitiveScanner(codes));
      this.nativeTest = this.trimmedRx();
      this.fastTest = (text) => scanner.find(text, 0) >= 0;
    }
  }

  initScanners() {
    if (this._scannersReady) return;
    this._scannersReady = true;
    if (!this.re) return;
    const scanner = makeRunFinder(this.re, false);
    this.scanner = scanner?.testOnly ? null : scanner;
    this.testScanner = scanner ?? makeRunFinder(this.trimmed(), true);
  }

  initPivot() {
    this.initScanners();
    if (this._pivotReady) return;
    this._pivotReady = true;
    if (this.re) this.pivot = findPivot(this.re, this.groupCount > 0);
  }

  /** Chooses fastTest, or nativeTest, or both: then nativeTest is for short texts. */
  buildFastTest() {
    if (this._fastTestBuilt) return;
    this._fastTestBuilt = true;
    this.initScanners();
    this.fastTest = this.scannerTest() ?? this.generatedTest();
    if (this.fastTest || this.useNativeTest()) return;
    this.fastTest =
      (this.lacksNative ? null : makeLineTester(this.trimmed())) ?? this.filteredMachineTest();
  }

  scannerTest() {
    if (!this.testScanner) return null;
    const { test, testOnly, min } = this.testScanner;
    // On a miss a run scanner can skip min - 1 characters at a time. Beyond a stride
    // of 32 even a full scan can be cheaper than comparing a fresh slice with a copy.
    return testOnly ? test : rememberLastLongText(test, null, min <= 32);
  }

  generatedTest() {
    const isAnchored = this.atStart || this.atEnd;
    if (!this.isBytes) {
      const isGuarded =
          (this.trimmedInfo()?.guard ?? null) !== null ||
          (this.trimmed() !== this.re && this.nativeInfo()?.guard !== null),
        hasRareNeedle = this.needle.length === 1 && rarestFrequency(this.needle) <= 28,
        compiled = this.jsTest(isGuarded || (hasRareNeedle && !isAnchored));
      if (compiled?.test) return compiled.test;
    }
    return isAnchored ? compileAnchoredAlternatives(this.trimmed()) : null;
  }

  /** Whether a native RegExp is the choice, with a cheap check before it where that pays. */
  useNativeTest() {
    const info = this.trimmedInfo();
    if (!info || !info.unanchored || info.singleLine || info.source.length > MAX_NATIVE_TEST_SOURCE)
      return false;
    const rx = this.trimmedRx();
    if (!rx) return false;
    const { endCheck, needle, needleAt, findNeedle } = this;
    if (endCheck) {
      this.fastTest = this.atEnd
        ? (text) => endCheck(text, 0) && this.testAtEnd(rx, text)
        : (text) => endCheck(text, 0) && rx.test(text);
      return true;
    }
    if (this.atStart || this.atEnd) {
      this.nativeTest = rx;
      if (this.atEnd) this.fastTest = (text) => this.testAtEnd(rx, text);
      return true;
    }
    if (this.needles) {
      // A short subject is cheaper to search once when the native pattern
      // already contains a long literal and needs no backtracking guard.
      if (!info.guard && needle.length >= 8) this.nativeTest = rx;
      const second = this.needles[1];
      this.fastTest = (text) =>
        findNeedle(text, needleAt) >= 0 && second.find(text, second.at) >= 0 && rx.test(text);
    } else if (needle && !this.prefix.includes(needle)) {
      if (rarestFrequency(needle) > 20 && !(needle.length >= 3 && info.guard)) this.nativeTest = rx;
      this.fastTest = (text) => findNeedle(text, needleAt) >= 0 && rx.test(text);
    } else {
      this.nativeTest = rx;
      const rareClass = needle ? null : rarestAsciiClass(this.trimmed(), 16);
      if (rareClass) {
        const classRx = new RegExp(classSource(rareClass, false, false));
        this.fastTest = (text) => classRx.test(text) && rx.test(text);
      }
    }
    return true;
  }

  /** The engine, for a pattern with something that is worth to look for first; else null. */
  filteredMachineTest() {
    const { needles } = this;
    if (this.findPrefix && !this.prefix) {
      const find = this.findPrefix;
      return (text) => {
        const start = find(text, 0);
        return start >= 0 && this.trimmedMachine().test(text, start, false);
      };
    }
    if (needles && this.atStart)
      return (text) => this.prefilter(text, 0, true) && this.trimmedMachine().test(text, 0, false);
    if (needles) {
      // A literal that cannot be at the start is missing more often.
      const checks =
        !needles[0].at && needles[1].at > 0 && needles[1].text.length >= 3
          ? [needles[1], needles[0], ...needles.slice(2)]
          : needles;
      return (text) => {
        for (let i = 0; i < checks.length; i++)
          if (checks[i].find(text, checks[i].at) < 0) return false;
        return this.trimmedMachine().test(text, 0, false);
      };
    }
    const info = this.trimmedInfo();
    if (info && info.source.length > MAX_NATIVE_TEST_SOURCE) {
      const machine = this.trimmedMachine();
      return (text) => machine.test(text, 0, false);
    }
    const rareClass = this.atEnd ? null : rarestAsciiClass(this.trimmed(), 32);
    if (!rareClass) return null;
    const machine = this.trimmedMachine(),
      classRx = new RegExp(classSource(rareClass, false, false));
    return (text) =>
      text.length >= this.minLen &&
      this.prefilter(text, 0, true) &&
      classRx.test(text) &&
      machine.test(text, 0, false);
  }

  /**
   * False if the text cannot contain a match from a position on, as a cheap search shows.
   *
   * Where a match has to start at that position (sticky, or ^ and the rest of a text), a tokenizer
   * asks for one position after the other. To search all that follows for a needle each time would
   * take O(n^2), so after a few searches that went far, the DFA looks at the next characters first.
   * @param willSkip the caller goes on with skipToPrefix(), which may look for the same literal
   */
  prefilter(text, from, isString, sticky = false, willSkip = false) {
    if (sticky && this.literal !== null) return this.hasLiteralAt(text, from);
    if (isString && this.endCheck && !this.endCheck(text, from)) return false;
    if (this.atEnd || !this.needle) return true;
    if (!(sticky || this.atStart) || text.length - from <= NEAR_TEXT)
      return this.findNeedles(text, from, isString, willSkip) >= 0;
    if (this.farSearches >= QUICK_CALLS) {
      const dfa = this.machine().anchoredDFA();
      if (dfa.statesBuilt() <= MAX_NEAR_STATES) {
        // The search takes about as long for 256 characters as the DFA for one.
        const limit = Math.min((text.length - from) >> 8, NEAR_TEXT),
          starts = dfa.startsMatch(text, from, limit);
        if (starts !== undefined) return starts;
      }
    }
    const last = this.findNeedles(text, from, isString);
    if (last < 0 || last - from > NEAR_TEXT) this.farSearches++;
    return last >= 0;
  }

  /** Whether a text that is not short has the needle, which V8 does not look for by itself. */
  mayMatch(text) {
    return (
      text.length <= SHORT_TEXT ||
      !this.needle ||
      this.atStart ||
      this.prefix.length >= 2 ||
      this.findNeedle(text, this.needleAt, true) >= 0
    );
  }

  /**
   * The largest of the places where the needles are found from a position on, or -1. With willSkip
   * it leaves out the needle that skipToPrefix() is going to look for.
   */
  findNeedles(text, from, isString, willSkip = false) {
    let last = from;
    if (!willSkip || !this.isNeedleInPrefix || text.length - from <= SHORT_TEXT) {
      const at = from + this.needleAt;
      last = isString ? this.findNeedle(text, at) : this.findNeedleBytes(text, at);
    }
    if (!isString) return last;
    const { needles } = this;
    if (last >= 0 && needles)
      for (let i = 1; i < needles.length; i++) {
        const at = needles[i].find(text, from + needles[i].at);
        if (at < 0) return -1;
        if (at > last) last = at;
      }
    return last;
  }

  /**
   * On long texts, skip to a possible start using the prefix or a literal at a
   * fixed offset. Returns -1 if no such start remains.
   */
  skipToPrefix(text, from) {
    if (!this.findPrefix || text.length - from <= SHORT_TEXT) return from;
    return this.findPrefix(text, from);
  }

  /** (text, from) => the next place where a match may start, or -1. Null if there is no fast way. */
  findStart() {
    if (this._findStart === undefined) {
      // With UTF8 the tree has characters, and the text their bytes.
      if (this.isUtf8) this._findStart = this.prefix ? makeTextFinder(this.prefix) : null;
      else this._findStart = makeStartFinder(this.re, this.prefix, this.isBytes);
    }
    return this._findStart;
  }

  newMachine(re, groupCount) {
    return new (loadEngine().Machine)(re, groupCount, this.isUtf8, this.findStart());
  }
  machine() {
    return (this._machine ??= this.newMachine(this.re, this.groupCount));
  }
  get thrashes() {
    return this._machine?.thrashes || this._trimmedMachine?.thrashes;
  }
  trimmedMachine() {
    if (!this._trimmedMachine) {
      const trimmed = this.trimmed();
      this._trimmedMachine = trimmed === this.re ? this.machine() : this.newMachine(trimmed, 0);
    }
    return this._trimmedMachine;
  }

  /** The match of a native RegExp or null; undefined if none can be used for this text. */
  execNative(text, from, sticky, withIndices) {
    const info = this.nativeInfo();
    if (!info || (info.singleLine && text.includes('\n'))) return undefined;
    const rx = this.nativeRx(nativeFlags(sticky, withIndices));
    if (!rx) return undefined;
    if (!sticky && this.atEnd) {
      from = this.endSearchStart(text, from);
      if (from < 0) return null;
    }
    // The guard keeps a search from starting inside of a run, but from may be there.
    if (
      !sticky &&
      from > 0 &&
      info.guard &&
      hasCodePoint(info.guard, codePointBefore(text, from))
    ) {
      const stickyRx = this.nativeRx(nativeFlags(true, withIndices));
      if (!stickyRx) return undefined; // it could not be built: leave the answer to the engine
      const match = this.runNative(stickyRx, text, from);
      if (match !== null) return match;
    }
    return this.runNative(rx, text, from);
  }

  /** The match of a native RegExp or null; undefined if V8 cannot run it on this text. */
  runNative(rx, text, from) {
    rx.lastIndex = from;
    try {
      return rx.exec(text);
    } catch (error) {
      this.dropNative(error, text);
      return undefined;
    }
  }

  /** For a pattern with $ at its end: where a search can start, or -1 if there is no match. */
  endSearchStart(text, from) {
    // maxLen counts code points, which have at most two units.
    const maxUnits = this.maxLen * 2;
    if (maxUnits > 256) return this.startNearEnd(text, from) ?? from;
    return text.length - from <= maxUnits ? from : pairStart(text, text.length - maxUnits);
  }

  /**
   * For a pattern with $ at its end: the start of the match or -1, or undefined if the end of the
   * text does not tell, or if the text is short. A native RegExp would try every start in the text.
   */
  startNearEnd(text, from) {
    if (text.length - from <= SHORT_TEXT) return undefined;
    const dfa = this.machine().backDFA(),
      limit = pairStart(text, text.length - SHORT_TEXT),
      start = dfa.searchBackward(text, text.length, limit, true);
    return dfa.reachedLimit ? undefined : start;
  }

  /** test() with a native RegExp for a pattern with $ at its end. */
  testAtEnd(rx, text) {
    const start = this.startNearEnd(text, 0);
    return start === undefined ? rx.test(text) : start >= 0;
  }

  /**
   * Runs the engine only on the windows around the literal of a PIVOT_WINDOW. Returns the bounds
   * of the match and its groups, null, or undefined if a search in the whole text has to decide.
   */
  execPivot(text, from) {
    const { pivot } = this,
      { lit, find, prefixDelim, prefixTable, prefixMax, suffixDelim } = pivot,
      len = text.length;
    let pos = from,
      lastEnd = -1;
    while (pos < len) {
      const hit = find(text, pos);
      if (hit < 0) return null;
      let start;
      if (prefixDelim) {
        // prefixMax counts code points, not UTF-16 units.
        const lower = Math.max(from, hit - 2 * prefixMax);
        start = hit;
        while (start > lower && text[start - 1] !== prefixDelim) start--;
        if (start > from && splitsPair(text, start)) start--;
      } else start = skipBackInTable(text, Math.max(from, hit - prefixMax), hit, prefixTable);
      // Windows that overlap could add up to more than O(n).
      if (start < lastEnd) return undefined;
      let end = hit + lit.length;
      if (suffixDelim) {
        const delim = text.indexOf(suffixDelim, end);
        if (delim < 0) return null;
        end = delim + 1;
      }
      // One unit more on the left, for a word boundary at the start of the window.
      const windowStart = start && start - 1,
        bounds = this.machine().exec(text.slice(windowStart, end), start - windowStart, false);
      if (bounds) {
        if (pivot.mayCross && this.mayReachNextPivot(text, hit)) return undefined;
        for (let i = 0; i < bounds.length; i++) if (bounds[i] >= 0) bounds[i] += windowStart;
        return bounds;
      }
      lastEnd = end;
      // The window has shown that no match ends in it. A literal that contains the delimiter can
      // still take part in one that ends later, if it reaches the end of the window.
      pos = suffixDelim && suffixDelim === prefixDelim ? end - lit.length : hit + 1;
    }
    return null;
  }

  /** Whether a later pivot could change a greedy match. */
  mayReachNextPivot(text, hit) {
    const { lit, prefixTable } = this.pivot,
      // Bound the lookahead per result, even on a single long run with many global matches.
      limit = Math.min(text.length, hit + 256);
    for (let at = hit + 1; at < text.length && prefixTable[text.charCodeAt(at - 1)]; at++)
      if (at >= limit || text.startsWith(lit, at)) return true;
    return false;
  }

  shouldTryPivot(text, from) {
    return (
      this.pivot?.kind === PIVOT_WINDOW &&
      !this.pivot.delimited &&
      typeof text === 'string' &&
      (text.length - from > SHORT_TEXT || !this.nativeRx('g'))
    );
  }

  test(text, from) {
    if (!this._ready) this.init();
    const isString = typeof text === 'string';
    if (this.atStart && from > 0) return false;
    if (this.literal !== null)
      return (isString ? this.findNeedle(text, from) : this.findNeedleBytes(text, from)) >= 0;
    if (isString && !from) {
      if (!this.nativeTest && !this.fastTest) this.buildFastTest();
      try {
        if (this.nativeTest && (text.length <= SHORT_TEXT || !this.fastTest))
          return this.nativeTest.test(text);
        if (this.fastTest) return this.fastTest(text);
      } catch (error) {
        this.dropNative(error, text);
      }
    } else if (this.caseInsensitiveScanner) {
      const scanner = this.caseInsensitiveScanner;
      return (isString ? scanner.find(text, from) : scanner.findBytes(text, from)) >= 0;
    }
    if (!this.prefilter(text, from, isString)) return false;
    this.slowCalls++;
    this.initScanners();
    const find = isString ? this.testScanner?.find : this.testScanner?.findBytes;
    if (find) return find(text, from) !== null;
    const start = this.skipToPrefix(text, from);
    return start >= 0 && this.trimmedMachine().test(text, start, false);
  }

  /** test() for a match that has to start at a position. */
  testAt(text, from) {
    if (!this._ready) this.init();
    if (this.atStart && from > 0) return false;
    if (this.literal !== null) return this.hasLiteralAt(text, from);
    if (typeof text === 'string') {
      const match = this.execNative(text, from, true, false);
      if (match !== undefined) return match !== null;
    }
    return this.machine().test(text, from, true);
  }

  /**
   * Returns the start of the first match and sets lastEnd, or returns -1.
   * @param prefiltered the caller has seen prefilter() pass for this text and position
   * @param tail see failedTail; or else tailState, an object that keeps one for the next call
   */
  find(text, from, sticky = false, prefiltered = false, tail, tailState) {
    if (!this._ready) this.init();
    if ((this.atStart && from > 0) || text.length - from < this.minLen) return -1;
    const isString = typeof text === 'string';
    if (this.literal !== null) return this.findLiteral(text, from, sticky, isString);
    if (!sticky) {
      if (text.length - from > MIN_PIVOT_TEXT || !isString) this.initPivot();
      else this.initScanners();
      if (this.shouldTryPivot(text, from)) {
        const bounds = this.execPivot(text, from);
        if (bounds !== undefined) return this.found(bounds);
      }
      const scan = isString ? this.scanner?.find : this.scanner?.findBytes;
      if (!prefiltered && !this.prefilter(text, from, isString, false, !scan)) return -1;
      if (scan) return this.found(scan(text, from));
      from = this.skipToPrefix(text, from);
      if (from < 0) return -1;
      this.slowCalls++;
    }
    if (isString) {
      if (this.slowCalls < QUICK_CALLS && text.length - from <= MAX_QUICK_TEXT) {
        const bounds = quickExec(this.re, 0, text, from, sticky);
        if (bounds !== undefined) return this.found(bounds);
      }
      // Whole Buffer subjects may be stored as Latin-1 strings. Byte scanners
      // expect numeric indexing and cannot read a string carrier.
      if (!sticky && !this.isBytes) {
        const compiled = this.jsExec(false);
        if (compiled?.kind === JS_FIND_AT_END) {
          this.lastEnd = text.length;
          return compiled.find(text, from);
        }
      }
      const match = this.execNative(text, from, sticky, false);
      if (match === null) return -1;
      if (match !== undefined) {
        this.lastEnd = match.index + match[0].length;
        return match.index;
      }
    }
    const machine = this.machine(),
      usedTail = tail ?? (tailState ? resolveTail(tailState, text) : null),
      start = machine.find(text, from, sticky, usedTail);
    if (tailState && !tail) saveTail(tailState, text, usedTail);
    this.lastEnd = machine.lastEnd;
    return start;
  }

  findLiteral(text, from, sticky, isString) {
    let start;
    if (sticky) start = this.hasLiteralAt(text, from) ? from : -1;
    else start = isString ? this.findNeedle(text, from) : this.findNeedleBytes(text, from);
    this.lastEnd = start + this.literal.length;
    return start;
  }

  hasLiteralAt(text, from) {
    const { literal } = this;
    if (typeof text === 'string') return text.startsWith(literal, from);
    if (from + literal.length > text.length) return false;
    for (let k = 0; k < literal.length; k++)
      if (text[from + k] !== charCodeAt(literal, k)) return false;
    return true;
  }

  found(bounds) {
    if (!bounds) return -1;
    this.lastEnd = bounds[1];
    return bounds[0];
  }

  /** The bounds of a match and its groups, where one group is the whole match and no other is set. */
  withGroup([start, end], group) {
    const bounds = new Array(2 * this.groupCount + 2).fill(-1);
    bounds[0] = bounds[2 * group] = start;
    bounds[1] = bounds[2 * group + 1] = end;
    return bounds;
  }

  /** The bounds of the first match and its groups as a flat list, or null. Parameters as for find(). */
  exec(text, from, sticky = false, prefiltered = false, tail, tailState) {
    if (!this._ready) this.init();
    if ((this.atStart && from > 0) || text.length - from < this.minLen) return null;
    if (!this.groupCount) {
      const start = this.find(text, from, sticky, prefiltered, tail, tailState);
      return start < 0 ? null : [start, this.lastEnd];
    }
    const isString = typeof text === 'string';
    if (!sticky) {
      this.initScanners();
      const { scanner } = this,
        scan = isString ? scanner?.find : scanner?.findBytes;
      if (!prefiltered && !this.prefilter(text, from, isString, false, !scan)) return null;
      if (scan) {
        const bounds = scan(text, from);
        return bounds && this.withGroup(bounds, scanner.group);
      }
      from = this.skipToPrefix(text, from);
      if (from < 0) return null;
      this.slowCalls++;
    }
    if (isString && this.slowCalls < QUICK_CALLS && text.length - from <= MAX_QUICK_TEXT) {
      const bounds = quickExec(this.re, this.groupCount, text, from, sticky);
      if (bounds !== undefined) return bounds;
    }
    if (!sticky) {
      if (text.length - from > MIN_PIVOT_TEXT || !isString) this.initPivot();
      if (this.shouldTryPivot(text, from)) {
        const bounds = this.execPivot(text, from);
        if (bounds !== undefined) return bounds;
      }
    }
    if (isString) {
      const match = this.execNative(text, from, sticky, true);
      if (match === null) return null;
      if (match !== undefined) {
        const bounds = [];
        for (const span of match.indices)
          if (span) bounds.push(span[0], span[1]);
          else bounds.push(-1, -1);
        return bounds;
      }
    }
    const usedTail = tail ?? (tailState ? resolveTail(tailState, text) : null),
      bounds = this.machine().exec(text, from, sticky, usedTail);
    if (tailState && !tail) saveTail(tailState, text, usedTail);
    return bounds;
  }
}

const flagBits = ({ ignoreCase, dotAll }) =>
  ONE_LINE | (ignoreCase ? FOLD_CASE : 0) | (dotAll ? DOT_NL : 0);

/** Whether a pattern has so many different characters and classes that only bytes are practical. */
function hugeAlphabet(re) {
  const seen = new Set();
  let size = 0;
  const walk = (node) => {
    if (node.subs) node.subs.forEach(walk);
    if (!isOneChar(node)) return;
    const key = node.op === OP_LITERAL ? node.codePoint : node.ranges;
    if (seen.has(key)) return;
    seen.add(key);
    size += node.op === OP_LITERAL ? 2 : node.ranges.length;
  };
  walk(re);
  return seen.size > 2000 || seen.size * size > 4e6;
}

const hasNonAscii = (node) =>
  isOneChar(node)
    ? classOfNode(node).at(-1) >= 0x80
    : node.subs !== null && node.subs.some(hasNonAscii);

/**
 * Whether the engine has to decode Buffers for this pattern. As a pattern of bytes it is faster to
 * match while its program stays small, but past this many instructions the DFA fills its cache over
 * and over. FAST_RE2_UTF8=1 decodes for every pattern with characters outside ASCII, which is how
 * tests get there with small ones.
 */
const UTF8_ENGINE_MIN_INSTS = 1 << 14;
const decodesUtf8 = (re) =>
  process.env.FAST_RE2_UTF8 === '1' ||
  (progSizeBound(re) > UTF8_ENGINE_MIN_INSTS && progSize(re) > UTF8_ENGINE_MIN_INSTS);

/** A pattern with its matchers for strings and for bytes, which are made when needed. */
class Pattern {
  /**
   * @param parsed true for a source that is a plain literal, or { re, groupCount, groupNames }, or
   *   null to parse the source
   */
  constructor(source, options, parsed = null) {
    this.source = source;
    this._options = options;
    this._text = this._binary = null;
    this.decodeOnThrash = false;
    this._plainLiteral = parsed === true ? source : null;
    this._needsBytes = parsed === true ? false : null;
    const { re, groupCount, groupNames } =
      parsed === true
        ? { re: null, groupCount: 0, groupNames: null }
        : (parsed ?? this.parseSource());
    this._re = re;
    this.groupCount = groupCount;
    this.groupNames = groupNames ?? [];
  }
  parseSource() {
    const parsed = parse(this.source, flagBits(this._options)),
      names = parsed.groupNames;
    if ((this.source.length > 4000 || this.source.includes('{')) && tooLarge(parsed.re))
      throw new SyntaxError('pattern too large - compile failed');
    if (names && new Set(names.map(([name]) => name)).size < names.length)
      throw new SyntaxError('duplicate capture group name');
    return parsed;
  }
  get re() {
    return (this._re ??= parse(this.source, flagBits(this._options)).re);
  }
  /** Whether strings have to be matched as UTF-8, too. */
  get needsBytes() {
    return (this._needsBytes ??=
      containsOp(this.re, OP_ANY_BYTE) ||
      (containsOp(this.re, OP_NO_WORD_BOUNDARY) && canBeEmpty(this.re)) ||
      (this.re.subs !== null && hugeAlphabet(this.re)));
  }
  get text() {
    return (this._text ??= new Matcher(
      this._plainLiteral === null ? this.re : null,
      this.groupCount,
      this.groupNames,
      this._plainLiteral,
    ));
  }
  get binary() {
    if (!this._binary) {
      const re = coalesce(this.re),
        canDecode = !this.needsBytes && hasNonAscii(re),
        isUtf8 = canDecode && decodesUtf8(re);
      this._binary = this.binaryMatcher(re, isUtf8);
      this.decodeOnThrash = canDecode && !isUtf8;
    } else if (this.decodeOnThrash && this._binary.thrashes) {
      // The program over characters can fit the bit masks even when the byte program cannot.
      this._binary = this.binaryMatcher(coalesce(this.re), true);
      this.decodeOnThrash = false;
    }
    return this._binary;
  }
  binaryMatcher(re, isUtf8) {
    return new Matcher(
      isUtf8 ? re : toBytePattern(re),
      this.groupCount,
      this.groupNames,
      null,
      isUtf8 ? UTF8 : BYTES,
    );
  }
}

// The bits of an RE2 object's flags.
const FLAG_GLOBAL = 2,
  FLAG_IGNORE_CASE = 4,
  FLAG_DOT_ALL = 16;

// ---- replacements -------------------------------------------------------------------------------

// Parts of a replacement besides strings and the numbers of groups; 0 is the match.
const BEFORE_MATCH = -1,
  AFTER_MATCH = -2;

const digitValue = (code) => (code >= 48 && code <= 57 ? code - 48 : -1);

/** The highest number after a $ in a replacement, or 0. */
function highestReference(template, inBytes) {
  let highest = 0;
  for (let i = 0; i < template.length;) {
    const code = charCodeAt(template, i);
    if (code !== 36) {
      i += inBytes ? utf8Width(code) : 1;
      continue;
    }
    const next = template[i + 1],
      digit1 = digitValue(charCodeAt(template, i + 1)),
      digit2 = digitValue(charCodeAt(template, i + 2)),
      close = next === '<' ? template.indexOf('>', i) : -1;
    if (close >= 0) i = close + 1;
    else if (digit1 >= 0) {
      highest = Math.max(highest, digit2 < 0 ? digit1 : digit1 * 10 + digit2);
      i += digit2 < 0 ? 2 : 3;
    } else i += next && "$&`'<".includes(next) ? 2 : 1;
  }
  return highest;
}

/**
 * Splits a replacement string into { constant } if it is the same for every match, else into
 * { parts, expand }, where expand(input, bounds) gives the text for a match, or chunks for a
 * raw Buffer that may not fit into a string.
 */
function parseTemplate(template, inBytes, groupCount, groupNames) {
  if (!template.includes('$')) return { constant: template, expand: null, parts: null };
  const nameToIndex = new Map(groupNames),
    usableGroups = nameToIndex.size
      ? groupCount
      : Math.min(groupCount, highestReference(template, inBytes)),
    parts = [];
  let text = '';
  const addPart = (part) => {
    if (text) parts.push(text);
    text = '';
    parts.push(part);
  };
  for (let i = 0; i < template.length;) {
    const code = charCodeAt(template, i);
    if (code !== 36) {
      const width = inBytes ? utf8Width(code) : 1;
      text += template.slice(i, i + width);
      i += width;
      continue;
    }
    const next = template[i + 1],
      digit1 = digitValue(charCodeAt(template, i + 1)),
      digit2 = digitValue(charCodeAt(template, i + 2));
    i += 2;
    if (next === '$') text += '$';
    else if (next === '&') addPart(0);
    else if (next === '`') addPart(BEFORE_MATCH);
    else if (next === "'") addPart(AFTER_MATCH);
    else if (next === '<') {
      const close = nameToIndex.size ? template.indexOf('>', i) : -1;
      if (close < 0) text += '$<';
      else {
        const name = template.slice(i, close),
          index = nameToIndex.get(inBytes ? bytesOf(name).toString() : name);
        if (index !== undefined) addPart(index);
        i = close + 1;
      }
    } else if (digit1 >= 0 && digit2 >= 0) {
      const number = digit1 * 10 + digit2;
      i++;
      if (number > 0 && number <= usableGroups) addPart(number);
      else if (digit1 > 0 && digit1 <= usableGroups) {
        addPart(digit1);
        text += digit2;
      } else text += `$${digit1}${digit2}`;
    } else if (digit1 > 0 && digit1 <= usableGroups) addPart(digit1);
    else if (digit1 >= 0) text += '$' + digit1;
    else {
      text += '$';
      i--;
    }
  }
  if (text) parts.push(text);
  if (parts.every((part) => typeof part === 'string'))
    return { constant: parts.join(''), expand: null, parts: null };
  return {
    constant: null,
    parts,
    expand: (input, bounds) => {
      if (typeof input !== 'string') return parts.map((part) => partOfText(part, input, bounds));
      let out = '';
      for (const part of parts) out += partOfText(part, input, bounds);
      return out;
    },
  };
}

/** A literal part of the template or the slice it refers to. */
function partOfText(part, input, bounds) {
  if (typeof part === 'string') return part;
  if (part === BEFORE_MATCH) return input.slice(0, bounds[0]);
  if (part === AFTER_MATCH) return input.slice(bounds[1]);
  return bounds[2 * part] < 0 ? '' : input.slice(bounds[2 * part], bounds[2 * part + 1]);
}

const binaryReplacement = (value) => {
  const carrier = binaryCarrier(value);
  if (carrier === null) return null;
  const bytes = bytesOf(carrier);
  return { carrier, text: isUtf8(bytes) ? bytes.toString() : null };
};

// For generated code: r is what the replacer has returned, g the text before the match, o the result
// so far. As soon as a result is not a string (y=1), all of them become carriers of UTF-8 bytes. fR is
// replacerResult.
const REPLACER_RESULT_CODE =
    "if(y||typeof r!=='string'||r.includes('\\0')||!r.isWellFormed()){r=fR(r,y);if(typeof r!=='string'){o=fR.toCarrier(o);y=1;r=r.carrier}if(y)g=fR.toCarrier(g)}",
  REPLACER_END_CODE = '(y?fR.fromCarrier(o+fR.toCarrier(s.slice(l))):o+s.slice(l))';

/**
 * The text for what a replacer function has returned: a string, or a carrier of its bytes with
 * inBytes; or for bytes that are not UTF-8 what binaryReplacement gives.
 */
function replacerResult(value, inBytes) {
  if (typeof value !== 'string') {
    const bin = binaryReplacement(value);
    if (bin) return inBytes ? bin.carrier : (bin.text ?? bin);
    value = `${value}`;
  }
  const nul = value.indexOf('\0');
  if (nul >= 0) value = value.slice(0, nul);
  const text = value.isWellFormed() ? value : value.toWellFormed();
  return inBytes ? textCarrier(text) : text;
}
replacerResult.toCarrier = textCarrier;
replacerResult.fromCarrier = (carrier) => bytesOf(carrier).toString();

const wantsBuffers = (fn) => {
  const flag = fn.useBuffers;
  return flag !== undefined && flag !== null && flag !== false && flag !== 0 && flag !== '';
};

// ---- results ------------------------------------------------------------------------------------

/** [name, index] pairs in the order of the bytes of the names. */
const sortedNames = (names) =>
  names.length < 2
    ? names
    : names.toSorted(([a], [b]) => Buffer.compare(Buffer.from(a), Buffer.from(b)));

const asMatch = (arr, index, input, groups) => {
  arr.index = index;
  arr.input = input;
  arr.groups = groups;
  return arr;
};

const splitLimit = (limit) =>
    typeof limit === 'number' && limit >= 1 ? Math.floor(limit) : Infinity,
  // String.prototype.split wraps limits to uint32; undefined means no limit.
  nativeSplitLimit = (limit) => {
    const max = splitLimit(limit);
    return max > 0xffffffff ? undefined : max;
  };

// How a Subject holds its input, and so what its positions count and what its pieces are.
const SUBJECT_TEXT = 0, // the string itself: UTF-16 units, strings
  SUBJECT_BYTES = 1, // a Buffer, or its Latin-1 carrier string: bytes, Buffers
  SUBJECT_UTF8 = 2; // the carrier of a string's UTF-8 bytes: bytes, strings

const alignToCodePoint = (text, pos) =>
  pos < text.length && splitsPair(text, pos) ? pos + 1 : pos;

/** An input in the form in which its matcher takes it. index is a lastIndex, pos the place in text. */
class Subject {
  constructor(kind, text, input, matcher) {
    this.kind = kind;
    this.text = text;
    this.input = input;
    this.size = (kind === SUBJECT_UTF8 ? input : text).length;
    this.matcher = matcher;
    this.inBytes = kind !== SUBJECT_TEXT;
    this.index = this.pos = 0;
    // What utf16Offset() has counted so far.
    this.scanPos = this.scanUnits = 0;
  }

  /** Moves to an index, from the one before if that is possible: a loop over matches takes O(n). */
  seek(index) {
    if (this.kind === SUBJECT_BYTES) {
      this.pos = index > this.size ? 0 : index;
      return;
    }
    if (index === this.index) return;
    if (index < this.index || index > this.size) this.index = this.pos = 0;
    if (index === this.size) this.pos = this.text.length;
    else if (index < this.size) {
      const distance = index - this.index;
      this.pos = this.inBytes
        ? byteIndex(this.text, distance, this.pos)
        : alignToCodePoint(this.text, Math.min(this.pos + distance, this.size));
    }
    this.index = index;
  }

  piece(from, to) {
    const { text } = this;
    if (!this.inBytes) return text.slice(from, to);
    if (typeof text !== 'string')
      return this.kind === SUBJECT_UTF8 ? text.toString('utf8', from, to) : copyOf(text, from, to);
    const bytes = bytesOf(text.slice(from, to));
    return this.kind === SUBJECT_UTF8 ? bytes.toString() : bytes;
  }

  inputLength(from, to) {
    return this.kind === SUBJECT_UTF8 ? utf16Length(this.text, from, to) : to - from;
  }

  /** inputLength(0, pos) for positions that only grow. */
  utf16Offset(pos) {
    if (this.kind !== SUBJECT_UTF8) return pos;
    const { text } = this;
    while (this.scanPos < pos) {
      const byte = typeof text === 'string' ? charCodeAt(text, this.scanPos) : text[this.scanPos],
        width = utf16Width(byte),
        units = width === 4 ? 2 : 1;
      if (this.scanPos + width > pos) return this.scanUnits + units;
      this.scanPos += width;
      this.scanUnits += units;
    }
    return this.scanUnits;
  }

  /** The position after the character at pos: the step past an empty match. */
  after(pos) {
    const { text } = this;
    if (!this.inBytes) return pos + codePointUnits(text, pos);
    return pos + utf8Width(typeof text === 'string' ? charCodeAt(text, pos) : text[pos]);
  }
}

// ---- the methods of an RE2 object ---------------------------------------------------------------

/**
 * Whether a native RegExp is right, and the fastest way, to go through all matches of a text, if a
 * scanner is faster for runs of minRun characters and more.
 */
const canUseNativeGlobal = (matcher, textLen, minRun = 0) => {
  const info = matcher.nativeInfo();
  if (!info || !info.unanchored || info.singleLine || info.guard) return false;
  if (matcher.atEnd || matcher.scanner?.min >= minRun) return false;
  // Without the u flag an empty match could split a surrogate pair.
  if (!info.unicode && matcher.literal === null && canBeEmpty(matcher.re)) return false;
  if (textLen > MIN_PIVOT_TEXT) matcher.initPivot();
  const { pivot } = matcher;
  if (!pivot) return true;
  return pivot.kind !== PIVOT_RUN_AT_LINE_END && textLen <= SHORT_TEXT;
};

/** Whether exec() may return what a native RegExp does for a search from the start of a text. */
const canReturnNative = (matcher) => {
  matcher.initScanners();
  const info = matcher.nativeInfo();
  return (
    info !== null &&
    info.unanchored &&
    info.namesOk &&
    !matcher.atEnd &&
    !matcher.endCheck &&
    !matcher.scanner &&
    // With a guard V8 takes long to find nothing, so there has to be a literal to look for first.
    (!info.guard || matcher.needle !== '')
  );
};

/**
 * All matches as exec() returns them. Other calls may use the RegExp in between. Returns where to
 * go on with the engine, or -1 if there are no more matches.
 */
function* matchAllNative(matcher, rx, text, from) {
  while (from <= text.length) {
    const match = matcher.runNative(rx, text, from);
    if (match === undefined) return from;
    if (!match) return -1;
    from = match.index + match[0].length;
    if (!match[0]) from += codePointUnits(text, from);
    yield match;
  }
  return -1;
}

/**
 * (text, from = 0) => the match from there on as exec() returns it, or null; for generated code.
 * groupsObject makes the groups of a match.
 */
function generatedExec(matcher, withPivot, groupsObject) {
  // Asked at every call, so do not build the closures below when nothing was generated.
  const compiled = matcher.jsExec(withPivot);
  if (!compiled && !matcher.scanner) return null;
  const slice = matcher.isBytes ? copyOf : (text, from, to) => text.slice(from, to),
    execBounds =
      (find) =>
      (text, from = 0) => {
        const bounds = find(text, from);
        return bounds && asMatch([slice(text, bounds[0], bounds[1])], bounds[0], text);
      };
  switch (compiled?.kind) {
    case JS_EXEC_AT_END:
    case JS_PIVOT_EXEC:
      return compiled.exec;
    case JS_FIND_AT_END:
      return (text, from = 0) => {
        const start = compiled.find(text, from);
        return start < 0 ? null : asMatch([slice(text, start, text.length)], start, text);
      };
    case JS_BOUNDS:
    case JS_PIVOT:
      return execBounds(compiled.find);
    default: {
      const { scanner, groupCount, groupNames, isBytes } = matcher,
        find = isBytes ? scanner?.findBytes : scanner?.find;
      if (!find) return null;
      if (!groupCount) return execBounds(find);
      const { group } = scanner;
      return (text, from = 0) => {
        const bounds = find(text, from);
        if (!bounds) return null;
        const pieces = new Array(groupCount + 1).fill(undefined);
        pieces[0] = slice(text, bounds[0], bounds[1]);
        pieces[group] = slice(text, bounds[0], bounds[1]);
        return asMatch(pieces, bounds[0], text, groupsObject(groupNames, pieces));
      };
    }
  }
}

/** The fastest test for Buffers, or null if there is nothing better than Matcher.test(). */
function makeBufferTest(binary, onThrashing) {
  const { literal, caseInsensitiveScanner } = binary;
  if (literal !== null) return (buf) => binary.findNeedleBytes(buf, 0) >= 0;
  if (caseInsensitiveScanner) return (buf) => caseInsensitiveScanner.findBytes(buf, 0) >= 0;
  const rangeTest = binary.isUtf8 ? null : makeByteRangeTest(binary.re);
  if (rangeTest) return rangeTest;
  binary.initScanners();
  const findBytes = binary.testScanner?.findBytes;
  if (findBytes) return (buf) => findBytes(buf, 0) !== null;
  const compiled = binary.jsTest(true);
  if (compiled?.test) {
    if (!binary.needle || binary.atStart || binary.atEnd) return compiled.test;
    return (buf) =>
      (buf.length <= SHORT_TEXT || binary.findNeedleBytes(buf, binary.needleAt, true) >= 0) &&
      compiled.test(buf);
  }

  const machine = binary.trimmedMachine();
  if (machine.anchoredEndOnly) {
    const dfa = machine.backDFA();
    return (buf) => dfa.searchBackward(buf, buf.length, 0, false) >= 0;
  }
  if (machine.anchoredBothEnds) return null;
  const dfa = machine.searchDFA();
  return (buf) => {
    if (binary.needle && !binary.prefilter(buf, 0, false, false, true)) return false;
    const start = binary.skipToPrefix(buf, 0);
    if (start < 0) return false;
    const end = dfa.searchForward(buf, start, false);
    if (dfa.thrashes && onThrashing) onThrashing();
    return end >= 0;
  };
}

/** The pieces between pairs of positions; undefined for a group that is not part of the match. */
const piecesOf = (bounds, piece) => {
  const out = [];
  for (let i = 0; i < bounds.length; i += 2)
    out.push(bounds[i] < 0 ? undefined : piece(bounds[i], bounds[i + 1]));
  return out;
};

/** Puts together the result of a replacement in a Subject. */
class ReplacementOutput {
  constructor(subject) {
    this.subject = subject;
    this.out = '';
    this.copied = 0;
    // A replacement with bytes that are not UTF-8 turns the output into a carrier.
    this.isCarrier = false;
    // A string cannot hold a large Buffer.
    this.isBuffer = subject.kind === SUBJECT_BYTES;
    this.chunks = [];
  }

  // Batch small pieces as Latin-1. A large gap or template reference can exceed the string limit.
  appendBytes(piece) {
    if (this.out.length + piece.length > MAX_STRING_PIECE) {
      this.chunks.push(
        bytesOf(this.out),
        typeof piece === 'string' ? bytesOf(piece) : copyOf(piece, 0, piece.length),
      );
      this.out = '';
    } else this.out += typeof piece === 'string' ? piece : piece.latin1Slice(0, piece.length);
  }

  replace(start, end, replacement) {
    let gap = this.subject.text.slice(this.copied, start);
    this.copied = end;
    if (this.isBuffer) {
      this.appendBytes(gap);
      if (typeof replacement === 'string') this.appendBytes(replacement);
      else for (const piece of replacement) this.appendBytes(piece);
      return;
    }
    if (typeof replacement !== 'string') {
      if (!this.isCarrier) this.out = textCarrier(this.out);
      this.isCarrier = true;
      replacement = replacement.carrier;
      gap = textCarrier(gap);
    } else if (this.isCarrier) {
      replacement = textCarrier(replacement);
      gap = textCarrier(gap);
    }
    this.out += gap + replacement;
  }

  finish() {
    const { subject, copied, out } = this,
      rest = subject.text.slice(copied);
    if (this.isBuffer) {
      if (this.chunks.length || out.length + rest.length > MAX_STRING_PIECE)
        return Buffer.concat([
          ...this.chunks,
          bytesOf(out),
          typeof rest === 'string' ? bytesOf(rest) : rest,
        ]);
      this.appendBytes(rest);
      return bytesOf(this.out);
    }
    const result = out + (this.isCarrier ? textCarrier(rest) : rest);
    return this.isCarrier || subject.inBytes ? bytesOf(result).toString() : result;
  }
}

const MAX_STRING_PIECE = 1 << 24,
  // How many replacements with groups get a function of their own, and up to which length.
  MAX_COMPILED_TEMPLATES = 16,
  MAX_COMPILED_TEMPLATE_LEN = 256,
  // Longer replacements in a Buffer are left to ReplacementOutput.
  MAX_BYTES_REPLACEMENT = 4;

/**
 * The methods of RE2 objects. privateAccess reads and writes the private fields of an object, see
 * RE2Object in re2.js: sharedState() is what this module keeps for it, and the set...Fn() functions
 * install a function that answers all later calls with a string, as far as lastIndex allows.
 */
function bindRE2(privateAccess, RE2) {
  const {
    sharedState,
    getLastIndex,
    setLastIndex,
    resetLastIndex,
    groupsOf: groupsObject,
    setExecFn,
  } = privateAccess;

  const makePattern = (instance, state) => {
    const { re2Source, plainLiteral, groupCount, groupNames, flags } = state;
    let parsed = null;
    if (plainLiteral !== null && plainLiteral === re2Source) parsed = true;
    else {
      const re = privateAccess.parsedAst(instance);
      if (re) parsed = { re, groupCount, groupNames };
    }
    const options = {
      ignoreCase: (flags & FLAG_IGNORE_CASE) !== 0,
      dotAll: (flags & FLAG_DOT_ALL) !== 0,
    };
    return new Pattern(re2Source, options, parsed);
  };
  const patternOf = (instance, state) => (state.pattern ??= makePattern(instance, state));

  /** The matcher for strings as they are, or null if the pattern needs their bytes. */
  const textMatcher = (instance, state = sharedState(instance)) => {
    if (!state.matcher) {
      const pattern = patternOf(instance, state);
      if (!pattern.needsBytes) {
        pattern.text.init();
        state.matcher = pattern.text;
      }
    }
    return state.matcher;
  };

  /**
   * @param isWhole whether all of a Buffer will be read, so that a string of it pays
   * @param isLoop whether the next call can go on in the same text from lastIndex
   */
  const subjectOf = (instance, state, input, isWhole, isLoop = false) => {
    const pattern = patternOf(instance, state),
      lastIndex = getLastIndex(instance);
    if (typeof input !== 'string') {
      const buf = bufferOver(input);
      if (buf) {
        state.keptSubject = null;
        const text = isWhole && buf.length <= MAX_CARRIER ? buf.latin1Slice(0, buf.length) : buf,
          subject = new Subject(SUBJECT_BYTES, text, undefined, pattern.binary);
        subject.seek(lastIndex);
        return subject;
      }
      input = `${input}`;
    }
    // A loop over the matches in a string must not convert it again each time.
    if (state.keptSubject && state.keptSubject.input === input) {
      state.keptSubject.seek(lastIndex);
      return state.keptSubject;
    }
    const matcher = textMatcher(instance, state);
    let subject;
    if (matcher) {
      subject = new Subject(SUBJECT_TEXT, input, input, matcher);
      state.keptSubject = alignToCodePoint(input, lastIndex) === lastIndex ? null : subject;
    } else {
      const carrier = textCarrier(input),
        kind = carrier === input ? SUBJECT_TEXT : SUBJECT_UTF8;
      subject = new Subject(kind, carrier, input, pattern.binary);
      if (isLoop) state.keptSubject = state.updatesLastIndex || lastIndex > 0 ? subject : null;
    }
    subject.seek(lastIndex);
    return subject;
  };

  const noMatch = (instance, state) => {
    if (state.updatesLastIndex) resetLastIndex(instance);
    return null;
  };
  /** What a global match returns; a match also resets lastIndex. */
  const allMatches = (instance, out) => {
    if (!out.length) return null;
    resetLastIndex(instance);
    return out;
  };

  /** Whether the matcher for strings can start at lastIndex, or else a Subject is needed. */
  const startsPlainly = (state, input, lastIndex) =>
    !state.keptSubject &&
    lastIndex <= input.length &&
    alignToCodePoint(input, lastIndex) === lastIndex;

  // ---- test, search ----

  const testFromStart = (instance, state, input) => {
    if (typeof input === 'string') {
      const matcher = textMatcher(instance, state);
      if (matcher) {
        const result = matcher.test(input, 0),
          { nativeTest, fastTest } = matcher;
        if (nativeTest) privateAccess.setTestRegExp(instance, nativeTest);
        if (fastTest || !nativeTest)
          privateAccess.setTestFn(instance, fastTest ?? ((text) => matcher.test(text, 0)));
        return result;
      }
    } else if (Buffer.isBuffer(input)) {
      const { binary, decodeOnThrash } = patternOf(instance, state);
      binary.init();
      // When the engine thrashes, the next call may get another matcher.
      state.bufferTest = makeBufferTest(
        binary,
        decodeOnThrash ? () => (state.bufferTest = null) : null,
      );
      return state.bufferTest ? state.bufferTest(input) : binary.test(input, 0);
    }
    const subject = subjectOf(instance, state, input, false);
    return subject.matcher.test(subject.text, 0);
  };
  const test = (instance, input) => {
    const state = sharedState(instance),
      { sticky } = state;
    if (!state.updatesLastIndex) return testFromStart(instance, state, input);
    if (typeof input === 'string') {
      const matcher = textMatcher(instance, state),
        lastIndex = getLastIndex(instance);
      if (matcher && startsPlainly(state, input, lastIndex)) {
        if (matcher.find(input, lastIndex, sticky, false, null, state) < 0) {
          resetLastIndex(instance);
          return false;
        }
        setLastIndex(instance, matcher.lastEnd);
        return true;
      }
    }
    const subject = subjectOf(instance, state, input, false, true),
      { matcher, text, pos } = subject,
      lastIndex = getLastIndex(instance);
    if (lastIndex > subject.size || matcher.find(text, pos, sticky, false, null, state) < 0) {
      resetLastIndex(instance);
      return false;
    }
    setLastIndex(instance, lastIndex + subject.inputLength(pos, matcher.lastEnd));
    return true;
  };

  const search = (instance, input) => {
    const state = sharedState(instance),
      { sticky } = state;
    if (typeof input === 'string') {
      const matcher = textMatcher(instance, state);
      if (matcher) return matcher.find(input, 0, sticky);
    } else if (Buffer.isBuffer(input))
      return patternOf(instance, state).binary.find(input, 0, sticky);
    const subject = subjectOf(instance, state, input, false),
      start = subject.matcher.find(subject.text, 0, sticky);
    return start < 0 ? -1 : subject.inputLength(0, start);
  };

  // ---- exec ----

  /** Runs what generatedExec() gives, and lets later calls go to it directly. */
  const execGenerated = (instance, state, input, lastIndex, execFrom, isBuffer) => {
    const install = (fn) => {
      if (isBuffer) state.bufferExec = fn;
      else setExecFn(instance, fn);
    };
    if (!state.updatesLastIndex) {
      install(execFrom);
      const match = execFrom(input, lastIndex);
      // Here the result counts from lastIndex on.
      if (match) match.index -= lastIndex;
      return match;
    }
    const execNext = (text) => {
      const from = getLastIndex(instance);
      if (from > text.length) return noMatch(instance, state);
      if (!isBuffer && !startsPlainly(state, text, from)) return exec(instance, text);
      const match = execFrom(text, from);
      if (!match) return noMatch(instance, state);
      setLastIndex(instance, match.index + match[0].length);
      return match;
    };
    install(execNext);
    return execNext(input);
  };

  /**
   * Runs a native RegExp that needs no lastIndex, and lets later calls go to it directly where
   * every text can. The input has passed Matcher.prefilter().
   */
  const execNativeFirst = (instance, matcher, input, hasIndices, rx) => {
    const { needle, needleAt } = matcher,
      info = matcher.nativeInfo();
    if (matcher.pivot) {
      if (input.length <= SHORT_TEXT && needle.length >= 2)
        setExecFn(instance, (text) =>
          text.length <= SHORT_TEXT ? rx.exec(text) : exec(instance, text),
        );
      return rx.exec(input);
    }
    // V8 looks for a literal at the start of a pattern by itself.
    const looksForNeedle =
      info.guard ||
      (needle.length >= 3 &&
        !matcher.atStart &&
        (hasIndices || info.unicode || !matcher.prefix.includes(needle)));
    if (info.singleLine) {
      if (!looksForNeedle)
        setExecFn(instance, (text) => (text.includes('\n') ? exec(instance, text) : rx.exec(text)));
    } else if (looksForNeedle)
      setExecFn(instance, (text) => (text.indexOf(needle, needleAt) < 0 ? null : rx.exec(text)));
    else privateAccess.setExecRegExp(instance, rx);
    return rx.exec(input);
  };

  /** Makes the match of a native RegExp what exec() has to return. */
  const finishNativeMatch = (instance, state, match, namesOk, lastIndex) => {
    if (!match) return noMatch(instance, state);
    const { updatesLastIndex, hasIndices, groupNames } = state;
    if (updatesLastIndex) setLastIndex(instance, match.index + match[0].length);
    else if (lastIndex > 0) {
      match.index -= lastIndex;
      for (const span of match.indices ?? [])
        if (span) {
          span[0] -= lastIndex;
          span[1] -= lastIndex;
        }
    }
    if (!namesOk) {
      match.groups = groupsObject(groupNames, match);
      if (hasIndices) match.indices.groups = groupsObject(groupNames, match.indices);
    }
    return match;
  };

  /** Returns undefined if the match has to be put together from a Subject. */
  const execString = (instance, state, input, matcher, lastIndex, tail) => {
    const { updatesLastIndex, sticky, hasIndices, groupNames } = state;
    if (!matcher.prefilter(input, lastIndex, true, sticky)) return noMatch(instance, state);
    if (input.length > MIN_PIVOT_TEXT) matcher.initPivot();
    else matcher.initScanners();
    const info = matcher.nativeInfo(),
      { pivot, scanner } = matcher;

    const canGoNative = !updatesLastIndex && !lastIndex && canReturnNative(matcher),
      flags = hasIndices ? 'd' : '';
    if (
      canGoNative &&
      !info.singleLine &&
      (!pivot || (input.length <= SHORT_TEXT && matcher.needle.length >= 2))
    ) {
      const rx = matcher.nativeRx(flags);
      if (rx) return execNativeFirst(instance, matcher, input, hasIndices, rx);
    }

    if (!sticky && !hasIndices) {
      const execFrom = generatedExec(matcher, info !== null && info.guard !== null, groupsObject);
      if (execFrom) return execGenerated(instance, state, input, lastIndex, execFrom, false);
    }

    const usePivot = pivot && input.length - lastIndex > SHORT_TEXT;
    if (sticky || (!usePivot && !scanner)) {
      if (canGoNative && !(info.singleLine && input.includes('\n'))) {
        const rx = matcher.nativeRx(flags);
        if (rx) return execNativeFirst(instance, matcher, input, hasIndices, rx);
      }
      const match = matcher.execNative(input, lastIndex, sticky, hasIndices);
      if (match !== undefined)
        return finishNativeMatch(instance, state, match, info.namesOk, lastIndex);
    }

    if (hasIndices) return undefined;
    const tailState = !tail && updatesLastIndex ? state : null;
    if (!matcher.groupCount) {
      const start = matcher.find(input, lastIndex, sticky, true, tail, tailState);
      if (start < 0) return noMatch(instance, state);
      if (updatesLastIndex) setLastIndex(instance, matcher.lastEnd);
      return asMatch(
        [input.slice(start, matcher.lastEnd)],
        updatesLastIndex ? start : start - lastIndex,
        input,
      );
    }
    const bounds = matcher.exec(input, lastIndex, sticky, true, tail, tailState);
    if (!bounds) return noMatch(instance, state);
    if (updatesLastIndex) setLastIndex(instance, bounds[1]);
    const result = piecesOf(bounds, (from, to) => input.slice(from, to));
    return asMatch(
      result,
      updatesLastIndex ? bounds[0] : bounds[0] - lastIndex,
      input,
      groupsObject(groupNames, result),
    );
  };

  const execBuffer = (instance, state, input, lastIndex) => {
    const { updatesLastIndex, sticky, hasIndices, groupNames } = state;
    if (lastIndex > input.length) {
      if (updatesLastIndex) return noMatch(instance, state);
      lastIndex = 0;
    }
    const { binary } = patternOf(instance, state);
    if (!sticky && !hasIndices) {
      binary.initScanners();
      const execFrom = generatedExec(binary, true, groupsObject);
      if (execFrom) return execGenerated(instance, state, input, lastIndex, execFrom, true);
    }
    const tailState = updatesLastIndex ? state : null,
      bounds = binary.exec(input, lastIndex, sticky, false, null, tailState);
    if (!bounds) return noMatch(instance, state);
    if (updatesLastIndex) setLastIndex(instance, bounds[1]);
    const base = updatesLastIndex ? 0 : -lastIndex,
      result = piecesOf(bounds, (from, to) => copyOf(input, from, to));
    asMatch(result, bounds[0] + base, input, groupsObject(groupNames, result));
    if (hasIndices) {
      result.indices = piecesOf(bounds, (from, to) => [from + base, to + base]);
      result.indices.groups = groupsObject(groupNames, result.indices);
    }
    return result;
  };

  /** The match with positions in the input: bounds count from `from`, and that is at `base`. */
  const matchInSubject = (state, subject, bounds, from, base, input) => {
    const { groupNames } = state,
      result = piecesOf(bounds, (start, end) => subject.piece(start, end)),
      index = base + subject.inputLength(from, bounds[0]);
    asMatch(result, index, input, groupsObject(groupNames, result));
    if (state.hasIndices) {
      result.indices = piecesOf(bounds, (start, end) => {
        const at = base + subject.inputLength(from, start);
        return [at, at + subject.inputLength(start, end)];
      });
      result.indices.groups = groupsObject(groupNames, result.indices);
    }
    return result;
  };

  const exec = (instance, input, tail = null) => {
    const state = sharedState(instance),
      { updatesLastIndex, sticky } = state,
      lastIndex = getLastIndex(instance);
    if (typeof input === 'string') {
      const matcher = textMatcher(instance, state);
      if (matcher && startsPlainly(state, input, lastIndex)) {
        const result = execString(instance, state, input, matcher, lastIndex, tail);
        if (result !== undefined) return result;
      }
    } else if (Buffer.isBuffer(input)) return execBuffer(instance, state, input, lastIndex);
    else if (input instanceof Uint8Array) {
      // A plain Uint8Array takes the Buffer path over the same bytes, without a copy
      const result = execBuffer(instance, state, bufferOver(input), lastIndex);
      if (result) result.input = input;
      return result;
    }
    const subject = subjectOf(instance, state, input, false, true);
    if (updatesLastIndex && lastIndex > subject.size) return noMatch(instance, state);
    const { text, matcher, pos } = subject,
      tailState = !tail && updatesLastIndex ? state : null,
      bounds = matcher.exec(text, pos, sticky, false, tail, tailState);
    if (!bounds) return noMatch(instance, state);
    if (updatesLastIndex) setLastIndex(instance, lastIndex + subject.inputLength(pos, bounds[1]));
    return matchInSubject(state, subject, bounds, pos, updatesLastIndex ? lastIndex : 0, input);
  };

  // ---- match, matchAll ----

  const matchAllString = (instance, input, matcher) => {
    if (input.length > MIN_PIVOT_TEXT) matcher.initPivot();
    else matcher.initScanners();
    const { pivot, scanner } = matcher;
    if (pivot && (input.length > SHORT_TEXT || pivot.kind === PIVOT_TO_LINE_END)) {
      const findAll = makePivotMatchAll(pivot);
      if (findAll) {
        const matchText = (text) => allMatches(instance, findAll(text));
        privateAccess.setMatchFn(instance, matchText);
        return matchText(input);
      }
    }
    if (scanner?.matchAll) return allMatches(instance, scanner.matchAll(input));
    if (canUseNativeGlobal(matcher, input.length)) {
      const rx = matcher.nativeRx('g');
      if (rx) {
        const matchText = (text) => {
          if (!matcher.mayMatch(text)) return null;
          const result = text.match(rx);
          if (result) resetLastIndex(instance);
          return result;
        };
        if (!pivot) privateAccess.setMatchFn(instance, matchText);
        return matchText(input);
      }
    }
    const out = [],
      tail = scanner ? null : failedTail(input);
    for (let pos = 0; pos <= input.length;) {
      let start, end;
      if (scanner) {
        const bounds = scanner.find(input, pos);
        if (!bounds) break;
        start = bounds[0];
        end = bounds[1];
      } else {
        start = matcher.find(input, pos, false, false, tail);
        if (start < 0) break;
        end = matcher.lastEnd;
      }
      out.push(input.slice(start, end));
      pos = end > start ? end : start + codePointUnits(input, start);
    }
    return allMatches(instance, out);
  };

  const matchOnceString = (instance, state, input, matcher, lastIndex) => {
    if (!state.hasIndices) {
      const compiled = matcher.jsExec(true);
      let execText = null;
      if (compiled?.kind === JS_PIVOT_EXEC) execText = compiled.exec;
      else {
        const info = matcher.nativeInfo();
        if (canReturnNative(matcher) && !info.singleLine && !info.guard && !matcher.pivot) {
          const rx = matcher.nativeRx('');
          if (rx) execText = (text) => rx.exec(text);
        }
      }
      if (execText) {
        privateAccess.setMatchFn(instance, execText);
        return execText(input);
      }
    }
    setLastIndex(instance, 0);
    const result = privateAccess.exec(instance, input);
    setLastIndex(instance, lastIndex);
    return result;
  };

  const match = (instance, input) => {
    const state = sharedState(instance),
      global = (state.flags & FLAG_GLOBAL) !== 0,
      { sticky } = state,
      lastIndex = getLastIndex(instance);
    if (typeof input === 'string') {
      const matcher = textMatcher(instance, state);
      if (matcher) {
        if (lastIndex > input.length) {
          resetLastIndex(instance);
          return null;
        }
        if (global && !sticky) return matchAllString(instance, input, matcher);
        if (!global && !sticky && !state.keptSubject)
          return matchOnceString(instance, state, input, matcher, lastIndex);
      }
    } else if (Buffer.isBuffer(input) && global && !sticky && lastIndex <= input.length) {
      const ops = patternOf(instance, state).binary.stringOps();
      if (ops?.kind === OPS_BYTES) {
        state.bufferMatch = (buf) => {
          const result = ops.matchAll(buf);
          if (result) resetLastIndex(instance);
          return result;
        };
        return state.bufferMatch(input);
      }
    }
    const subject = subjectOf(instance, state, input, global, sticky && !global);
    if (lastIndex > subject.size) {
      resetLastIndex(instance);
      return null;
    }
    return global
      ? allMatches(instance, matchAllInSubject(subject, sticky))
      : matchOnceInSubject(instance, state, subject, input, lastIndex);
  };

  const matchAllInSubject = (subject, sticky) => {
    const { text, matcher } = subject,
      out = [],
      tail = failedTail(text);
    for (let pos = 0; pos <= text.length;) {
      const start = matcher.find(text, pos, sticky, false, tail);
      if (start < 0) break;
      const end = matcher.lastEnd;
      out.push(subject.piece(start, end));
      pos = end > start ? end : subject.after(start);
    }
    return out;
  };

  const matchOnceInSubject = (instance, state, subject, input, lastIndex) => {
    const { sticky } = state,
      pos = sticky ? subject.pos : 0,
      bounds = subject.matcher.exec(subject.text, pos, sticky);
    if (!bounds) {
      if (sticky) resetLastIndex(instance);
      return null;
    }
    const result = matchInSubject(state, subject, bounds, pos, 0, input);
    // Only the index counts from the start of the input, not the indices.
    result.index = subject.inputLength(0, bounds[0]);
    if (sticky) setLastIndex(instance, lastIndex + subject.inputLength(pos, bounds[1]));
    return result;
  };

  function* matchAllFallback(re, text, from = re.lastIndex) {
    const clone = new RE2(re),
      state = sharedState(clone),
      tail = failedTail(text);
    clone.lastIndex = from;
    for (;;) {
      const fastExec = state.updatesLastIndex ? privateAccess.getExecFn(clone) : null,
        match = fastExec ? fastExec(text) : exec(clone, text, tail);
      if (!match) return;
      if (!match[0]) {
        const next = getLastIndex(clone);
        setLastIndex(clone, next + codePointUnits(text, next));
      }
      yield match;
    }
  }

  // Like node-re2, read lastIndex at the first next(), even when no clone is needed.
  function* matchAll(instance, input) {
    if (!privateAccess.isRE2(instance)) return yield* matchAllFallback(instance, input);
    const state = sharedState(instance),
      matcher = textMatcher(instance, state),
      lastIndex = getLastIndex(instance);
    if (
      !matcher ||
      state.hasIndices ||
      state.sticky ||
      alignToCodePoint(input, lastIndex) !== lastIndex
    )
      return yield* matchAllFallback(instance, input);

    if (input.length > MIN_PIVOT_TEXT) matcher.initPivot();
    const { pivot } = matcher;
    if (
      pivot?.kind === PIVOT_LINE_START_CHOICE &&
      pivot.groups &&
      input.length > SHORT_TEXT &&
      !state.groupNames.length
    )
      return yield* matchAllAtLineStart(pivot, input, lastIndex);
    if (canUseNativeGlobal(matcher, input.length) && matcher.nativeInfo().namesOk) {
      const rx = matcher.nativeRx('g');
      if (rx) {
        const next = yield* matchAllNative(matcher, rx, input, lastIndex);
        if (next >= 0) yield* matchAllFallback(instance, input, next);
        return;
      }
    }
    return yield* matchAllFallback(instance, input);
  }

  // ---- split ----

  /** Returns undefined if the pieces have to be found one by one. */
  const splitString = (instance, input, matcher, limit) => {
    // No function in here may use input or limit of this call: the installed one shares its scope,
    // and would keep the text alive for as long as the pattern.
    const install = (splitText) => {
        privateAccess.setSplitFn(instance, splitText);
        return splitText;
      },
      ops = matcher.stringOps();
    if (ops?.kind === OPS_SPLIT)
      return install((text, limit) => ops.split(text, splitLimit(limit)))(input, limit);

    matcher.initScanners();
    const canSplitNative = canUseNativeGlobal(matcher, input.length, LONG_RUN),
      rx = canSplitNative ? matcher.nativeRx('') : null;
    if (ops?.kind === OPS_OPTIONAL_CHAR) {
      // Without the optional character the other one is all there is to look for.
      const { optional, lit } = ops;
      if (rx)
        return install((text, limit) =>
          text.split(text.includes(optional) ? rx : lit, nativeSplitLimit(limit)),
        )(input, limit);
      if (!input.includes(optional)) return input.split(lit, nativeSplitLimit(limit));
    }
    if (!rx || (matcher.literal === null && canBeEmpty(matcher.re))) return undefined;
    const splitText = (text, limit) => {
      return matcher.mayMatch(text) ? text.split(rx, nativeSplitLimit(limit)) : [text];
    };
    return (matcher.pivot ? splitText : install(splitText))(input, limit);
  };

  const split = (instance, input, limit) => {
    const state = sharedState(instance);
    if (typeof input === 'string' && input.length > 0) {
      const matcher = textMatcher(instance, state),
        out = matcher ? splitString(instance, input, matcher, limit) : undefined;
      if (out !== undefined) return out;
    } else if (Buffer.isBuffer(input) && input.length > 0) {
      const ops = patternOf(instance, state).binary.stringOps();
      if (ops?.kind === OPS_BYTES) {
        state.bufferSplit = (buf, limit) => ops.split(buf, splitLimit(limit));
        return state.bufferSplit(input, limit);
      }
    }
    const subject = subjectOf(instance, state, input, true),
      out = splitSubject(subject, state.groupCount > 0, splitLimit(limit));
    return out.length ? out : [input];
  };

  const splitSubject = (subject, hasGroups, maxPieces) => {
    const { text, matcher } = subject,
      size = text.length,
      tail = failedTail(text),
      out = [];
    let pos = 0,
      isAfterDelimiter = false;
    while (pos < size && out.length < maxPieces) {
      const bounds = hasGroups ? matcher.exec(text, pos, false, false, tail) : null;
      let start;
      if (hasGroups) start = bounds ? bounds[0] : -1;
      else start = matcher.find(text, pos, false, false, tail);
      if (start < 0) break;
      const end = hasGroups ? bounds[1] : matcher.lastEnd;
      isAfterDelimiter = end > start;
      if (isAfterDelimiter) {
        out.push(subject.piece(pos, start));
        pos = end;
        if (hasGroups)
          for (let i = 2; i < bounds.length; i += 2)
            out.push(bounds[i] < 0 ? undefined : subject.piece(bounds[i], bounds[i + 1]));
      } else {
        // An empty match splits after one character, and there is none before it.
        do {
          const next = Math.min(subject.after(pos), size);
          out.push(subject.piece(pos, next));
          pos = next;
        } while (pos <= start && pos < size && out.length < maxPieces);
      }
    }
    if (out.length < maxPieces && (pos < size || isAfterDelimiter))
      out.push(subject.piece(pos, size));
    if (out.length > maxPieces) out.length = maxPieces;
    return out;
  };

  // ---- replace ----

  const isPlainReplacement = (rep) =>
      typeof rep === 'string' && !rep.includes('$') && rep.isWellFormed(),
    isStringReplacer = (rep) => typeof rep === 'function' && !wantsBuffers(rep);

  /** Lets later calls with the same replacement go to a function directly. */
  const rememberReplace = (instance, state, input, rep, replaceText) => {
    const global = (state.flags & FLAG_GLOBAL) !== 0;
    privateAccess.setReplaceCache(instance, { replacement: rep, global, replace: replaceText });
    if (global) resetLastIndex(instance);
    return replaceText(input);
  };

  /** replace() for a pattern that is one class or its runs; undefined if there is no short way. */
  const replaceByOps = (instance, state, input, rep, ops) => {
    if (ops.kind === OPS_TRIM_ENDS && rep === '')
      return rememberReplace(instance, state, input, rep, ops.trimEnds);
    if (ops.kind !== OPS_REPLACE) return undefined;
    if (ops.replaceWith && isPlainReplacement(rep))
      return rememberReplace(instance, state, input, rep, ops.replaceWith(rep));
    // Even a class can have groups that never match, as in (a){0}b.
    if (!ops.replaceFn || state.groupCount || !isStringReplacer(rep)) return undefined;
    const replaceText = (text, replacer) => {
      const out = ops.replaceFn(text, replacer, replacerResult);
      resetLastIndex(instance);
      return out;
    };
    state.stringReplace = (text, replacer) =>
      isStringReplacer(replacer) ? replaceText(text, replacer) : undefined;
    return replaceText(input, rep);
  };

  /** replace() around a pivot, for a pattern with groups; undefined if there is no short way. */
  const replaceByPivot = (instance, state, input, rep, compiled) => {
    const { replaceConst, replaceFn, makeReplace } = compiled,
      global = (state.flags & FLAG_GLOBAL) !== 0;
    const install = () => {
      state.stringReplace ??= (text, replacer) => {
        let out;
        if (replaceConst && isPlainReplacement(replacer))
          out = replaceConst(text, replacer, global);
        else if (replaceFn && isStringReplacer(replacer))
          out = replaceFn(text, replacer, global, replacerResult);
        else return undefined;
        if (global) resetLastIndex(instance);
        return out;
      };
    };
    if (typeof rep === 'function') {
      if (!replaceFn || wantsBuffers(rep)) return undefined;
      install();
      const out = replaceFn(input, rep, global, replacerResult);
      if (global) resetLastIndex(instance);
      return out;
    }
    if (typeof rep !== 'string' || !rep.isWellFormed()) return undefined;
    const template = parseTemplate(rep, false, state.groupCount, state.groupNames);
    if (template.constant !== null) {
      if (!replaceConst) return undefined;
      if (!rep.includes('$')) install();
      return rememberReplace(instance, state, input, rep, (text) =>
        replaceConst(text, template.constant, global),
      );
    }
    if (rep.length > MAX_COMPILED_TEMPLATE_LEN || state.compiledTemplates >= MAX_COMPILED_TEMPLATES)
      return undefined;
    // A function of its own pays from the second call on.
    if (state.lastReplaceTemplate !== rep) {
      state.lastReplaceTemplate = rep;
      return undefined;
    }
    state.lastReplaceTemplate = null;
    state.compiledTemplates++;
    const replaceText = makeReplace(template.parts, global);
    return replaceText ? rememberReplace(instance, state, input, rep, replaceText) : undefined;
  };

  /** Returns undefined if the matches have to be found one by one. */
  const replaceString = (instance, state, input, rep, matcher) => {
    const global = (state.flags & FLAG_GLOBAL) !== 0,
      isPlain = isPlainReplacement(rep),
      ops = global ? matcher.stringOps() : null;
    if (ops) {
      const out = replaceByOps(instance, state, input, rep, ops);
      if (out !== undefined) return out;
    }
    const compiled = matcher.jsExec(true);
    if (compiled?.kind === JS_PIVOT && compiled.replaceConst && isPlain)
      return rememberReplace(instance, state, input, rep, (text) =>
        compiled.replaceConst(text, rep, global),
      );
    if (compiled?.kind === JS_PIVOT_EXEC) {
      const out = replaceByPivot(instance, state, input, rep, compiled);
      if (out !== undefined) return out;
    }
    if (input.length > MIN_PIVOT_TEXT) matcher.initPivot();
    const { pivot } = matcher;
    if (global && isPlain && matcher.scanner?.replaceAll) {
      const { replaceAll } = matcher.scanner;
      return rememberReplace(instance, state, input, rep, (text) => replaceAll(text, rep));
    }
    if (isPlain && pivot?.kind === PIVOT_RUN_AT_LINE_END)
      return rememberReplace(instance, state, input, rep, (text) =>
        replaceRunsBeforeNewlines(pivot.table, text, rep, global),
      );
    if (isPlain && canUseNativeGlobal(matcher, input.length)) {
      const rx = matcher.nativeRx(global ? 'g' : '');
      if (rx) {
        const { needle, needleAt } = matcher,
          replaceText =
            needle && !matcher.atStart
              ? (text) => (text.indexOf(needle, needleAt) < 0 ? text : text.replace(rx, rep))
              : (text) => text.replace(rx, rep);
        if (!matcher.pivot) return rememberReplace(instance, state, input, rep, replaceText);
        if (global) resetLastIndex(instance);
        return replaceText(input);
      }
    }
    if (matcher.prefilter(input, 0, true)) return undefined;
    if (global) resetLastIndex(instance);
    return input;
  };

  /** Returns undefined if there is no short way for this pattern and replacement. */
  const replaceInBuffer = (instance, state, input, rep) => {
    if (!isPlainReplacement(rep) || rep.length > MAX_BYTES_REPLACEMENT) return undefined;
    const ops = patternOf(instance, state).binary.stringOps(),
      replacementBytes = Buffer.from(rep, 'utf8'),
      maxLength = Math.floor(MAX_SCRATCH / Math.max(1, replacementBytes.length));
    // Check the worst-case output before allocating scratch space. Long
    // replacements use the normal builder, which grows only for actual hits.
    if (ops?.kind !== OPS_BYTES || input.length > maxLength) return undefined;
    state.bufferReplace = {
      replacement: rep,
      replacementBytes,
      maxLength,
      replace: ops.replaceConst,
    };
    resetLastIndex(instance);
    return ops.replaceConst(input, replacementBytes);
  };

  /** The subject over the UTF-8 bytes of a string, at the same place. */
  const asUtf8Subject = (instance, state, subject) => {
    const { text } = subject,
      bytesSubject = new Subject(
        SUBJECT_UTF8,
        textCarrier(text),
        text,
        patternOf(instance, state).binary,
      );
    bytesSubject.seek(subject.pos);
    bytesSubject.index = subject.index;
    if (state.keptSubject === subject) state.keptSubject = bytesSubject;
    return bytesSubject;
  };

  /**
   * @param constant the replacement if it is the same for each match, else null
   * @param expand (text, bounds) => the replacement for a match, see replacerResult
   */
  const replaceInSubject = (instance, state, subject, constant, expand) => {
    const { text, matcher } = subject,
      { sticky } = state,
      global = (state.flags & FLAG_GLOBAL) !== 0,
      tail = global ? failedTail(text) : null,
      output = new ReplacementOutput(subject);
    let pos = sticky && !global ? subject.pos : 0,
      found = false;
    while (pos <= text.length) {
      let start,
        end,
        replacement = constant;
      if (constant === null) {
        const bounds = matcher.exec(text, pos, sticky, false, tail);
        if (!bounds) break;
        start = bounds[0];
        end = bounds[1];
        found = true;
        if (sticky && !global) advanceSticky(instance, subject, pos, end);
        replacement = expand(text, bounds);
      } else {
        start = matcher.find(text, pos, sticky, false, tail);
        if (start < 0) break;
        end = matcher.lastEnd;
        found = true;
        if (sticky && !global) advanceSticky(instance, subject, pos, end);
      }
      output.replace(start, end, replacement);
      if (!global || (start === end && end === text.length)) break;
      pos = end > start ? end : Math.min(subject.after(start), text.length);
    }
    if (global || (sticky && !found)) resetLastIndex(instance);
    return output.finish();
  };
  const advanceSticky = (instance, subject, from, end) =>
    setLastIndex(instance, getLastIndex(instance) + subject.inputLength(from, end));

  const replaceWithFunction = (instance, state, subject, rep, input) => {
    const { groupCount, groupNames } = state,
      useBuffers = wantsBuffers(rep);
    if (useBuffers && !subject.inBytes) subject = asUtf8Subject(instance, state, subject);
    const { inBytes } = subject;
    if (!inBytes && !groupCount && subject.text === subject.input)
      return replaceInSubject(instance, state, subject, null, (text, bounds) => {
        const args = [text.slice(bounds[0], bounds[1]), bounds[0], input];
        return replacerResult(Reflect.apply(rep, globalThis, args), false);
      });
    // What the function gets: Buffers, or strings with positions in UTF-16 units.
    let view = subject;
    if (useBuffers) view = new Subject(SUBJECT_BYTES, subject.text, undefined, null);
    else if (inBytes) view = new Subject(SUBJECT_UTF8, subject.text, '', null);
    const names = sortedNames(groupNames);
    return replaceInSubject(instance, state, subject, null, (_text, bounds) => {
      const args = piecesOf(bounds, (from, to) => view.piece(from, to));
      args.push(view.utf16Offset(bounds[0]), input);
      if (names.length) args.push(groupsObject(names, args));
      return replacerResult(Reflect.apply(rep, globalThis, args), inBytes);
    });
  };

  const replaceWithTemplate = (instance, state, subject, rep) => {
    const { groupCount, groupNames } = state,
      binary = typeof rep === 'string' ? null : binaryReplacement(rep);
    let source = binary ? binary.text : `${rep}`.toWellFormed();
    if (source === null && !subject.inBytes) subject = asUtf8Subject(instance, state, subject);
    const { inBytes } = subject;
    if (inBytes) source = binary ? binary.carrier : textCarrier(source);
    let template = state.replaceTemplate;
    if (template?.source !== source || template.inBytes !== inBytes) {
      template = { source, inBytes, ...parseTemplate(source, inBytes, groupCount, groupNames) };
      state.replaceTemplate = template;
    }
    return replaceInSubject(instance, state, subject, template.constant, template.expand);
  };

  const replace = (instance, input, rep) => {
    const state = sharedState(instance),
      { sticky } = state,
      global = (state.flags & FLAG_GLOBAL) !== 0,
      lastIndex = getLastIndex(instance);
    if (typeof input === 'string') {
      const matcher = textMatcher(instance, state);
      if (matcher) {
        if (lastIndex > input.length) return input;
        if (typeof rep !== 'string' && typeof rep !== 'function' && binaryCarrier(rep) === null)
          rep = `${rep}`;
        if (!sticky) {
          try {
            const out = replaceString(instance, state, input, rep, matcher);
            if (out !== undefined) return out;
          } catch (error) {
            // A function must not be called again. No native RegExp runs unguarded with one.
            if (typeof rep === 'function') throw error;
            matcher.dropNative(error, input);
            privateAccess.setReplaceCache(instance, null);
          }
        }
      }
    } else if (Buffer.isBuffer(input) && global && !sticky && lastIndex <= input.length) {
      const out = replaceInBuffer(instance, state, input, rep);
      if (out !== undefined) return out;
    }
    const subject = subjectOf(instance, state, input, true, sticky && !global);
    if (lastIndex > subject.size) {
      // Keep the original Buffer, but return a Buffer for other binary inputs too.
      return subject.kind === SUBJECT_BYTES && !Buffer.isBuffer(input)
        ? subject.piece(0, subject.size)
        : input;
    }
    return typeof rep === 'function'
      ? replaceWithFunction(instance, state, subject, rep, input)
      : replaceWithTemplate(instance, state, subject, rep);
  };

  return { matcherOf: textMatcher, test, exec, search, match, split, replace, matchAll };
}

module.exports = { Matcher, Pattern, flagBits, hugeAlphabet, maxLength, trim, bindRE2, loadEngine };
