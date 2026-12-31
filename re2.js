// @ts-self-types="./re2.d.ts"
'use strict';

// The native one, also after a program has set globalThis.RegExp to RE2.
const { constructor: RegExp } = /./;

// Everything but this file is loaded on first need: a literal pattern needs no parser, and many
// patterns never need the engine.
let cachedUtilTypes,
  cachedParseLib,
  cachedMemoLib,
  cachedFastLib,
  cachedSetClass,
  cachedFastMethods;

// A script timeout (node:vm) can stop the first load half-way and leave a module without its
// exports in require.cache. Retry only that dependency, not an importer still being evaluated.
// Bundlers have no file to resolve, and only know paths that are written out in the call.
const loadOwnModule = (name, load, resolve) => {
  const loaded = load();
  if (name in loaded) return loaded;
  delete require.cache[resolve()];
  return load();
};
const utilTypes = () => (cachedUtilTypes ??= require('node:util').types),
  parseLib = () =>
    (cachedParseLib ??= loadOwnModule(
      'parse',
      () => require('./lib/parse.js'),
      () => require.resolve('./lib/parse.js'),
    )),
  memoLib = () =>
    (cachedMemoLib ??= loadOwnModule(
      'rememberText',
      () => require('./lib/memo.js'),
      () => require.resolve('./lib/memo.js'),
    )),
  // Both fast.js and engine.js take the parser's functions when they load.
  fastLib = () => (
    parseLib(),
    memoLib(),
    (cachedFastLib ??= loadOwnModule(
      'bindRE2',
      () => require('./lib/fast.js'),
      () => require.resolve('./lib/fast.js'),
    ))
  ),
  fastMethods = () => (cachedFastMethods ??= fastLib().bindRE2(privateAccess, RE2));

const MAX_LAST_INDEX = 0x7fffffff;

// Subjects up to this length are cheap enough to hand to a prefilter or a native RegExp without
// thinking; longer ones are worth a scanner of their own.
const SHORT_TEXT = 256;

const FLAG_HAS_INDICES = 1,
  FLAG_GLOBAL = 2,
  FLAG_IGNORE_CASE = 4,
  FLAG_MULTILINE = 8,
  FLAG_DOT_ALL = 16,
  FLAG_UNICODE = 32,
  FLAG_STICKY = 64;

// The flags that change what a pattern compiles to; the others only change how it is used.
const COMPILE_FLAGS = FLAG_IGNORE_CASE | FLAG_DOT_ALL;

const FLAG_BY_CHAR_CODE = new Uint8Array(128);
for (const [letter, flag] of [
  ['d', FLAG_HAS_INDICES],
  ['g', FLAG_GLOBAL],
  ['i', FLAG_IGNORE_CASE],
  ['m', FLAG_MULTILINE],
  ['s', FLAG_DOT_ALL],
  ['u', FLAG_UNICODE],
  ['y', FLAG_STICKY],
])
  FLAG_BY_CHAR_CODE[letter.charCodeAt(0)] = flag;

// "u" is always reported: every pattern is a Unicode pattern.
const makeFlagsString = (flags) =>
  (flags & FLAG_HAS_INDICES ? 'd' : '') +
  (flags & FLAG_GLOBAL ? 'g' : '') +
  (flags & FLAG_IGNORE_CASE ? 'i' : '') +
  (flags & FLAG_MULTILINE ? 'm' : '') +
  (flags & FLAG_DOT_ALL ? 's' : '') +
  'u' +
  (flags & FLAG_STICKY ? 'y' : '');
const flagsStrings = [], // by flags, each made when it is first needed
  flagsString = (flags) => (flagsStrings[flags] ??= makeFlagsString(flags));

const parserFlags = (flags) => {
  const { FOLD_CASE, DOT_NL, ONE_LINE } = parseLib();
  return (
    ONE_LINE | (flags & FLAG_IGNORE_CASE ? FOLD_CASE : 0) | (flags & FLAG_DOT_ALL ? DOT_NL : 0)
  );
};

const isObject = (v) => (typeof v === 'object' && v !== null) || typeof v === 'function',
  isBinary = (v) => ArrayBuffer.isView(v) || utilTypes().isAnyArrayBuffer(v),
  isPatternInput = (v) => typeof v === 'string' || utilTypes().isRegExp(v) || isBinary(v);

const regExpGetter = (name) => Object.getOwnPropertyDescriptor(RegExp.prototype, name).get,
  regExpSource = regExpGetter('source'),
  regExpFlags = regExpGetter('flags');

/** The bits of a flags string or binary value; -1 for a value that is neither. */
function parseFlags(flagsValue, onUnknown) {
  const text = typeof flagsValue === 'string' ? flagsValue : parseLib().binaryCarrier(flagsValue);
  if (text === null) return -1;
  let flags = 0;
  for (let i = 0; i < text.length; i++) {
    const code = text.charCodeAt(i),
      bit = code < 128 ? FLAG_BY_CHAR_CODE[code] : 0;
    if (bit) flags |= bit;
    else onUnknown?.();
  }
  return flags;
}

const regExpFlagBits = (regExp) => parseFlags(regExpFlags.call(regExp));

function patternText(pattern) {
  if (typeof pattern === 'string') return pattern.toWellFormed();
  if (utilTypes().isRegExp(pattern)) return regExpSource.call(pattern).toWellFormed();
  return parseLib().decodePattern(parseLib().binaryCarrier(pattern));
}

// Character codes are compared as numbers throughout: the scanners below run for every
// constructed pattern and must not allocate.
const SPACE = 32,
  DOLLAR = 36,
  OPEN_PAREN = 40,
  CLOSE_PAREN = 41,
  STAR = 42,
  PLUS = 43,
  COMMA = 44,
  HYPHEN = 45,
  DOT = 46,
  SLASH = 47,
  COLON = 58,
  LESS_THAN = 60,
  QUESTION_MARK = 63,
  OPEN_BRACKET = 91,
  BACKSLASH = 92,
  CLOSE_BRACKET = 93,
  CARET = 94,
  UNDERSCORE = 95,
  LOWER_B = 98,
  LOWER_D = 100,
  LOWER_W = 119,
  OPEN_BRACE = 123,
  BAR = 124,
  CLOSE_BRACE = 125;

// All are false for NaN, which charCodeAt() returns past the end.
const isPrintableAscii = (c) => c >= 32 && c < 127,
  isDigit = (c) => (c ^ 48) <= 9,
  isAsciiLetter = (c) => ((c | 32) - 97) >>> 0 <= 25,
  isAlnum = (c) => isAsciiLetter(c) || isDigit(c),
  isWordChar = (c) => isAlnum(c) || c === UNDERSCORE,
  // Whether an escaped character stands for itself, in RE2 and in JavaScript. An escaped "/" does
  // too, but it is left to the parser, because sources have every other "/" escaped.
  isPlainEscape = (c) => isPrintableAscii(c) && !isAlnum(c) && c !== SLASH;
const hasAsciiLetter = (text) => {
  for (let i = 0; i < text.length; i++) if (isAsciiLetter(text.charCodeAt(i))) return true;
  return false;
};

/** Whether a part of a text is not empty and has only word characters and those of `extra`. */
const allWordCharsOr = (text, start, end, extra) => {
  for (let i = start; i < end; i++)
    if (!isWordChar(text.charCodeAt(i)) && !extra.includes(text[i])) return false;
  return end > start;
};

/** The groups property of a match: values by name, or undefined for a pattern without names. */
const groupsOf = (names, values) => {
  if (!names.length) return undefined;
  const groups = { __proto__: null };
  for (let i = 0; i < names.length; i++) groups[names[i][0]] = values[names[i][1]];
  return groups;
};

const makeMatch = (array, index, input, groups) => {
  array.index = index;
  array.input = input;
  array.groups = groups;
  return array;
};
/** The result of exec() for offsets [start, end, start of group 1, end of group 1, ...]. */
function matchFromOffsets(offsets, text, groupNames) {
  const match = [text.slice(offsets[0], offsets[1])];
  for (let i = 2; i < offsets.length; i += 2)
    match.push(offsets[i] < 0 ? undefined : text.slice(offsets[i], offsets[i + 1]));
  return makeMatch(match, offsets[0], text, groupsOf(groupNames, match));
}

function throwIllegalInvocation() {
  throw new TypeError('Illegal invocation');
}

const IS_SYNTAX_CHAR = new Uint8Array(128);
for (const ch of '^$.*+?()[]{}|\\') IS_SYNTAX_CHAR[ch.charCodeAt(0)] = 1;

const MAX_PLAIN_LITERAL = 128;

/**
 * The text a pattern stands for when it is nothing but printable ASCII characters and escaped
 * punctuation, else null. Such a pattern needs neither the parser nor the engine.
 */
function plainLiteral(pattern) {
  const n = pattern.length;
  if (!n || n > MAX_PLAIN_LITERAL) return null;
  let unescaped = '',
    hasEscape = false;
  for (let i = 0; i < n; i++) {
    const c = pattern.charCodeAt(i);
    if (!isPrintableAscii(c) || c === SLASH) return null;
    if (c === BACKSLASH) {
      if (!isPlainEscape(pattern.charCodeAt(++i))) return null;
      if (!hasEscape) {
        unescaped = pattern.slice(0, i - 1);
        hasEscape = true;
      }
      unescaped += pattern[i];
      continue;
    }
    if (IS_SYNTAX_CHAR[c]) return null;
    if (hasEscape) unescaped += pattern[i];
  }
  return hasEscape ? unescaped : pattern;
}

// The literal is the entire pattern. Skipping RegExp.escape's extra hex escapes is faster here.
const escapeForRegExp = (text) => text.replace(/[\\/^$.*+?()[\]{}|]/g, '\\$&');
// "u" for the Kelvin sign and the long s, which fold to k and s only in Unicode mode.
const foldedLiteralRegExp = (literal) => new RegExp(escapeForRegExp(literal), 'iu');

const LETTERS_BY_RARITY = 'zqjxkvbypgwfmucdlhrsnioate',
  COMMON = 99,
  COMMON_PUNCTUATION = '/ =[]"',
  OTHER_RARITY = 2; // digits and other punctuation

// How rare an ASCII character is in ordinary text, lowest first. A search for the rarest part of a
// literal stops least often on the way.
const rarity = (c) => {
  const rank = LETTERS_BY_RARITY.indexOf(String.fromCharCode(c | 32));
  if (rank >= 0) return rank;
  return COMMON_PUNCTUATION.includes(String.fromCharCode(c)) ? COMMON : OTHER_RARITY;
};

/** The place of the rarest character in a part of an ASCII text; 0 if all of them are common. */
function rarestPlace(text, start, end) {
  let place = 0,
    lowest = COMMON;
  for (let i = start; i < end; i++) {
    const score = rarity(text.charCodeAt(i));
    if (score < lowest) {
      lowest = score;
      place = i;
    }
  }
  return place;
}

/** Finds an ASCII literal whatever its case, for the first calls, before a RegExp is worth it. */
function makeFoldedFind(literal) {
  const lowerLiteral = literal.toLowerCase();
  return (text) => {
    const lower = text.toLowerCase();
    // Lower-casing covers the Kelvin sign but not the long s, and where it changes the length
    // (as for a dotted capital I) its indices are not those of the text.
    return lower.length === text.length
      ? lower.replaceAll('ſ', 's').indexOf(lowerLiteral)
      : text.search(foldedLiteralRegExp(literal));
  };
}

// When the rare part of a literal is worth a search of its own, and after how many false starts
// that search gives up. The rarities are those of rarity().
const MIN_KEYED_LITERAL = 5,
  MAX_KEY_RARITY = 14,
  MIN_RARITY_GAIN = 2,
  KEY_SEARCH_TRIES = 1000;

/**
 * test() for a plain literal. A literal that starts with a common character but has a rare one
 * further on is found by searching for a piece from the rare character and checking around it.
 */
function makeLiteralTest(literal) {
  const n = literal.length,
    // Not one of the last two characters, so that there is a piece to search for.
    keyAt = n >= MIN_KEYED_LITERAL ? rarestPlace(literal, 0, n - 2) : 0,
    keyRarity = rarity(literal.charCodeAt(keyAt)),
    useKey =
      keyAt > 0 &&
      keyRarity <= MAX_KEY_RARITY &&
      rarity(literal.charCodeAt(0)) > keyRarity + MIN_RARITY_GAIN,
    key = literal.slice(keyAt, keyAt + 8);
  let entry = null,
    lastResult = false;
  return (text) => {
    if (text === entry?.text) return lastResult;
    let found = false;
    if (useKey) {
      let at = keyAt;
      for (let tries = 0; tries < KEY_SEARCH_TRIES; tries++) {
        at = text.indexOf(key, at);
        if (at < 0) break;
        if (text.startsWith(literal, at - keyAt)) {
          found = true;
          break;
        }
        at++;
      }
      if (!found && at >= 0) found = text.indexOf(literal, at - keyAt) >= 0;
    } else found = text.includes(literal);
    // Comparing shorter texts costs as much as searching them.
    if (text.length > SHORT_TEXT) {
      entry = memoLib().rememberText(text, entry, found ? literal : null);
      lastResult = found;
    }
    return found;
  };
}

// What comes before the current position: what a quantifier there would apply to.
const NOTHING = 0,
  ATOM = 1,
  GROUP = 2,
  QUANTIFIED = 3; // a quantifier, and there cannot be another one

const MAX_SIMPLE_PATTERN = 256,
  MAX_SIMPLE_DEPTH = 16,
  MAX_SIMPLE_REPEAT = 50;

// A single character that every match contains is worth a search only if it is rare in ordinary text.
const RARE_PUNCTUATION = '@=[]"<>_';

const longerText = (a, b) => (b.length > a.length ? b : a),
  // * ? {
  isOptionalQuantifier = (c) => c === STAR || c === QUESTION_MARK || c === OPEN_BRACE;

/**
 * Checks a pattern against the syntax that RE2 and JavaScript share and read alike: printable
 * ASCII, groups, classes, the usual quantifiers, \d \w \s and \b. For such a pattern the
 * constructor needs no parser (its source is valid as it is), and chooseShortcut may find a way
 * to answer without the engine. Returns null for everything else.
 *
 * Also collects `needle`, a text that every match contains, and `firstChar`, the character that
 * every match of a pattern anchored with ^ starts with (-1 for none).
 */
function scanSimplePattern(pattern, flags) {
  const n = pattern.length;
  if (!n || n > MAX_SIMPLE_PATTERN || flags & FLAG_MULTILINE) return null;
  const ignoreCase = (flags & FLAG_IGNORE_CASE) !== 0;

  const shape = {
    groupCount: 0,
    names: null, // [name, index] of each named group
    namePositions: null, // of the "<" before each name
    // Places where a match can go one way or another: "|", "?" and bounded repetitions.
    branches: 0,
    hasAlternation: false,
    topLevelAlternation: false,
    hasUnbounded: false, // * + {n,}
    hasBigRepeat: false, // {n} or {n,m} with n >= 4
    hasDot: false,
    hasClass: false,
    hasNegatedClass: false,
    hasRange: false, // a-z inside a class
    hasOtherClassEscape: false, // \s \D \W \S
    hasWordBoundary: false,
    hasDollar: false,
    hasLetter: false, // anything that the i flag changes
  };

  // The literal text just before the current position and the longest one so far. Both are parts of
  // every match, so they stay empty inside groups and next to a top-level "|".
  let run = '',
    longestRun = '',
    depth = 0,
    previous = NOTHING,
    quantifiedGroup = false,
    // A group may match nothing: it has an optional part, or a branch that ends without an atom.
    emptyGroupPossible = false;
  for (let i = 0; i < n;) {
    const c = pattern.charCodeAt(i),
      isRequired = !depth && !shape.topLevelAlternation;
    if (!isPrintableAscii(c)) return null;
    if (!IS_SYNTAX_CHAR[c]) {
      // Copy a literal span once. Under /i, letters can't be part of a
      // case-sensitive search needle, so split the span at those boundaries.
      const start = i++,
        folded = ignoreCase && isAsciiLetter(c);
      while (i < n) {
        const d = pattern.charCodeAt(i);
        if (
          !isPrintableAscii(d) ||
          IS_SYNTAX_CHAR[d] ||
          (ignoreCase && isAsciiLetter(d) !== folded)
        )
          break;
        i++;
      }
      if (folded) shape.hasLetter = true;
      previous = ATOM;
      if (isRequired) {
        const lastIsOptional = isOptionalQuantifier(pattern.charCodeAt(i));
        if (!folded) run += pattern.slice(start, lastIsOptional ? i - 1 : i);
        if (lastIsOptional || folded) {
          longestRun = longerText(longestRun, run);
          run = '';
        }
      }
      continue;
    }
    if (c === BACKSLASH) {
      const escaped = pattern.charCodeAt(i + 1);
      i += 2;
      previous = ATOM;
      if (escaped === LOWER_B) {
        shape.hasWordBoundary = true;
        previous = NOTHING;
      } else if (isClassEscape(escaped)) {
        shape.hasClass = true;
        noteClassEscape(escaped, shape);
      } else {
        // Escaped letters and digits mean different things in the two syntaxes, and for \B a
        // non-Unicode RegExp can report a non-boundary inside a surrogate pair.
        if (!isPlainEscape(escaped)) return null;
        if (isRequired && !isOptionalQuantifier(pattern.charCodeAt(i))) {
          run += String.fromCharCode(escaped);
          continue;
        }
      }
      longestRun = longerText(longestRun, run);
      run = '';
      continue;
    }

    // Any other syntax ends the run; after "x+" one x is still certain.
    longestRun = longerText(longestRun, run);
    run = c === PLUS ? run.slice(-1) : '';
    switch (c) {
      case OPEN_BRACKET:
        shape.hasClass = true;
        i = scanClass(pattern, i, shape);
        previous = ATOM;
        break;
      case OPEN_PAREN:
        if (++depth > MAX_SIMPLE_DEPTH) return null;
        i = scanGroupStart(pattern, i, shape);
        previous = NOTHING;
        break;
      case CLOSE_PAREN:
        if (--depth < 0) return null;
        if (previous === NOTHING) emptyGroupPossible = true;
        previous = GROUP;
        i++;
        break;
      case BAR:
        shape.hasAlternation = true;
        shape.branches++;
        if (!depth) {
          shape.topLevelAlternation = true;
          longestRun = '';
        } else if (previous === NOTHING) emptyGroupPossible = true;
        previous = NOTHING;
        i++;
        break;
      case STAR:
      case PLUS:
      case QUESTION_MARK:
        if (previous === NOTHING || previous === QUANTIFIED) return null;
        if (previous === GROUP) quantifiedGroup = true;
        if (depth && c !== PLUS) emptyGroupPossible = true;
        if (c === QUESTION_MARK) shape.branches++;
        else shape.hasUnbounded = true;
        previous = QUANTIFIED;
        i = afterLazyMark(pattern, i + 1);
        break;
      case OPEN_BRACE:
        if (previous !== ATOM) return null;
        if (depth) emptyGroupPossible = true;
        previous = QUANTIFIED;
        i = scanRepeat(pattern, i, shape);
        break;
      case CARET:
      case DOLLAR:
        if (c === DOLLAR) shape.hasDollar = true;
        previous = NOTHING;
        i++;
        break;
      case DOT:
        shape.hasDot = true;
        previous = ATOM;
        i++;
        break;
      default:
        return null; // a lone ] or }
    }
    if (i < 0) return null;
  }
  if (depth) return null;
  longestRun = longerText(longestRun, run);

  const hasSlash = pattern.includes('/'),
    source = hasSlash ? escapeSlashes(pattern) : pattern,
    foldsCase = ignoreCase && shape.hasLetter;
  let internal = source;
  if (shape.namePositions) {
    internal = withRE2GroupNames(pattern, shape.namePositions);
    if (hasSlash) internal = escapeSlashes(internal);
  }
  return {
    source,
    internal,
    groupCount: shape.groupCount,
    names: shape.names ?? [],
    needle: longestRun.length > 1 || RARE_PUNCTUATION.includes(longestRun) ? longestRun : '',
    firstChar: requiredFirstChar(pattern, shape, ignoreCase),
    shortcut: chooseShortcut(pattern, source, shape, ignoreCase, foldsCase),

    // A repeated group that exec() cannot hand to a RegExp, see #execSimple.
    quantifiedGroup: quantifiedGroup && (shape.groupCount > 0 || emptyGroupPossible),
  };
}

// The scanners below take the position where a part of the pattern begins and return the position
// behind it, or -1 if the pattern is not simple. They note in `shape` what they find.

const afterLazyMark = (pattern, at) => (pattern.charCodeAt(at) === QUESTION_MARK ? at + 1 : at);

// d w s D W S
const isClassEscape = (c) =>
  c === 100 || c === LOWER_W || c === 115 || c === 68 || c === 87 || c === 83;

function noteClassEscape(escaped, shape) {
  // The i flag adds the partners of k and s outside of ASCII to \w.
  if (escaped === LOWER_W) shape.hasLetter = true;
  else if (escaped !== LOWER_D) shape.hasOtherClassEscape = true;
}

function scanGroupStart(pattern, open, shape) {
  if (pattern.charCodeAt(open + 1) !== QUESTION_MARK) {
    shape.groupCount++;
    return open + 1;
  }
  // Only (?: and (?<name> ; lookarounds and inline flags are left to the parser.
  const kind = pattern.charCodeAt(open + 2);
  if (kind === COLON) return open + 3;
  if (kind !== LESS_THAN) return -1;
  const start = open + 3,
    end = pattern.indexOf('>', start),
    name = pattern.slice(start, end);
  if (end < 0 || !isGroupName(name) || shape.names?.some(([taken]) => taken === name)) return -1;
  (shape.names ??= []).push([name, ++shape.groupCount]);
  (shape.namePositions ??= []).push(open + 2);
  return end + 1;
}

// For a simple pattern, in which no slash is escaped yet.
const escapeSlashes = (pattern) => pattern.replaceAll('/', '\\/');

/** The pattern with (?P<name> for (?<name> , as RE2 writes it. */
function withRE2GroupNames(pattern, namePositions) {
  let internal = '',
    copied = 0;
  for (const position of namePositions) {
    internal += pattern.slice(copied, position) + 'P';
    copied = position;
  }
  return internal + pattern.slice(copied);
}

/** The a of ^abc if every match starts with it, else -1. */
function requiredFirstChar(pattern, shape, ignoreCase) {
  if (pattern.length < 2 || pattern.charCodeAt(0) !== CARET || shape.topLevelAlternation) return -1;
  const c = pattern.charCodeAt(1);
  return IS_SYNTAX_CHAR[c] ||
    isOptionalQuantifier(pattern.charCodeAt(2)) ||
    (ignoreCase && isAsciiLetter(c))
    ? -1
    : c;
}

function isGroupName(name) {
  const first = name.charCodeAt(0);
  return (
    name !== '__proto__' &&
    (first === UNDERSCORE || isAsciiLetter(first)) &&
    allWordCharsOr(name, 0, name.length, '')
  );
}

function scanClass(pattern, open, shape) {
  let i = open + 1;
  if (pattern.charCodeAt(i) === CARET) {
    shape.hasNegatedClass = true;
    i++;
  }
  // For RE2 a "]" is a member here, for JavaScript it ends the class.
  if (pattern.charCodeAt(i) === CLOSE_BRACKET) return -1;
  const firstMember = i;
  // The character before the current position, where a "-" may make a range of it; -1 if none may.
  let rangeStart = -1;
  for (;;) {
    const c = pattern.charCodeAt(i);
    if (c === CLOSE_BRACKET) return i + 1;
    // "[" may begin [:alpha:], and "(?<" is rewritten even inside a class.
    if (
      !isPrintableAscii(c) ||
      c === OPEN_BRACKET ||
      (c === LESS_THAN && pattern.startsWith('(?', i - 2))
    )
      return -1;
    if (c === HYPHEN && i > firstMember && pattern.charCodeAt(i + 1) !== CLOSE_BRACKET) {
      let rangeEnd = pattern.charCodeAt(++i);
      if (rangeEnd === BACKSLASH) {
        rangeEnd = pattern.charCodeAt(++i);
        if (!isPlainEscape(rangeEnd)) return -1;
      } else if (!isPrintableAscii(rangeEnd) || rangeEnd === OPEN_BRACKET) return -1;
      if (rangeStart < 0 || rangeEnd < rangeStart) return -1;
      // Whether it overlaps with A-Z or a-z.
      if ((rangeStart <= 90 && rangeEnd >= 65) || (rangeStart <= 122 && rangeEnd >= 97))
        shape.hasLetter = true;
      shape.hasRange = true;
      rangeStart = -1;
    } else if (c === BACKSLASH) {
      const escaped = pattern.charCodeAt(++i);
      if (isClassEscape(escaped)) {
        noteClassEscape(escaped, shape);
        rangeStart = -1;
      } else {
        if (!isPlainEscape(escaped)) return -1;
        rangeStart = escaped;
      }
    } else {
      if (isAsciiLetter(c)) shape.hasLetter = true;
      rangeStart = c;
    }
    i++;
  }
}

function scanRepeat(pattern, open, shape) {
  const min = repeatCountAt(pattern, open + 1);
  if (min < 0) return -1;
  let i = open + 1 + digitsOf(min);
  if (pattern.charCodeAt(i) === COMMA) {
    i++;
    if (pattern.charCodeAt(i) === CLOSE_BRACE) shape.hasUnbounded = true;
    else {
      const max = repeatCountAt(pattern, i);
      if (max < min) return -1;
      shape.branches += max - min;
      i += digitsOf(max);
    }
  }
  if (pattern.charCodeAt(i) !== CLOSE_BRACE) return -1;
  if (min >= 4) shape.hasBigRepeat = true;
  return afterLazyMark(pattern, i + 1);
}

/** The number at a position; -1 if there is none, it has leading zeros or is too large. */
function repeatCountAt(pattern, at) {
  let count = -1;
  for (let c; isDigit((c = pattern.charCodeAt(at))); at++) {
    if (count === 0) return -1;
    count = (count < 0 ? 0 : count * 10) + c - 48;
    if (count > MAX_SIMPLE_REPEAT) return -1;
  }
  return count;
}
const digitsOf = (count) => (count < 10 ? 1 : 2);

/**
 * A way to answer for a simple pattern without the engine, or null. By kind:
 *   regexp          source, flags: a native RegExp that finds what RE2 finds and cannot backtrack
 *                   far; an optional test(text) is a faster way to only test
 *   testOnlyRegExp  source, flags: a RegExp that agrees on whether there is a match, not on where
 *   prefixDigits    matchEnd(text): the end of the match of ^prefix\d+, 0 for no match
 *   tester          test(text): a scanner for one shape of pattern
 */
function chooseShortcut(pattern, source, shape, ignoreCase, foldsCase) {
  let flags = '';
  // k and s (also inside \w) have partners outside ASCII, which only Unicode mode folds.
  if (foldsCase) flags = /[sk]|\\w/i.test(pattern) ? 'iu' : 'i';
  if (hasFewPaths(pattern, shape, foldsCase)) return { kind: 'regexp', source, flags };
  if (shape.hasDot || shape.hasWordBoundary) return null;

  if (!shape.groupCount) {
    const shortcut = shortcutWithoutGroups(pattern, source, shape, ignoreCase, foldsCase, flags);
    if (shortcut) return shortcut;
  }
  if (shape.hasNegatedClass) return null;

  // (word|word|...) \w+"
  if (
    pattern.charCodeAt(0) === OPEN_PAREN &&
    pattern.endsWith(') \\w+"') &&
    shape.branches >= 1 &&
    shape.branches <= 6 &&
    alnumOrBarOnly(pattern, 1, pattern.length - 6)
  )
    return { kind: 'regexp', source, flags };

  // The lookbehind keeps a RegExp from starting again inside a run of "a" that has failed already,
  // which would take quadratic time.
  const repeated = ignoreCase ? '' : runBeforeOther(pattern);
  return repeated
    ? { kind: 'testOnlyRegExp', source: `(?<!${repeated})${source}`, flags: '' }
    : null;
}

/** Nothing unbounded and hardly a choice: a backtracking engine has no room to go wrong. */
function hasFewPaths(pattern, shape, foldsCase) {
  if (
    shape.hasUnbounded ||
    shape.hasBigRepeat ||
    shape.branches > 2 ||
    shape.hasDot ||
    shape.hasNegatedClass ||
    shape.hasOtherClassEscape ||
    shape.hasDollar
  )
    return false;
  // A range may contain k and s, and \b sees their partners as word characters in Unicode mode.
  if (foldsCase && (shape.hasRange || shape.hasWordBoundary)) return false;
  if (!shape.hasAlternation) return true;
  // lib/fast.js has faster ways for ^(a|b) and for alternatives with classes.
  const anchoredStart = pattern.charCodeAt(0) === CARET && !shape.topLevelAlternation;
  return !shape.hasClass && !anchoredStart;
}

/** Shapes common in logs and configuration: prefix\d+, prefix[^x]*x, \[name\d*\], "\w+ \w{n,}". */
function shortcutWithoutGroups(pattern, source, shape, ignoreCase, foldsCase, flags) {
  const n = pattern.length;
  if (pattern.endsWith('\\d+') && n > 4 && !shape.topLevelAlternation && !shape.hasDollar)
    return prefixDigitsShortcut(pattern, source, foldsCase, flags);
  if (ignoreCase) return null;
  if (shape.hasNegatedClass) return quotedUntilShortcut(pattern);
  if (
    pattern.startsWith('\\[') &&
    n > 7 &&
    (pattern.endsWith('\\d*\\]') || pattern.endsWith('\\d+\\]')) &&
    allWordCharsOr(pattern, 2, n - 5, '=-')
  )
    return bracketDigitsShortcut(pattern, source);
  if (pattern.startsWith('"\\w+ \\w{') && pattern.endsWith(',}"'))
    return quotedWordsShortcut(pattern);
  return null;
}

/** The a of a+b and (a+)b, for two different letters or digits; else "". */
function runBeforeOther(pattern) {
  const inGroup =
      pattern.length === 5 &&
      pattern.charCodeAt(0) === OPEN_PAREN &&
      pattern.charCodeAt(3) === CLOSE_PAREN,
    at = inGroup ? 1 : 0,
    other = pattern.at(-1);
  return (inGroup || pattern.length === 3) &&
    pattern.charCodeAt(at + 1) === PLUS &&
    pattern[at] !== other &&
    isAlnum(pattern.charCodeAt(at)) &&
    isAlnum(other.charCodeAt(0))
    ? pattern[at]
    : '';
}

const alnumOrBarOnly = (text, start, end) => {
  for (let i = start; i < end; i++) {
    const c = text.charCodeAt(i);
    if (!isAlnum(c) && c !== BAR) return false;
  }
  return true;
};

/** The end of the digits that begin at a position. */
const skipDigits = (text, at) => {
  while (at < text.length && isDigit(text.charCodeAt(at))) at++;
  return at;
};
/** The end of the word that begins at a position, `limit` at the latest. */
const skipWord = (text, at, limit) => {
  while (at < limit && isWordChar(text.charCodeAt(at))) at++;
  return at;
};

/** prefix\d+ and ^prefix\d+ for a prefix of word characters, "/", ":" and "-". */
function prefixDigitsShortcut(pattern, source, foldsCase, flags) {
  const n = pattern.length,
    start = pattern.charCodeAt(0) === CARET ? 1 : 0;
  if (!allWordCharsOr(pattern, start, n - 3, '/:-')) return null;
  if (!start) return { kind: 'regexp', source, flags };
  const prefix = pattern.slice(start, n - 3),
    prefixLength = prefix.length;
  // The long s is not lower-cased to s.
  if (foldsCase && /[sk]/i.test(prefix)) return null;
  const lowerPrefix = prefix.toLowerCase(),
    firstCode = prefix.charCodeAt(0);
  return {
    kind: 'prefixDigits',
    matchEnd: (text) => {
      const hasPrefix = foldsCase
        ? text.slice(0, prefixLength).toLowerCase() === lowerPrefix
        : // Most texts differ here already, and the call takes longer to see it.
          text.charCodeAt(0) === firstCode && text.startsWith(prefix);
      if (!hasPrefix) return 0;
      const end = skipDigits(text, prefixLength);
      return end > prefixLength ? end : 0;
    },
  };
}

/** prefix[^x]*x and prefix[^x]*middle[^x]*x: the text up to the next x decides. */
function quotedUntilShortcut(pattern) {
  const n = pattern.length,
    open = pattern.indexOf('[^'),
    stop = pattern[open + 2],
    notStop = `[^${stop}]*`,
    second = pattern.indexOf(notStop, open + 5),
    middle = second < 0 ? '' : pattern.slice(open + 5, second),
    end = (second < 0 ? open : second) + 5;
  if (
    !pattern.startsWith(notStop, open) ||
    end + 1 !== n ||
    pattern[end] !== stop ||
    IS_SYNTAX_CHAR[pattern.charCodeAt(open + 2)] ||
    !allWordCharsOr(pattern, 0, open, ' :/"\'-=')
  )
    return null;
  if (second >= 0 && (middle.includes(stop) || !allWordCharsOr(middle, 0, middle.length, ' -')))
    return null;
  const prefix = pattern.slice(0, open),
    prefixLength = prefix.length;
  return {
    kind: 'tester',
    test: (text) => {
      let middleAt = -1;
      for (let at = text.indexOf(prefix); at >= 0; at = text.indexOf(prefix, at)) {
        const from = at + prefixLength,
          stopAt = text.indexOf(stop, from);
        if (stopAt < 0) return false;
        if (middleAt < from) {
          middleAt = text.indexOf(middle, from);
          if (middleAt < 0) return false;
        }
        if (middleAt + middle.length <= stopAt) return true;
        // Every prefix that ends before this x has the same x behind it. (The prefix may contain
        // an x itself.)
        at = Math.max(at, stopAt - prefixLength) + 1;
      }
      return false;
    },
  };
}

/** \[name\d+\] and \[name\d*\] for a name of word characters, "=" and "-". */
function bracketDigitsShortcut(pattern, source) {
  const n = pattern.length,
    head = '[' + pattern.slice(2, n - 5),
    headLength = head.length;
  if (pattern.charCodeAt(n - 3) === PLUS) {
    return {
      kind: 'regexp',
      source,
      flags: '',
      test: (text) => {
        let from = 0;
        while ((from = text.indexOf(head, from)) >= 0) {
          from += headLength;
          const end = skipDigits(text, from);
          if (end > from && text.charCodeAt(end) === CLOSE_BRACKET) return true;
          from = end;
        }
        return false;
      },
    };
  }

  // Search for the part of the head from its rarest character on.
  const keyAt = headLength >= 6 ? rarestPlace(head, 1, headLength - 2) : 0,
    key = head.slice(keyAt);
  return {
    kind: 'tester',
    test: (text) => {
      let hit = text.indexOf(key, keyAt);
      while (hit >= 0) {
        const at = hit - keyAt;
        hit++;
        if (text.startsWith(head, at)) {
          const digitsAt = at + headLength,
            end = skipDigits(text, digitsAt);
          if (text.charCodeAt(end) === CLOSE_BRACKET) return true;
          if (end > digitsAt) hit = end + keyAt;
        }
        hit = text.indexOf(key, hit);
      }
      return false;
    },
  };
}

/** "\w+ \w{n,}": two words in quotes, the second of at least n characters. */
function quotedWordsShortcut(pattern) {
  // NaN if there is more than the number, as in "\w+ \w{3,}x\w{4,}".
  const minLength = Number(pattern.slice(8, -3));
  if (!(minLength > 0)) return null;
  return {
    kind: 'tester',
    test: (text) => {
      let open = text.indexOf('"');
      while (open >= 0) {
        const close = text.indexOf('"', open + 1);
        if (close < 0) return false;
        if (close - open >= minLength + 3) {
          // Inspect only this pair of quotes, even when there is no space until EOF.
          const space = skipWord(text, open + 1, close);
          if (
            space > open + 1 &&
            text.charCodeAt(space) === SPACE &&
            close - space - 1 >= minLength &&
            skipWord(text, space + 1, close) === close
          )
            return true;
        }
        open = close;
      }
      return false;
    },
  };
}

// A short subject without the text that every match contains, or (for a pattern anchored at the
// start) with another first character, cannot match.
const missesRequiredText = (simple, text) =>
  text.length <= SHORT_TEXT &&
  ((simple.firstChar >= 0 && (!text.length || text.charCodeAt(0) !== simple.firstChar)) ||
    (simple.needle !== '' && !text.includes(simple.needle)));

/** Whether a parsed pattern ends with an ASCII character that the text does not contain. */
function missesLastChar(ast, text) {
  const { OP_BEGIN_TEXT, OP_CONCAT, OP_LITERAL, FOLD_CASE } = parseLib();
  // The start of the text mostly settles it for ^, so do not read all of it at every call.
  if (ast.op !== OP_CONCAT || ast.subs[0].op === OP_BEGIN_TEXT) return false;
  const last = ast.subs.at(-1);
  return (
    last.op === OP_LITERAL &&
    last.codePoint < 128 &&
    !(last.flags & FOLD_CASE) &&
    !text.includes(String.fromCharCode(last.codePoint))
  );
}

// Most objects are used a few times at most. Their first calls on short subjects are answered by
// a direct search, before a RegExp or a matcher is built for the calls that may follow.
const TEST_WARMUP_CALLS = 4,
  EXEC_WARMUP_CALLS = 12,
  WARMUP_MAX_LENGTH = 128;

const UNICODE_WARNING_LEVELS = ['nothing', 'warnOnce', 'warn', 'throw'];
let unicodeWarningLevel = 'nothing',
  warnedOnce = 0;

function warnMissingUnicode(forSet) {
  if (unicodeWarningLevel === 'nothing') return;
  const caller = forSet ? 'RE2.Set' : 'the RE2 constructor';
  const message = `BMP patterns aren't supported by node-re2. An implicit "u" flag is assumed by ${caller}. In a future major version, calling ${caller} without the "u" flag may become forbidden, or cause a different behavior. Please see https://github.com/uhop/node-re2/issues/21 for more information.`;
  if (unicodeWarningLevel === 'throw') throw new SyntaxError(message);
  if (unicodeWarningLevel === 'warnOnce' && warnedOnce) return;
  console.error('DeprecationWarning: ' + message);
  if (unicodeWarningLevel === 'warnOnce') warnedOnce = 1;
}

let isRE2, flagsOf, sourceOf, privateAccess;

class RE2Object {
  // The pattern is kept in one of three forms: #literal or #foldedLiteral (a text to find as
  // written, or whatever its case), #simple (the result of scanSimplePattern, parsed only when an
  // engine is needed) or #ast (the parsed tree).
  //
  // #testRegExp, #testFn, #execRegExp, #execFn, #matchFn, #splitFn and #replaceCache are fast
  // paths. The slow paths below and lib/fast.js install them once a way to answer a kind of call
  // is known, and the public methods try them first. #shared is what lib/fast.js keeps for this
  // object: the compiled pattern and the fast paths for Buffers.
  //
  // The fields are not grouped by meaning, because their order is the order V8 lays them out in:
  // with the fast paths moved further down, test() of a literal measured about 15% slower.
  #testRegExp = null;
  #testFn = null;
  #literal = null;
  #foldedLiteral = null;
  #foldedFind = null;
  #internal = null; // the pattern in RE2 syntax
  #ast = null;
  #simple = null;
  #groupCount = 0;
  #shared = null;
  #execRegExp = null;
  #execFn = null;
  #matchFn = null;
  #splitFn = null;
  #replaceCache = null;
  #warmupCalls = 0;
  #source;
  #flags;
  #groupNames;
  #sticky;
  #updatesLastIndex;
  #hasIndices;
  #lastIndex = 0;

  // lastIndex is an own accessor and the second own property, so the initializer of the property
  // after it defines it.
  internalSource;

  hasIndices = RE2Object.#defineLastIndex(this);
  sticky;
  unicode = true;
  dotAll;
  multiline;
  ignoreCase;
  global;
  flags;
  source;

  static {
    isRE2 = (v) => isObject(v) && #flags in v;
    flagsOf = (re) => re.#flags;
    sourceOf = (re) => re.#source;

    const { exec } = this.prototype;
    privateAccess = {
      isRE2,
      exec: (re, text) => exec.call(re, text),
      groupsOf,
      parsedAst: (re) => re.#parsedAst(),
      sharedState: (re) => re.#sharedState(),
      getLastIndex: (re) => re.#lastIndex,
      resetLastIndex: (re) => re.#resetLastIndex(),
      setLastIndex: (re, value) => {
        re.#lastIndex = value;
      },

      setTestRegExp: (re, value) => {
        re.#testRegExp = value;
      },
      setTestFn: (re, value) => {
        re.#testFn = value;
      },
      setExecRegExp: (re, value) => {
        re.#execRegExp = value;
      },
      getExecFn: (re) => re.#execFn,
      setExecFn: (re, value) => {
        re.#execFn = value;
      },
      setMatchFn: (re, value) => {
        re.#matchFn = value;
      },
      setSplitFn: (re, value) => {
        re.#splitFn = value;
      },
      setReplaceCache: (re, value) => {
        re.#replaceCache = value;
      },
    };
  }

  static #lastIndexProperty = {
    // Also read through objects that inherit from an RE2 object.
    get() {
      let re = this;
      while (re !== null && !isRE2(re)) re = Object.getPrototypeOf(re);
      return re === null ? undefined : re.#lastIndex;
    },

    // Only numbers are taken, truncated and clamped to [0, 2^31 - 1]; NaN counts as 0.
    set(value) {
      try {
        if (typeof value === 'number') {
          if (value > 0) this.#lastIndex = value > MAX_LAST_INDEX ? MAX_LAST_INDEX : value | 0;
          else this.#lastIndex = 0;
        }
        // Do not keep the last text alive after a loop. A write inside of a loop, such as the
        // lastIndex++ after an empty match, leaves what is known about the text as it is.
        if (this.#lastIndex === 0) this.#resetLastIndex();
      } catch {
        throw new TypeError('Cannot set lastIndex of an invalid RE2 object.');
      }
    },
    enumerable: true,
    configurable: true,
  };
  static #defineLastIndex(re) {
    Object.defineProperty(re, 'lastIndex', RE2Object.#lastIndexProperty);
  }

  #setLiteral(literal, flags) {
    this.#groupNames = [];
    if (!(flags & FLAG_IGNORE_CASE) || !hasAsciiLetter(literal)) this.#literal = literal;
    else this.#foldedLiteral = literal;
  }

  #compile(parse, internal, flags, fromString) {
    // A pattern from a string comes here only after it was found to be no literal, and no
    // translation makes it one.
    if (!fromString && plainLiteral(internal) === internal) {
      this.internalSource = internal;
      this.#setLiteral(internal, flags);
      return;
    }
    const {
      re: ast,
      groupCount,
      groupNames: names,
      needsSizeCheck,
      properties,
    } = parse.parse(internal, parserFlags(flags));
    if (needsSizeCheck && parse.tooLarge(ast))
      throw new SyntaxError('pattern too large - compile failed');
    if (names && new Set(names.map(([name]) => name)).size < names.length)
      throw new SyntaxError('duplicate capture group name');
    this.#ast = ast;
    this.#groupCount = groupCount;
    this.#groupNames = names ?? [];
    const expanded = parse.expandInternalSource(internal, properties);
    this.internalSource = fromString ? expanded : parse.printablePattern(expanded);
  }

  constructor(pattern, flagsArg, hasFlagsArg) {
    const other = isRE2(pattern) ? pattern : null,
      givenFlags = hasFlagsArg ? parseFlags(flagsArg) : -1;
    let flags = givenFlags >= 0 ? givenFlags : 0,
      validPattern = true;
    if (typeof pattern !== 'string') {
      // Without a flags argument, an RE2 object or a RegExp brings its own.
      if (!hasFlagsArg) {
        if (other) flags = other.#flags;
        else if (utilTypes().isRegExp(pattern)) flags = regExpFlagBits(pattern);
      }
      validPattern = other !== null || isPatternInput(pattern);
      // With usable flags, any other value stands for an empty pattern with the source "".
      if (!validPattern && givenFlags < 0)
        throw new TypeError(
          'Expected string, Buffer, TypedArray, DataView, ArrayBuffer, SharedArrayBuffer, RegExp, or RE2 as the 1st argument.',
        );
    }
    if (!(flags & FLAG_UNICODE)) warnMissingUnicode(false);
    this.#flags = flags;
    this.#sticky = (flags & FLAG_STICKY) !== 0;
    this.#updatesLastIndex = (flags & (FLAG_GLOBAL | FLAG_STICKY)) !== 0;
    this.#hasIndices = (flags & FLAG_HAS_INDICES) !== 0;
    if (typeof pattern === 'string') this.#initFromString(pattern, flags);
    else if (other && (flags & COMPILE_FLAGS) === (other.#flags & COMPILE_FLAGS))
      this.#initFromSameRE2(other);
    else {
      // A RegExp, bytes, or an RE2 object that has to be compiled again for other flags.
      const parse = parseLib();
      let internal, source;
      if (other) {
        source = other.#source;
        internal = other.#internal;
      } else {
        const text = validPattern ? patternText(pattern) : '';
        source = validPattern ? parse.escapeSource(text) : '';
        internal = parse.translateJsPattern(text, (flags & FLAG_MULTILINE) !== 0);
      }
      this.#source = source;
      this.#internal = internal;
      this.#compile(parse, internal, flags, false);
      if (other) this.internalSource = other.internalSource;
    }
    this.hasIndices = this.#hasIndices;
    this.sticky = this.#sticky;
    this.dotAll = (flags & FLAG_DOT_ALL) !== 0;
    this.multiline = (flags & FLAG_MULTILINE) !== 0;
    this.ignoreCase = (flags & FLAG_IGNORE_CASE) !== 0;
    this.global = (flags & FLAG_GLOBAL) !== 0;
    this.flags = flagsString(flags);
    this.source = this.#source;
  }

  #initFromString(pattern, flags) {
    const literal = plainLiteral(pattern);
    if (literal !== null) {
      this.#internal = this.#source = pattern;
      this.internalSource = flags & FLAG_MULTILINE ? '(?m)' + pattern : pattern;
      this.#setLiteral(literal, flags);
      return;
    }
    const simple = scanSimplePattern(pattern, flags);
    if (simple) {
      this.#source = simple.source;
      this.#internal = this.internalSource = simple.internal;
      this.#groupCount = simple.groupCount;
      this.#groupNames = simple.names;
      this.#simple = simple;
      return;
    }
    const parse = parseLib(),
      prepared = parse.prepareStringPattern(pattern, (flags & FLAG_MULTILINE) !== 0);
    this.#source = prepared.source;
    this.#internal = prepared.internal;
    this.#compile(parse, prepared.internal, flags, true);
  }

  // Shares everything that was worked out for the other object, the compiled pattern included.
  #initFromSameRE2(other) {
    this.#source = other.#source;
    this.#literal = other.#literal;
    this.#foldedLiteral = other.#foldedLiteral;
    this.#internal = other.#internal;
    this.#ast = other.#ast;
    this.#simple = other.#simple;
    this.#groupCount = other.#groupCount;
    this.#groupNames = other.#groupNames;
    if (other.#shared?.pattern) this.#sharedState().pattern = other.#shared.pattern;
    this.internalSource = other.internalSource;
  }

  // The fields are read and written by lib/fast.js (bindRE2).
  #sharedState() {
    return (this.#shared ??= {
      flags: this.#flags,
      groupCount: this.#groupCount,
      groupNames: this.#groupNames,
      sticky: this.#sticky,
      updatesLastIndex: this.#updatesLastIndex,
      hasIndices: this.#hasIndices,
      re2Source: this.#internal,
      plainLiteral: this.#literal,
      pattern: null,
      matcher: null,
      bufferTest: null,
      bufferExec: null,
      bufferMatch: null,
      bufferSplit: null,
      bufferReplace: null,
      stringReplace: null,
      replaceTemplate: null,
      lastReplaceTemplate: null,
      compiledTemplates: 0,
      keptSubject: null,
      tailText: null,
      tail: null,
    });
  }

  #parsedAst() {
    if (!this.#ast && this.#literal === null && this.#foldedLiteral === null)
      this.#ast = parseLib().parse(this.#internal, parserFlags(this.#flags)).re;
    return this.#ast;
  }

  #resetLastIndex() {
    this.#lastIndex = 0;
    const shared = this.#shared;
    if (shared !== null) {
      shared.keptSubject = null;
      if (shared.tail !== null) shared.tailText = shared.tail = null;
    }
  }

  /**
   * After an error in a fast path: the methods of lib/fast.js to call instead, if a native RegExp
   * failed because the text is too long for it, see Matcher.dropNative(). Throws all other errors.
   */
  static #withoutNative(re, error, text) {
    if (!isRE2(re)) throwIllegalInvocation();
    if (typeof text !== 'string' || !(error instanceof RangeError)) throw error;
    const fast = fastMethods(),
      matcher = fast.matcherOf(re);
    if (!matcher) throw error;
    matcher.dropNative(error, text);
    re.#testRegExp = re.#testFn = re.#execRegExp = re.#execFn = null;
    re.#matchFn = re.#splitFn = re.#replaceCache = null;
    if (re.#simple) re.#simple.shortcut = null;
    return fast;
  }

  // Each public method tries the fast paths installed for it first. Reading a private field also
  // rejects a receiver that is not an RE2 object.
  test(text = undefined) {
    try {
      const testRegExp = this.#testRegExp;
      if (typeof text === 'string') {
        if (testRegExp !== null && (text.length <= SHORT_TEXT || this.#testFn === null))
          return testRegExp.test(text);
        if (this.#testFn !== null) return this.#testFn(text);
      } else if (this.#shared !== null && this.#shared.bufferTest !== null && Buffer.isBuffer(text))
        return this.#shared.bufferTest(text);
      return this.#testSlowPath(text);
    } catch (error) {
      return RE2Object.#withoutNative(this, error, text).test(this, text);
    }
  }

  // Chooses a fast path for the test() calls to come where the pattern allows one, else asks the
  // engine.
  #testSlowPath(text) {
    if (typeof text === 'string' && !this.#updatesLastIndex && !this.#shared?.matcher) {
      if (this.#literal !== null) return (this.#testFn = makeLiteralTest(this.#literal))(text);
      if (this.#foldedLiteral !== null) return this.#testFoldedLiteral(text);
      const simple = this.#simple;
      if (simple && !this.#ast) {
        const shortcut = simple.shortcut;
        if (shortcut) {
          const kind = shortcut.kind;
          if (shortcut.test) return (this.#testFn = shortcut.test)(text);
          if (kind === 'prefixDigits')
            return (this.#testFn = (s) => shortcut.matchEnd(s) > 0)(text);

          try {
            const regExp = new RegExp(shortcut.source, shortcut.flags);
            // A RegExp that begins with a class has many places to start: look for the required
            // text first.
            if (kind === 'regexp' && this.#source.charCodeAt(0) === 91 && simple.needle) {
              const needle = simple.needle;
              return (this.#testFn = (s) => s.includes(needle) && regExp.test(s))(text);
            }
            this.#testRegExp = regExp;
            return regExp.test(text);
          } catch {
            // JavaScript rejects a few things that RE2 takes, such as an escaped "-" under the
            // u flag. The engine handles those.
            simple.shortcut = null;
          }
        }
        // The same check as missesRequiredText(), written out on purpose: with the call this
        // method is small enough for V8 to inline into test(), and test() of a literal then
        // measured 25% slower.
        if (text.length <= SHORT_TEXT) {
          if (simple.firstChar >= 0 && (!text.length || text.charCodeAt(0) !== simple.firstChar))
            return false;
          if (simple.needle && !text.includes(simple.needle)) return false;
        }
        this.#parsedAst();
      }
      // The parser is enough for the first answers of a process. The rest takes longer to load.
      if (!cachedFastMethods) {
        const offsets = this.#quickSearch(text);
        if (offsets !== undefined) return offsets !== null;
      }
    }
    return fastMethods().test(this, text);
  }

  #testFoldedLiteral(text) {
    const literal = this.#foldedLiteral;

    if (this.#warmupCalls < TEST_WARMUP_CALLS && text.length <= SHORT_TEXT) {
      this.#warmupCalls++;
      return (this.#foldedFind ??= makeFoldedFind(literal))(text) >= 0;
    }
    const regExp = foldedLiteralRegExp(literal);
    this.#testRegExp = regExp;

    // Long subjects go to the engine's scanner, which does not know the partners of k and s
    // outside ASCII.
    if (!/[sk]/i.test(literal)) {
      let scanner;
      this.#testFn = (s) =>
        (scanner ??= fastMethods().matcherOf(this)?.caseInsensitiveScanner ?? 0)
          ? scanner.find(s, 0) >= 0
          : regExp.test(s);
    }
    return text.length <= SHORT_TEXT || this.#testFn === null
      ? regExp.test(text)
      : this.#testFn(text);
  }

  exec(text = undefined) {
    try {
      const execRegExp = this.#execRegExp;
      if (typeof text === 'string') {
        if (execRegExp !== null && this.#lastIndex === 0) return execRegExp.exec(text);
        if (this.#execFn !== null && (this.#updatesLastIndex || this.#lastIndex === 0))
          return this.#execFn(text);
      } else if (
        this.#shared !== null &&
        this.#shared.bufferExec !== null &&
        Buffer.isBuffer(text) &&
        (this.#updatesLastIndex || this.#lastIndex === 0)
      )
        return this.#shared.bufferExec(text);
      return this.#execSlowPath(text);
    } catch (error) {
      return RE2Object.#withoutNative(this, error, text).exec(this, text);
    }
  }

  // Like #testSlowPath; the paths chosen here are for a search from the start of a string.
  #execSlowPath(text) {
    if (typeof text === 'string' && this.#lastIndex === 0 && !this.#hasIndices && !this.#sticky) {
      if (this.#literal !== null) return this.#execLiteral(text);
      let result;
      if (!this.#updatesLastIndex) {
        if (this.#foldedLiteral !== null) return this.#execFoldedLiteral(text);
        if (this.#simple) result = this.#execSimple(text);
      }
      if (result === undefined) result = this.#execUnprepared(text);
      if (result !== undefined) return result;
    }
    return fastMethods().exec(this, text);
  }

  #execLiteral(text) {
    const literal = this.#literal;
    if (!this.#updatesLastIndex) {
      const exec = (s) => {
        const at = s.indexOf(literal);
        return at < 0 ? null : makeMatch([literal], at, s);
      };
      this.#execFn = exec;
      return exec(text);
    }
    const at = text.indexOf(literal);
    if (at < 0) {
      this.#resetLastIndex();
      return null;
    }
    this.#lastIndex = at + literal.length;
    return makeMatch([literal], at, text);
  }

  #execFoldedLiteral(text) {
    const literal = this.#foldedLiteral;
    if (this.#warmupCalls < EXEC_WARMUP_CALLS && text.length <= SHORT_TEXT) {
      this.#warmupCalls++;
      const at = (this.#foldedFind ??= makeFoldedFind(literal))(text);
      return at < 0 ? null : makeMatch([text.slice(at, at + literal.length)], at, text);
    }
    const regExp = foldedLiteralRegExp(literal);
    this.#execRegExp = regExp;
    return regExp.exec(text);
  }

  /** The match or null; undefined (with the pattern parsed) where no shortcut applies. */
  #execSimple(text) {
    const simple = this.#simple,
      shortcut = simple.shortcut;
    if (shortcut?.kind === 'prefixDigits') {
      const exec = (s) => {
        const end = shortcut.matchEnd(s);
        return end ? makeMatch([s.slice(0, end)], 0, s) : null;
      };
      this.#execFn = exec;
      return exec(text);
    }
    if (missesRequiredText(simple, text)) return null;
    // JavaScript and RE2 disagree about what a group holds after it was repeated, and about a
    // repeated group that can match nothing: JavaScript retries it for a longer match.
    if (shortcut?.kind === 'regexp' && !simple.quantifiedGroup) {
      try {
        const regExp = new RegExp(shortcut.source, shortcut.flags);
        if (simple.needle) {
          const needle = simple.needle;
          return (this.#execFn = (s) => (s.includes(needle) ? regExp.exec(s) : null))(text);
        }
        this.#execRegExp = regExp;
        return regExp.exec(text);
      } catch {
        // Not valid in JavaScript, see #testSlowPath.
        simple.shortcut = null;
      }
    }
    this.#parsedAst();
    return undefined;
  }

  /** Like #execSimple, for a parsed pattern that has no matcher yet. */
  #execUnprepared(text) {
    if (!this.#ast) return undefined;
    if (text.length > WARMUP_MAX_LENGTH)
      return !this.#shared && missesLastChar(this.#ast, text) ? null : undefined;
    if (this.#shared?.matcher || this.#updatesLastIndex) return undefined;
    const offsets = this.#quickSearch(text);
    return offsets && matchFromOffsets(offsets, text, this.#groupNames);
  }

  /**
   * The offsets of the first match as in matchFromOffsets() or null, found without a matcher; or
   * undefined after a few calls, or if the pattern or the text is too much for quickExec().
   */
  #quickSearch(text) {
    if (!this.#ast || this.#warmupCalls >= EXEC_WARMUP_CALLS) return undefined;
    this.#warmupCalls++;
    const offsets = parseLib().quickExec(this.#ast, this.#groupCount, text, 0, false);
    // Do not try again.
    if (offsets === undefined) this.#warmupCalls = EXEC_WARMUP_CALLS;
    return offsets;
  }

  search(text = undefined) {
    let literal;
    try {
      literal = this.#literal;
    } catch {
      throwIllegalInvocation();
    }
    if (typeof text === 'string') {
      if (literal !== null && !this.#sticky) return text.indexOf(literal);
      const matcher = this.#shared?.matcher;
      if (matcher) return matcher.find(text, 0, this.#sticky);
    }
    return fastMethods().search(this, text);
  }
  match(text = undefined) {
    try {
      const matchFn = this.#matchFn;
      if (typeof text === 'string' && matchFn !== null && this.#lastIndex <= text.length)
        return matchFn(text);
      if (
        this.#shared !== null &&
        this.#shared.bufferMatch !== null &&
        Buffer.isBuffer(text) &&
        this.#lastIndex <= text.length
      )
        return this.#shared.bufferMatch(text);
      return fastMethods().match(this, text);
    } catch (error) {
      return RE2Object.#withoutNative(this, error, text).match(this, text);
    }
  }
  split(text = undefined, limit = undefined) {
    try {
      const splitFn = this.#splitFn;
      if (typeof text === 'string' && text.length > 0 && splitFn !== null)
        return splitFn(text, limit);
      if (
        this.#shared !== null &&
        this.#shared.bufferSplit !== null &&
        Buffer.isBuffer(text) &&
        text.length > 0
      )
        return this.#shared.bufferSplit(text, limit);
      return fastMethods().split(this, text, limit);
    } catch (error) {
      return RE2Object.#withoutNative(this, error, text).split(this, text, limit);
    }
  }
  replace(text = undefined, replacement = undefined) {
    let replaceCache;
    try {
      replaceCache = this.#replaceCache;
    } catch {
      throwIllegalInvocation();
    }
    if (typeof text === 'string' && this.#lastIndex <= text.length) {
      if (replaceCache !== null && replaceCache.replacement === replacement) {
        if (replaceCache.global) this.#resetLastIndex();
        try {
          return replaceCache.replace(text);
        } catch (error) {
          return RE2Object.#withoutNative(this, error, text).replace(this, text, replacement);
        }
      }

      if (this.#shared !== null && this.#shared.stringReplace !== null) {
        const result = this.#shared.stringReplace(text, replacement);
        if (result !== undefined) return result;
      }
    } else if (this.#shared !== null && this.#shared.bufferReplace !== null) {
      const cached = this.#shared.bufferReplace;
      if (
        Buffer.isBuffer(text) &&
        text.length <= cached.maxLength &&
        this.#lastIndex <= text.length &&
        cached.replacement === replacement
      ) {
        this.#resetLastIndex();
        return cached.replace(text, cached.replacementBytes);
      }
    }
    return fastMethods().replace(this, text, replacement);
  }
  toString() {
    if (!isRE2(this)) throwIllegalInvocation();
    return `/${this.#source}/${flagsString(this.#flags)}`;
  }
}

// A function and not the class itself, so that it can be called without `new`. A subclass
// constructs through new.target.
/** @type {import('./re2.d.ts')} */
function RE2(pattern, flags) {
  const hasFlags = arguments.length > 1;
  return !new.target || new.target === RE2
    ? new RE2Object(pattern, flags, hasFlags)
    : Reflect.construct(RE2Object, [pattern, flags, hasFlags], new.target);
}
RE2.prototype = RE2Object.prototype;

for (const name of ['toString', 'exec', 'test', 'match', 'replace', 'search', 'split'])
  Object.defineProperty(RE2.prototype, name, { enumerable: true });
Object.defineProperty(RE2.prototype, 'constructor', { value: RE2 });
Object.assign(RE2.prototype, {
  source: '(?:)',
  flags: '',
  [Symbol.match]: RE2.prototype.match,
  [Symbol.search]: RE2.prototype.search,
  [Symbol.replace]: RE2.prototype.replace,
  [Symbol.split]: RE2.prototype.split,

  // (0, ...) keeps the function without a name.
  [Symbol.matchAll]:
    (0,
    function (str) {
      if (!this.global)
        return (function* () {
          throw TypeError('String.prototype.matchAll() is called with a non-global RE2 argument');
        })();
      return fastMethods().matchAll(this, String(str));
    }),
});

// RE2.Set lives in lib/engine.js and is loaded on first use. RE2Set is its public face: the real
// class inherits from RE2Set.prototype, whose methods pass the call on.
function loadSetClass() {
  if (!cachedSetClass) {
    const fast = fastLib();
    const SetClass = fast.loadEngine().defineSet(
      {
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
      },
      fast,
    );
    Object.setPrototypeOf(SetClass.prototype, RE2Set.prototype);
    Object.defineProperty(SetClass.prototype, 'constructor', {
      value: RE2Set,
      writable: true,
      configurable: true,
    });
    cachedSetClass = SetClass;
  }
  return cachedSetClass;
}
function RE2Set(...args) {
  const SetClass = loadSetClass();
  return !new.target || new.target === RE2Set
    ? new SetClass(...args)
    : Reflect.construct(SetClass, args, new.target);
}

for (const name of ['test', 'match', 'toString'])
  Object.defineProperty(RE2Set.prototype, name, {
    value: {
      [name](...args) {
        // No set can exist before the class does.
        if (!cachedSetClass) throwIllegalInvocation();
        return cachedSetClass.prototype[name].apply(this, args);
      },
    }[name],
    enumerable: true,
    writable: true,
    configurable: true,
  });
RE2.Set = RE2Set;
RE2.getUtf8Length = (value) => Buffer.byteLength(`${value}`);
RE2.getUtf16Length = (value) => {
  const { bufferOver, utf16Length } = parseLib(),
    buffer = bufferOver(value);
  return buffer ? utf16Length(buffer, 0, buffer.length) : -1;
};
Object.defineProperty(RE2, 'unicodeWarningLevel', {
  get: () => unicodeWarningLevel,
  set(value) {
    if (UNICODE_WARNING_LEVELS.includes(value)) {
      unicodeWarningLevel = value;
      if (value === 'warnOnce') warnedOnce = 0;
    }
  },
  enumerable: true,
  configurable: true,
});
Object.defineProperty(RE2, 'length', { value: 0 });
Object.defineProperty(RE2, 'toString', {
  value: () => 'function RE2() { [native code] }',
  writable: true,
  configurable: true,
});
module.exports = RE2;
module.exports.RE2 = RE2;
