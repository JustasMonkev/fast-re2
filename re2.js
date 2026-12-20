// @ts-self-types="./re2.d.ts"
'use strict';

// Everything but this file is loaded on first need: a literal pattern needs no parser, and many
// patterns never need the engine.
let cachedUtilTypes, cachedParseLib, cachedFastLib, cachedSetClass, cachedFastMethods;

// A script timeout (node:vm) can stop the first load half-way and leave a module without its
// exports in require.cache. Drop our unfinished modules then and load again.
const loadOwnModule = (load, exportName) => {
  let loaded = load();
  if (!Object.hasOwn(loaded, exportName)) {
    for (const id in require.cache)
      if (!require.cache[id].loaded && id.startsWith(__dirname)) delete require.cache[id];
    loaded = load();
  }
  return loaded;
};
const utilTypes = () => (cachedUtilTypes ??= require('node:util').types),
  parseLib = () => (cachedParseLib ??= loadOwnModule(() => require('./lib/parse.js'), 'parse')),
  fastLib = () => (cachedFastLib ??= loadOwnModule(() => require('./lib/fast.js'), 'Pattern')),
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
  FLAG_STICKY = 64,
  FLAG_BY_CHAR_CODE = new Uint8Array(128);

// The flags that change what a pattern compiles to; the others only change how it is used.
const COMPILE_FLAGS = FLAG_IGNORE_CASE | FLAG_DOT_ALL;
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
const FLAGS_STRING_BY_BITS = Array.from(
  { length: 128 },
  (_, bits) =>
    (bits & FLAG_HAS_INDICES ? 'd' : '') +
    (bits & FLAG_GLOBAL ? 'g' : '') +
    (bits & FLAG_IGNORE_CASE ? 'i' : '') +
    (bits & FLAG_MULTILINE ? 'm' : '') +
    (bits & FLAG_DOT_ALL ? 's' : '') +
    'u' +
    (bits & FLAG_STICKY ? 'y' : ''),
);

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
  regExpFlags = regExpGetter('flags'),
  flagsString = (flags) => FLAGS_STRING_BY_BITS[flags];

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
  if (typeof pattern === 'string') return pattern.isWellFormed() ? pattern : pattern.toWellFormed();
  if (utilTypes().isRegExp(pattern)) {
    const source = regExpSource.call(pattern);
    return source.isWellFormed() ? source : source.toWellFormed();
  }
  return parseLib().decodePattern(parseLib().binaryCarrier(pattern));
}

// Character codes are compared as numbers throughout: the scanners below run for every
// constructed pattern and must not allocate.
const isDigit = (c) => (c - 48) >>> 0 <= 9,
  isAsciiLetter = (c) => ((c | 32) - 97) >>> 0 <= 25,
  isAlnum = (c) => isAsciiLetter(c) || isDigit(c),
  isWordChar = (c) => isAlnum(c) || c === 95;

// d w s D W S
const isClassEscape = (c) =>
  c === 100 || c === 119 || c === 115 || c === 68 || c === 87 || c === 83;
const hasAsciiLetter = (text) => {
  for (let i = 0; i < text.length; i++) if (isAsciiLetter(text.charCodeAt(i))) return true;
  return false;
};

const allWordCharsOr = (text, start, end, extra) => {
  for (let i = start; i < end; i++)
    if (!isWordChar(text.charCodeAt(i)) && !extra.includes(text[i])) return false;
  return end > start;
};

const groupsOf = (names, values) => {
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
  return makeMatch(
    match,
    offsets[0],
    text,
    groupNames.length ? groupsOf(groupNames, match) : undefined,
  );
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
    if (c < 32 || c >= 127 || c === 47) return null;
    if (c === 92) {
      if (++i >= n) return null;
      const escaped = pattern.charCodeAt(i);

      if (escaped < 32 || escaped >= 127 || isAlnum(escaped) || escaped === 47) return null;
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
const escapeForRegExp = (text) => text.replace(/[\\/^$.*+?()[\]{}|]/g, '\\$&');
// "u" for the Kelvin sign and the long s, which fold to k and s only in Unicode mode.
const foldedLiteralRegExp = (literal) => new RegExp(escapeForRegExp(literal), 'iu');

const LETTERS_BY_RARITY = 'zqjxkvbypgwfmucdlhrsnioate ';
const COMMON = 99;

// How rare a character is in ordinary text, lowest first. A search for the rarest part of a
// literal stops least often on the way.
const rarity = (c) => {
  // / space = [ ] "
  if (c === 47 || c === 32 || c === 61 || c === 91 || c === 93 || c === 34) return COMMON;
  if (c >= 128) return 1;
  const rank = LETTERS_BY_RARITY.indexOf(String.fromCharCode(c | 32));
  return rank < 0 ? 2 : rank;
};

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

// test() remembers its last answer for subjects in this range of lengths: comparing shorter ones
// costs as much as searching them, and longer ones should not be kept alive.
const MEMO_MIN_LENGTH = SHORT_TEXT + 1,
  MEMO_MAX_LENGTH = 1 << 18;
// The search for the rare part of a literal gives up after this many false starts.
const KEY_SEARCH_TRIES = 1000;

/**
 * test() for a plain literal. A literal that starts with a common character but has a rare one
 * further on is found by searching for a piece from the rare character and checking around it.
 */
function makeLiteralTest(literal) {
  const n = literal.length;
  let lastText = null,
    lastResult = false,
    rarestAt = 0,
    rarestScore = COMMON,
    keyAt = 0,
    keyScore = COMMON;
  if (n >= 5)
    for (let i = 0; i < n; i++) {
      const score = rarity(literal.charCodeAt(i));
      if (score < rarestScore) {
        rarestScore = score;
        rarestAt = i;
      }
      if (i < n - 2 && score < keyScore) {
        keyScore = score;
        keyAt = i;
      }
    }
  const useKey =
      rarestAt > 0 && rarestScore <= 14 && rarity(literal.charCodeAt(0)) > rarestScore + 2,
    key = literal.slice(keyAt, keyAt + 8);
  return (text) => {
    if (text === lastText) return lastResult;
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
    if (text.length >= MEMO_MIN_LENGTH && text.length <= MEMO_MAX_LENGTH) {
      lastText = text;
      lastResult = found;
    }
    return found;
  };
}

// What a quantifier would apply to at the current position.
const AFTER_NOTHING = 0,
  AFTER_ATOM = 1,
  AFTER_GROUP = 2;

const MAX_SIMPLE_PATTERN = 256,
  MAX_SIMPLE_DEPTH = 16,
  MAX_SIMPLE_REPEAT = 50;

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

  let longestRun = '',
    run = '',
    depth = 0,
    lastAtom = AFTER_NOTHING,
    afterQuantifier = false,
    quantifiedGroup = false,
    // A group may match nothing: it has an optional part, or a branch that ends without an atom.
    emptyGroupPossible = false,
    names = null,
    namePositions = null;
  for (let i = 0; i < n;) {
    const c = pattern.charCodeAt(i);
    if (c < 32 || c >= 127) return null;
    if (!IS_SYNTAX_CHAR[c]) {
      // Copy a literal span once. Under /i, letters can't be part of a
      // case-sensitive search needle, so split the span at those boundaries.
      const start = i++,
        folded = ignoreCase && isAsciiLetter(c);
      while (i < n) {
        const d = pattern.charCodeAt(i);
        if (d < 32 || d >= 127 || IS_SYNTAX_CHAR[d] || (ignoreCase && isAsciiLetter(d) !== folded))
          break;
        i++;
      }
      if (folded) shape.hasLetter = true;
      lastAtom = AFTER_ATOM;
      afterQuantifier = false;
      if (!depth && !shape.topLevelAlternation) {
        const next = pattern.charCodeAt(i),
          optional = next === 42 || next === 63 || next === 123;
        if (!folded) run += pattern.slice(start, optional ? i - 1 : i);
        if (optional || folded) {
          if (run.length > longestRun.length) longestRun = run;
          run = '';
        }
      }
      continue;
    }
    if (c === 92) {
      if (i + 1 >= n) return null;
      const escaped = pattern.charCodeAt(i + 1);
      // \B: a non-Unicode RegExp can report a non-boundary inside a surrogate pair.
      if (escaped === 66) return null;
      if (escaped === 98) {
        shape.hasWordBoundary = true;
        i += 2;
        lastAtom = AFTER_NOTHING;
        afterQuantifier = false;
      } else if (isClassEscape(escaped)) {
        if (escaped !== 100 && escaped !== 119) shape.hasOtherClassEscape = true;
        if (escaped === 119) shape.hasLetter = true;
        shape.hasClass = true;
        i += 2;
        lastAtom = AFTER_ATOM;
        afterQuantifier = false;
      } else {
        // Escaped letters and digits mean different things in the two syntaxes.
        if (isAlnum(escaped) || escaped === 47 || escaped >= 127) return null;
        i += 2;
        lastAtom = AFTER_ATOM;
        afterQuantifier = false;
        if (!depth && !shape.topLevelAlternation) {
          const next = pattern.charCodeAt(i);
          if (next !== 42 && next !== 63 && next !== 123) {
            run += String.fromCharCode(escaped);
            continue;
          }
        }
      }
      if (!depth && !shape.topLevelAlternation && run.length > longestRun.length) longestRun = run;
      run = '';
      continue;
    }

    // Any other syntax ends the run; after "x+" one x is still certain.
    const kept = c === 43 ? run.slice(-1) : '';
    if (!depth && !shape.topLevelAlternation && run.length > longestRun.length) longestRun = run;
    run = kept;
    if (c === 91) {
      shape.hasClass = true;
      i = scanClass(pattern, i, shape);
      if (i < 0) return null;
      lastAtom = AFTER_ATOM;
      afterQuantifier = false;
    } else if (c === 40) {
      if (++depth > MAX_SIMPLE_DEPTH) return null;
      if (pattern.charCodeAt(i + 1) === 63) {
        // Only (?: and (?<name> ; lookarounds and inline flags are left to the parser.
        const kind = pattern.charCodeAt(i + 2);
        if (kind === 58) i += 3;
        else if (
          kind === 60 &&
          pattern.charCodeAt(i + 3) !== 61 &&
          pattern.charCodeAt(i + 3) !== 33
        ) {
          const close = pattern.indexOf('>', i + 3);
          if (close <= i + 3) return null;
          const name = pattern.slice(i + 3, close);

          if (!isGroupName(name) || names?.some(([taken]) => taken === name)) return null;
          (names ??= []).push([name, ++shape.groupCount]);
          (namePositions ??= []).push(i + 2);
          i = close + 1;
        } else return null;
      } else {
        shape.groupCount++;
        i++;
      }
      lastAtom = AFTER_NOTHING;
      afterQuantifier = false;
    } else if (c === 41) {
      if (--depth < 0) return null;
      if (lastAtom === AFTER_NOTHING) emptyGroupPossible = true;
      i++;
      lastAtom = AFTER_GROUP;
      afterQuantifier = false;
    } else if (c === 124) {
      shape.hasAlternation = true;
      shape.branches++;
      if (depth && lastAtom === AFTER_NOTHING) emptyGroupPossible = true;
      if (!depth) {
        shape.topLevelAlternation = true;
        longestRun = '';
      }
      i++;
      lastAtom = AFTER_NOTHING;
      afterQuantifier = false;
    } else if (c === 42 || c === 43 || c === 63) {
      if (!lastAtom || afterQuantifier) return null;
      if (lastAtom === AFTER_GROUP) quantifiedGroup = true;
      if (depth && c !== 43) emptyGroupPossible = true;
      if (c === 63) shape.branches++;
      else shape.hasUnbounded = true;
      i++;
      if (i < n && pattern.charCodeAt(i) === 63) i++;
      afterQuantifier = true;
    } else if (c === 123) {
      if (lastAtom !== AFTER_ATOM || afterQuantifier) return null;
      if (depth) emptyGroupPossible = true;
      i = scanRepeat(pattern, i, shape);
      if (i < 0) return null;
      afterQuantifier = true;
    } else if (c === 94 || c === 36) {
      if (c === 36) shape.hasDollar = true;
      i++;
      lastAtom = AFTER_NOTHING;
      afterQuantifier = false;
    } else if (c === 46) {
      shape.hasDot = true;
      i++;
      lastAtom = AFTER_ATOM;
      afterQuantifier = false;
    } else return null;
  }
  if (depth) return null;
  if (!shape.topLevelAlternation && run.length > longestRun.length) longestRun = run;
  const hasSlash = pattern.includes('/');

  const source = hasSlash ? pattern.replaceAll('/', '\\/') : pattern,
    foldsCase = ignoreCase && shape.hasLetter,
    // k and s (also inside \w) have partners outside ASCII, which only Unicode mode folds.
    jsFlags = foldsCase ? (/[sk]|\\w/i.test(pattern) ? 'iu' : 'i') : '';

  // RE2 writes a named group as (?P<name>.
  let internal = source;
  if (namePositions) {
    internal = '';
    let copied = 0;
    for (const position of namePositions) {
      const at = hasSlash ? source.indexOf('(?<', copied) + 2 : position;
      internal += source.slice(copied, at) + 'P';
      copied = at;
    }
    internal += source.slice(copied);
  }

  let firstChar = -1;
  if (pattern.charCodeAt(0) === 94 && !shape.topLevelAlternation && n >= 2) {
    const c = pattern.charCodeAt(1),
      next = pattern.charCodeAt(2);
    if (
      c !== 92 &&
      c !== 40 &&
      c !== 91 &&
      c !== 46 &&
      c !== 94 &&
      c !== 36 &&
      next !== 42 &&
      next !== 63 &&
      next !== 123 &&
      (!ignoreCase || !isAsciiLetter(c))
    )
      firstChar = c;
  }
  const shortcut = chooseShortcut(pattern, source, shape, ignoreCase, foldsCase, jsFlags);

  // A single required character is worth a search only when it is rare in ordinary text.
  const needle =
    longestRun.length >= 2 || (longestRun.length === 1 && '@=[]"<>_'.includes(longestRun))
      ? longestRun
      : '';
  return {
    source,
    internal,
    groupCount: shape.groupCount,
    names: names ?? [],
    needle,
    firstChar,
    shortcut,

    // A repeated group that exec() cannot hand to a RegExp, see #execSimple.
    quantifiedGroup: quantifiedGroup && (shape.groupCount > 0 || emptyGroupPossible),
  };
}

function isGroupName(name) {
  const first = name.charCodeAt(0);
  return (
    name !== '__proto__' &&
    (first === 36 || first === 95 || isAsciiLetter(first)) &&
    allWordCharsOr(name, 0, name.length, '$')
  );
}

function scanClass(pattern, open, shape) {
  const n = pattern.length;
  let i = open + 1;
  if (i >= n) return -1;
  if (pattern.charCodeAt(i) === 94) {
    shape.hasNegatedClass = true;
    i++;
  }
  if (i >= n || pattern.charCodeAt(i) === 93) return -1;
  let first = true,
    previous = -2;
  while (i < n && pattern.charCodeAt(i) !== 93) {
    const c = pattern.charCodeAt(i);

    if (c < 32 || c >= 127 || c === 91 || (c === 60 && pattern.startsWith('(?', i - 2))) return -1;
    if (c === 45 && !first && i + 1 < n && pattern.charCodeAt(i + 1) !== 93) {
      if (previous < 0) return -1;
      let last = pattern.charCodeAt(++i);
      if (last < 32 || last >= 127 || last === 91) return -1;
      if (last === 92) {
        if (++i >= n) return -1;
        last = pattern.charCodeAt(i);
        if (isAlnum(last) || last === 47 || last >= 127) return -1;
      }
      if (last < previous) return -1;
      if ((previous <= 90 && last >= 65) || (previous <= 122 && last >= 97)) shape.hasLetter = true;
      shape.hasRange = true;
      i++;
      previous = -2;
      continue;
    }
    first = false;
    if (c === 92) {
      if (++i >= n) return -1;
      const escaped = pattern.charCodeAt(i);
      if (isClassEscape(escaped)) {
        if (escaped !== 100 && escaped !== 119) shape.hasOtherClassEscape = true;
        if (escaped === 119) shape.hasLetter = true;
        previous = -1;
        i++;
        continue;
      }
      if (isAlnum(escaped) || escaped === 47 || escaped >= 127) return -1;
      previous = escaped;
      i++;
      continue;
    }
    if (isAsciiLetter(c)) shape.hasLetter = true;
    previous = c;
    i++;
  }
  if (i >= n) return -1;
  return i + 1;
}

function scanRepeat(pattern, open, shape) {
  const n = pattern.length;
  let j = open + 1,
    digit = pattern.charCodeAt(j),
    min = 0;
  if (j >= n || !isDigit(digit) || (digit === 48 && isDigit(pattern.charCodeAt(j + 1)))) return -1;
  while (j < n && isDigit(pattern.charCodeAt(j))) {
    min = min * 10 + pattern.charCodeAt(j++) - 48;
    if (min > MAX_SIMPLE_REPEAT) return -1;
  }
  let max = min;
  if (pattern.charCodeAt(j) === 44) {
    j++;
    if (pattern.charCodeAt(j) === 125) max = -1;
    else {
      digit = pattern.charCodeAt(j);
      if (!isDigit(digit) || (digit === 48 && isDigit(pattern.charCodeAt(j + 1)))) return -1;
      max = 0;
      while (j < n && isDigit(pattern.charCodeAt(j))) {
        max = max * 10 + pattern.charCodeAt(j++) - 48;
        if (max > MAX_SIMPLE_REPEAT) return -1;
      }
      if (max < min) return -1;
    }
  }
  if (pattern.charCodeAt(j) !== 125) return -1;
  if (max < 0) shape.hasUnbounded = true;
  else if (max > min) shape.branches += Math.min(4, max - min);
  if (min >= 4) shape.hasBigRepeat = true;
  let end = j + 1;
  if (end < n && pattern.charCodeAt(end) === 63) end++;
  return end;
}

/**
 * A way to answer for a simple pattern without the engine, or null. By kind:
 *   regexp          source, flags: a native RegExp that finds what RE2 finds and cannot backtrack
 *                   far; an optional test(text) is a faster way to only test
 *   testOnlyRegExp  source, flags: a RegExp that agrees on whether there is a match, not on where
 *   prefixDigits    matchEnd(text): the end of the match of ^prefix\d+, 0 for no match
 *   tester          test(text): a scanner for one shape of pattern
 */
function chooseShortcut(pattern, source, shape, ignoreCase, foldsCase, jsFlags) {
  const n = pattern.length;
  const anchoredStart =
    pattern.charCodeAt(0) === 94 && !shape.hasDollar && !shape.topLevelAlternation;

  // Nothing unbounded and hardly a choice: a backtracking engine has no room to go wrong.
  if (
    !shape.hasUnbounded &&
    !shape.hasDot &&
    !shape.hasNegatedClass &&
    !shape.hasOtherClassEscape &&
    !shape.hasDollar &&
    shape.branches <= 2 &&
    !(shape.hasClass && shape.hasAlternation) &&
    !shape.hasBigRepeat &&
    !(anchoredStart && shape.hasAlternation) &&
    (!foldsCase || (!shape.hasWordBoundary && !shape.hasRange))
  )
    return { kind: 'regexp', source, flags: jsFlags };
  // Shapes common in logs and configuration: prefix\d+, prefix[^x]*x, \[name\d*\], "\w+ \w{n,}".
  if (!shape.hasDot && !shape.hasWordBoundary && !shape.groupCount) {
    let shortcut = null;
    if (pattern.endsWith('\\d+') && n > 4 && !shape.topLevelAlternation && !shape.hasDollar)
      shortcut = prefixDigitsShortcut(pattern, source, foldsCase, jsFlags);
    else if (!ignoreCase && shape.hasNegatedClass) shortcut = quotedUntilShortcut(pattern);
    else if (
      !ignoreCase &&
      pattern.charCodeAt(0) === 92 &&
      pattern.charCodeAt(1) === 91 &&
      pattern.endsWith('\\]') &&
      n > 7 &&
      (pattern.endsWith('\\d*\\]') || pattern.endsWith('\\d+\\]')) &&
      allWordCharsOr(pattern, 2, n - 5, '=-')
    )
      shortcut = bracketDigitsShortcut(pattern, source);
    else if (!ignoreCase && pattern.startsWith('"\\w+ \\w{') && pattern.endsWith(',}"'))
      shortcut = quotedWordsShortcut(pattern);
    if (shortcut) return shortcut;
  }

  // (word|word|...) \w+"
  if (
    !shape.hasDot &&
    !shape.hasWordBoundary &&
    !shape.hasNegatedClass &&
    pattern.charCodeAt(0) === 40 &&
    pattern.endsWith(') \\w+"') &&
    shape.branches >= 1 &&
    shape.branches <= 6 &&
    alnumOrBarOnly(pattern, 1, n - 6)
  )
    return { kind: 'regexp', source, flags: foldsCase ? 'iu' : '' };

  // a+b and (a)+b: the lookbehind keeps a RegExp from starting again inside a run of "a" that
  // has failed already, which would take quadratic time.
  if (
    !ignoreCase &&
    !shape.hasDot &&
    !shape.hasWordBoundary &&
    !shape.hasNegatedClass &&
    ((n === 3 &&
      pattern.charCodeAt(1) === 43 &&
      isAlnum(pattern.charCodeAt(0)) &&
      isAlnum(pattern.charCodeAt(2)) &&
      pattern.charCodeAt(0) !== pattern.charCodeAt(2)) ||
      (n === 5 &&
        pattern.charCodeAt(0) === 40 &&
        pattern.charCodeAt(3) === 41 &&
        pattern.charCodeAt(2) === 43 &&
        isAlnum(pattern.charCodeAt(1)) &&
        isAlnum(pattern.charCodeAt(4)) &&
        pattern.charCodeAt(1) !== pattern.charCodeAt(4)))
  ) {
    const repeated = pattern[pattern.charCodeAt(0) === 40 ? 1 : 0];
    return { kind: 'testOnlyRegExp', source: `(?<!${repeated})${source}`, flags: '' };
  }
  return null;
}

const alnumOrBarOnly = (text, start, end) => {
  for (let i = start; i < end; i++) {
    const c = text.charCodeAt(i);
    if (!isAlnum(c) && c !== 124) return false;
  }
  return true;
};

/** prefix\d+ and ^prefix\d+ for a prefix of word characters, "/", ":" and "-". */
function prefixDigitsShortcut(pattern, source, foldsCase, jsFlags) {
  const n = pattern.length,
    start = pattern.charCodeAt(0) === 94 ? 1 : 0;
  if (!allWordCharsOr(pattern, start, n - 3, '/:-')) return null;
  const prefix = pattern.slice(start, n - 3);

  if (start && (!foldsCase || !/[sk]/i.test(prefix))) {
    const prefixLength = prefix.length,
      lowerPrefix = prefix.toLowerCase();
    return {
      kind: 'prefixDigits',
      matchEnd: (text) => {
        const length = text.length;
        if (
          foldsCase
            ? text.slice(0, prefixLength).toLowerCase() !== lowerPrefix
            : !text.startsWith(prefix)
        )
          return 0;
        let end = prefixLength;
        while (end < length && isDigit(text.charCodeAt(end))) end++;
        return end > prefixLength ? end : 0;
      },
    };
  }
  if (!start && prefix.length >= 2) return { kind: 'regexp', source, flags: jsFlags };
  return null;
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
    !allWordCharsOr(pattern, 0, open, ' :/"\'-=') ||
    !(
      second < 0 ||
      (middle && !middle.includes(stop) && allWordCharsOr(middle, 0, middle.length, ' -'))
    )
  )
    return null;
  const prefix = pattern.slice(0, open),
    prefixLength = prefix.length;
  return {
    kind: 'tester',
    test: (text) => {
      let at = text.indexOf(prefix),
        middleAt = -2;
      for (; at >= 0; at = text.indexOf(prefix, at)) {
        const from = at + prefixLength,
          stopAt = text.indexOf(stop, from);
        if (stopAt < 0) return false;
        if (middleAt < from) {
          middleAt = text.indexOf(middle, from);
          if (middleAt < 0) return false;
        }
        if (middleAt + middle.length <= stopAt) return true;

        const next = stopAt - prefixLength + 1;
        at = next > at ? next : at + 1;
      }
      return false;
    },
  };
}

/** \[name\d+\] and \[name\d*\] for a name of word characters, "=" and "-". */
function bracketDigitsShortcut(pattern, source) {
  const n = pattern.length;
  const required = pattern.charCodeAt(n - 3) === 43;
  const head = '[' + pattern.slice(2, n - 5),
    headLength = head.length;
  if (required) {
    return {
      kind: 'regexp',
      source,
      flags: '',
      test: (text) => {
        let from = 0;
        while ((from = text.indexOf(head, from)) >= 0) {
          from += headLength;
          let end = from;
          while (end < text.length && isDigit(text.charCodeAt(end))) end++;
          if (end > from && text.charCodeAt(end) === 93) return true;
          from = end;
        }
        return false;
      },
    };
  }

  let keyAt = 0,
    keyScore = COMMON;
  if (headLength >= 6)
    for (let j = 1; j <= headLength - 3; j++) {
      const score = rarity(head.charCodeAt(j));
      if (score < keyScore) {
        keyScore = score;
        keyAt = j;
      }
    }
  const key = head.slice(keyAt);
  return {
    kind: 'tester',
    test: (text) => {
      let hit = text.indexOf(key, keyAt);
      if (hit < 0) return false;
      const length = text.length;
      for (;;) {
        const at = hit - keyAt;
        if (text.startsWith(head, at)) {
          let j = at + headLength;
          while (j < length && isDigit(text.charCodeAt(j))) j++;
          if (j < length && text.charCodeAt(j) === 93) return true;

          hit = j > at + headLength ? j + keyAt : hit + 1;
        } else hit++;
        hit = text.indexOf(key, hit);
        if (hit < 0) return false;
      }
    },
  };
}

/** "\w+ \w{n,}": two words in quotes, the second of at least n characters. */
function quotedWordsShortcut(pattern) {
  const n = pattern.length;
  let minLength = 0,
    valid = n > 11;
  for (let j = 8; j < n - 3; j++) {
    const c = pattern.charCodeAt(j);
    if (!isDigit(c)) {
      valid = false;
      break;
    }
    minLength = minLength * 10 + c - 48;
  }
  if (!valid || minLength <= 0) return null;
  return {
    kind: 'tester',
    test: (text) => {
      let open = text.indexOf('"');
      while (open >= 0) {
        const close = text.indexOf('"', open + 1);
        if (close < 0) return false;
        if (close - open >= minLength + 3) {
          // Inspect only this pair of quotes, even when there is no space until EOF.
          let j = open + 1;
          while (j < close && isWordChar(text.charCodeAt(j))) j++;
          if (j > open + 1 && text.charCodeAt(j) === 32 && close - j - 1 >= minLength) {
            j++;
            while (j < close && isWordChar(text.charCodeAt(j))) j++;
            if (j === close) return true;
          }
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

    privateAccess = {
      isRE2,
      ast: (re) => re.#ast,
      parsedAst: (re) => re.#parsedAst(),
      sharedState: (re) => re.#sharedState(),
      getLastIndex: (re) => re.#lastIndex,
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
        // Reading the field first makes any receiver but an RE2 object throw, whatever the value.
        const current = this.#lastIndex;
        if (typeof value !== 'number') this.#lastIndex = current;
        else if (value > 0) this.#lastIndex = value > MAX_LAST_INDEX ? MAX_LAST_INDEX : value | 0;
        else this.#lastIndex = 0;
        const shared = this.#shared;
        if (shared !== null && shared.tail !== null) shared.tailText = shared.tail = null;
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
    } = parse.parse(internal, parserFlags(flags));
    if (needsSizeCheck && parse.tooLarge(ast))
      throw new SyntaxError('pattern too large - compile failed');
    if (names && new Set(names.map(([name]) => name)).size < names.length)
      throw new SyntaxError('duplicate capture group name');
    this.#ast = ast;
    this.#groupCount = groupCount;
    this.#groupNames = names ?? [];
    this.internalSource = parse.expandInternalSource(
      fromString ? internal : parse.printablePattern(internal),
    );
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
      foldedLiteral: this.#foldedLiteral,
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
      if (!shared.matcher) shared.keptSubject = null;
      if (shared.tail !== null) shared.tailText = shared.tail = null;
    }
  }

  // Each public method tries the fast paths installed for it first. Reading a private field also
  // rejects a receiver that is not an RE2 object.
  test(text = undefined) {
    let testRegExp;
    try {
      testRegExp = this.#testRegExp;
    } catch {
      throwIllegalInvocation();
    }
    if (typeof text === 'string') {
      if (testRegExp !== null && (text.length <= SHORT_TEXT || this.#testFn === null))
        return testRegExp.test(text);
      if (this.#testFn !== null) return this.#testFn(text);
    } else if (this.#shared !== null && this.#shared.bufferTest !== null && Buffer.isBuffer(text))
      return this.#shared.bufferTest(text);
    return this.#testSlowPath(text);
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
    let execRegExp;
    try {
      execRegExp = this.#execRegExp;
    } catch {
      throwIllegalInvocation();
    }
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
    if (missesRequiredText(simple, text)) return null;
    if (shortcut?.kind === 'prefixDigits') {
      const end = shortcut.matchEnd(text);
      return end ? makeMatch([text.slice(0, end)], 0, text) : null;
    }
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
      }
    }
    this.#parsedAst();
    return undefined;
  }

  /**
   * An answer for a parsed pattern that has no matcher yet, without building one: the match,
   * null, or undefined when the engine has to be asked.
   */
  #execUnprepared(text) {
    const ast = this.#ast;
    if (!ast) return undefined;
    if (text.length > WARMUP_MAX_LENGTH) {
      // A pattern that ends with an ASCII character cannot match a text without it.
      if (!this.#shared) {
        const { OP_CONCAT, OP_LITERAL, FOLD_CASE } = parseLib();
        if (ast.op === OP_CONCAT) {
          const tail = ast.subs.at(-1);
          if (
            tail.op === OP_LITERAL &&
            tail.codePoint < 128 &&
            !(tail.flags & FOLD_CASE) &&
            !text.includes(String.fromCharCode(tail.codePoint))
          )
            return null;
        }
      }
      return undefined;
    }
    if (this.#shared?.matcher || this.#updatesLastIndex || this.#warmupCalls >= EXEC_WARMUP_CALLS)
      return undefined;
    this.#warmupCalls++;
    const offsets = parseLib().quickExec(ast, this.#groupCount, text, 0, false);
    if (offsets === undefined) {
      // The pattern or this text is too much for the quick matcher: do not try again.
      this.#warmupCalls = EXEC_WARMUP_CALLS;
      return undefined;
    }
    return offsets && matchFromOffsets(offsets, text, this.#groupNames);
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
    let matchFn;
    try {
      matchFn = this.#matchFn;
    } catch {
      throwIllegalInvocation();
    }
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
  }
  split(text = undefined, limit = undefined) {
    let splitFn;
    try {
      splitFn = this.#splitFn;
    } catch {
      throwIllegalInvocation();
    }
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
        return replaceCache.replace(text);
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
    cachedSetClass = loadOwnModule(() => require('./lib/engine.js'), 'defineSet').defineSet(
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
      fastLib(),
    );
    Object.setPrototypeOf(cachedSetClass.prototype, RE2Set.prototype);
    Object.defineProperty(cachedSetClass.prototype, 'constructor', {
      value: RE2Set,
      writable: true,
      configurable: true,
    });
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
Object.defineProperty(RE2Set.prototype, 'constructor', {
  value: RE2Set,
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
