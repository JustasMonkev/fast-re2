// @ts-self-types="./re2.d.ts"
'use strict';

let cachedUtilTypes, cachedParseLib, cachedFastLib, cachedSetClass, cachedFastMethods;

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

const FLAG_HAS_INDICES = 1,
  FLAG_GLOBAL = 2,
  FLAG_IGNORE_CASE = 4,
  FLAG_MULTILINE = 8,
  FLAG_DOT_ALL = 16,
  FLAG_UNICODE = 32,
  FLAG_STICKY = 64,
  FLAG_BY_CHAR_CODE = new Uint8Array(128);

const COMPILE_FLAGS = FLAG_IGNORE_CASE | FLAG_DOT_ALL;
FLAG_BY_CHAR_CODE[100] = FLAG_HAS_INDICES;
FLAG_BY_CHAR_CODE[103] = FLAG_GLOBAL;
FLAG_BY_CHAR_CODE[105] = FLAG_IGNORE_CASE;
FLAG_BY_CHAR_CODE[109] = FLAG_MULTILINE;
FLAG_BY_CHAR_CODE[115] = FLAG_DOT_ALL;
FLAG_BY_CHAR_CODE[117] = FLAG_UNICODE;
FLAG_BY_CHAR_CODE[121] = FLAG_STICKY;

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

const isDigit = (c) => (c - 48) >>> 0 <= 9,
  isAlnum = (c) => ((c | 32) - 97) >>> 0 <= 25 || isDigit(c),
  isWordChar = (c) => isAlnum(c) || c === 95,
  isAsciiLetter = (c) => ((c | 32) - 97) >>> 0 <= 25;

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
function throwIllegalInvocation() {
  throw new TypeError('Illegal invocation');
}

const REGEX_SYNTAX = '^$.*+?()[]{}|';

const IS_SYNTAX_CHAR = new Uint8Array(128);
for (const ch of REGEX_SYNTAX + '\\') IS_SYNTAX_CHAR[ch.charCodeAt(0)] = 1;

function plainLiteral(pattern) {
  const n = pattern.length;
  if (!n || n > 128) return null;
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
    if (REGEX_SYNTAX.includes(pattern[i])) return null;
    if (hasEscape) unescaped += pattern[i];
  }
  return hasEscape ? unescaped : pattern;
}
const escapeForRegExp = (text) => text.replace(/[\\/^$.*+?()[\]{}|]/g, '\\$&');

const LETTERS_BY_RARITY = 'zqjxkvbypgwfmucdlhrsnioate ';

const rarity = (c) => {
  if (c === 47 || c === 32 || c === 61 || c === 91 || c === 93 || c === 34) return 99;
  if (c >= 128) return 1;
  const rank = LETTERS_BY_RARITY.indexOf(String.fromCharCode(c | 32));
  return rank < 0 ? 2 : rank;
};

function makeFoldedFind(literal) {
  const lowerLiteral = literal.toLowerCase();
  return (text) => {
    const lower = text.toLowerCase();

    return lower.length === text.length
      ? lower.replaceAll('ſ', 's').indexOf(lowerLiteral)
      : text.search(new RegExp(escapeForRegExp(literal), 'iu'));
  };
}

function makeLiteralTest(literal) {
  const n = literal.length;
  let lastText = null,
    lastResult = false,
    rarestAt = 0,
    rarestScore = 99,
    keyAt = 0,
    keyScore = 99;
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

      for (let tries = 0; tries < 1000; tries++) {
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
    if (text.length > 256 && text.length <= 262144) {
      lastText = text;
      lastResult = found;
    }
    return found;
  };
}

const AFTER_NOTHING = 0,
  AFTER_ATOM = 1,
  AFTER_GROUP = 2;

function scanSimplePattern(pattern, flags) {
  const n = pattern.length;
  if (!n || n > 256 || flags & FLAG_MULTILINE) return null;
  const ignoreCase = (flags & FLAG_IGNORE_CASE) !== 0;

  const shape = {
    groupCount: 0,

    branches: 0,
    hasAlternation: false,
    topLevelAlternation: false,
    hasUnbounded: false,
    hasBigRepeat: false,
    hasDot: false,
    hasClass: false,
    hasNegatedClass: false,
    hasRange: false,

    hasOtherClassEscape: false,
    hasWordBoundary: false,
    hasDollar: false,
    hasLetter: false,
  };

  let longestRun = '',
    run = '',
    depth = 0,
    lastAtom = AFTER_NOTHING,
    afterQuantifier = false,
    quantifiedGroup = false,
    names = null,
    namePositions = null;
  for (let i = 0; i < n;) {
    const c = pattern.charCodeAt(i);
    if (c < 32 || c >= 127) return null;
    if (!IS_SYNTAX_CHAR[c]) {
      if (isAsciiLetter(c)) shape.hasLetter = true;
      i++;
      lastAtom = AFTER_ATOM;
      afterQuantifier = false;
      if (!depth && !shape.topLevelAlternation) {
        const next = pattern.charCodeAt(i);

        if (next !== 42 && next !== 63 && next !== 123 && (!ignoreCase || !isAsciiLetter(c)))
          run += String.fromCharCode(c);
        else {
          if (run.length > longestRun.length) longestRun = run;
          run = '';
        }
      }
      continue;
    }
    if (c === 92) {
      if (i + 1 >= n) return null;
      const escaped = pattern.charCodeAt(i + 1);
      // A non-Unicode RegExp can report a non-boundary inside a surrogate pair.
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
      if (++depth > 16) return null;
      if (pattern.charCodeAt(i + 1) === 63) {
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
      i++;
      lastAtom = AFTER_GROUP;
      afterQuantifier = false;
    } else if (c === 124) {
      shape.hasAlternation = true;
      shape.branches++;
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
      if (c === 63) shape.branches++;
      else shape.hasUnbounded = true;
      i++;
      if (i < n && pattern.charCodeAt(i) === 63) i++;
      afterQuantifier = true;
    } else if (c === 123) {
      if (lastAtom !== AFTER_ATOM || afterQuantifier) return null;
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
    jsFlags = foldsCase ? (/[sk]|\\w/i.test(pattern) ? 'iu' : 'i') : '';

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

    quantifiedGroup: quantifiedGroup && shape.groupCount > 0,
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
      if ((previous <= 90 && last >= 65) || (previous <= 122 && last >= 97))
        shape.hasLetter = true;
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
    if (min > 50) return -1;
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
        if (max > 50) return -1;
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

function chooseShortcut(pattern, source, shape, ignoreCase, foldsCase, jsFlags) {
  const n = pattern.length;
  const anchoredStart =
    pattern.charCodeAt(0) === 94 && !shape.hasDollar && !shape.topLevelAlternation;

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
    (REGEX_SYNTAX + '\\').includes(stop) ||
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
    keyScore = 99;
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
  #testRegExp = null;
  #testFn = null;
  #literal = null;
  #foldedLiteral = null;
  #foldedFind = null;
  #internal = null;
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
    get() {
      let re = this;
      while (re !== null && !isRE2(re)) re = Object.getPrototypeOf(re);
      return re === null ? undefined : re.#lastIndex;
    },

    set(value) {
      try {
        if (value === 0) {
          this.#lastIndex = 0;
          return;
        }

        const current = this.#lastIndex;
        if (typeof value !== 'number') this.#lastIndex = current;
        else if (value > 0) this.#lastIndex = value > MAX_LAST_INDEX ? MAX_LAST_INDEX : value | 0;
        else this.#lastIndex = 0;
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

  #compile(parse, internal, flags, fromString) {
    const literal = plainLiteral(internal);
    if (literal !== null && literal === internal) {
      this.#groupNames = [];
      this.internalSource = internal;
      if (!(flags & FLAG_IGNORE_CASE) || !hasAsciiLetter(literal)) this.#literal = literal;
      else this.#foldedLiteral = literal;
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
    this.internalSource = fromString ? internal : parse.printablePattern(internal);
  }

  constructor(pattern, flagsArg, hasFlagsArg) {
    const other = isRE2(pattern) ? pattern : null,
      givenFlags = hasFlagsArg ? parseFlags(flagsArg) : -1;
    let flags = givenFlags >= 0 ? givenFlags : 0,
      validPattern = true;
    if (typeof pattern !== 'string') {
      if (!hasFlagsArg) {
        if (other) flags = other.#flags;
        else if (utilTypes().isRegExp(pattern)) flags = regExpFlagBits(pattern);
      }
      validPattern = other !== null || isPatternInput(pattern);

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
      this.#groupNames = [];
      if (!(flags & FLAG_IGNORE_CASE) || !hasAsciiLetter(literal)) this.#literal = literal;
      else this.#foldedLiteral = literal;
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
      keptSubject: null,
    });
  }

  #parsedAst() {
    if (!this.#ast && this.#literal === null && this.#foldedLiteral === null)
      this.#ast = parseLib().parse(this.#internal, parserFlags(this.#flags)).re;
    return this.#ast;
  }

  #resetLastIndex() {
    this.#lastIndex = 0;
    if (this.#shared && !this.#shared.matcher) this.#shared.keptSubject = null;
  }

  test(text = undefined) {
    let testRegExp;
    try {
      testRegExp = this.#testRegExp;
    } catch {
      throwIllegalInvocation();
    }
    if (typeof text === 'string') {
      if (testRegExp !== null && (text.length <= 256 || this.#testFn === null))
        return testRegExp.test(text);
      if (this.#testFn !== null) return this.#testFn(text);
    } else if (this.#shared !== null && this.#shared.bufferTest !== null && Buffer.isBuffer(text))
      return this.#shared.bufferTest(text);
    return this.#testSlowPath(text);
  }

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

            if (kind === 'regexp' && this.#source.charCodeAt(0) === 91 && simple.needle) {
              const needle = simple.needle;
              return (this.#testFn = (s) => s.includes(needle) && regExp.test(s))(text);
            }
            this.#testRegExp = regExp;
            return regExp.test(text);
          } catch {}
        }
        if (text.length <= 256) {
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

    if (this.#warmupCalls < 4 && text.length <= 256) {
      this.#warmupCalls++;
      return (this.#foldedFind ??= makeFoldedFind(literal))(text) >= 0;
    }
    const regExp = new RegExp(escapeForRegExp(literal), 'iu');
    this.#testRegExp = regExp;

    if (!/[sk]/i.test(literal)) {
      let scanner;
      this.#testFn = (s) =>
        (scanner ??= fastMethods().matcherOf(this)?.caseInsensitiveScanner ?? 0)
          ? scanner.find(s, 0) >= 0
          : regExp.test(s);
    }
    return text.length <= 256 || this.#testFn === null ? regExp.test(text) : this.#testFn(text);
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

  #execSlowPath(text) {
    if (typeof text === 'string' && this.#lastIndex === 0 && !this.#hasIndices && !this.#sticky) {
      if (this.#literal !== null) {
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
      if (this.#foldedLiteral !== null && !this.#updatesLastIndex) {
        const literal = this.#foldedLiteral;
        if (this.#warmupCalls < 12 && text.length <= 256) {
          this.#warmupCalls++;
          const at = (this.#foldedFind ??= makeFoldedFind(literal))(text);
          return at < 0 ? null : makeMatch([text.slice(at, at + literal.length)], at, text);
        }
        const regExp = new RegExp(escapeForRegExp(literal), 'iu');
        this.#execRegExp = regExp;
        return regExp.exec(text);
      } else if (this.#simple && !this.#updatesLastIndex) {
        const simple = this.#simple,
          shortcut = simple.shortcut;
        if (text.length <= 256) {
          if (simple.firstChar >= 0 && (!text.length || text.charCodeAt(0) !== simple.firstChar))
            return null;
          if (simple.needle && !text.includes(simple.needle)) return null;
        }
        if (shortcut?.kind === 'prefixDigits') {
          const end = shortcut.matchEnd(text);
          return end ? makeMatch([text.slice(0, end)], 0, text) : null;
        }
        if (shortcut?.kind === 'regexp' && !simple.quantifiedGroup) {
          try {
            const regExp = new RegExp(shortcut.source, shortcut.flags);
            if (simple.needle) {
              const needle = simple.needle;
              return (this.#execFn = (s) => (s.includes(needle) ? regExp.exec(s) : null))(text);
            }
            this.#execRegExp = regExp;
            return regExp.exec(text);
          } catch {}
        }
        if (!this.#ast) this.#parsedAst();
      }

      // A required final ASCII literal can rule out a cold miss without
      // constructing a matcher for the entire pattern.
      if (this.#ast && !this.#shared && text.length > 128) {
        const { OP_CONCAT, OP_LITERAL, FOLD_CASE } = parseLib();
        if (this.#ast.op === OP_CONCAT) {
          const tail = this.#ast.subs.at(-1);
          if (
            tail.op === OP_LITERAL &&
            tail.codePoint < 128 &&
            !(tail.flags & FOLD_CASE) &&
            !text.includes(String.fromCharCode(tail.codePoint))
          )
            return null;
        }
      }
      if (
        !this.#shared?.matcher &&
        !this.#updatesLastIndex &&
        this.#ast &&
        this.#warmupCalls < 12 &&
        text.length <= 128
      ) {
        this.#warmupCalls++;
        const offsets = parseLib().quickExec(this.#ast, this.#groupCount, text, 0, false);
        if (offsets !== undefined) {
          if (!offsets) return null;
          const groups = [text.slice(offsets[0], offsets[1])];
          for (let i = 2; i < offsets.length; i += 2)
            groups.push(offsets[i] < 0 ? undefined : text.slice(offsets[i], offsets[i + 1]));
          return makeMatch(
            groups,
            offsets[0],
            text,
            this.#groupNames.length ? groupsOf(this.#groupNames, groups) : undefined,
          );
        }
        this.#warmupCalls = 12;
      }
    }
    return fastMethods().exec(this, text);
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
    } else if (
      this.#shared !== null &&
      this.#shared.bufferReplace !== null &&
      Buffer.isBuffer(text) &&
      text.length <= this.#shared.bufferReplace.maxLength &&
      this.#lastIndex <= text.length &&
      this.#shared.bufferReplace.replacement === replacement
    ) {
      this.#resetLastIndex();
      return this.#shared.bufferReplace.replace(text, this.#shared.bufferReplace.replacementBytes);
    }
    return fastMethods().replace(this, text, replacement);
  }
  toString() {
    if (!isRE2(this)) throwIllegalInvocation();
    return `/${this.#source}/${flagsString(this.#flags)}`;
  }
}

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

function loadSetClass() {
  if (!cachedSetClass) {
    cachedSetClass = loadOwnModule(() => require('./lib/engine.js'), 'defineSet').defineSet(
      {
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
