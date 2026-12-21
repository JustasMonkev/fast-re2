// The pattern side of the engine: translation from JavaScript syntax to RE2 syntax, the RE2
// parser and its syntax tree, tree rewrites, the size limits of the original, and the helpers
// that convert between UTF-16 and UTF-8 positions.
'use strict';

const { isAnyArrayBuffer } = require('node:util').types;

const { Buffer } = require('node:buffer');

const MAX_CODE_POINT = 0x10ffff;

// The largest count in {n,m}, also for nested repetitions multiplied together.
const MAX_REPEAT = 1000;

// The two characters outside ASCII that fold to ASCII letters: k and s.
const KELVIN_SIGN = 0x212a,
  LONG_S = 0x17f;

// Sets of code points are flat lists of inclusive ranges [lo, hi, lo, hi, ...]. A normalized
// list is sorted and its ranges neither overlap nor touch.

const WORD_RANGES = [48, 57, 65, 90, 95, 95, 97, 122],
  DIGIT_RANGES = [48, 57],
  SPACE_RANGES = [9, 10, 12, 13, 32, 32];
const isHexDigit = (c) => (c ^ 48) <= 9 || ((c | 32) - 97) >>> 0 <= 5,
  isWordChar = (c) => ((c | 32) - 97) >>> 0 <= 25 || (c - 48) >>> 0 <= 9 || c === 95;
const fromCharCode = String.fromCharCode,
  fromCodePoint = String.fromCodePoint;

// Decode only the RE2 tables a pattern needs. Building them from V8 on first
// use makes compilation depend on the host's Unicode version and scans all code points.
let categoryByLongName, foldTable, packedRanges;
const tableNames = new Map();
const decodedRanges = new Map();
const TABLE_DIGITS = new Uint8Array(128);
for (const [i, ch] of [
  ...'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_',
].entries())
  TABLE_DIGITS[ch.charCodeAt(0)] = i;

/** Numbers as make-tables.js packs them: 5 bits a character, lowest first; bit 6 means more. */
function unpack(text) {
  const values = [];
  let value = 0,
    shift = 0;
  for (let i = 0; i < text.length; i++) {
    const digit = TABLE_DIGITS[text.charCodeAt(i)];
    value |= (digit & 31) << shift;
    if (digit & 32) shift += 5;
    else {
      values.push(value);
      value = shift = 0;
    }
  }
  return values;
}

/** The ranges of a named set of tables.js (kind: groups, binary or scx), undefined if unknown. */
function unicodeSet(kind, name) {
  let names = tableNames.get(kind);
  if (!names) {
    const tables = require('./tables.js');
    const entries = tables[kind].split(' ');
    names = new Map();
    for (let i = 0; i < entries.length; i += 2) names.set(entries[i], +entries[i + 1]);
    packedRanges ??= tables.data.split(' ');
    tableNames.set(kind, names);
  }
  const id = names.get(name);
  if (id === undefined) return;
  let ranges = decodedRanges.get(id);
  if (!ranges) {
    ranges = unpack(packedRanges[id]);
    for (let i = 1; i < ranges.length; i++) ranges[i] += ranges[i - 1];
    decodedRanges.set(id, ranges);
  }
  return ranges;
}

// Triples [lo, hi, delta]: after c in lo..hi comes c + delta in its fold orbit. A delta of 1 or
// -1 stands for pairs of neighbours that fold to each other.
function caseFoldTable() {
  if (foldTable) return foldTable;
  const values = unpack(require('./tables.js').fold);
  for (let i = 0, prev = 0; i < values.length; i += 3) {
    values[i] += prev;
    prev = values[i + 1] += values[i];
    const encoded = values[i + 2];
    values[i + 2] = (encoded >>> 1) ^ -(encoded & 1);
  }
  return (foldTable = values);
}

function foldTableIndex(c) {
  const table = caseFoldTable();
  let lo = 0,
    hi = table.length / 3;
  while (lo < hi) {
    const mid = (lo + hi) >> 1;
    if (table[mid * 3 + 1] < c) lo = mid + 1;
    else hi = mid;
  }
  return lo * 3;
}

/** The next code point of the fold orbit of c (the orbit of k: k, the Kelvin sign, K), or c. */
function simpleFold(c) {
  if (c < 128)
    return c === 107 ? KELVIN_SIGN : c === 115 ? LONG_S : ((c | 32) - 97) >>> 0 <= 25 ? c ^ 32 : c;
  const table = caseFoldTable(),
    i = foldTableIndex(c);
  if (i >= table.length || c < table[i]) return c;
  const delta = table[i + 2];
  return delta === 1 ? c ^ 1 : delta === -1 ? ((c + 1) ^ 1) - 1 : c + delta;
}

/** The list normalized; the list itself when it is normalized already. */
function normalizeRanges(ranges) {
  const n = ranges.length;
  let isNormal = 1;
  for (let i = 2; i < n; i += 2)
    if (ranges[i] <= ranges[i - 1] + 1) {
      isNormal = 0;
      break;
    }
  if (isNormal) return ranges;
  if (n === 4) {
    const [lo1, hi1, lo2, hi2] = ranges;
    return lo2 > hi1 + 1
      ? ranges
      : lo1 > hi2 + 1
        ? [lo2, hi2, lo1, hi1]
        : [Math.min(lo1, lo2), Math.max(hi1, hi2)];
  }

  const sorted = n <= INSERTION_SORT_MAX ? insertionSortedPairs(ranges) : nativeSortedPairs(ranges),
    out = [];
  for (let i = 0; i < n; i += 2) {
    const lo = sorted[i],
      hi = sorted[i + 1],
      z = out.length;
    if (z && lo <= out[z - 1] + 1) {
      if (hi > out[z - 1]) out[z - 1] = hi;
    } else out.push(lo, hi);
  }
  return out;
}

// Lists are mostly short and nearly sorted, where an insertion sort beats a comparator sort.
// The limit is a list length, so 32 ranges.
const INSERTION_SORT_MAX = 64;

/** A copy of the pairs, ordered by lower and then by upper bound. */
function insertionSortedPairs(ranges) {
  const sorted = ranges.slice();
  for (let i = 2; i < sorted.length; i += 2) {
    const lo = sorted[i],
      hi = sorted[i + 1];
    let j = i;
    for (; j > 0 && (sorted[j - 2] > lo || (sorted[j - 2] === lo && sorted[j - 1] > hi)); j -= 2) {
      sorted[j] = sorted[j - 2];
      sorted[j + 1] = sorted[j - 1];
    }
    sorted[j] = lo;
    sorted[j + 1] = hi;
  }
  return sorted;
}

// A pair fits one double (a bound takes 21 bits), and typed arrays sort numbers without callbacks.
const PAIR_BASE = 0x200000;

function nativeSortedPairs(ranges) {
  const n = ranges.length,
    packed = new Float64Array(n >> 1);
  for (let i = 0; i < n; i += 2) packed[i >> 1] = ranges[i] * PAIR_BASE + ranges[i + 1];
  packed.sort();
  const sorted = new Array(n);
  for (let i = 0; i < n; i += 2) {
    const pair = packed[i >> 1],
      hi = pair % PAIR_BASE;
    sorted[i] = (pair - hi) / PAIR_BASE;
    sorted[i + 1] = hi;
  }
  return sorted;
}
function negateRanges(ranges, maxCodePoint = MAX_CODE_POINT) {
  const out = [];
  let next = 0;
  for (let i = 0; i < ranges.length; i += 2) {
    if (next < ranges[i]) out.push(next, ranges[i] - 1);
    next = ranges[i + 1] + 1;
  }
  if (next <= maxCodePoint) out.push(next, maxCodePoint);
  return out;
}
function hasCodePoint(ranges, c) {
  let lo = 0,
    hi = ranges.length >> 1;
  while (lo < hi) {
    const mid = (lo + hi) >> 1;
    if (ranges[2 * mid + 1] < c) lo = mid + 1;
    else hi = mid;
  }
  return lo < ranges.length >> 1 && ranges[2 * lo] <= c;
}
const sameRanges = (a, b) => {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
};

/** The union of two normalized lists, normalized as well. */
function unionRanges(a, b) {
  const out = [];
  for (let i = 0, j = 0; i < a.length || j < b.length;) {
    let lo, hi;
    if (j >= b.length || (i < a.length && a[i] <= b[j])) {
      lo = a[i];
      hi = a[i + 1];
      i += 2;
    } else {
      lo = b[j];
      hi = b[j + 1];
      j += 2;
    }
    const z = out.length;
    if (z && lo <= out[z - 1] + 1) {
      if (hi > out[z - 1]) out[z - 1] = hi;
    } else out.push(lo, hi);
  }
  return out;
}

function rangesIntersect(a, b) {
  for (let i = 0, j = 0; i < a.length && j < b.length;)
    if (a[i + 1] < b[j]) i += 2;
    else if (b[j + 1] < a[i]) j += 2;
    else return 1;
  return 0;
}
function intersectRanges(a, b) {
  const out = [];
  for (let i = 0, j = 0; i < a.length && j < b.length;) {
    const lo = Math.max(a[i], b[j]),
      hi = Math.min(a[i + 1], b[j + 1]);
    if (lo <= hi) out.push(lo, hi);
    if (a[i + 1] < b[j + 1]) i += 2;
    else j += 2;
  }
  return out;
}

/** The set with everything added that differs from a member only by case. */
function foldRanges(ranges) {
  ranges = normalizeRanges(ranges);
  // ASCII only: no table needed.
  if (ranges.length && ranges[ranges.length - 1] < 128) {
    const added = [];
    for (let i = 0; i < ranges.length; i += 2) {
      const lo = ranges[i],
        hi = ranges[i + 1];
      if (hi < 65 || lo > 122) continue;
      const upperLo = Math.max(lo, 65),
        upperHi = Math.min(hi, 90),
        lowerLo = Math.max(lo, 97),
        lowerHi = Math.min(hi, 122);
      if (upperLo <= upperHi) {
        added.push(upperLo + 32, upperHi + 32);
        if (upperLo <= 75 && 75 <= upperHi) added.push(KELVIN_SIGN, KELVIN_SIGN);
        if (upperLo <= 83 && 83 <= upperHi) added.push(LONG_S, LONG_S);
      }
      if (lowerLo <= lowerHi) {
        added.push(lowerLo - 32, lowerHi - 32);
        if (lowerLo <= 107 && 107 <= lowerHi) added.push(KELVIN_SIGN, KELVIN_SIGN);
        if (lowerLo <= 115 && 115 <= lowerHi) added.push(LONG_S, LONG_S);
      }
    }
    return added.length ? normalizeRanges(ranges.concat(added)) : ranges;
  }

  // What a round adds can fold further (k gives the Kelvin sign, which gives K), so the new
  // ranges are folded again until nothing is added.
  const table = caseFoldTable();
  for (let todo = ranges, round = 0; round < 4; round++) {
    const added = [];
    for (let i = 0; i < todo.length; i += 2)
      for (let k = foldTableIndex(todo[i]); k < table.length && table[k] <= todo[i + 1]; k += 3) {
        let lo = Math.max(todo[i], table[k]),
          hi = Math.min(todo[i + 1], table[k + 1]),
          delta = table[k + 2];
        if (delta === 1) {
          lo &= ~1;
          hi |= 1;
        } else if (delta === -1) {
          lo = ((lo + 1) & ~1) - 1;
          hi = ((hi + 1) | 1) - 1;
        } else {
          lo += delta;
          hi += delta;
        }
        added.push(lo, hi);
      }
    if (!added.length) break;
    const addedSet = normalizeRanges(added),
      next = unionRanges(ranges, addedSet);
    if (sameRanges(next, ranges)) break;
    ranges = next;
    todo = addedSet;
  }
  return ranges;
}

// Long and short names of the general categories. A digit stands for a suffix of
// CATEGORY_SUFFIXES: "Uppercase0 Lu" is Uppercase_Letter.
const CATEGORY_LONG_NAMES =
  'Uppercase0 Lu Lowercase0 Ll Titlecase0 Lt Cased0 LC Modifier0 Lm Other0 Lo Letter L Nonspacing1 Mn Spacing1 Mc Enclosing1 Me Mark M Decimal2 Nd Letter2 Nl Other2 No Number N Connector3 Pc Dash3 Pd Open3 Ps Close3 Pe Initial3 Pi Final3 Pf Other3 Po Punctuation P Math4 Sm Currency4 Sc Modifier4 Sk Other4 So Symbol S Space5 Zs Line5 Zl Paragraph5 Zp Separator Z Control Cc Format Cf Surrogate Cs Private_Use Co Unassigned Cn Other C';
const CATEGORY_SUFFIXES = ['_Letter', '_Mark', '_Number', '_Punctuation', '_Symbol', '_Separator'];

const stripPrefix = (s, long, short) =>
  s.startsWith(long) && s.length > long.length
    ? s.slice(long.length)
    : s.startsWith(short) && s.length > short.length
      ? s.slice(short.length)
      : null;

const syntaxCache = new Map();
const MAX_EXPANDED_INTERNAL = 65536;

/** A set written out as an RE2 class, or as the inside of one. */
function rangesSyntax(ranges, negated, inClass) {
  let s = '';
  const list = inClass && negated ? negateRanges(ranges) : ranges;
  if (inClass && !list.length) return null;
  for (let i = 0; i < list.length; i += 2) {
    const lo = `\\x{${list[i].toString(16).toUpperCase()}}`;
    s += list[i] === list[i + 1] ? lo : `${lo}-\\x{${list[i + 1].toString(16).toUpperCase()}}`;
  }
  return inClass ? s : (negated ? '[^' : '[') + s + ']';
}

function cachedRangesSyntax(key, ranges, negated, inClass) {
  const fullKey = (inClass ? 'c' : 'o') + (negated ? '^' : '') + ':' + key;
  let syntax = syntaxCache.get(fullKey);
  if (syntax === undefined) {
    syntax = rangesSyntax(ranges, negated, inClass);
    syntaxCache.set(fullKey, syntax);
  }
  return syntax;
}

/**
 * Expands binary and Script_Extensions \p{...}/\P{...} properties in a validated internal RE2
 * pattern into \x{...} ranges for internalSource compatibility with node-re2, while accurately
 * tracking character classes (leading ], POSIX [:...:]) and bounding expansion size.
 */
function expandInternalSource(pattern) {
  if (!pattern.includes('\\p') && !pattern.includes('\\P')) return pattern;
  const n = pattern.length,
    maxLen = Math.max(MAX_EXPANDED_INTERNAL, n * 4);
  let out = '',
    copiedTo = 0,
    expandedLen = 0,
    inClass = 0,
    seenPos = null,
    seenNeg = null;
  for (let i = 0; i < n;) {
    const c = pattern.charCodeAt(i);
    if (c === 92 && i + 1 < n) {
      const escaped = pattern.charCodeAt(i + 1);
      if (!inClass && escaped === 81) {
        const end = pattern.indexOf('\\E', i + 2);
        i = end < 0 ? n : end + 2;
        continue;
      }
      if ((escaped === 112 || escaped === 80) && pattern.charCodeAt(i + 2) === 123) {
        const close = pattern.indexOf('}', i + 3);
        if (close >= 0) {
          let negated = escaped === 80,
            name = pattern.slice(i + 3, close);
          if (name.charCodeAt(0) === 94) {
            negated = !negated;
            name = name.slice(1);
          }
          const extensionsOf = stripPrefix(name, 'Script_Extensions=', 'scx='),
            ranges =
              extensionsOf !== null ? unicodeSet('scx', extensionsOf) : unicodeSet('binary', name);
          if (ranges) {
            const seen = inClass ? (negated ? seenNeg : seenPos) : null;
            let replacement;
            if (seen && seen.has(ranges)) replacement = '';
            else {
              const key = extensionsOf !== null ? 's:' + extensionsOf : 'b:' + name;
              replacement = cachedRangesSyntax(key, ranges, negated, inClass);
              if (seen && replacement !== null) seen.add(ranges);
            }
            if (replacement !== null) {
              expandedLen += i - copiedTo + replacement.length;
              if (expandedLen > maxLen) return pattern;
              out += pattern.slice(copiedTo, i) + replacement;
              copiedTo = close + 1;
            }
          }
          i = close + 1;
          continue;
        }
      }
      i += 2;
      continue;
    }
    if (inClass) {
      if (c === 91 && pattern.charCodeAt(i + 1) === 58) {
        const close = pattern.indexOf(':]', i + 2);
        if (close >= 0) {
          let name = pattern.slice(i + 2, close);
          if (name.charCodeAt(0) === 94) name = name.slice(1);
          if (Object.hasOwn(POSIX_CLASSES, name)) {
            i = close + 2;
            continue;
          }
        }
      }
      if (c === 93) {
        inClass = 0;
        seenPos = seenNeg = null;
      }
      i++;
    } else if (c === 91) {
      inClass = 1;
      seenPos = new Set();
      seenNeg = new Set();
      i++;
      if (i < n && pattern.charCodeAt(i) === 94) i++;
      if (i < n && pattern.charCodeAt(i) === 93) i++;
    } else i++;
  }
  if (!copiedTo) return pattern;
  if (expandedLen + (n - copiedTo) > maxLen) return pattern;
  return out + pattern.slice(copiedTo);
}

// \p{...} in RE2 syntax. General categories and scripts map to short names; binary properties
// and Script_Extensions stay compact and are resolved directly by parseUnicodeClass().
function translateProperty(name, negated) {
  const extensionsOf = stripPrefix(name, 'Script_Extensions=', 'scx=');
  if (extensionsOf !== null && unicodeSet('scx', extensionsOf))
    return (negated ? '\\P' : '\\p') + `{scx=${extensionsOf}}`;
  name = stripPrefix(name, 'General_Category=', 'gc=') ?? name;
  if (unicodeSet('binary', name)) return (negated ? '\\P' : '\\p') + `{${name}}`;
  if (!categoryByLongName) {
    categoryByLongName = Object.create(null);
    const words = CATEGORY_LONG_NAMES.replace(/[0-5]/g, (d) => CATEGORY_SUFFIXES[d]).split(' ');
    for (let i = 0; i < words.length; i += 2) categoryByLongName[words[i]] = words[i + 1];
  }
  name = categoryByLongName[name] ?? stripPrefix(name, 'Script=', 'sc=') ?? name;
  return (negated ? '\\P' : '\\p') + (name.length === 1 && name < '\x80' ? name : `{${name}}`);
}

/**
 * A pattern in JavaScript syntax as RE2 syntax: \cX, \uXXXX, \u{...} and \p{...} are
 * rewritten, "/" is escaped, (?<name> becomes (?P<name>, and the m flag becomes (?m).
 */
function translateJsPattern(pattern, multiline = 0) {
  const n = pattern.length;
  if (!n) return '(?:)';
  const prefix = multiline ? '(?m)' : '';
  let out = prefix,
    copiedTo = 0;
  for (let i = 0; i < n;) {
    const c = pattern.charCodeAt(i);
    let replacement = null,
      end = i + 1;
    if (c === 92 && i + 1 < n) {
      const escaped = pattern.charCodeAt(i + 1),
        after = pattern.charCodeAt(i + 2);
      end = i + 2;
      if (escaped === 99 && after >= 65 && after <= 90) {
        replacement = '\\x' + (after - 64).toString(16).toUpperCase().padStart(2, '0');
        end = i + 3;
      } else if (escaped === 117 && after === 123) replacement = '\\x';
      else if (escaped === 117 && isHexDigit(after)) {
        end = i + 3;
        while (end < i + 6 && isHexDigit(pattern.charCodeAt(end))) end++;
        replacement = '\\x{' + pattern.slice(i + 2, end) + '}';
      } else if ((escaped === 112 || escaped === 80) && after === 123) {
        const close = pattern.indexOf('}', i + 3);
        if (close >= 0) {
          replacement = translateProperty(pattern.slice(i + 3, close), escaped === 80);
          end = close + 1;
        }
      }
    } else if (c === 47) replacement = '\\/';
    else if (
      c === 40 &&
      pattern.charCodeAt(i + 1) === 63 &&
      pattern.charCodeAt(i + 2) === 60 &&
      pattern.charCodeAt(i + 3) !== 61 &&
      pattern.charCodeAt(i + 3) !== 33
    ) {
      replacement = '(?P<';
      end = i + 3;
    }
    if (replacement !== null) {
      out += pattern.slice(copiedTo, i) + replacement;
      copiedTo = end;
    }
    i = end;
  }
  return copiedTo ? out + pattern.slice(copiedTo) : prefix + pattern;
}

// internalSource shows a lone surrogate as three replacement characters.
const printablePattern = (pattern) =>
  pattern.isWellFormed()
    ? pattern
    : Array.from(pattern, (c) => (c.isWellFormed() ? c : '\ufffd\ufffd\ufffd')).join('');

/** The `source` property: the pattern with every unescaped "/" escaped. */
function escapeSource(pattern, isWellFormed = 0) {
  if (!pattern.length) return '(?:)';
  if (!isWellFormed && !pattern.isWellFormed()) pattern = printablePattern(pattern);
  let i = pattern.indexOf('/');
  if (i < 0) return pattern;
  let out = '',
    copiedTo = 0;
  for (; i >= 0; i = pattern.indexOf('/', i + 1)) {
    let backslashes = i;
    while (backslashes > 0 && pattern.charCodeAt(backslashes - 1) === 92) backslashes--;
    if ((i - backslashes) & 1) continue;
    out += pattern.slice(copiedTo, i) + '\\';
    copiedTo = i;
  }
  return out + pattern.slice(copiedTo);
}

/** source and RE2 syntax for a string pattern; most patterns need no translation at all. */
function prepareStringPattern(pattern, multiline) {
  const n = pattern.length;
  if (!n) return { source: '(?:)', internal: '(?:)' };
  let needsTranslation = 0,
    hasSlash = 0,
    hasSurrogate = 0;
  for (let i = 0; i < n; i++) {
    const c = pattern.charCodeAt(i);
    if (c === 47) hasSlash = needsTranslation = 1;
    else if (c === 92) {
      const escaped = pattern.charCodeAt(++i);
      if (escaped === 99 || escaped === 117 || escaped === 112 || escaped === 80)
        needsTranslation = 1;
    } else if (c === 40 && pattern.charCodeAt(i + 1) === 63 && pattern.charCodeAt(i + 2) === 60)
      needsTranslation = 1;
    else if (c >= 0xd800 && c <= 0xdfff) hasSurrogate = 1;
  }
  if (hasSurrogate && !pattern.isWellFormed()) pattern = pattern.toWellFormed();
  return {
    source: hasSlash ? escapeSource(pattern, 1) : pattern,
    internal: needsTranslation
      ? translateJsPattern(pattern, multiline)
      : multiline
        ? '(?m)' + pattern
        : pattern,
  };
}

// ---- the syntax tree ---------------------------------------------------------------------------

const OP_NO_MATCH = 0,
  OP_EMPTY = 1,
  OP_LITERAL = 2,
  OP_CLASS = 3,
  OP_CONCAT = 4,
  OP_ALTERNATE = 5,
  OP_STAR = 6,
  OP_PLUS = 7,
  OP_QUEST = 8,
  OP_REPEAT = 9,
  OP_CAPTURE = 10,
  OP_BEGIN_LINE = 11,
  OP_END_LINE = 12,
  OP_BEGIN_TEXT = 13,
  OP_END_TEXT = 14,
  OP_WORD_BOUNDARY = 15,
  OP_NO_WORD_BOUNDARY = 16,
  OP_ANY_BYTE = 17,
  OP_MATCH = 18,
  FOLD_CASE = 1,
  DOT_NL = 8,
  ONE_LINE = 16,
  NON_GREEDY = 64,
  NEVER_CAPTURE = 2048;

// One class with every field for all kinds of node, so that code which walks trees sees a
// single object shape. codePoint: OP_LITERAL. ranges: OP_CLASS. subs: the operators. min, max:
// OP_REPEAT (max -1 for no limit); for OP_CAPTURE min is the number of the group.
// Trees are immutable and share nodes freely.
class RegexpNode {
  constructor(op, flags, codePoint, ranges, subs, min, max) {
    this.op = op;
    this.flags = flags;
    this.codePoint = codePoint;
    this.ranges = ranges;
    this.subs = subs;
    this.min = min;
    this.max = max;
  }
}
const leaf = (op, flags) => new RegexpNode(op, flags, -1, null, null, 0, 0),
  literal = (c, flags) => new RegexpNode(OP_LITERAL, flags, c, null, null, 0, 0),
  charClass = (ranges, flags) => new RegexpNode(OP_CLASS, flags, -1, ranges, null, 0, 0),
  tree = (op, flags, subs, min = 0, max = 0) => new RegexpNode(op, flags, -1, null, subs, min, max);

const classNode = (ranges) =>
  !ranges.length
    ? leaf(OP_NO_MATCH, 0)
    : ranges.length === 2 && ranges[0] === ranges[1]
      ? literal(ranges[0], 0)
      : charClass(ranges, 0);
const isStarPlusQuest = (op) => op === OP_STAR || op === OP_PLUS || op === OP_QUEST,
  isRepeat = (op) => isStarPlusQuest(op) || op === OP_REPEAT,
  isEmptyWidth = (op) => op >= OP_BEGIN_LINE && op <= OP_NO_WORD_BOUNDARY,
  isOneChar = (op) => op === OP_LITERAL || op === OP_CLASS || op === OP_ANY_BYTE;

const starPlusQuest = (op, sub, flags) =>
  isStarPlusQuest(sub.op) && sub.flags === flags
    ? sub.op === op || sub.op === OP_STAR
      ? sub
      : tree(OP_STAR, flags, sub.subs)
    : tree(op, flags, [sub]);

const repeatBounds = (node) =>
  node.op === OP_STAR
    ? [0, -1]
    : node.op === OP_PLUS
      ? [1, -1]
      : node.op === OP_QUEST
        ? [0, 1]
        : [node.min, node.max];

function canBeEmpty(node) {
  const op = node.op;
  return op === OP_NO_MATCH || isOneChar(op)
    ? 0
    : op === OP_CONCAT
      ? node.subs.every(canBeEmpty)
      : op === OP_ALTERNATE
        ? node.subs.some(canBeEmpty)
        : op === OP_PLUS || op === OP_CAPTURE
          ? canBeEmpty(node.subs[0])
          : op === OP_REPEAT
            ? !node.min || canBeEmpty(node.subs[0])
            : 1;
}
const containsOp = (node, op) =>
  node.op === op || (node.subs !== null && node.subs.some((x) => containsOp(x, op)));

const anchoredAtStart = (node) =>
  node.op === OP_BEGIN_TEXT ||
  ((node.op === OP_CONCAT || node.op === OP_CAPTURE) && anchoredAtStart(node.subs[0]));
const startsWithBeginLine = (node) =>
  node.op === OP_BEGIN_LINE ||
  ((node.op === OP_CONCAT || node.op === OP_CAPTURE) && startsWithBeginLine(node.subs[0]));
const anchoredAtEnd = (node) =>
  node.op === OP_END_TEXT ||
  ((node.op === OP_CONCAT || node.op === OP_CAPTURE) &&
    anchoredAtEnd(node.subs[node.subs.length - 1]));

// A number for a node that alternatives may share as a literal prefix: twice the code point,
// plus one when case is ignored; -1 for other nodes. [Aa] counts as "a" with case ignored, as in
// the original parser.
const literalKey = (node) =>
  node.op === OP_LITERAL
    ? node.codePoint * 2 + (node.flags & FOLD_CASE ? 1 : 0)
    : node.op === OP_CLASS &&
        node.ranges.length === 4 &&
        node.ranges[0] === node.ranges[1] &&
        node.ranges[2] === node.ranges[3] &&
        node.ranges[2] === node.ranges[0] + 32 &&
        node.ranges[0] >= 65 &&
        node.ranges[0] <= 90
      ? node.ranges[2] * 2 + 1
      : -1;

/** The key of the item at an offset in an open alternative, -1 past its end or for no literal. */
const literalKeyAt = ({ items, start }, offset) =>
  start + offset < items.length ? literalKey(items[start + offset]) : -1;

const samePiece = (a, b) =>
  a === b ||
  (a.op === b.op &&
    (a.op === OP_LITERAL
      ? a.codePoint === b.codePoint
      : a.op === OP_CLASS
        ? a.ranges === b.ranges || sameRanges(a.ranges, b.ranges)
        : a.op === OP_REPEAT
          ? a.min === b.min && a.max === b.max && samePiece(a.subs[0], b.subs[0])
          : isEmptyWidth(a.op) || a.op === OP_ANY_BYTE));
// While alternatives are factored, each is a window into a list of items: {items, start}.
const openAlternative = (node) => ({
    items: node.op === OP_CONCAT ? node.subs : node.op === OP_EMPTY ? [] : [node],
    start: 0,
  }),
  closeAlternative = ({ items, start }) =>
    items.length === start
      ? EMPTY_NODE
      : items.length - start === 1
        ? items[start]
        : tree(OP_CONCAT, 0, start ? items.slice(start) : items),
  joinAlternatives = (alts) =>
    alts.length === 1
      ? closeAlternative(alts[0])
      : tree(OP_ALTERNATE, 0, alts.map(closeAlternative));

/** The alternation of the nodes with shared beginnings factored out; null when nested too deep. */
function alternate(nodes) {
  const alts = [];
  for (const x of nodes)
    if (x.op === OP_ALTERNATE) for (const sub of x.subs) alts.push(openAlternative(sub));
    else alts.push(openAlternative(x));
  const factored = factorAlternatives(alts, 0);
  return factored ? joinAlternatives(factored) : null;
}

function factorPrefix(alts, from, to, prefixLength, depth) {
  const { items, start } = alts[from],
    rests = [];
  for (let i = from; i < to; i++)
    rests.push({ items: alts[i].items, start: alts[i].start + prefixLength });
  const factored = factorAlternatives(rests, depth + 1);
  if (!factored) return null;
  const rest = joinAlternatives(factored);
  return {
    items: items
      .slice(start, start + prefixLength)
      .concat(rest.op === OP_CONCAT ? rest.subs : [rest]),
    start: 0,
  };
}

const MAX_FACTOR_DEPTH = 100;

// Round 0 factors out literal prefixes shared by neighbours (abc|abd -> ab(?:c|d)), round 1
// a shared leading class, assertion or fixed repetition; then single characters next to each
// other become one class. Only neighbours are merged, which keeps the order of preference.
function factorAlternatives(alts, depth) {
  if (depth > MAX_FACTOR_DEPTH) return null;
  for (let round = 0; round < 2 && alts.length > 1; round++) {
    const out = [];
    for (let i = 0; i < alts.length;) {
      const first = alts[i];
      let prefixLength = 0,
        end = i + 1;
      if (!round) {
        // The longest run of literals that the following alternatives start with as well.
        const firstKey = literalKeyAt(first, 0);
        if (firstKey >= 0 && end < alts.length && literalKeyAt(alts[end], 0) === firstKey) {
          const keys = [firstKey];
          for (let key; (key = literalKeyAt(first, keys.length)) >= 0; keys.push(key))
            if ((key & 1) !== (firstKey & 1)) break;
          prefixLength = keys.length;
          for (; end < alts.length; end++) {
            const other = alts[end];
            let shared = 0;
            while (shared < prefixLength && literalKeyAt(other, shared) === keys[shared]) shared++;
            if (!shared) break;
            prefixLength = shared;
          }
        }
      } else {
        prefixLength = 1;
        const piece = first.items[first.start];
        if (
          piece &&
          (isEmptyWidth(piece.op) ||
            piece.op === OP_CLASS ||
            piece.op === OP_ANY_BYTE ||
            (piece.op === OP_REPEAT && piece.min === piece.max && isOneChar(piece.subs[0].op)))
        )
          while (
            end < alts.length &&
            alts[end].start < alts[end].items.length &&
            samePiece(piece, alts[end].items[alts[end].start])
          )
            end++;
      }
      const merged = end === i + 1 ? first : factorPrefix(alts, i, end, prefixLength, depth);
      if (!merged) return null;
      out.push(merged);
      i = end;
    }
    alts = out;
  }
  if (alts.length <= 1) return alts;
  return mergeSingleChars(alts);
}
function mergeSingleChars(alts) {
  const isSingleChar = ({ items, start }) =>
      start === items.length - 1 &&
      (items[start].op === OP_LITERAL || items[start].op === OP_CLASS),
    out = [];
  for (let i = 0; i < alts.length;) {
    let end = i + 1;
    if (isSingleChar(alts[i])) while (end < alts.length && isSingleChar(alts[end])) end++;
    if (end === i + 1) out.push(alts[i]);
    else {
      const ranges = [];
      for (let k = i; k < end; k++) {
        const node = alts[k].items[alts[k].start];
        if (node.op === OP_LITERAL) ranges.push(node.codePoint, node.codePoint);
        else {
          // [Kk] and [Ss] count as k and s with case ignored (see literalKey), and such a literal
          // brings its partner outside ASCII into a merged class. The original does the same.
          const key = literalKey(node);
          ranges.push(...(key === 215 || key === 231 ? foldRanges(node.ranges) : node.ranges));
        }
      }
      out.push(openAlternative(classNode(normalizeRanges(ranges))));
    }
    i = end;
  }
  return out;
}

/** Joins repetitions of the same character that stand next to each other: a+a* becomes a{1,}. */
function coalesce(node) {
  if (!node.subs) return node;
  let subs = node.subs;
  for (let i = 0; i < subs.length; i++) {
    const sub = coalesce(subs[i]);
    if (sub !== subs[i]) {
      if (subs === node.subs) subs = subs.slice();
      subs[i] = sub;
    }
  }
  if (node.op === OP_CONCAT) {
    const out = [];
    for (const next of subs) {
      const prev = out[out.length - 1];
      if (prev && isRepeat(prev.op) && isOneChar(prev.subs[0].op)) {
        const repeated = prev.subs[0],
          bothRepeats =
            isRepeat(next.op) &&
            samePiece(repeated, next.subs[0]) &&
            (prev.flags & NON_GREEDY) === (next.flags & NON_GREEDY);
        if (bothRepeats || (isOneChar(next.op) && samePiece(repeated, next))) {
          const [min1, max1] = repeatBounds(prev),
            [min2, max2] = bothRepeats ? repeatBounds(next) : [1, 1];
          out[out.length - 1] = tree(
            OP_REPEAT,
            prev.flags,
            [repeated],
            min1 + min2,
            max1 < 0 || max2 < 0 ? -1 : max1 + max2,
          );
          continue;
        }
      }
      out.push(next);
    }
    if (out.length < subs.length) subs = out;
  }
  return subs === node.subs ? node : tree(node.op, node.flags, subs, node.min, node.max);
}

/** Rewrites counted repetitions as concatenations of plain copies, ?, * and +. */
function simplify(node) {
  const op = node.op;
  if (op === OP_CONCAT || op === OP_ALTERNATE) {
    let changed = null;
    for (let i = 0; i < node.subs.length; i++) {
      const sub = simplify(node.subs[i]);
      if (sub !== node.subs[i]) (changed ??= node.subs.slice())[i] = sub;
    }
    return changed ? tree(op, node.flags, changed) : node;
  }
  if (op === OP_CAPTURE) {
    const sub = simplify(node.subs[0]);
    return sub === node.subs[0] ? node : tree(OP_CAPTURE, node.flags, [sub], node.min);
  }
  if (isStarPlusQuest(op)) {
    const sub = simplify(node.subs[0]);
    return sub.op === OP_EMPTY
      ? sub
      : sub === node.subs[0]
        ? node
        : sub.op === op && sub.flags === node.flags
          ? sub
          : tree(op, node.flags, [sub]);
  }
  if (op === OP_REPEAT) {
    const sub = simplify(node.subs[0]),
      flags = node.flags;
    let { min: minCount, max: maxCount } = node;
    if (sub.op === OP_EMPTY) return sub;

    if (
      isEmptyWidth(sub.op) ||
      ((sub.op === OP_CONCAT || sub.op === OP_ALTERNATE) &&
        sub.subs.every((x) => isEmptyWidth(x.op)))
    ) {
      minCount = Math.min(minCount, 1);
      maxCount = Math.min(maxCount, 1);
    }
    if (maxCount === -1) {
      if (!minCount) return starPlusQuest(OP_STAR, sub, flags);
      if (minCount === 1) return starPlusQuest(OP_PLUS, sub, flags);
      const items = new Array(minCount - 1).fill(sub);
      items.push(starPlusQuest(OP_PLUS, sub, flags));
      return tree(OP_CONCAT, 0, items);
    }
    if (!maxCount) return EMPTY_NODE;
    if (minCount === 1 && maxCount === 1) return sub;
    const items = new Array(minCount).fill(sub);
    if (maxCount > minCount) {
      const optional = starPlusQuest(OP_QUEST, sub, flags);
      items.push(
        maxCount - minCount === 1
          ? optional
          : tree(OP_REPEAT, flags, [sub, optional], 0, maxCount - minCount),
      );
    }
    return items.length === 1 ? items[0] : tree(OP_CONCAT, 0, items);
  }
  return node;
}

// ---- bytes -------------------------------------------------------------------------------------
// A Buffer is matched byte by byte with a tree whose characters are bytes (toBytePattern). Where
// string functions help, the bytes travel in a "carrier": a Latin-1 string with one character
// for each byte.

const UTF8_LEAD_BITS = [0, 0, 0xc0, 0xe0, 0xf0],
  ANY_BYTE_CLASS = classNode([0, 255]),
  EMPTY_BUFFER = Buffer.alloc(0),
  MAX_CARRIER = 1 << 28,
  // Stands for bytes of a pattern that are no UTF-8 (decodePattern); the parser rejects it.
  INVALID_UTF8 = '\udbff\udbff';

const utf8Byte = (c, i, length) =>
  !i
    ? UTF8_LEAD_BITS[length] | (c >> (6 * (length - 1)))
    : 0x80 | ((c >> (6 * (length - 1 - i))) & 63);

/**
 * Splits a range of code points into ranges that are, in UTF-8, sequences of one length with an
 * independent range of values for each byte, and calls onRange(length, lo, hi) for each. The
 * whole of 0x80..0x10FFFF is reported as one call with length -1.
 */
function splitUtf8Range(lo, hi, onRange) {
  if (lo > hi) return;
  if (lo === 0x80 && hi === MAX_CODE_POINT) return onRange(-1, 0, 0);
  for (const lastOfLength of [0x7f, 0x7ff, 0xffff])
    if (lo <= lastOfLength && lastOfLength < hi) {
      splitUtf8Range(lo, lastOfLength, onRange);
      return splitUtf8Range(lastOfLength + 1, hi, onRange);
    }
  if (hi < 0x80) return onRange(1, lo, hi);
  const length = hi < 0x800 ? 2 : hi < 0x10000 ? 3 : 4;
  for (let i = 1; i < length; i++) {
    const lowBits = (1 << (6 * i)) - 1;
    if ((lo & ~lowBits) !== (hi & ~lowBits)) {
      if (lo & lowBits) {
        splitUtf8Range(lo, lo | lowBits, onRange);
        return splitUtf8Range((lo | lowBits) + 1, hi, onRange);
      }
      if ((hi & lowBits) !== lowBits) {
        splitUtf8Range(lo, (hi & ~lowBits) - 1, onRange);
        return splitUtf8Range(hi & ~lowBits, hi, onRange);
      }
    }
  }
  onRange(length, lo, hi);
}

// Byte-level trees are hash-consed: the pool maps the key of a structure to its one node and a
// node to its id (a number from 1 up), so the alternatives of a big class share their equal
// tails. The pool also holds toBytePattern's own entries, under code points and range lists, so
// the numeric keys here start above the code points; most of them are small integers, which a
// Map looks up fastest.
const SINGLE_RANGE_KEY = 0x200000, // + lo << 8 | hi; ends below PAIR_KEY
  PAIR_KEY = 0x4000000, // + head id << 13 | tail id
  PAIR_KEY_MAX_ID = 0x2000;

function pooled(pool, key, node) {
  pool.set(key, node);
  pool.set(node, pool.size);
  return node;
}

const CONTINUATION = 0x80bf;

/**
 * The tree for byte sequences of one length: sequences[i * length + at] is byte `at` of
 * sequence i as a range, packed as lo << 8 | hi. Covers the sequences from..to from byte `at` on.
 */
function byteSequenceTree(sequences, length, from, to, at, pool) {
  // One class of leading bytes for every distinct tail, in the order the tails turn up.
  const tails = [],
    headsByTail = [];
  for (let i = from; i < to;) {
    const head = sequences[i * length + at];
    let end = i + 1;
    while (end < to && sequences[end * length + at] === head) end++;
    const tail = at + 1 < length ? byteSequenceTree(sequences, length, i, end, at + 1, pool) : null,
      known = tails.indexOf(tail);
    if (known < 0) {
      tails.push(tail);
      headsByTail.push([head >> 8, head & 255]);
    } else headsByTail[known].push(head >> 8, head & 255);
    i = end;
  }
  const alts = [];
  for (let t = 0; t < tails.length; t++) {
    const tail = tails[t],
      ranges = normalizeRanges(headsByTail[t]),
      classKey =
        ranges.length === 2 ? SINGLE_RANGE_KEY + ((ranges[0] << 8) | ranges[1]) : ranges.join(),
      head = pool.get(classKey) ?? pooled(pool, classKey, classNode(ranges));
    if (!tail) alts.push(head);
    else {
      const headId = pool.get(head),
        tailId = pool.get(tail),
        key =
          headId < PAIR_KEY_MAX_ID && tailId < PAIR_KEY_MAX_ID
            ? PAIR_KEY + ((headId << 13) | tailId)
            : headId + '+' + tailId;
      alts.push(
        pool.get(key) ??
          pooled(
            pool,
            key,
            tree(OP_CONCAT, 0, [head, ...(tail.op === OP_CONCAT ? tail.subs : [tail])]),
          ),
      );
    }
  }
  if (alts.length === 1) return alts[0];
  let key = '' + pool.get(alts[0]);
  for (let i = 1; i < alts.length; i++) key += '|' + pool.get(alts[i]);
  return pool.get(key) ?? pooled(pool, key, tree(OP_ALTERNATE, 0, alts));
}

function charsToBytes(node, pool) {
  const ranges = node.ranges ?? [node.codePoint, node.codePoint],
    byLength = [[], [], [], []];
  const addSequences = (length, lo, hi) => {
    if (length < 0) {
      // Everything outside ASCII.
      byLength[1].push(0xc2df, CONTINUATION);
      byLength[2].push(0xe0ef, CONTINUATION, CONTINUATION);
      byLength[3].push(0xf0f4, CONTINUATION, CONTINUATION, CONTINUATION);
    } else {
      const sequences = byLength[length - 1];
      for (let k = 0; k < length; k++)
        sequences.push((utf8Byte(lo, k, length) << 8) | utf8Byte(hi, k, length));
    }
  };
  for (let i = 0; i < ranges.length; i += 2) splitUtf8Range(ranges[i], ranges[i + 1], addSequences);
  const alts = [];
  for (let length = 1; length <= 4; length++) {
    const sequences = byLength[length - 1];
    if (sequences.length)
      alts.push(byteSequenceTree(sequences, length, 0, sequences.length / length, 0, pool));
  }
  return alts.length === 1 ? alts[0] : tree(OP_ALTERNATE, 0, alts);
}

/**
 * The tree with every character outside ASCII replaced by the alternatives of its UTF-8 bytes.
 * Trees converted with the same pool share their byte-level nodes.
 */
function toBytePattern(node, pool = new Map()) {
  if (node.op === OP_ANY_BYTE) return ANY_BYTE_CLASS;
  if (node.op === OP_LITERAL || node.op === OP_CLASS) {
    if (node.op === OP_LITERAL ? node.codePoint < 0x80 : node.ranges[node.ranges.length - 1] < 0x80)
      return node;
    const key = node.ranges ?? node.codePoint;
    let bytes = pool.get(key);
    if (!bytes) pool.set(key, (bytes = charsToBytes(node, pool)));
    return bytes;
  }
  if (!node.subs) return node;
  let subs = node.subs.map((x) => toBytePattern(x, pool));
  if (node.op === OP_CONCAT) subs = subs.flatMap((x) => (x.op === OP_CONCAT ? x.subs : [x]));
  return tree(node.op, node.flags, subs, node.min, node.max);
}

/** A Buffer over the memory of any binary value (no copy), null for anything else. */
function bufferOver(value) {
  if (Buffer.isBuffer(value)) return value;
  const isView = ArrayBuffer.isView(value);
  if (!isView && !isAnyArrayBuffer(value)) return null;
  const arrayBuffer = isView ? value.buffer : value;
  return !arrayBuffer.byteLength
    ? EMPTY_BUFFER
    : Buffer.from(arrayBuffer, isView ? value.byteOffset : 0, value.byteLength);
}
const binaryCarrier = (value) => {
  const bytes = bufferOver(value);
  return bytes === null ? null : bytes.latin1Slice(0, bytes.length);
};

// The UTF-8 bytes of a text as a carrier; an ASCII text is its own carrier.
const textCarrier = (text) => {
  const bytes = Buffer.from(text, 'utf8');
  return bytes.length === text.length ? text : bytes.toString('latin1');
};

// The length in bytes of the sequence that a lead byte starts. utf16Width trusts the bytes to be
// UTF-8; utf8Width counts a stray continuation byte as a sequence of its own.
const utf16Width = (b) => (b < 0x80 ? 1 : b < 0xe0 ? 2 : b < 0xf0 ? 3 : 4),
  utf8Width = (b) => (b < 0xc0 ? 1 : b < 0xe0 ? 2 : b < 0xf0 ? 3 : 4);

/** The length in UTF-16 units of the UTF-8 bytes from..to of a Buffer or a carrier. */
function utf16Length(bytes, from, to) {
  let length = 0,
    isString = typeof bytes === 'string';
  while (from < to) {
    const width = utf16Width(isString ? bytes.charCodeAt(from) : bytes[from]);
    from += width;
    length += width === 4 ? 2 : 1;
  }
  return length;
}

/** The byte position that lies utf16Index UTF-16 units after the byte position `from`. */
function byteIndex(carrier, utf16Index, from = 0) {
  while (utf16Index > 0 && from < carrier.length) {
    const width = utf8Width(carrier.charCodeAt(from));
    from += width;
    utf16Index -= width === 4 ? 2 : 1;
  }
  return Math.min(from, carrier.length);
}

/** A pattern given as bytes; from the first invalid byte on it is marked INVALID_UTF8. */
function decodePattern(carrier) {
  let out = '';
  for (let i = 0; i < carrier.length;) {
    const lead = carrier.charCodeAt(i),
      length =
        lead < 0x80 ? 1 : lead < 0xc2 ? 0 : lead < 0xe0 ? 2 : lead < 0xf0 ? 3 : lead < 0xf5 ? 4 : 0;
    let c = length === 1 ? lead : lead & (0x7f >> length),
      valid = length > 0 && i + length <= carrier.length;
    for (let j = 1; valid && j < length; j++) {
      const next = carrier.charCodeAt(i + j);
      valid = (next & 0xc0) === 0x80;
      c = (c << 6) | (next & 63);
    }
    if (
      !valid ||
      c > MAX_CODE_POINT ||
      (length === 3 && c < 0x800) ||
      (length === 4 && c < 0x10000)
    )
      return out + INVALID_UTF8 + Buffer.from(carrier.slice(i), 'latin1').toString();
    out += fromCodePoint(c);
    i += length;
  }
  return out;
}

// Copies into memory of their own: results must not share the pool of small Buffers. Short
// copies are faster as a loop than as a call into native code.
const SHORT_COPY = 40;
const bytesOf = (carrier) => {
  const n = carrier.length,
    bytes = Buffer.allocUnsafeSlow(n);
  if (n > SHORT_COPY) bytes.latin1Write(carrier, 0, n);
  else for (let i = 0; i < n; i++) bytes[i] = carrier.charCodeAt(i);
  return bytes;
};
const copyOf = (buffer, from, to) => {
  const n = to - from,
    copy = Buffer.allocUnsafeSlow(n);
  if (n > SHORT_COPY) buffer.copy(copy, 0, from, to);
  else for (let i = 0; i < n; i++) copy[i] = buffer[from + i];
  return copy;
};

const ASCII_LITERALS = Array.from({ length: 128 }, (_, c) => literal(c, 0));

// An ASCII character when case is ignored: a letter is the class of both its cases (k and s also
// have a partner outside ASCII), anything else a literal.
const ASCII_FOLDED_NODES = Array.from({ length: 128 }, (_, c) => literal(c, FOLD_CASE));
for (let c = 97; c <= 122; c++)
  ASCII_FOLDED_NODES[c] = ASCII_FOLDED_NODES[c - 32] = charClass(
    c === 107
      ? [75, 75, 107, 107, KELVIN_SIGN, KELVIN_SIGN]
      : c === 115
        ? [83, 83, 115, 115, LONG_S, LONG_S]
        : [c - 32, c - 32, c, c],
    0,
  );

// Characters that parse() handles itself; every other ASCII character is a literal.
const IS_OPERATOR = new Uint8Array(128);
for (const ch of '()|^$.[*+?{\\') IS_OPERATOR[ch.charCodeAt(0)] = 1;

const PERL_CLASSES = {
  d: charClass(DIGIT_RANGES, 0),
  D: charClass(negateRanges(DIGIT_RANGES), 0),
  s: charClass(SPACE_RANGES, 0),
  S: charClass(negateRanges(SPACE_RANGES), 0),
  w: charClass(WORD_RANGES, 0),
  W: charClass(negateRanges(WORD_RANGES), 0),
};
const POSIX_CLASSES = {
  alnum: [48, 57, 65, 90, 97, 122],
  alpha: [65, 90, 97, 122],
  ascii: [0, 127],
  blank: [9, 9, 32, 32],
  cntrl: [0, 31, 127, 127],
  digit: DIGIT_RANGES,
  graph: [33, 126],
  lower: [97, 122],
  print: [32, 126],
  punct: [33, 47, 58, 64, 91, 96, 123, 126],
  space: [9, 13, 32, 32],
  upper: [65, 90],
  word: WORD_RANGES,
  xdigit: [48, 57, 65, 70, 97, 102],
};
const ANY_CHAR = charClass([0, MAX_CODE_POINT], 0),
  ANY_CHAR_BUT_NL = charClass([0, 9, 11, MAX_CODE_POINT], 0),
  EMPTY_NODE = leaf(OP_EMPTY, 0),
  BEGIN_TEXT_NODE = leaf(OP_BEGIN_TEXT, 0),
  BEGIN_LINE_NODE = leaf(OP_BEGIN_LINE, 0),
  END_TEXT_NODE = leaf(OP_END_TEXT, 0),
  END_LINE_NODE = leaf(OP_END_LINE, 0),
  WORD_BOUNDARY_NODE = leaf(OP_WORD_BOUNDARY, 0),
  NO_WORD_BOUNDARY_NODE = leaf(OP_NO_WORD_BOUNDARY, 0),
  ANY_BYTE_NODE = leaf(OP_ANY_BYTE, 0);
const CAPTURE_NAME_GROUPS = ['L', 'Nl', 'Mn', 'Mc', 'Nd', 'Pc'];

// ---- the parser --------------------------------------------------------------------------------

// The messages are those of the original, where a NUL character ends a message.
const fail = (message, part) => {
  if (part !== undefined) message += ': ' + printablePattern(part.replace(INVALID_UTF8, ''));
  throw new SyntaxError(message.split('\0', 1)[0]);
};
const failInvalidUtf8 = () => fail('invalid UTF-8'),
  checkUtf8 = (text) => (text.includes(INVALID_UTF8) ? failInvalidUtf8() : text);

/** What is left of a budget of repetitions after dividing it by every nested count. */
function repeatBudget(node, budget) {
  if (node.op === OP_REPEAT) {
    const count = node.max < 0 ? node.min : node.max;
    if (count > 0) budget = Math.floor(budget / count);
  }
  let least = budget;
  if (node.subs)
    for (const sub of node.subs) {
      const left = repeatBudget(sub, budget);
      if (left < least) least = left;
    }
  return least;
}

function closeConcat(frame) {
  const items = frame.items;
  frame.items = [];
  if (!items.length) return EMPTY_NODE;
  if (items.length === 1) return items[0];
  return tree(
    OP_CONCAT,
    0,
    items.some((x) => x.op === OP_CONCAT)
      ? items.flatMap((x) => (x.op === OP_CONCAT ? x.subs : [x]))
      : items,
  );
}
function closeFrame(frame) {
  const last = closeConcat(frame);
  if (!frame.alternatives) return last;
  frame.alternatives.push(last);
  return alternate(frame.alternatives) ?? fail('pattern nests too deeply');
}
const groupCache = new Map(),
  classCache = new Map(),
  foldedPerlCache = {};

function unicodeGroup(name, foldCase, negated) {
  const key = (negated ? '^' : '') + (foldCase ? 'i' : '') + ':' + name;
  let ranges = groupCache.get(key);
  if (!ranges) {
    const extensionsOf = stripPrefix(name, 'Script_Extensions=', 'scx=');
    ranges =
      extensionsOf !== null
        ? unicodeSet('scx', extensionsOf)
        : name === 'Any'
          ? [0, MAX_CODE_POINT]
          : (unicodeSet('groups', name) ?? unicodeSet('binary', name));
    if (!ranges) return;
    if (foldCase) ranges = foldRanges(ranges);
    if (negated) ranges = negateRanges(ranges);
    groupCache.set(key, ranges);
  }
  return ranges;
}

function isValidCaptureName(name) {
  if (!name.length) return 0;
  for (let i = 0; i < name.length; i++) {
    const c = name.charCodeAt(i);
    if (c < 128) {
      if (!isWordChar(c)) return 0;
    } else {
      const codePoint = name.codePointAt(i);
      if (codePoint > 0xffff) i++;
      if (
        !CAPTURE_NAME_GROUPS.some((group) => hasCodePoint(unicodeSet('groups', group), codePoint))
      )
        return 0;
    }
  }
  return 1;
}

const foldedPerlClass = (letter) =>
  (foldedPerlCache[letter] ??= (() => {
    const ranges = foldRanges(PERL_CLASSES[letter.toLowerCase()].ranges);
    return charClass(letter > 'Z' ? ranges : negateRanges(ranges), 0);
  })());

// The state of the one parse in progress. parse() cannot be entered again while it runs, and
// module variables are cheaper to reach than fields of a parser object.
// A frame is an open group: {capture, outerFlags, alternatives, items}, where items is the
// concatenation in progress and alternatives holds the ones closed by "|".
let src = '',
  srcLength = 0,
  pos = 0,
  flags = 0,
  captureCount = 0,
  captureNames = null,
  frame = null,
  frameStack = null,
  needsSizeCheck = false,
  countedRepeats = 0,
  unicodeRangeCount = 0;

function nextCodePoint() {
  const c = src.charCodeAt(pos);
  if (c < 0xd800 || c > 0xdfff) {
    pos++;
    return c;
  }
  if (c === 0xdbff && src.startsWith(INVALID_UTF8, pos)) failInvalidUtf8();
  const codePoint = src.codePointAt(pos);
  pos += codePoint > 0xffff ? 2 : 1;
  return codePoint;
}

function pushLiteral(c) {
  if (c < 128) {
    frame.items.push(flags & FOLD_CASE ? ASCII_FOLDED_NODES[c] : ASCII_LITERALS[c]);
    return;
  }
  if (flags & FOLD_CASE) {
    let other = simpleFold(c);
    if (other !== c) {
      const orbit = [c, c];
      for (; other !== c; other = simpleFold(other)) orbit.push(other, other);
      frame.items.push(charClass(normalizeRanges(orbit), 0));
      return;
    }
  }
  frame.items.push(literal(c, flags));
}

/** The code point of an escape sequence in a literal or a class; pos is at the backslash. */
function parseEscape() {
  const start = pos;
  if (++pos >= srcLength) fail('trailing \\');
  let c = nextCodePoint(),
    value;
  const invalid = () => fail('invalid escape sequence', src.slice(start, pos));

  if (c < 128 && !((c - 48) >>> 0 <= 9 || ((c | 32) - 97) >>> 0 <= 25)) return c;
  if (c >= 48 && c <= 55) {
    if (c > 48 && (pos >= srcLength || src.charCodeAt(pos) < 48 || src.charCodeAt(pos) > 55))
      invalid();
    value = c - 48;
    for (let k = 0; k < 2 && pos < srcLength; k++) {
      c = src.charCodeAt(pos);
      if (c < 48 || c > 55) break;
      value = value * 8 + c - 48;
      pos++;
    }
    return value;
  }
  if (c === 120) {
    if (pos >= srcLength) invalid();
    c = nextCodePoint();
    if (c === 123) {
      if (pos >= srcLength) failInvalidUtf8();
      let digits = 0;
      value = 0;
      c = nextCodePoint();
      while (isHexDigit(c)) {
        digits++;
        value = value * 16 + (c <= 57 ? c - 48 : (c | 32) - 87);
        if (value > MAX_CODE_POINT || pos >= srcLength) invalid();
        c = nextCodePoint();
      }
      if (c !== 125 || !digits) invalid();
      return value;
    }
    if (pos >= srcLength) invalid();
    const c2 = nextCodePoint();
    if (!isHexDigit(c) || !isHexDigit(c2)) invalid();
    return (c <= 57 ? c - 48 : (c | 32) - 87) * 16 + (c2 <= 57 ? c2 - 48 : (c2 | 32) - 87);
  }
  const which = 'nrtafv'.indexOf(fromCharCode(c));
  if (which >= 0) return [10, 13, 9, 7, 12, 11][which];
  invalid();
}

/** The ranges of \pN, \p{Name}, \PN, \P{Name} or \p{^Name}; pos is at the backslash. */
function parseUnicodeClass() {
  const start = pos;
  let negated = src.charCodeAt(pos + 1) === 80,
    name;
  pos += 2;
  if (src.charCodeAt(pos) === 123) {
    const close = src.indexOf('}', pos);
    if (close < 0) fail('invalid character class range', checkUtf8(src.slice(start)));
    name = checkUtf8(src.slice(pos + 1, close));
    pos = close + 1;
  } else {
    const nameStart = pos;
    if (src.startsWith(INVALID_UTF8, pos))
      fail('invalid character class range', src.slice(start, pos));
    if (pos < srcLength) nextCodePoint();
    name = src.slice(nameStart, pos);
  }
  if (name.charCodeAt(0) === 94) {
    negated = !negated;
    name = name.slice(1);
  }
  const ranges =
    unicodeGroup(name, (flags & FOLD_CASE) !== 0, negated) ??
    fail('invalid character class range', src.slice(start, pos));
  if ((unicodeRangeCount += ranges.length) > 2000) needsSizeCheck = true;
  return ranges;
}

const CLASS_CACHE_SIZE = 512,
  CLASS_CACHE_MAX_LENGTH = 24;

/**
 * The key of a short class that certainly ends at its first "]" (no "[" and no escaped "]"
 * inside), else null. Such a class means the same wherever it stands; only the i flag matters.
 */
function classCacheKey(close) {
  if (close <= pos + 1 || close - pos > CLASS_CACHE_MAX_LENGTH) return null;
  for (let k = pos + 1; k < close; k++) {
    const c = src.charCodeAt(k);
    if (c === 91 || (c === 92 && src.charCodeAt(k + 1) === 93)) return null;
  }
  return (flags & FOLD_CASE ? 'i' : '') + src.slice(pos, close + 1);
}

function parseClass() {
  const start = pos,
    close = src.indexOf(']', pos + 2 + (src.charCodeAt(pos + 1) === 94 ? 1 : 0)),
    cacheKey = classCacheKey(close);
  if (cacheKey !== null) {
    const cached = classCache.get(cacheKey);
    if (cached) {
      if (cached.ranges && (unicodeRangeCount += cached.ranges.length) > 2000)
        needsSizeCheck = true;
      pos = close + 1;
      return cached;
    }
  }
  pos++;
  let negated = 0,
    isFirst = 1,
    ranges = [],
    done = [],
    seenUnicode = null;
  const add = (set, positive) => {
    (positive ? ranges : done).push(
      ...(positive ? set : negateRanges(flags & FOLD_CASE ? foldRanges(set) : set)),
    );
  };
  const classChar = () =>
    pos >= srcLength
      ? fail('missing ]', src.slice(start))
      : src.charCodeAt(pos) === 92
        ? parseEscape()
        : nextCodePoint();
  if (src.charCodeAt(pos) === 94) {
    pos++;
    negated = 1;
  }
  while (pos < srcLength && (src.charCodeAt(pos) !== 93 || isFirst)) {
    isFirst = 0;
    const c = src.charCodeAt(pos);
    if (srcLength - pos > 2) {
      if (c === 91 && src.charCodeAt(pos + 1) === 58) {
        const close = src.indexOf(':]', pos + 2);
        if (close >= 0) {
          let name = src.slice(pos + 2, close);
          const isNegated = name.charCodeAt(0) === 94;
          if (isNegated) name = name.slice(1);
          if (!Object.hasOwn(POSIX_CLASSES, name))
            fail('invalid character class range', src.slice(pos, close + 2));
          add(POSIX_CLASSES[name], !isNegated);
          pos = close + 2;
          continue;
        }
      }
      if (c === 92 && (src.charCodeAt(pos + 1) | 32) === 112) {
        const set = parseUnicodeClass();
        if (!seenUnicode) seenUnicode = new Set();
        if (!seenUnicode.has(set)) {
          seenUnicode.add(set);
          done.push(...set);
        }
        continue;
      }
    }
    if (c === 92 && pos + 1 < srcLength) {
      const letter = src[pos + 1],
        perl = PERL_CLASSES[letter.toLowerCase()];
      if (perl && Object.hasOwn(PERL_CLASSES, letter)) {
        add(perl.ranges, letter > 'Z');
        pos += 2;
        continue;
      }
    }
    const rangeStart = pos,
      lo = classChar();
    let hi = lo;
    if (srcLength - pos >= 2 && src.charCodeAt(pos) === 45 && src.charCodeAt(pos + 1) !== 93) {
      pos++;
      hi = classChar();
      if (hi < lo) fail('invalid character class range', src.slice(rangeStart, pos));
    }
    ranges.push(lo, hi);
  }
  if (pos >= srcLength) fail('missing ]', src.slice(start));
  pos++;
  if (flags & FOLD_CASE && ranges.length) ranges = foldRanges(ranges);
  const merged = normalizeRanges(done.length ? ranges.concat(done) : ranges),
    node = classNode(negated ? negateRanges(merged) : merged);
  if (cacheKey !== null && classCache.size < CLASS_CACHE_SIZE) classCache.set(cacheKey, node);
  return node;
}

/** (?P<name>, (?<name>, (?flags) and (?flags: ; pos is at the parenthesis. */
function parsePerlGroup() {
  const start = pos,
    left = srcLength - pos,
    c2 = src.charCodeAt(pos + 2),
    c3 = src.charCodeAt(pos + 3);
  if ((left > 3 && (c2 === 61 || c2 === 33)) || (left > 4 && c2 === 60 && (c3 === 61 || c3 === 33)))
    fail('invalid perl operator', src.slice(start, start + (c2 === 60 ? 4 : 3)));
  if ((left > 4 && c2 === 80 && c3 === 60) || (left > 3 && c2 === 60)) {
    const nameStart = pos + (c2 === 80 ? 4 : 3),
      close = src.indexOf('>', nameStart);
    if (close < 0) fail('invalid named capture group', checkUtf8(src.slice(start)));
    const name = checkUtf8(src.slice(nameStart, close));
    if (!isValidCaptureName(name)) fail('invalid named capture group', src.slice(start, close + 1));
    (captureNames ??= []).push([name, ++captureCount]);
    frameStack.push(frame);
    frame = { capture: captureCount, outerFlags: flags, alternatives: null, items: [] };
    pos = close + 1;
    return;
  }
  pos += 2;
  let afterMinus = 0,
    flagAfterMinus = 0,
    newFlags = flags;
  const invalid = () => fail('invalid perl operator', src.slice(start, pos));
  for (;;) {
    if (pos >= srcLength) invalid();
    const c = nextCodePoint();
    if (c === 58) {
      if (afterMinus && !flagAfterMinus) invalid();
      frameStack.push(frame);
      frame = { capture: -1, outerFlags: flags, alternatives: null, items: [] };
      break;
    }
    if (c === 41) {
      if (afterMinus && !flagAfterMinus) invalid();
      break;
    }
    if (c === 45) {
      if (afterMinus) invalid();
      afterMinus = 1;
      flagAfterMinus = 0;
      continue;
    }
    const bit =
      c === 105
        ? FOLD_CASE
        : c === 109
          ? ONE_LINE
          : c === 115
            ? DOT_NL
            : c === 85
              ? NON_GREEDY
              : invalid();
    flagAfterMinus = 1;
    if (Boolean(afterMinus) !== (bit === ONE_LINE)) newFlags &= ~bit;
    else newFlags |= bit;
  }
  flags = newFlags;
}

function parseRepeatCount() {
  let c = src.charCodeAt(pos);
  if (
    c < 48 ||
    c > 57 ||
    (c === 48 && src.charCodeAt(pos + 1) >= 48 && src.charCodeAt(pos + 1) <= 57)
  )
    return -1;
  let value = 0;
  for (; (c = src.charCodeAt(pos)) >= 48 && c <= 57; pos++) {
    if (value >= 1e8) return -1;
    value = value * 10 + c - 48;
  }
  return value;
}

/**
 * * + ? or {n,m} with an optional "?" for the item before it. Returns where the operator starts,
 * for the error about a doubled operator, or -1 for a "{" that is only a literal.
 */
function parseRepetition(op, lastRepeatStart) {
  const start = pos;
  let lo = 0,
    hi = 0;
  pos++;
  if (op === 123) {
    lo = parseRepeatCount();
    let isValid = lo >= 0;
    hi = lo;
    if (isValid && src.charCodeAt(pos) === 44) {
      pos++;
      if (src.charCodeAt(pos) === 125) hi = -1;
      else if ((hi = parseRepeatCount()) < 0) isValid = false;
    }
    if (!isValid || src.charCodeAt(pos) !== 125) {
      pos = start + 1;
      pushLiteral(123);
      return -1;
    }
    pos++;
  }
  let repeatFlags = flags;
  if (src.charCodeAt(pos) === 63) {
    pos++;
    repeatFlags ^= NON_GREEDY;
  }

  if (lastRepeatStart >= 0) fail('bad repetition operator', src.slice(lastRepeatStart, pos));
  const items = frame.items,
    last = items.length - 1;
  if (op === 123 && ((hi !== -1 && hi < lo) || lo > MAX_REPEAT || hi > MAX_REPEAT))
    fail('invalid repetition size', src.slice(start, pos));
  if (last < 0) fail('no argument for repetition operator', src.slice(start, pos));
  if (op !== 123)
    items[last] = starPlusQuest(
      op === 42 ? OP_STAR : op === 43 ? OP_PLUS : OP_QUEST,
      items[last],
      repeatFlags,
    );
  else {
    const sub = items[last];

    if (
      !needsSizeCheck &&
      (lo >= 50 ||
        hi >= 50 ||
        ++countedRepeats >= 4 ||
        (sub.op !== OP_LITERAL && (sub.op !== OP_CLASS || sub.ranges.length > 16)))
    )
      needsSizeCheck = true;
    items[last] = tree(OP_REPEAT, repeatFlags, [sub], lo, hi);
    if ((lo >= 2 || hi >= 2) && !repeatBudget(items[last], MAX_REPEAT))
      fail('invalid repetition size', src.slice(start, pos));
  }
  return start;
}

function parseBackslash() {
  const next = pos + 1 < srcLength ? src.charCodeAt(pos + 1) : -1;
  // \b \B, then \A \z \C, \Q...\E, \p \P, \d \D \s \S \w \W; anything else is one character.
  if (next === 98 || next === 66) {
    frame.items.push(next === 98 ? WORD_BOUNDARY_NODE : NO_WORD_BOUNDARY_NODE);
    pos += 2;
  } else if (next === 65 || next === 122 || next === 67) {
    frame.items.push(next === 65 ? BEGIN_TEXT_NODE : next === 122 ? END_TEXT_NODE : ANY_BYTE_NODE);
    pos += 2;
  } else if (next === 81) {
    pos += 2;
    while (pos < srcLength) {
      if (src.charCodeAt(pos) === 92 && src.charCodeAt(pos + 1) === 69) {
        pos += 2;
        break;
      }
      pushLiteral(nextCodePoint());
    }
  } else if (next === 112 || next === 80) frame.items.push(classNode(parseUnicodeClass()));
  else if (
    next === 100 ||
    next === 68 ||
    next === 115 ||
    next === 83 ||
    next === 119 ||
    next === 87
  ) {
    frame.items.push(
      flags & FOLD_CASE && next !== 100 && next !== 68
        ? foldedPerlClass(src[pos + 1])
        : PERL_CLASSES[src[pos + 1]],
    );
    pos += 2;
  } else pushLiteral(parseEscape());
}

// Limits on nesting: of groups in the pattern, and of the tree for long patterns (shared
// beginnings of alternatives nest as well). Deeper trees would overflow the stack later on.
const MAX_GROUP_DEPTH = 250,
  MAX_TREE_DEPTH = 1200,
  LONG_PATTERN = 2000,
  // A pattern longer than this is always checked against the program size limit.
  SIZE_CHECK_LENGTH = 4000;

/**
 * Parses a pattern in RE2 syntax. Returns {re, groupCount, groupNames, needsSizeCheck}; throws
 * a SyntaxError with the message of the original for a pattern it would reject.
 */
function parse(pattern, initialFlags) {
  const n = pattern.length;
  src = pattern;
  srcLength = n;
  pos = 0;
  flags = initialFlags;
  captureCount = 0;
  captureNames = null;
  frame = { capture: 0, outerFlags: initialFlags, alternatives: null, items: [] };
  frameStack = [];
  needsSizeCheck = n > SIZE_CHECK_LENGTH;
  countedRepeats = 0;
  unicodeRangeCount = 0;
  let lastRepeatStart = -1,
    maxDepth = 0;
  try {
    while (pos < n) {
      let repeatStart = -1,
        c = pattern.charCodeAt(pos);
      switch (c) {
        default:
          if (c < 128) {
            // A whole run of plain characters, without a dispatch for each of them.
            const nodes = flags & FOLD_CASE ? ASCII_FOLDED_NODES : ASCII_LITERALS,
              items = frame.items;
            let at = pos;
            do items.push(nodes[c]);
            while (++at < n && (c = pattern.charCodeAt(at)) < 128 && !IS_OPERATOR[c]);
            pos = at;
          } else pushLiteral(nextCodePoint());
          break;
        case 40: // (
          if (pattern.charCodeAt(pos + 1) === 63) parsePerlGroup();
          else {
            frameStack.push(frame);
            frame = {
              capture: initialFlags & NEVER_CAPTURE ? 0 : ++captureCount,
              outerFlags: flags,
              alternatives: null,
              items: [],
            };
            pos++;
          }
          if (frameStack.length > maxDepth) maxDepth = frameStack.length;
          break;
        case 124: // |
          (frame.alternatives ??= []).push(closeConcat(frame));
          pos++;
          break;
        case 41: {
          // )
          if (!frameStack.length) fail('unexpected )', pattern);
          let group = closeFrame(frame);
          flags = frame.outerFlags;
          if (frame.capture > 0) group = tree(OP_CAPTURE, 0, [group], frame.capture);
          frame = frameStack.pop();
          frame.items.push(group);
          pos++;
          break;
        }
        case 94: // ^
          frame.items.push(flags & ONE_LINE ? BEGIN_TEXT_NODE : BEGIN_LINE_NODE);
          pos++;
          break;
        case 36: // $
          frame.items.push(flags & ONE_LINE ? END_TEXT_NODE : END_LINE_NODE);
          pos++;
          break;
        case 46: // .
          frame.items.push(flags & DOT_NL ? ANY_CHAR : ANY_CHAR_BUT_NL);
          pos++;
          break;
        case 91: // [
          frame.items.push(parseClass());
          break;
        case 42: // *
        case 43: // +
        case 63: // ?
        case 123: // {
          repeatStart = parseRepetition(c, lastRepeatStart);
          break;
        case 92: // backslash
          parseBackslash();
      }
      lastRepeatStart = repeatStart;
    }
    if (frameStack.length) fail('missing )', pattern);
    const re = maxDepth > MAX_GROUP_DEPTH ? null : closeFrame(frame);
    if (!re || (n > LONG_PATTERN && deeperThan(re, MAX_TREE_DEPTH)))
      fail('pattern nests too deeply');
    return { re, groupCount: captureCount, groupNames: captureNames, needsSizeCheck };
  } finally {
    src = '';
    frame = frameStack = captureNames = null;
  }
}

function deeperThan(root, depth) {
  let level = [root];
  for (let i = 0; i <= depth && level.length; i++) {
    const next = [];
    for (const { subs } of level) if (subs) for (const child of subs) next.push(child);
    level = next;
  }
  return level.length > 0;
}

const hasEmptyLoop = (node) =>
  node.subs !== null &&
  ((isRepeat(node.op) && canBeEmpty(node.subs[0])) || node.subs.some(hasEmptyLoop));

const codePointAt = (s, i) => {
  const c = s.charCodeAt(i);
  if (c < 0xd800 || c > 0xdfff) return c;
  const codePoint = s.codePointAt(i);
  return codePoint > 0xffff ? codePoint : 0xfffd;
};

function firstCharHint(re) {
  for (let node = re; ;) {
    if (node.op === OP_CAPTURE || node.op === OP_PLUS || (node.op === OP_REPEAT && node.min >= 1)) {
      node = node.subs[0];
      continue;
    }
    if (node.op === OP_CONCAT && node.subs.length) {
      let prefix = '',
        first = node.subs[0].op === OP_WORD_BOUNDARY && node.subs.length > 1 ? 1 : 0;
      for (let i = first; i < node.subs.length; i++) {
        let item = node.subs[i];
        while (item.op === OP_CAPTURE) item = item.subs[0];
        if (item.op === OP_LITERAL && item.codePoint < 0xd800)
          prefix += fromCharCode(item.codePoint);
        else break;
      }
      if (prefix) return { literal: prefix, ranges: null };
      node = node.subs[first];
      continue;
    }
    if (node.op === OP_LITERAL && node.codePoint < 0xd800)
      return { literal: fromCharCode(node.codePoint), ranges: null };
    if (node.op === OP_CLASS)
      return node.ranges.length <= 32 ? { literal: null, ranges: node.ranges } : null;
    if (node.op === OP_ALTERNATE && node.subs.length <= 8) {
      const ranges = [];
      for (const sub of node.subs) {
        const hint = firstCharHint(sub);
        if (!hint) return null;
        if (hint.literal !== null) {
          const c = hint.literal.charCodeAt(0);
          ranges.push(c, c);
        } else ranges.push(...hint.ranges);
      }
      return { literal: null, ranges: normalizeRanges(ranges) };
    }
    return null;
  }
}

// What quickExec needs to know about a tree. Trees are immutable, so it is worked out once and
// kept on the root: a WeakMap costs more than it saves for a pattern that is used only once.
function quickInfo(re) {
  const anchored = anchoredAtStart(re);
  return (re._quickInfo = {
    unsupported:
      containsOp(re, OP_ANY_BYTE) ||
      (containsOp(re, OP_NO_WORD_BOUNDARY) && canBeEmpty(re)) ||
      hasEmptyLoop(re),
    anchored,
    hint: anchored ? null : firstCharHint(re),
    startsWithWordBoundary: re.op === OP_CONCAT && re.subs[0].op === OP_WORD_BOUNDARY,
  });
}

const QUICK_EXEC_MAX_LENGTH = 128,
  QUICK_EXEC_STEPS = 300,
  QUICK_EXEC_MAX_REPEAT = 256;

/**
 * A small backtracking matcher for short subjects, used before a real matcher is worth building.
 * Returns the capture offsets, null for no match, or undefined when it gives up (unsupported
 * tree, long subject, step budget spent) and the caller has to use the linear-time engine.
 */
function quickExec(re, captureCount, subject, from, sticky) {
  const n = subject.length;
  if (n - from > QUICK_EXEC_MAX_LENGTH) return;
  const info = re._quickInfo ?? quickInfo(re);
  if (info.unsupported) return;
  const anchored = sticky || info.anchored,
    hint = anchored ? null : info.hint,
    startsWithWordBoundary = info.startsWithWordBoundary;
  let budget = QUICK_EXEC_STEPS;
  // The matchers return the end of the match, or -1 for no match here, -2 to give up, and
  // (matchAtom only) -3 for a node that is no single character or assertion.
  const captures = new Array(2 * captureCount + 2).fill(-1);
  const matchAtom = (node, at) => {
    const op = node.op;
    if (op === OP_EMPTY) return at;
    if (op === OP_NO_MATCH) return -1;
    if (op === OP_LITERAL || op === OP_CLASS) {
      if (at >= n) return -1;
      const c = codePointAt(subject, at);
      return (op === OP_LITERAL ? c === node.codePoint : hasCodePoint(node.ranges, c))
        ? at + (c > 0xffff ? 2 : 1)
        : -1;
    }
    if (op === OP_BEGIN_TEXT) return !at ? at : -1;
    if (op === OP_END_TEXT) return at === n ? at : -1;
    if (op === OP_BEGIN_LINE) return !at || subject.charCodeAt(at - 1) === 10 ? at : -1;
    if (op === OP_END_LINE) return at === n || subject.charCodeAt(at) === 10 ? at : -1;
    if (op === OP_WORD_BOUNDARY || op === OP_NO_WORD_BOUNDARY)
      return ((at > 0 && isWordChar(subject.charCodeAt(at - 1))) !==
        (at < n && isWordChar(subject.charCodeAt(at)))) ===
        (op === OP_WORD_BOUNDARY)
        ? at
        : -1;
    return -3;
  };
  const matchNode = (node, at, next) => {
    if (--budget < 0) return -2;
    const atomEnd = matchAtom(node, at);
    if (atomEnd !== -3) return atomEnd < 0 ? -1 : next(atomEnd);
    const op = node.op;
    if (op === OP_CAPTURE) {
      const slot = node.min * 2,
        oldStart = captures[slot],
        oldEnd = captures[slot + 1];
      captures[slot] = at;
      const result = matchNode(node.subs[0], at, (end) => {
        captures[slot + 1] = end;
        const r = next(end);
        if (r >= 0 || r === -2) return r;
        captures[slot + 1] = oldEnd;
        return -1;
      });
      if (result >= 0 || result === -2) return result;
      captures[slot] = oldStart;
      captures[slot + 1] = oldEnd;
      return -1;
    }
    if (op === OP_CONCAT) {
      const items = node.subs,
        count = items.length,
        matchFrom = (i, end) => {
          while (i < count) {
            const atomEnd = matchAtom(items[i], end);
            if (atomEnd === -1) return -1;
            if (atomEnd === -3) return matchNode(items[i], end, (after) => matchFrom(i + 1, after));
            end = atomEnd;
            i++;
          }
          return next(end);
        };
      return matchFrom(0, at);
    }
    if (op === OP_ALTERNATE) {
      for (const alt of node.subs) {
        const r = matchNode(alt, at, next);
        if (r >= 0 || r === -2) return r;
      }
      return -1;
    }
    if (isRepeat(op)) {
      const sub = node.subs[0],
        isLazy = (node.flags & NON_GREEDY) !== 0,
        [minCount, maxCount] = repeatBounds(node),
        limit = maxCount < 0 ? QUICK_EXEC_MAX_REPEAT : maxCount;
      if (isLazy) {
        const lazy = (count, end) => {
          if (count >= minCount) {
            const r = next(end);
            if (r >= 0 || r === -2) return r;
          }
          return count >= limit
            ? -1
            : matchNode(sub, end, (after) => (after === end ? -2 : lazy(count + 1, after)));
        };
        return lazy(0, at);
      }
      if (sub.op === OP_LITERAL || sub.op === OP_CLASS) {
        const ranges = sub.op === OP_CLASS ? sub.ranges : null,
          c0 = sub.codePoint,
          ends = [at];
        let end = at;
        for (let count = 0; count < limit && end < n; count++) {
          const c = codePointAt(subject, end);
          if (ranges ? !hasCodePoint(ranges, c) : c !== c0) break;
          end += c > 0xffff ? 2 : 1;
          ends.push(end);
        }
        for (let j = ends.length - 1; j >= minCount; j--) {
          const r = next(ends[j]);
          if (r >= 0 || r === -2) return r;
        }
        return -1;
      }
      const greedy = (count, end) => {
        if (count < limit) {
          const r = matchNode(sub, end, (after) => (after === end ? -2 : greedy(count + 1, after)));
          if (r >= 0 || r === -2) return r;
        }
        return count >= minCount ? next(end) : -1;
      };
      return greedy(0, at);
    }
    return -2;
  };
  for (let start = from; start <= n; start++) {
    if (hint) {
      if (hint.literal !== null) {
        start = subject.indexOf(hint.literal, start);
        if (start < 0) return null;
      } else {
        while (
          start < n &&
          ((startsWithWordBoundary &&
            (start > 0 && isWordChar(subject.charCodeAt(start - 1))) ===
              isWordChar(subject.charCodeAt(start))) ||
            !hasCodePoint(hint.ranges, codePointAt(subject, start)))
        )
          start++;
        if (start === n) return null;
      }
    }

    if (
      start > from &&
      start < n &&
      (subject.charCodeAt(start) & 0xfc00) === 0xdc00 &&
      (subject.charCodeAt(start - 1) & 0xfc00) === 0xd800
    )
      continue;
    const end = matchNode(re, start, (e) => e);
    if (end === -2) return;
    if (end >= 0) {
      captures[0] = start;
      captures[1] = end;
      return captures;
    }
    if (anchored) break;
  }
  return null;
}

// ---- size limits -------------------------------------------------------------------------------
// The original refuses a pattern whose compiled program does not fit its memory budget ("pattern
// too large"). To refuse exactly the same patterns, the size of the program it would build is
// worked out here: instruction counts for the single pattern, and for a set also the layout of
// its flattened program.

// The original's default budget is 8 MiB, of which two thirds go to the forward program.
const instLimit = (maxMem) => Math.floor((maxMem - 432) / 8),
  DEFAULT_INST_LIMIT = instLimit(((8 << 20) * 2) / 3),
  classSizeBySource = new Map(),
  classSizeByRanges = new WeakMap();

function classProgSize(ranges) {
  let size = classSizeByRanges.get(ranges);
  if (size) return size;
  const key = ranges.join();
  size = classSizeBySource.get(key) ?? measureClassProg(ranges);
  if (classSizeBySource.size < 256) classSizeBySource.set(key, size);
  classSizeByRanges.set(ranges, size);
  return size;
}

function measureClassProg(ranges) {
  const prog = buildClassProg(ranges),
    { leaves, nops, lists } = flattenClassProg(prog);
  return { insts: prog.count, leaves, nops, lists };
}

/** The instructions the original compiles for a class, with its sharing of common suffixes. */
function buildClassProg(ranges) {
  const isAlt = [0],
    lo = [0],
    hi = [0],
    out = [0],
    out1 = [0],
    cachedByKey = new Map(),
    cached = new Set();
  let count = 0,
    root = 0;
  const byteRange = (l, h, next) => (
    count++,
    isAlt.push(0),
    lo.push(l),
    hi.push(h),
    out.push(next),
    out1.push(0),
    isAlt.length - 1
  );
  const cachedByteRange = (l, h, next) => {
    const key = next * 65536 + l * 256 + h;
    let id = cachedByKey.get(key);
    if (id === undefined) {
      id = byteRange(l, h, next);
      cachedByKey.set(key, id);
      cached.add(id);
    }
    return id;
  };
  const sameRange = (i, j) => !isAlt[i] && lo[i] === lo[j] && hi[i] === hi[j];

  const merge = (alt, id) => {
    let shared = 0,
      inOut1 = 0;
    if (!isAlt[alt]) {
      if (sameRange(alt, id)) shared = alt;
    } else if (sameRange(out1[alt], id)) {
      shared = out1[alt];
      inOut1 = 1;
    }
    if (!shared) {
      count++;
      isAlt.push(1);
      lo.push(0);
      hi.push(0);
      out.push(alt);
      out1.push(id);
      return isAlt.length - 1;
    }
    if (cached.has(shared)) {
      shared = byteRange(lo[shared], hi[shared], out[shared]);
      if (inOut1) out1[alt] = shared;
      else alt = shared;
    }
    if (!cached.has(id)) count--;
    out[shared] = merge(out[shared], out[id]);
    return alt;
  };
  const addSequence = (id) => {
    root = root ? merge(root, id) : id;
  };

  let asciiFoldClosed = 1;
  for (let c = 65; c <= 90; c++)
    if (hasCodePoint(ranges, c) !== hasCodePoint(ranges, c + 32)) {
      asciiFoldClosed = 0;
      break;
    }
  for (let i = 0; i < ranges.length; i += 2)
    if (!(asciiFoldClosed && ranges[i] >= 65 && ranges[i + 1] <= 90))
      splitUtf8Range(ranges[i], ranges[i + 1], (length, l, h) => {
        if (length < 0) {
          const continuation = byteRange(0x80, 0xbf, 0);
          addSequence(byteRange(0xc2, 0xdf, continuation));
          const continuation2 = byteRange(0x80, 0xbf, continuation);
          addSequence(byteRange(0xe0, 0xef, continuation2));
          addSequence(byteRange(0xf0, 0xf4, byteRange(0x80, 0xbf, continuation2)));
        } else if (length === 1) addSequence(byteRange(l, h, 0));
        else {
          let id = 0;
          for (let k = length - 1; k >= 0; k--) {
            const x = utf8Byte(l, k, length),
              y = utf8Byte(h, k, length);
            id =
              k === length - 1 || (x < y && k !== 0)
                ? cachedByteRange(x, y, id)
                : byteRange(x, y, id);
          }
          addSequence(id);
        }
      });
  return { isAlt, out, out1, root, count };
}

/** How the instructions of a class come out when the program is flattened into lists. */
function flattenClassProg({ isAlt, out, out1, root }) {
  const listStarts = new Set([0, root]),
    parents = new Map(),
    seen = new Set([0]),
    todo = [root];
  while (todo.length) {
    const id = todo.pop();
    if (seen.has(id)) continue;
    seen.add(id);
    if (!isAlt[id]) {
      listStarts.add(out[id]);
      todo.push(out[id]);
      continue;
    }
    for (const to of [out[id], out1[id]]) {
      const p = parents.get(to);
      if (p) p.push(id);
      else parents.set(to, [id]);
      todo.push(to);
    }
  }

  const listOf = (first) => {
    const found = new Set(),
      stack = [first];
    while (stack.length) {
      const id = stack.pop();
      if (found.has(id)) continue;
      found.add(id);
      if ((id === first || !listStarts.has(id)) && isAlt[id]) stack.push(out[id], out1[id]);
    }
    return found;
  };
  for (const first of [...listStarts].sort((x, y) => y - x)) {
    const list = listOf(first);
    for (const id of list)
      if (!listStarts.has(id) && parents.get(id)?.some((p) => !list.has(p))) listStarts.add(id);
  }
  let leaves = 0,
    nops = 0;
  for (const first of listStarts)
    if (first)
      for (const id of listOf(first)) {
        if (id !== first && listStarts.has(id)) nops++;
        else if (!isAlt[id]) leaves++;
      }
  return { leaves, nops, lists: listStarts.size - 1 };
}

/** The number of instructions of the program for a tree. */
function progSize(node) {
  const op = node.op;
  if (op === OP_NO_MATCH) return 0;
  if (op === OP_LITERAL)
    return node.codePoint < 0x80
      ? 1
      : node.codePoint < 0x800
        ? 2
        : node.codePoint < 0x10000
          ? 3
          : 4;
  if (op === OP_CLASS) return classProgSize(node.ranges).insts;
  if (op === OP_CONCAT || op === OP_ALTERNATE) {
    let size = op === OP_ALTERNATE ? node.subs.length - 1 : 0;
    for (const sub of node.subs) size += progSize(sub);
    return size;
  }
  if (op === OP_STAR) return progSize(node.subs[0]) + (canBeEmpty(node.subs[0]) ? 2 : 1);
  if (op === OP_PLUS || op === OP_QUEST) return progSize(node.subs[0]) + 1;
  if (op === OP_CAPTURE) return progSize(node.subs[0]) + 2;
  if (op === OP_REPEAT) {
    const size = progSize(node.subs[0]);
    return node.max < 0 ? size * Math.max(node.min, 1) + 1 : size * node.max + node.max - node.min;
  }
  return 1;
}

// A cheap upper bound on progSize; only trees above it are measured exactly.
const progSizeBound = (node) => {
  let size =
    node.op === OP_CLASS
      ? node.ranges[node.ranges.length - 1] < 0x80
        ? node.ranges.length
        : node.ranges.length <= 6 && node.ranges[node.ranges.length - 1] <= KELVIN_SIGN
          ? 6
          : 16 * node.ranges.length
      : 4;
  if (node.subs) for (const sub of node.subs) size += progSizeBound(sub);
  return node.op === OP_REPEAT ? size * Math.max(node.min, node.max, 1) + 2 : size;
};

const tooLarge = (node) =>
  progSizeBound(node) > DEFAULT_INST_LIMIT && progSize(coalesce(node)) + 4 > DEFAULT_INST_LIMIT;
const isStar = (node) =>
    node.op === OP_STAR || (node.op === OP_REPEAT && !node.min && node.max < 0),
  cannotMatch = (node) =>
    node.op === OP_NO_MATCH ||
    (node.op === OP_CLASS && !node.ranges.length) ||
    (node.op === OP_CONCAT && node.subs.some(cannotMatch)) ||
    (node.op === OP_ALTERNATE && node.subs.every(cannotMatch)) ||
    ((node.op === OP_PLUS || node.op === OP_CAPTURE) && cannotMatch(node.subs[0])) ||
    (node.op === OP_REPEAT && node.min > 0 && cannotMatch(node.subs[0]));

function flatSize(node) {
  if (cannotMatch(node)) return { insts: 0, nops: 0, lists: 0 };
  if (node.op === OP_EMPTY || (node.op === OP_REPEAT && !node.max))
    return { insts: 1, nops: 0, lists: 0 };
  if (node.op === OP_CLASS) {
    const { leaves, nops, lists } = classProgSize(node.ranges);
    return { insts: leaves + nops, nops, lists };
  }
  if (!node.subs) {
    const size = progSize(node);
    return { insts: size, nops: 0, lists: size };
  }
  const total = { insts: isStarPlusQuest(node.op) ? 1 : 0, nops: 0, lists: 0 };
  for (const sub of node.subs) {
    const size = flatSize(sub);
    total.insts += size.insts;
    total.nops += size.nops;
    total.lists += size.lists;
  }
  if (node.op === OP_ALTERNATE) {
    total.lists -= node.subs.length - 1;
    const stars = node.subs.filter(isStar).length;
    total.insts += stars;
    total.nops += stars;
    total.lists += stars;
  }
  if (node.op !== OP_REPEAT) return total;
  const times = Math.max(node.min, node.max, 1);
  return { insts: total.insts * times, nops: total.nops * times, lists: total.lists * times };
}

/** Whether a set of these patterns exceeds maxMem, as the original would find when it compiles. */
function setTooLarge(sources, trees, anchor, maxMem, Alphabet) {
  const memory = (insts, nops, lists, byteClasses) =>
    596 + (insts > 512 ? 24 : 26) * insts + 4 * nops + 20 * (28 + 8 * byteClasses + 4 * lists);
  let bound = 8;
  for (const t of trees) bound += progSizeBound(t) + 2;
  if (memory(bound, bound, bound, 256) <= maxMem) return 0;

  const order = sources.map((_, i) => i).sort((a, b) => (sources[a] < sources[b] ? -1 : 1));
  const alts = order.map((i) => {
    const node = trees[i],
      ending = [EMPTY_NODE];
    if (anchor === 'both') ending.unshift(END_TEXT_NODE);
    return tree(OP_CONCAT, 0, (node.op === OP_CONCAT ? node.subs : [node]).concat(ending));
  });
  const all = !alts.length
    ? leaf(OP_NO_MATCH, 0)
    : coalesce(alternate(alts) ?? tree(OP_ALTERNATE, 0, alts));
  if (progSize(all) + 4 > instLimit(maxMem)) return 1;
  const unanchored = anchor === 'unanchored' ? 1 : 0,
    { insts, nops, lists } = flatSize(all),
    matchEntries = Math.max(alts.length - 1, 0),
    needed = (byteClasses) =>
      memory(insts + (unanchored ? 2 : 1), nops, lists + matchEntries + 1, byteClasses);
  if (needed(1) > maxMem) return 1;
  if (needed(256) <= maxMem) return 0;
  const alphabet = new Alphabet(),
    addRanges = (node) => {
      if (node.op === OP_LITERAL) alphabet.add([node.codePoint, node.codePoint]);
      else if (node.op === OP_CLASS) alphabet.add(node.ranges);
      if (node.subs) node.subs.forEach(addRanges);
    };
  addRanges(toBytePattern(all));
  alphabet.build();
  return needed(alphabet.classCount) > maxMem;
}

module.exports = {
  MAX_CODE_POINT,
  WORD_RANGES,
  isWordChar,
  normalizeRanges,
  negateRanges,
  intersectRanges,
  hasCodePoint,
  rangesIntersect,

  translateJsPattern,
  expandInternalSource,
  escapeSource,
  printablePattern,
  prepareStringPattern,
  decodePattern,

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
  FOLD_CASE,
  DOT_NL,
  ONE_LINE,
  NON_GREEDY,
  NEVER_CAPTURE,
  RegexpNode,
  leaf,
  tree,
  repeatBounds,
  canBeEmpty,
  containsOp,
  anchoredAtStart,
  anchoredAtEnd,
  startsWithBeginLine,
  alternate,
  coalesce,
  simplify,
  parse,
  quickExec,
  progSize,
  progSizeBound,
  tooLarge,
  setTooLarge,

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

  unicodeSet,
  simpleFold,
};
