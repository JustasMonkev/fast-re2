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

// Character codes of the syntax.
const SLASH = 47,
  BACKSLASH = 92,
  OPEN_PAREN = 40,
  OPEN_BRACKET = 91,
  CLOSE_BRACKET = 93,
  OPEN_BRACE = 123,
  CLOSE_BRACE = 125,
  QUESTION_MARK = 63,
  LESS_THAN = 60,
  CARET = 94,
  COLON = 58,
  COMMA = 44,
  HYPHEN = 45;

// Tests of character codes. All are false for NaN, which charCodeAt() returns past the end.
const isDigit = (c) => (c ^ 48) <= 9,
  isAsciiLetter = (c) => ((c | 32) - 97) >>> 0 <= 25,
  isOctalDigit = (c) => (c ^ 48) <= 7,
  isHexDigit = (c) => isDigit(c) || ((c | 32) - 97) >>> 0 <= 5,
  hexDigitValue = (c) => (c <= 57 ? c - 48 : (c | 32) - 87),
  isWordChar = (c) => isAsciiLetter(c) || isDigit(c) || c === 95;
const fromCharCode = String.fromCharCode,
  fromCodePoint = String.fromCodePoint;

// Decode only the RE2 tables a pattern needs. Building them from V8 on first
// use makes compilation depend on the host's Unicode version and scans all code points.
let shortCategoryNames, foldTable, packedRanges;
const tableNames = new Map();
const decodedRanges = new Map();
const TABLE_DIGITS = new Uint8Array(128),
  DIGIT_CHARS = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_';
for (let i = 0; i < 64; i++) TABLE_DIGITS[DIGIT_CHARS.charCodeAt(i)] = i;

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

/** tables.js, loaded on first need, and again if a script timeout left it half-built. */
function loadTables() {
  const loaded = require('./tables.js');
  if (Object.hasOwn(loaded, 'data')) return loaded;
  delete require.cache[require.resolve('./tables.js')];
  return require('./tables.js');
}

/** The ranges of a named set of tables.js (kind: groups, binary or scx), undefined if unknown. */
function unicodeSet(kind, name) {
  let names = tableNames.get(kind);
  if (!names) {
    const tables = loadTables();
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

// Triples [lo, hi, delta]: after c in lo..hi comes c + delta in its fold orbit. EVEN_ODD and
// ODD_EVEN stand for pairs of neighbours that fold to each other, by which of the two is first.
const EVEN_ODD = 1,
  ODD_EVEN = -1;

function caseFoldTable() {
  if (foldTable) return foldTable;
  const values = unpack(loadTables().fold);
  for (let i = 0, prev = 0; i < values.length; i += 3) {
    values[i] += prev;
    prev = values[i + 1] += values[i];
    const encoded = values[i + 2];
    values[i + 2] = (encoded >>> 1) ^ -(encoded & 1);
  }
  return (foldTable = values);
}

/** Where the first triple starts that does not end before c. */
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
  if (c < 128) {
    if (c === 107) return KELVIN_SIGN;
    if (c === 115) return LONG_S;
    return isAsciiLetter(c) ? c ^ 32 : c;
  }
  const table = caseFoldTable(),
    i = foldTableIndex(c);
  if (i >= table.length || c < table[i]) return c;
  const delta = table[i + 2];
  if (delta === EVEN_ODD) return c ^ 1;
  if (delta === ODD_EVEN) return ((c + 1) ^ 1) - 1;
  return c + delta;
}

/** Adds a range to a normalized list whose ranges all start at or before it. */
function appendRange(list, lo, hi) {
  const last = list.length - 1;
  if (last < 0 || lo > list[last] + 1) list.push(lo, hi);
  else if (hi > list[last]) list[last] = hi;
}

function isNormalized(ranges) {
  for (let i = 2; i < ranges.length; i += 2) if (ranges[i] <= ranges[i - 1] + 1) return false;
  return true;
}

// Lists are mostly short and nearly sorted, where an insertion sort beats any other. The limit
// is a list length, so 32 ranges.
const INSERTION_SORT_MAX = 64;

/** The list normalized; the list itself when it is normalized already. */
function normalizeRanges(ranges) {
  if (isNormalized(ranges)) return ranges;
  const n = ranges.length;
  if (n === 4) {
    const [lo1, hi1, lo2, hi2] = ranges;
    return lo1 > hi2 + 1 ? [lo2, hi2, lo1, hi1] : [Math.min(lo1, lo2), Math.max(hi1, hi2)];
  }
  const sorted = n <= INSERTION_SORT_MAX ? insertionSortedPairs(ranges) : nativeSortedPairs(ranges),
    out = [];
  for (let i = 0; i < n; i += 2) appendRange(out, sorted[i], sorted[i + 1]);
  return out;
}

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

// The functions from here on take normalized lists and return normalized ones.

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

function sameRanges(a, b) {
  if (a === b) return true;
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

function unionRanges(a, b) {
  if (!a.length) return b;
  if (!b.length) return a;
  const out = [];
  let i = 0,
    j = 0;
  while (i < a.length && j < b.length)
    if (a[i] <= b[j]) {
      appendRange(out, a[i], a[i + 1]);
      i += 2;
    } else {
      appendRange(out, b[j], b[j + 1]);
      j += 2;
    }
  for (; i < a.length; i += 2) appendRange(out, a[i], a[i + 1]);
  for (; j < b.length; j += 2) appendRange(out, b[j], b[j + 1]);
  return out;
}

/** The union of any number of lists, joined in pairs like the runs of a merge sort. */
function unionOfAll(lists) {
  while (lists.length > 1) {
    const joined = [];
    for (let i = 0; i < lists.length; i += 2)
      joined.push(i + 1 < lists.length ? unionRanges(lists[i], lists[i + 1]) : lists[i]);
    lists = joined;
  }
  return lists[0];
}

function rangesIntersect(a, b) {
  for (let i = 0, j = 0; i < a.length && j < b.length;)
    if (a[i + 1] < b[j]) i += 2;
    else if (b[j + 1] < a[i]) j += 2;
    else return true;
  return false;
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

/** The members of a that are not in b. */
function subtractRanges(a, b) {
  const out = [];
  for (let i = 0, j = 0; i < a.length; i += 2) {
    let lo = a[i];
    const hi = a[i + 1];
    while (j < b.length && b[j + 1] < lo) j += 2;
    for (let k = j; k < b.length && b[k] <= hi; k += 2) {
      if (lo < b[k]) out.push(lo, b[k] - 1);
      lo = b[k + 1] + 1;
    }
    if (lo <= hi) out.push(lo, hi);
  }
  return out;
}

/** The set with everything added that differs from a member only by case. */
function foldRanges(ranges) {
  ranges = normalizeRanges(ranges);
  const isAscii = !ranges.length || ranges[ranges.length - 1] < 128;
  if (isAscii) return foldAsciiRanges(ranges);
  // What a round adds can fold further (k gives the Kelvin sign, which gives K), so whatever is
  // new is folded again. An orbit has at most four members, so there are few rounds.
  let added = subtractRanges(normalizeRanges(foldOnce(ranges)), ranges);
  while (added.length) {
    ranges = unionRanges(ranges, added);
    added = subtractRanges(normalizeRanges(foldOnce(added)), ranges);
  }
  return ranges;
}

/** foldRanges for ASCII, which needs no table: only k and s have partners outside of it. */
function foldAsciiRanges(ranges) {
  const partners = [];
  for (let i = 0; i < ranges.length; i += 2)
    for (let letterA = 65; letterA <= 97; letterA += 32) {
      const lo = Math.max(ranges[i], letterA),
        hi = Math.min(ranges[i + 1], letterA + 25);
      if (lo > hi) continue;
      partners.push(lo ^ 32, hi ^ 32);
      if (lo <= letterA + 10 && letterA + 10 <= hi) partners.push(KELVIN_SIGN, KELVIN_SIGN);
      if (lo <= letterA + 18 && letterA + 18 <= hi) partners.push(LONG_S, LONG_S);
    }
  return partners.length ? normalizeRanges(ranges.concat(partners)) : ranges;
}

/** What follows the members of a normalized list in their fold orbits; not normalized. */
function foldOnce(ranges) {
  const table = caseFoldTable(),
    folded = [];
  // Both lists are sorted. The next triple is mostly the right one for the next range as well,
  // and only a gap in the ranges needs a search.
  for (let i = 0, k = 0; i < ranges.length; i += 2) {
    if (k < table.length && table[k + 1] < ranges[i]) k = foldTableIndex(ranges[i]);
    for (; k < table.length && table[k] <= ranges[i + 1]; k += 3) {
      const lo = Math.max(ranges[i], table[k]),
        hi = Math.min(ranges[i + 1], table[k + 1]),
        delta = table[k + 2];
      if (delta === EVEN_ODD) folded.push(lo & ~1, hi | 1);
      else if (delta === ODD_EVEN) folded.push(((lo + 1) & ~1) - 1, ((hi + 1) | 1) - 1);
      else folded.push(lo + delta, hi + delta);
    }
    // The last triple can go on behind this range.
    if (k > 0 && table[k - 2] > ranges[i + 1]) k -= 3;
  }
  return folded;
}

// ---- pattern syntax ----------------------------------------------------------------------------

/** What RE2 calls a general category that JavaScript also knows by a long name. */
const shortCategoryName = (name) =>
  (shortCategoryNames ??= {
    __proto__: null,
    Letter: 'L',
    Cased_Letter: 'LC',
    Uppercase_Letter: 'Lu',
    Lowercase_Letter: 'Ll',
    Titlecase_Letter: 'Lt',
    Modifier_Letter: 'Lm',
    Other_Letter: 'Lo',
    Mark: 'M',
    Nonspacing_Mark: 'Mn',
    Spacing_Mark: 'Mc',
    Enclosing_Mark: 'Me',
    Number: 'N',
    Decimal_Number: 'Nd',
    Letter_Number: 'Nl',
    Other_Number: 'No',
    Punctuation: 'P',
    Connector_Punctuation: 'Pc',
    Dash_Punctuation: 'Pd',
    Open_Punctuation: 'Ps',
    Close_Punctuation: 'Pe',
    Initial_Punctuation: 'Pi',
    Final_Punctuation: 'Pf',
    Other_Punctuation: 'Po',
    Symbol: 'S',
    Math_Symbol: 'Sm',
    Currency_Symbol: 'Sc',
    Modifier_Symbol: 'Sk',
    Other_Symbol: 'So',
    Separator: 'Z',
    Space_Separator: 'Zs',
    Line_Separator: 'Zl',
    Paragraph_Separator: 'Zp',
    Other: 'C',
    Control: 'Cc',
    Format: 'Cf',
    Surrogate: 'Cs',
    Private_Use: 'Co',
    Unassigned: 'Cn',
  })[name];

/** The rest of a string behind a prefix; null without the prefix or when nothing follows it. */
const stripPrefix = (s, prefix) =>
  s.length > prefix.length && s.startsWith(prefix) ? s.slice(prefix.length) : null;

const scriptExtensionsName = (name) =>
  stripPrefix(name, 'Script_Extensions=') ?? stripPrefix(name, 'scx=');

/** The ranges of a property that RE2 itself does not know, undefined for any other name. */
function extraPropertySet(name) {
  const scripts = scriptExtensionsName(name);
  return scripts !== null ? unicodeSet('scx', scripts) : unicodeSet('binary', name);
}

const hexEscape = (c) => `\\x{${c.toString(16).toUpperCase()}}`;

/** A set written out as an RE2 class, or as the inside of one (null if that would be empty). */
function rangesSyntax(ranges, negated, inClass) {
  const list = inClass && negated ? negateRanges(ranges) : ranges;
  let items = '';
  for (let i = 0; i < list.length; i += 2)
    items +=
      list[i] === list[i + 1]
        ? hexEscape(list[i])
        : `${hexEscape(list[i])}-${hexEscape(list[i + 1])}`;
  return inClass ? items || null : (negated ? '[^' : '[') + items + ']';
}

const syntaxCache = new Map();

/**
 * A \p{...} written out as ranges, null when it stays as it is. Within a class, classSets has the
 * sets it holds already: a set that is repeated adds nothing.
 */
function expandProperty(name, negated, classSets) {
  if (name.startsWith('^')) {
    negated = !negated;
    name = name.slice(1);
  }
  const ranges = extraPropertySet(name);
  if (!ranges) return null;
  const known = classSets && (negated ? classSets.negative : classSets.positive);
  if (known?.has(ranges)) return '';
  const key = (classSets ? 'c' : 'o') + (negated ? '^' : '') + ':' + name;
  let syntax = syntaxCache.get(key);
  if (syntax === undefined) {
    syntax = rangesSyntax(ranges, negated, classSets !== null);
    syntaxCache.set(key, syntax);
  }
  if (syntax !== null) known?.add(ranges);
  return syntax;
}

const MAX_EXPANDED_INTERNAL = 65536;

/**
 * The internalSource of a pattern: like node-re2, it shows binary properties and
 * Script_Extensions as ranges, unless that takes too much room. parse() found the properties.
 */
function expandInternalSource(pattern, properties) {
  if (!properties.length) return pattern;
  const n = pattern.length,
    maxLength = Math.max(MAX_EXPANDED_INTERNAL, n * 4);
  let out = '',
    copiedTo = 0,
    lastClass = -1,
    classSets = null; // null outside of a class
  for (const { from, to, classStart } of properties) {
    if (classStart !== lastClass) {
      classSets = classStart < 0 ? null : { positive: new Set(), negative: new Set() };
      lastClass = classStart;
    }
    // Between \p{ or \P{ and }.
    const name = pattern.slice(from + 3, to - 1),
      expanded = expandProperty(name, pattern[from + 1] === 'P', classSets);
    if (expanded === null) continue;
    out += pattern.slice(copiedTo, from) + expanded;
    copiedTo = to;
    if (out.length > maxLength) return pattern;
  }
  if (!copiedTo || out.length + (n - copiedTo) > maxLength) return pattern;
  return out + pattern.slice(copiedTo);
}

/**
 * \p{...} in RE2 syntax: general categories and scripts get the names RE2 knows them by.
 * Binary properties and Script_Extensions keep theirs, which the parser here looks up itself.
 */
function translateProperty(name, negated) {
  const escape = negated ? '\\P' : '\\p',
    scripts = scriptExtensionsName(name);
  if (scripts !== null && unicodeSet('scx', scripts)) return `${escape}{scx=${scripts}}`;
  name = stripPrefix(name, 'General_Category=') ?? stripPrefix(name, 'gc=') ?? name;
  if (unicodeSet('binary', name)) return `${escape}{${name}}`;
  name =
    shortCategoryName(name) ?? stripPrefix(name, 'Script=') ?? stripPrefix(name, 'sc=') ?? name;
  return escape + (name.length === 1 && name < '\x80' ? name : `{${name}}`);
}

/** Whether "(?<" starts here, but no lookbehind. */
const isNamedGroup = (pattern, i) =>
  pattern.charCodeAt(i) === OPEN_PAREN &&
  pattern.charCodeAt(i + 1) === QUESTION_MARK &&
  pattern.charCodeAt(i + 2) === LESS_THAN &&
  pattern[i + 3] !== '=' &&
  pattern[i + 3] !== '!';

/**
 * A pattern in JavaScript syntax as RE2 syntax: \cX, \uXXXX, \u{...} and \p{...} are
 * rewritten, "/" is escaped, (?<name> becomes (?P<name>, and the m flag becomes (?m).
 */
function translateJsPattern(pattern, multiline = false) {
  const n = pattern.length;
  if (!n) return '(?:)';
  const prefix = multiline ? '(?m)' : '';
  let out = prefix,
    copiedTo = 0,
    mayHaveProperty = true;
  for (let i = 0; i < n;) {
    const c = pattern.charCodeAt(i);
    let replacement = null,
      end = i + 1;
    if (c === BACKSLASH && i + 1 < n) {
      const escaped = pattern[i + 1],
        after = pattern[i + 2];
      end = i + 2;
      if (escaped === 'c' && after >= 'A' && after <= 'Z') {
        const code = pattern.charCodeAt(i + 2) - 64;
        replacement = '\\x' + code.toString(16).toUpperCase().padStart(2, '0');
        end = i + 3;
      } else if (escaped === 'u' && after === '{') replacement = '\\x';
      else if (escaped === 'u' && isHexDigit(pattern.charCodeAt(i + 2))) {
        end = i + 3;
        while (end < i + 6 && isHexDigit(pattern.charCodeAt(end))) end++;
        replacement = `\\x{${pattern.slice(i + 2, end)}}`;
      } else if ((escaped === 'p' || escaped === 'P') && after === '{' && mayHaveProperty) {
        const close = pattern.indexOf('}', i + 3);
        if (close < 0) mayHaveProperty = false;
        else {
          replacement = translateProperty(pattern.slice(i + 3, close), escaped === 'P');
          end = close + 1;
        }
      }
    } else if (c === SLASH) replacement = '\\/';
    else if (isNamedGroup(pattern, i)) {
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
function escapeSource(pattern) {
  return pattern.length ? escapeSlashes(printablePattern(pattern)) : '(?:)';
}

function escapeSlashes(pattern) {
  let out = '',
    copiedTo = 0;
  for (let i = pattern.indexOf('/'); i >= 0; i = pattern.indexOf('/', i + 1)) {
    let backslashes = i;
    while (backslashes > 0 && pattern.charCodeAt(backslashes - 1) === BACKSLASH) backslashes--;
    const isEscaped = (i - backslashes) & 1;
    if (isEscaped) continue;
    out += pattern.slice(copiedTo, i) + '\\';
    copiedTo = i;
  }
  return out + pattern.slice(copiedTo);
}

/** source and RE2 syntax for a string pattern; most patterns need no translation at all. */
function prepareStringPattern(pattern, multiline) {
  const n = pattern.length;
  if (!n) return { source: '(?:)', internal: '(?:)' };
  let needsTranslation = false,
    hasSlash = false,
    hasSurrogate = false;
  for (let i = 0; i < n; i++) {
    const c = pattern.charCodeAt(i);
    if (c === SLASH) hasSlash = true;
    else if (c === BACKSLASH) {
      const escaped = pattern[++i];
      if (escaped === 'c' || escaped === 'u' || escaped === 'p' || escaped === 'P')
        needsTranslation = true;
    } else if (isNamedGroup(pattern, i)) needsTranslation = true;
    else if (c >= 0xd800 && c <= 0xdfff) hasSurrogate = true;
  }
  if (hasSurrogate) pattern = pattern.toWellFormed();
  const source = hasSlash ? escapeSlashes(pattern) : pattern;
  if (needsTranslation) return { source, internal: translateJsPattern(pattern, multiline) };
  // Escaping "/" is all that translateJsPattern() would do.
  return { source, internal: multiline ? '(?m)' + source : source };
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
  OP_MATCH = 18;

// The flags of parse(). Nodes keep those they were parsed with.
const FOLD_CASE = 1,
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

/** The node for a normalized list: a class, a literal for one character, or OP_NO_MATCH. */
function classNode(ranges) {
  if (!ranges.length) return leaf(OP_NO_MATCH, 0);
  const isOneCodePoint = ranges.length === 2 && ranges[0] === ranges[1];
  return isOneCodePoint ? literal(ranges[0], 0) : charClass(ranges, 0);
}

const isStarPlusQuest = (op) => op === OP_STAR || op === OP_PLUS || op === OP_QUEST,
  isRepeat = (op) => isStarPlusQuest(op) || op === OP_REPEAT,
  isEmptyWidth = (op) => op >= OP_BEGIN_LINE && op <= OP_NO_WORD_BOUNDARY,
  isOneChar = (op) => op === OP_LITERAL || op === OP_CLASS || op === OP_ANY_BYTE;

/** x*, x+ or x?. Operators on top of each other become one: (?:x+)+ is x+, (?:x+)? is x*. */
function starPlusQuest(op, sub, flags) {
  if (!isStarPlusQuest(sub.op) || sub.flags !== flags) return tree(op, flags, [sub]);
  return sub.op === op || sub.op === OP_STAR ? sub : tree(OP_STAR, flags, sub.subs);
}

/** [min, max] of any kind of repetition; max is -1 for no limit. */
function repeatBounds(node) {
  if (node.op === OP_STAR) return [0, -1];
  if (node.op === OP_PLUS) return [1, -1];
  if (node.op === OP_QUEST) return [0, 1];
  return [node.min, node.max];
}

/** Whether a tree can match the empty string somewhere (assertions count as if they held). */
function canBeEmpty(node) {
  switch (node.op) {
    case OP_NO_MATCH:
    case OP_LITERAL:
    case OP_CLASS:
    case OP_ANY_BYTE:
      return false;
    case OP_CONCAT:
      return node.subs.every(canBeEmpty);
    case OP_ALTERNATE:
      return node.subs.some(canBeEmpty);
    case OP_PLUS:
    case OP_CAPTURE:
      return canBeEmpty(node.subs[0]);
    case OP_REPEAT:
      return !node.min || canBeEmpty(node.subs[0]);
    default:
      return true;
  }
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

/** The class of one ASCII letter in both cases, such as [Aa]. */
const isCasePair = ({ op, ranges }) =>
  op === OP_CLASS &&
  ranges.length === 4 &&
  ranges[0] === ranges[1] &&
  ranges[2] === ranges[3] &&
  ranges[0] >= 65 &&
  ranges[0] <= 90 &&
  ranges[2] === ranges[0] + 32;

/**
 * A number for a node that alternatives may share as a literal prefix: twice the code point,
 * plus one when case is ignored; -1 for other nodes. [Aa] counts as "a" with case ignored, as in
 * the original parser.
 */
function literalKey(node) {
  if (node.op === OP_LITERAL) return node.codePoint * 2 + (node.flags & FOLD_CASE ? 1 : 0);
  return isCasePair(node) ? node.ranges[2] * 2 + 1 : -1;
}

/** Whether two nodes are the same; only the kinds that factoring and coalesce() ask for. */
function samePiece(a, b) {
  if (a === b) return true;
  if (a.op !== b.op) return false;
  if (a.op === OP_LITERAL) return a.codePoint === b.codePoint;
  if (a.op === OP_CLASS) return sameRanges(a.ranges, b.ranges);
  if (a.op === OP_REPEAT)
    return a.min === b.min && a.max === b.max && samePiece(a.subs[0], b.subs[0]);
  return isEmptyWidth(a.op) || a.op === OP_ANY_BYTE;
}

/** The items with every concatenation among them replaced by its own items. */
function flattenConcats(items) {
  let i = 0;
  while (i < items.length && items[i].op !== OP_CONCAT) i++;
  if (i === items.length) return items;
  const flat = items.slice(0, i);
  for (; i < items.length; i++)
    if (items[i].op === OP_CONCAT) for (const sub of items[i].subs) flat.push(sub);
    else flat.push(items[i]);
  return flat;
}

// ---- factoring alternatives --------------------------------------------------------------------
// abc|abd becomes ab[cd], in exactly the steps of the original: which patterns are too large, and
// what matches first, depends on them. Only neighbours are merged, which keeps the order of
// preference. While they are factored, alternatives are windows into lists of items: {items,
// start}, so that taking off a prefix copies nothing.

const openAlternative = (node) => ({
  items: node.op === OP_CONCAT ? node.subs : node.op === OP_EMPTY ? [] : [node],
  start: 0,
});

function closeAlternative({ items, start }) {
  const length = items.length - start;
  if (!length) return EMPTY_NODE;
  return length === 1 ? items[start] : tree(OP_CONCAT, 0, start ? items.slice(start) : items);
}

const joinAlternatives = (alts) =>
  alts.length === 1 ? closeAlternative(alts[0]) : tree(OP_ALTERNATE, 0, alts.map(closeAlternative));

/** The alternation of the nodes with shared beginnings factored out; null when nested too deep. */
function alternate(nodes) {
  const alts = [];
  for (const x of nodes)
    if (x.op === OP_ALTERNATE) for (const sub of x.subs) alts.push(openAlternative(sub));
    else alts.push(openAlternative(x));
  const factored = factorAlternatives(alts, 0);
  return factored && joinAlternatives(factored);
}

const MAX_FACTOR_DEPTH = 100;

/**
 * First factors out literal prefixes shared by neighbours (abc|abd -> ab(?:c|d)), then a shared
 * leading class, assertion or fixed repetition; at last single characters next to each other
 * become one class.
 */
function factorAlternatives(alts, depth) {
  if (depth > MAX_FACTOR_DEPTH) return null;
  const byLiterals = factorNeighbours(alts, depth, endOfLiteralRun, sharedLiteralCount),
    byPieces = byLiterals && factorNeighbours(byLiterals, depth, endOfPieceRun, onePiece);
  return byPieces && mergeSingleChars(byPieces);
}

/** Factors every run of alternatives that begin with the same; null when nested too deep. */
function factorNeighbours(alts, depth, endOfRun, sharedLength) {
  let out = null; // stays null as long as nothing is merged
  for (let i = 0; i < alts.length;) {
    const end = endOfRun(alts, i);
    if (end === i + 1) out?.push(alts[i]);
    else {
      const merged = factorPrefix(alts, i, end, sharedLength(alts, i, end), depth);
      if (!merged) return null;
      (out ??= alts.slice(0, i)).push(merged);
    }
    i = end;
  }
  return out ?? alts;
}

/** One alternative for from..to-1: the items they share, then the alternation of the rests. */
function factorPrefix(alts, from, to, prefixLength, depth) {
  const { items, start } = alts[from],
    rests = [];
  for (let i = from; i < to; i++)
    rests.push({ items: alts[i].items, start: alts[i].start + prefixLength });
  const factored = factorAlternatives(rests, depth + 1);
  if (!factored) return null;
  const prefix = items.slice(start, start + prefixLength),
    rest = joinAlternatives(factored);
  return { items: prefix.concat(rest.op === OP_CONCAT ? rest.subs : rest), start: 0 };
}

/** The key of the item at an offset in an open alternative, -1 past its end or for no literal. */
const literalKeyAt = ({ items, start }, offset) =>
  start + offset < items.length ? literalKey(items[start + offset]) : -1;

/** The end of the run of alternatives that begin with the same literal as the one at `from`. */
function endOfLiteralRun(alts, from) {
  const key = literalKeyAt(alts[from], 0);
  let end = from + 1;
  if (key >= 0) while (end < alts.length && literalKeyAt(alts[end], 0) === key) end++;
  return end;
}

/**
 * How many literals the alternatives from..to-1 begin with in common, where the first one is
 * known to be shared. A prefix never mixes literals that ignore case with others.
 */
function sharedLiteralCount(alts, from, to) {
  const ignoresCase = literalKeyAt(alts[from], 0) & 1;
  for (let count = 1; ; count++) {
    const key = literalKeyAt(alts[from], count);
    if (key < 0 || (key & 1) !== ignoresCase) return count;
    for (let i = from + 1; i < to; i++) if (literalKeyAt(alts[i], count) !== key) return count;
  }
}

const onePiece = () => 1;

/**
 * The same for the rest of what can be shared: a class, an assertion, or a single character that
 * is repeated a fixed number of times.
 */
function endOfPieceRun(alts, from) {
  const { items, start } = alts[from];
  let end = from + 1;
  if (start === items.length) return end;
  const piece = items[start],
    { op } = piece,
    canBeShared =
      op === OP_CLASS ||
      op === OP_ANY_BYTE ||
      isEmptyWidth(op) ||
      (op === OP_REPEAT && piece.min === piece.max && isOneChar(piece.subs[0].op));
  if (!canBeShared) return end;
  for (; end < alts.length; end++) {
    const other = alts[end];
    if (other.start === other.items.length || !samePiece(piece, other.items[other.start])) break;
  }
  return end;
}

const isSingleChar = ({ items, start }) =>
  start === items.length - 1 && (items[start].op === OP_LITERAL || items[start].op === OP_CLASS);

function mergeSingleChars(alts) {
  let out = null; // stays null as long as nothing is merged
  for (let i = 0; i < alts.length;) {
    let end = i + 1;
    if (isSingleChar(alts[i])) while (end < alts.length && isSingleChar(alts[end])) end++;
    if (end === i + 1) out?.push(alts[i]);
    else {
      const ranges = [];
      for (let k = i; k < end; k++) appendCharRanges(ranges, alts[k].items[alts[k].start]);
      (out ??= alts.slice(0, i)).push(openAlternative(classNode(normalizeRanges(ranges))));
    }
    i = end;
  }
  return out ?? alts;
}

function appendCharRanges(ranges, node) {
  if (node.op === OP_LITERAL) {
    ranges.push(node.codePoint, node.codePoint);
    return;
  }
  // [Kk] and [Ss] count as k and s with case ignored (see literalKey), and such a literal brings
  // its partner outside ASCII into a merged class. The original does the same.
  const hasPartner = isCasePair(node) && (node.ranges[0] === 75 || node.ranges[0] === 83);
  // A loop, because a class can have more ranges than a call can take arguments.
  for (const bound of hasPartner ? foldRanges(node.ranges) : node.ranges) ranges.push(bound);
}

// ---- rewriting trees ---------------------------------------------------------------------------

/** The nodes after a conversion: the same array when it changed none of them. */
function convertAll(nodes, convert) {
  let copy = null;
  for (let i = 0; i < nodes.length; i++) {
    const converted = convert(nodes[i]);
    if (converted !== nodes[i]) (copy ??= nodes.slice())[i] = converted;
  }
  return copy ?? nodes;
}

/** Joins repetitions of the same character that stand next to each other: a+a* becomes a{1,}. */
function coalesce(node) {
  if (!node.subs) return node;
  let subs = convertAll(node.subs, coalesce);
  if (node.op === OP_CONCAT) {
    const out = [subs[0]];
    for (let i = 1; i < subs.length; i++) {
      const joined = joinRepeats(out[out.length - 1], subs[i]);
      if (joined) out[out.length - 1] = joined;
      else out.push(subs[i]);
    }
    if (out.length < subs.length) subs = out;
  }
  return subs === node.subs ? node : tree(node.op, node.flags, subs, node.min, node.max);
}

/** One repetition for x{n,m} followed by x or x{k,l}, where x is a single character; or null. */
function joinRepeats(prev, next) {
  if (!isRepeat(prev.op) || !isOneChar(prev.subs[0].op)) return null;
  const repeated = prev.subs[0];
  let nextMin = 1,
    nextMax = 1;
  if (isRepeat(next.op)) {
    const sameGreed = (prev.flags & NON_GREEDY) === (next.flags & NON_GREEDY);
    if (!sameGreed || !samePiece(repeated, next.subs[0])) return null;
    [nextMin, nextMax] = repeatBounds(next);
  } else if (!isOneChar(next.op) || !samePiece(repeated, next)) return null;
  const [min, max] = repeatBounds(prev),
    joinedMax = max < 0 || nextMax < 0 ? -1 : max + nextMax;
  return tree(OP_REPEAT, prev.flags, [repeated], min + nextMin, joinedMax);
}

/**
 * Rewrites counted repetitions as concatenations of plain copies, ?, * and +. What is left of
 * them is OP_REPEAT with the subs [x, x?] and a maximum n: up to n copies of x, nested as in
 * (x(x(x)?)?)?.
 */
function simplify(node) {
  const { op, flags } = node;
  if (op === OP_CONCAT || op === OP_ALTERNATE || op === OP_CAPTURE) {
    const subs = convertAll(node.subs, simplify);
    return subs === node.subs ? node : tree(op, flags, subs, node.min);
  }
  if (isStarPlusQuest(op)) {
    const sub = simplify(node.subs[0]);
    if (sub.op === OP_EMPTY) return sub;
    if (sub === node.subs[0]) return node;
    return sub.op === op && sub.flags === flags ? sub : tree(op, flags, [sub]);
  }
  return op === OP_REPEAT ? simplifyRepeat(node) : node;
}

function simplifyRepeat({ subs, flags, min, max }) {
  const sub = simplify(subs[0]);
  if (sub.op === OP_EMPTY) return sub;
  // An assertion that holds once holds any number of times.
  const isAssertion =
    isEmptyWidth(sub.op) ||
    ((sub.op === OP_CONCAT || sub.op === OP_ALTERNATE) &&
      sub.subs.every((x) => isEmptyWidth(x.op)));
  if (isAssertion) {
    min = Math.min(min, 1);
    max = Math.min(max, 1);
  }
  if (max < 0) {
    if (!min) return starPlusQuest(OP_STAR, sub, flags);
    const plus = starPlusQuest(OP_PLUS, sub, flags);
    if (min === 1) return plus;
    const copies = new Array(min - 1).fill(sub);
    copies.push(plus);
    return tree(OP_CONCAT, 0, copies);
  }
  if (!max) return EMPTY_NODE;
  const items = new Array(min).fill(sub),
    optionalCount = max - min;
  if (optionalCount > 0) {
    const optional = starPlusQuest(OP_QUEST, sub, flags);
    items.push(
      optionalCount === 1 ? optional : tree(OP_REPEAT, flags, [sub, optional], 0, optionalCount),
    );
  }
  return items.length === 1 ? items[0] : tree(OP_CONCAT, 0, items);
}

// ---- grouping word lists -----------------------------------------------------------------------
// foo|bar|fox becomes fo(?:o|x)|bar. While the parser only merges neighbours, this brings
// alternatives together from anywhere in a list: otherwise a thread for each word of an unsorted
// list starts at every position. Matches and their priority stay the same. Of two alternatives that
// begin with different characters at most one can match at a position, so they may change places.
// An alternative that has another kind of beginning is not moved, and none is moved past it.

const MIN_GROUPED_ALTERNATIVES = 8, // fewer threads than that do no harm
  MAX_FIRST_CHARS = 4; // enough for a letter with case ignored

/** Groups the alternatives of the long alternations in a tree by their first characters. */
function groupAlternatives(node) {
  if (!node.subs) return node;
  const subs = convertAll(node.subs, groupAlternatives);
  if (node.op === OP_ALTERNATE && subs.length >= MIN_GROUPED_ALTERNATIVES) {
    const alts = subs.map(openAlternative),
      grouped = groupByFirstChars(alts, 0);
    if (grouped !== alts) return joinAlternatives(grouped);
  }
  return subs === node.subs ? node : tree(node.op, node.flags, subs, node.min, node.max);
}

/** The characters that an open alternative can begin with; null for many, or for none. */
function firstChars({ items, start }) {
  if (start === items.length) return null;
  const { op, codePoint, ranges } = items[start];
  if (op === OP_LITERAL) return [codePoint];
  if (op !== OP_CLASS) return null;
  const chars = [];
  for (let i = 0; i < ranges.length; i += 2)
    for (let c = ranges[i]; c <= ranges[i + 1]; c++)
      if (chars.push(c) > MAX_FIRST_CHARS) return null;
  return chars;
}

/** The grouped alternatives: the same array if no two of them belong together. */
function groupByFirstChars(alts, depth) {
  if (depth > MAX_FACTOR_DEPTH) return alts;
  const groups = [],
    groupOf = new Map(); // by first character, for the groups that may still grow
  let count = 0;
  const add = (alt) => {
    count++;
    const chars = firstChars(alt);
    if (!chars) {
      groupOf.clear();
      groups.push({ chars, alts: [alt] });
      return;
    }
    const known = groupOf.get(chars[0]);
    if (known?.chars.length === chars.length && chars.every((c) => groupOf.get(c) === known)) {
      known.alts.push(alt);
      return;
    }
    // Classes that overlap, such as [ab] and [bc], have to stay in order.
    if (chars.some((c) => groupOf.has(c))) groupOf.clear();
    const group = { chars, alts: [alt] };
    groups.push(group);
    for (const c of chars) groupOf.set(c, group);
  };
  for (const alt of alts) {
    // What the parser has factored, such as the rests of ab(?:c|d), is grouped anew.
    const only = alt.start === alt.items.length - 1 ? alt.items[alt.start] : null;
    if (only?.op === OP_ALTERNATE) for (const sub of only.subs) add(openAlternative(sub));
    else add(alt);
  }
  if (groups.length === count) return alts;
  return groups.map((group) =>
    group.alts.length === 1 ? group.alts[0] : mergeGroup(group.alts, depth),
  );
}

/** One alternative for several that begin with the same character. */
function mergeGroup(alts, depth) {
  const [{ items, start }] = alts;
  let length = 1;
  while (alts.every((alt) => sharesCharAt(alt, alts[0], length))) length++;
  const rests = alts.map((alt) => ({ items: alt.items, start: alt.start + length })),
    rest = joinAlternatives(groupByFirstChars(rests, depth + 1));
  return {
    items: items.slice(start, start + length).concat(rest.op === OP_CONCAT ? rest.subs : rest),
    start: 0,
  };
}

function sharesCharAt(a, b, offset) {
  const x = a.items[a.start + offset],
    y = b.items[b.start + offset];
  return x !== undefined && y !== undefined && isOneChar(x.op) && samePiece(x, y);
}

// ---- bytes -------------------------------------------------------------------------------------
// A Buffer is matched byte by byte with a tree whose characters are bytes (toBytePattern). Where
// string functions help, the bytes travel in a "carrier": a Latin-1 string with one character
// for each byte.

const ANY_BYTE_CLASS = classNode([0, 255]),
  MAX_CARRIER = 1 << 28,
  // Stands for bytes of a pattern that are no UTF-8 (decodePattern); the parser rejects it.
  INVALID_UTF8 = '\udbff\udbff';

// The mark in the lead byte of a sequence, by its length, and the last code points that take
// one, two and three bytes.
const UTF8_LEAD_BITS = [0, 0, 0xc0, 0xe0, 0xf0],
  UTF8_LAST_BY_LENGTH = [0x7f, 0x7ff, 0xffff];

const utf8Length = (c) => (c < 0x80 ? 1 : c < 0x800 ? 2 : c < 0x10000 ? 3 : 4);

/** Byte i of the UTF-8 sequence of c, which has the given length. */
function utf8Byte(c, i, length) {
  const bits = c >> (6 * (length - 1 - i));
  return i ? 0x80 | (bits & 63) : UTF8_LEAD_BITS[length] | bits;
}

/**
 * Splits a range of code points into ranges that are, in UTF-8, sequences of one length with an
 * independent range of values for each byte, and calls onRange(length, lo, hi) for each. The
 * whole of 0x80..0x10FFFF is reported as one call with length -1.
 */
function splitUtf8Range(lo, hi, onRange) {
  if (lo === 0x80 && hi === MAX_CODE_POINT) return onRange(-1, 0, 0);
  for (const last of UTF8_LAST_BY_LENGTH)
    if (lo <= last && last < hi) {
      splitUtf8Range(lo, last, onRange);
      return splitUtf8Range(last + 1, hi, onRange);
    }
  const length = utf8Length(hi);
  // Where the bytes in front of the last i differ between lo and hi, those last bytes must run
  // through all their values: whatever does not is cut off at either end.
  for (let i = 1; i < length; i++) {
    const lowBits = (1 << (6 * i)) - 1;
    if ((lo & ~lowBits) === (hi & ~lowBits)) continue;
    if (lo & lowBits) {
      splitUtf8Range(lo, lo | lowBits, onRange);
      return splitUtf8Range((lo | lowBits) + 1, hi, onRange);
    }
    if ((hi & lowBits) !== lowBits) {
      splitUtf8Range(lo, (hi & ~lowBits) - 1, onRange);
      return splitUtf8Range(hi & ~lowBits, hi, onRange);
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
    const isLast = at + 1 === length,
      tail = isLast ? null : byteSequenceTree(sequences, length, i, end, at + 1, pool),
      known = tails.indexOf(tail);
    if (known < 0) {
      tails.push(tail);
      headsByTail.push([head >> 8, head & 255]);
    } else headsByTail[known].push(head >> 8, head & 255);
    i = end;
  }
  const alts = tails.map((tail, t) => {
    const head = pooledByteClass(normalizeRanges(headsByTail[t]), pool);
    return tail ? pooledPair(head, tail, pool) : head;
  });
  if (alts.length === 1) return alts[0];
  const key = alts.map((alt) => pool.get(alt)).join('|');
  return pool.get(key) ?? pooled(pool, key, tree(OP_ALTERNATE, 0, alts));
}

function pooledByteClass(ranges, pool) {
  const isOneRange = ranges.length === 2,
    key = isOneRange ? SINGLE_RANGE_KEY + ((ranges[0] << 8) | ranges[1]) : ranges.join();
  return pool.get(key) ?? pooled(pool, key, classNode(ranges));
}

function pooledPair(head, tail, pool) {
  const headId = pool.get(head),
    tailId = pool.get(tail),
    isSmall = headId < PAIR_KEY_MAX_ID && tailId < PAIR_KEY_MAX_ID,
    key = isSmall ? PAIR_KEY + ((headId << 13) | tailId) : headId + '+' + tailId;
  return pool.get(key) ?? pooled(pool, key, tree(OP_CONCAT, 0, flattenConcats([head, tail])));
}

function charsToBytes(node, pool) {
  const ranges = node.ranges ?? [node.codePoint, node.codePoint],
    byLength = [null, [], [], [], []];
  const addSequences = (length, lo, hi) => {
    if (length < 0) {
      // Everything outside ASCII.
      byLength[2].push(0xc2df, CONTINUATION);
      byLength[3].push(0xe0ef, CONTINUATION, CONTINUATION);
      byLength[4].push(0xf0f4, CONTINUATION, CONTINUATION, CONTINUATION);
    } else
      for (let i = 0; i < length; i++)
        byLength[length].push((utf8Byte(lo, i, length) << 8) | utf8Byte(hi, i, length));
  };
  for (let i = 0; i < ranges.length; i += 2) splitUtf8Range(ranges[i], ranges[i + 1], addSequences);
  const alts = [];
  for (let length = 1; length <= 4; length++) {
    const sequences = byLength[length],
      count = sequences.length / length;
    if (count) alts.push(byteSequenceTree(sequences, length, 0, count, 0, pool));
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
    const last = node.op === OP_LITERAL ? node.codePoint : node.ranges[node.ranges.length - 1];
    if (last < 0x80) return node;
    const key = node.ranges ?? node.codePoint;
    let bytes = pool.get(key);
    if (!bytes) pool.set(key, (bytes = charsToBytes(node, pool)));
    return bytes;
  }
  if (!node.subs) return node;
  const subs = node.subs.map((x) => toBytePattern(x, pool)),
    flat = node.op === OP_CONCAT ? flattenConcats(subs) : subs;
  return tree(node.op, node.flags, flat, node.min, node.max);
}

/** A Buffer over the memory of any binary value (no copy), null for anything else. */
function bufferOver(value) {
  if (Buffer.isBuffer(value)) return value;
  const isView = ArrayBuffer.isView(value);
  if (!isView && !isAnyArrayBuffer(value)) return null;
  const arrayBuffer = isView ? value.buffer : value;
  if (!arrayBuffer.byteLength) return Buffer.alloc(0);
  return Buffer.from(arrayBuffer, isView ? value.byteOffset : 0, value.byteLength);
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

/** The length of the sequence that a lead byte starts, 0 for a byte that cannot start one. */
function strictUtf8Width(lead) {
  if (lead < 0x80) return 1;
  if (lead < 0xc2 || lead >= 0xf5) return 0;
  return utf16Width(lead);
}

/** A pattern given as bytes; from the first invalid byte on it is marked INVALID_UTF8. */
function decodePattern(carrier) {
  let out = '';
  for (let i = 0; i < carrier.length;) {
    const lead = carrier.charCodeAt(i),
      length = strictUtf8Width(lead);
    let c = length === 1 ? lead : lead & (0x7f >> length),
      isValid = length > 0;
    for (let j = i + 1; isValid && j < i + length; j++) {
      const next = carrier.charCodeAt(j);
      isValid = (next & 0xc0) === 0x80; // false for NaN, behind the end
      c = (c << 6) | (next & 63);
    }
    const isOverlong = utf8Length(c) < length;
    if (!isValid || isOverlong || c > MAX_CODE_POINT)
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

// ---- nodes that patterns share -----------------------------------------------------------------

const EMPTY_NODE = leaf(OP_EMPTY, 0),
  BEGIN_TEXT_NODE = leaf(OP_BEGIN_TEXT, 0),
  BEGIN_LINE_NODE = leaf(OP_BEGIN_LINE, 0),
  END_TEXT_NODE = leaf(OP_END_TEXT, 0),
  END_LINE_NODE = leaf(OP_END_LINE, 0),
  WORD_BOUNDARY_NODE = leaf(OP_WORD_BOUNDARY, 0),
  NO_WORD_BOUNDARY_NODE = leaf(OP_NO_WORD_BOUNDARY, 0),
  ANY_BYTE_NODE = leaf(OP_ANY_BYTE, 0),
  ANY_CHAR = charClass([0, MAX_CODE_POINT], 0),
  ANY_CHAR_BUT_NL = charClass([0, 9, 11, MAX_CODE_POINT], 0);

const ASCII_LITERALS = Array.from({ length: 128 }, (_, c) => literal(c, 0));
let asciiFoldedNodes = null;

/** The nodes of the ASCII characters with the flags in force. */
function asciiNodes() {
  if (!(flags & FOLD_CASE)) return ASCII_LITERALS;
  // A letter is the class of both its cases (k and s also have a partner outside ASCII),
  // anything else a literal.
  return (asciiFoldedNodes ??= ASCII_LITERALS.map((_, c) =>
    isAsciiLetter(c) ? charClass(foldAsciiRanges([c, c]), 0) : literal(c, FOLD_CASE),
  ));
}

// Characters that parse() handles itself; every other ASCII character is a literal.
const IS_OPERATOR = new Uint8Array(128);
for (const ch of '()|^$.[*+?{\\') IS_OPERATOR[ch.charCodeAt(0)] = 1;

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

// ---- the parser --------------------------------------------------------------------------------

// The messages are those of the original, where a NUL character ends a message.
const fail = (message, part) => {
  if (part !== undefined) message += ': ' + printablePattern(part.replace(INVALID_UTF8, ''));
  throw new SyntaxError(message.split('\0', 1)[0]);
};
const failInvalidUtf8 = () => fail('invalid UTF-8'),
  checkUtf8 = (text) => (text.includes(INVALID_UTF8) ? failInvalidUtf8() : text);

// The state of the one parse in progress. parse() cannot be entered again while it runs, and
// module variables are cheaper to reach than fields of a parser object.
let src = '',
  srcLength = 0,
  pos = 0,
  flags = 0,
  captureCount = 0,
  captureNames = null,
  frame = null, // the innermost open group, see newFrame
  frameStack = null, // the groups around it
  isTooDeep = false, // the pattern will be refused, unless a syntax error is found first
  isPosixEndAhead = true, // false once a search for ":]" has found none
  properties = null, // where \p{...} was found, for expandInternalSource
  needsSizeCheck = false,
  countedRepeats = 0,
  unicodeRangeCount = 0;

// Limits on nesting: of groups in the pattern, and of the tree for long patterns (shared
// beginnings of alternatives nest as well). Deeper trees would overflow the stack later on.
const MAX_GROUP_DEPTH = 250,
  MAX_TREE_DEPTH = 1200,
  LONG_PATTERN = 2000;

// Up to these limits a pattern is certainly small enough. Beyond any of them parse() asks for its
// size to be measured (tooLarge): characters in the pattern, a count in {n,m}, the number of such
// repetitions, ranges in a class that is repeated, ranges in all sets together.
const UNCHECKED_LENGTH = 4000,
  UNCHECKED_COUNT = 49,
  UNCHECKED_REPEATS = 3,
  UNCHECKED_CLASS = 16,
  UNCHECKED_RANGES = 2000;

/**
 * An open group: `items` is the concatenation in progress, `alternatives` has the ones closed by
 * "|". capture is the number of the group, -1 for one without; 0 is the whole pattern.
 */
const newFrame = (capture) => ({ capture, outerFlags: flags, alternatives: null, items: [] });

function openGroup(capture) {
  frameStack.push(frame);
  frame = newFrame(capture);
  if (frameStack.length > MAX_GROUP_DEPTH) isTooDeep = true;
}

function closeConcat(items) {
  if (!items.length) return EMPTY_NODE;
  if (items.length === 1) return items[0];
  // Flattening and factoring go over the items again on every level of nesting. Without a limit
  // on the levels that would be quadratic, so it stops where the pattern is refused anyway.
  return tree(OP_CONCAT, 0, isTooDeep ? items : flattenConcats(items));
}

function closeFrame({ items, alternatives }) {
  const last = closeConcat(items);
  if (!alternatives) return last;
  alternatives.push(last);
  if (isTooDeep) return tree(OP_ALTERNATE, 0, alternatives);
  return alternate(alternatives) ?? fail('pattern nests too deeply');
}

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
    frame.items.push(asciiNodes()[c]);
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

// ---- escapes and classes ----

const CONTROL_ESCAPES = { a: 7, t: 9, n: 10, v: 11, f: 12, r: 13 };

/** The code point of an escape sequence in a literal or a class; pos is at the backslash. */
function parseEscape() {
  const start = pos;
  if (++pos >= srcLength) fail('trailing \\');
  const c = nextCodePoint(),
    invalid = () => fail('invalid escape sequence', src.slice(start, pos));
  if (isOctalDigit(c)) {
    // One digit alone is a backreference, except for \0.
    if (c !== 48 && !isOctalDigit(src.charCodeAt(pos))) invalid();
    let value = c - 48;
    for (let digits = 1; digits < 3 && isOctalDigit(src.charCodeAt(pos)); digits++)
      value = value * 8 + src.charCodeAt(pos++) - 48;
    return value;
  }
  const isPunctuation = c < 128 && !isAsciiLetter(c) && !isDigit(c);
  if (isPunctuation) return c;
  if (c === 120) return parseHexEscape(invalid);
  return CONTROL_ESCAPES[fromCodePoint(c)] ?? invalid();
}

/** \x41 or \x{1F600}; pos is behind the "x". */
function parseHexEscape(invalid) {
  if (pos >= srcLength) invalid();
  let c = nextCodePoint();
  if (c !== OPEN_BRACE) {
    if (pos >= srcLength) invalid();
    const c2 = nextCodePoint();
    if (!isHexDigit(c) || !isHexDigit(c2)) invalid();
    return hexDigitValue(c) * 16 + hexDigitValue(c2);
  }
  if (pos >= srcLength) failInvalidUtf8();
  const digitsStart = pos;
  let value = 0;
  while (isHexDigit((c = nextCodePoint()))) {
    value = value * 16 + hexDigitValue(c);
    if (value > MAX_CODE_POINT || pos >= srcLength) invalid();
  }
  const isEmpty = pos === digitsStart + 1;
  if (c !== CLOSE_BRACE || isEmpty) invalid();
  return value;
}

const PERL_CLASSES = {
  d: charClass(DIGIT_RANGES, 0),
  D: charClass(negateRanges(DIGIT_RANGES), 0),
  s: charClass(SPACE_RANGES, 0),
  S: charClass(negateRanges(SPACE_RANGES), 0),
  w: charClass(WORD_RANGES, 0),
  W: charClass(negateRanges(WORD_RANGES), 0),
};
const foldedPerlClasses = {};

/** The node of \d, \D, \s, \S, \w or \W with the flags in force. */
function perlClass(letter) {
  if (!(flags & FOLD_CASE)) return PERL_CLASSES[letter];
  if (!foldedPerlClasses[letter]) {
    // Folded before it is negated: \W must not contain the long s, which \w has as a partner of s.
    const ranges = foldRanges(PERL_CLASSES[letter.toLowerCase()].ranges);
    foldedPerlClasses[letter] = charClass(letter > 'Z' ? ranges : negateRanges(ranges), 0);
  }
  return foldedPerlClasses[letter];
}

const unicodeGroups = new Map();

/**
 * The ranges of a general category, script or property; undefined for an unknown name. In a class
 * node-re2 writes out the complement of a property that RE2 does not know, so RE2 folds that.
 */
function unicodeGroup(name, foldCase, negated, inClass) {
  const key = (inClass ? '[' : '') + (negated ? '^' : '') + (foldCase ? 'i' : '') + ':' + name;
  let ranges = unicodeGroups.get(key);
  if (!ranges) {
    const known = name === 'Any' ? [0, MAX_CODE_POINT] : unicodeSet('groups', name),
      negateFirst = negated && inClass && !known;
    ranges = known ?? extraPropertySet(name);
    if (!ranges) return;
    if (negateFirst) ranges = negateRanges(ranges);
    if (foldCase) ranges = foldRanges(ranges);
    if (negated && !negateFirst) ranges = negateRanges(ranges);
    unicodeGroups.set(key, ranges);
  }
  return ranges;
}

function countUnicodeRanges(ranges) {
  if ((unicodeRangeCount += ranges.length) > UNCHECKED_RANGES) needsSizeCheck = true;
}

/** The ranges of \pN, \p{Name}, \PN, \P{Name} or \p{^Name}; pos is at the backslash. */
function parseUnicodeClass(classStart = -1) {
  const start = pos;
  let negated = src[pos + 1] === 'P',
    name;
  pos += 2;
  if (src.charCodeAt(pos) === OPEN_BRACE) {
    const close = src.indexOf('}', pos);
    if (close < 0) fail('invalid character class range', checkUtf8(src.slice(start)));
    name = checkUtf8(src.slice(pos + 1, close));
    pos = close + 1;
    properties.push({ from: start, to: pos, classStart });
  } else {
    const nameStart = pos;
    if (src.startsWith(INVALID_UTF8, pos))
      fail('invalid character class range', src.slice(start, pos));
    if (pos < srcLength) nextCodePoint();
    name = src.slice(nameStart, pos);
  }
  if (name.charCodeAt(0) === CARET) {
    negated = !negated;
    name = name.slice(1);
  }
  const ranges =
    unicodeGroup(name, (flags & FOLD_CASE) !== 0, negated, classStart >= 0) ??
    fail('invalid character class range', src.slice(start, pos));
  countUnicodeRanges(ranges);
  return ranges;
}

// Short classes that were parsed before, by their text: {node, start, properties}, the last two as
// they were in the pattern where the class was found.
const classCache = new Map(),
  foldedClassCache = new Map(),
  CLASS_CACHE_SIZE = 512,
  CLASS_CACHE_MAX_LENGTH = 25;

function parseClass() {
  const start = pos,
    // A "]" in the first place is a member of the class.
    close = src.indexOf(']', pos + (src.charCodeAt(pos + 1) === CARET ? 3 : 2)),
    text = close >= 0 && close - pos < CLASS_CACHE_MAX_LENGTH ? src.slice(pos, close + 1) : null,
    cache = flags & FOLD_CASE ? foldedClassCache : classCache,
    cached = text === null ? undefined : cache.get(text);
  if (cached) {
    pos = close + 1;
    if (cached.node.ranges) countUnicodeRanges(cached.node.ranges);
    const shift = start - cached.start;
    for (const { from, to } of cached.properties)
      properties.push({ from: from + shift, to: to + shift, classStart: start });
    return cached.node;
  }

  const propertiesBefore = properties.length,
    node = parseClassItems();
  // The text means the same wherever it stands if the class ended at this "]", unless there is a
  // "[" in it: whether [: begins a name depends on what follows the class.
  const isReusable = text !== null && pos === close + 1 && !text.includes('[', 1);
  if (isReusable && cache.size < CLASS_CACHE_SIZE)
    cache.set(text, { node, start, properties: properties.slice(propertiesBefore) });
  return node;
}

function parseClassItems() {
  const start = pos,
    isNegated = src.charCodeAt(pos + 1) === CARET,
    foldCase = (flags & FOLD_CASE) !== 0,
    // What is written as characters and ranges, and the complete sets of \w, \p{L} or [:alpha:].
    chars = [];
  let sets = null;
  pos += isNegated ? 2 : 1;
  for (const first = pos; src.charCodeAt(pos) !== CLOSE_BRACKET || pos === first;) {
    const set = parseClassSet(start);
    // As a Set, because a set that is repeated many times must cost nothing.
    if (set) (sets ??= new Set()).add(set);
    else parseClassRange(start, chars);
  }
  pos++;
  let ranges = foldCase ? foldRanges(chars) : normalizeRanges(chars);
  if (sets) ranges = unionOfAll([ranges, ...sets]);
  return classNode(isNegated ? negateRanges(ranges) : ranges);
}

/** The set at pos in a class, with case folded if need be; null if there is a character. */
function parseClassSet(classStart) {
  const c = src.charCodeAt(pos);
  if (c === OPEN_BRACKET && src.charCodeAt(pos + 1) === COLON && isPosixEndAhead) {
    const close = src.indexOf(':]', pos + 2);
    if (close >= 0) return parsePosixClass(close);
    isPosixEndAhead = false;
  }
  if (c !== BACKSLASH) return null;
  const letter = src[pos + 1];
  if ((letter === 'p' || letter === 'P') && pos + 2 < srcLength)
    return parseUnicodeClass(classStart);
  if (!PERL_CLASSES[letter]) return null;
  pos += 2;
  return perlClass(letter).ranges;
}

/** [:alpha:] or [:^alpha:]; pos is at the "[" and close at the ":]". */
function parsePosixClass(close) {
  const isNegated = src.charCodeAt(pos + 2) === CARET,
    name = src.slice(pos + (isNegated ? 3 : 2), close);
  if (!Object.hasOwn(POSIX_CLASSES, name))
    fail('invalid character class range', src.slice(pos, close + 2));
  pos = close + 2;
  let ranges = POSIX_CLASSES[name];
  if (flags & FOLD_CASE) ranges = foldRanges(ranges);
  return isNegated ? negateRanges(ranges) : ranges;
}

/** Adds a character or a range such as a-z to the ranges of the class. */
function parseClassRange(classStart, ranges) {
  const start = pos,
    lo = parseClassChar(classStart);
  let hi = lo;
  // In front of the "]" a "-" is a character.
  if (src.charCodeAt(pos) === HYPHEN && src.charCodeAt(pos + 1) !== CLOSE_BRACKET) {
    pos++;
    hi = parseClassChar(classStart);
    if (hi < lo) fail('invalid character class range', src.slice(start, pos));
  }
  ranges.push(lo, hi);
}

function parseClassChar(classStart) {
  if (pos >= srcLength) fail('missing ]', src.slice(classStart));
  return src.charCodeAt(pos) === BACKSLASH ? parseEscape() : nextCodePoint();
}

// ---- groups, repetitions and the rest ----

const CAPTURE_NAME_GROUPS = ['L', 'Nl', 'Mn', 'Mc', 'Nd', 'Pc'];

function isValidCaptureName(name) {
  for (const ch of name) {
    const c = ch.codePointAt(0),
      isValid =
        c < 128
          ? isWordChar(c)
          : CAPTURE_NAME_GROUPS.some((group) => hasCodePoint(unicodeSet('groups', group), c));
    if (!isValid) return false;
  }
  return name.length > 0;
}

/** (?P<name>, (?<name>, (?flags) and (?flags: ; pos is at the parenthesis. */
function parsePerlGroup() {
  const start = pos,
    left = srcLength - pos,
    c2 = src[pos + 2],
    c3 = src[pos + 3];
  if (c2 === ':') {
    openGroup(-1);
    pos += 3;
    return;
  }
  // (?= (?! (?<= (?<!
  if (left > 3 && (c2 === '=' || c2 === '!'))
    fail('invalid perl operator', src.slice(start, start + 3));
  if (left > 4 && c2 === '<' && (c3 === '=' || c3 === '!'))
    fail('invalid perl operator', src.slice(start, start + 4));
  if (left > 3 && c2 === '<') parseNamedGroup(start + 3);
  else if (left > 4 && c2 === 'P' && c3 === '<') parseNamedGroup(start + 4);
  else parseGroupFlags();
}

function parseNamedGroup(nameStart) {
  const close = src.indexOf('>', nameStart);
  if (close < 0) fail('invalid named capture group', checkUtf8(src.slice(pos)));
  const name = checkUtf8(src.slice(nameStart, close));
  if (!isValidCaptureName(name)) fail('invalid named capture group', src.slice(pos, close + 1));
  openGroup(++captureCount);
  (captureNames ??= []).push([name, captureCount]);
  pos = close + 1;
}

const GROUP_FLAGS = { i: FOLD_CASE, m: ONE_LINE, s: DOT_NL, U: NON_GREEDY };

/** (?i), (?i-s), (?i: and the like; pos is at the parenthesis. */
function parseGroupFlags() {
  const start = pos,
    invalid = () => fail('invalid perl operator', src.slice(start, pos));
  let newFlags = flags,
    isMinus = false,
    needsFlag = false;
  pos += 2;
  for (;;) {
    if (pos >= srcLength) invalid();
    const ch = fromCodePoint(nextCodePoint());
    if (ch === ':' || ch === ')') {
      if (needsFlag) invalid();
      if (ch === ':') openGroup(-1);
      break;
    }
    if (ch === '-') {
      if (isMinus) invalid();
      isMinus = needsFlag = true;
      continue;
    }
    const flag = GROUP_FLAGS[ch] ?? invalid(),
      // ONE_LINE is the opposite of m.
      isSet = isMinus === (flag === ONE_LINE);
    newFlags = isSet ? newFlags | flag : newFlags & ~flag;
    needsFlag = false;
  }
  flags = newFlags;
}

/** A number in {n,m}, -1 if there is none or one that is written with a leading zero. */
function parseRepeatCount() {
  const start = pos;
  let value = 0;
  for (; isDigit(src.charCodeAt(pos)); pos++) {
    if (value >= 1e8) return -1;
    value = value * 10 + src.charCodeAt(pos) - 48;
  }
  const digits = pos - start;
  return !digits || (digits > 1 && src.charCodeAt(start) === 48) ? -1 : value;
}

/**
 * Whether the counts of nested repetitions multiplied together exceed MAX_REPEAT somewhere in a
 * tree. Not recursive, because nothing limits its depth yet.
 */
function repeatsTooOften(root) {
  const nodes = [root],
    budgets = [MAX_REPEAT];
  while (nodes.length) {
    const node = nodes.pop();
    let budget = budgets.pop();
    if (node.op === OP_REPEAT) {
      const count = node.max < 0 ? node.min : node.max;
      if (count > 0) budget = Math.floor(budget / count);
      if (!budget) return true;
    }
    if (node.subs)
      for (const sub of node.subs) {
        nodes.push(sub);
        budgets.push(budget);
      }
  }
  return false;
}

/** The op of * + and ? by its character code. */
const starPlusQuestOp = (c) => (c === 42 ? OP_STAR : c === 43 ? OP_PLUS : OP_QUEST);

/**
 * * + ? or {n,m} with an optional "?" for the item before it. Returns where the operator starts,
 * for the error about a doubled operator, or -1 for a "{" that is only a literal.
 */
function parseRepetition(operator, lastRepeatStart) {
  const start = pos,
    isCounted = operator === OPEN_BRACE;
  let min = 0,
    max = 0;
  pos++;
  if (isCounted) {
    min = max = parseRepeatCount();
    let isValid = min >= 0;
    if (isValid && src.charCodeAt(pos) === COMMA) {
      pos++;
      if (src.charCodeAt(pos) === CLOSE_BRACE) max = -1;
      else isValid = (max = parseRepeatCount()) >= 0;
    }
    if (!isValid || src.charCodeAt(pos) !== CLOSE_BRACE) {
      pos = start + 1;
      pushLiteral(OPEN_BRACE);
      return -1;
    }
    pos++;
  }
  let repeatFlags = flags;
  if (src.charCodeAt(pos) === QUESTION_MARK) {
    pos++;
    repeatFlags ^= NON_GREEDY;
  }

  if (lastRepeatStart >= 0) fail('bad repetition operator', src.slice(lastRepeatStart, pos));
  if (min > MAX_REPEAT || max > MAX_REPEAT || (max >= 0 && max < min))
    fail('invalid repetition size', src.slice(start, pos));
  const items = frame.items,
    last = items.length - 1;
  if (last < 0) fail('no argument for repetition operator', src.slice(start, pos));
  const sub = items[last];
  if (!isCounted) {
    items[last] = starPlusQuest(starPlusQuestOp(operator), sub, repeatFlags);
    return start;
  }
  items[last] = tree(OP_REPEAT, repeatFlags, [sub], min, max);
  if (sub.subs && (min >= 2 || max >= 2) && repeatsTooOften(items[last]))
    fail('invalid repetition size', src.slice(start, pos));
  const isSmall =
    sub.op === OP_LITERAL || (sub.op === OP_CLASS && sub.ranges.length <= UNCHECKED_CLASS);
  if (!isSmall || Math.max(min, max) > UNCHECKED_COUNT || ++countedRepeats > UNCHECKED_REPEATS)
    needsSizeCheck = true;
  return start;
}

function parseBackslash() {
  switch (src.charCodeAt(pos + 1)) {
    case 98: // \b
      frame.items.push(WORD_BOUNDARY_NODE);
      break;
    case 66: // \B
      frame.items.push(NO_WORD_BOUNDARY_NODE);
      break;
    case 65: // \A
      frame.items.push(BEGIN_TEXT_NODE);
      break;
    case 122: // \z
      frame.items.push(END_TEXT_NODE);
      break;
    case 67: // \C
      frame.items.push(ANY_BYTE_NODE);
      break;
    case 100: // \d \D \s \S \w \W
    case 68:
    case 115:
    case 83:
    case 119:
    case 87:
      frame.items.push(perlClass(src[pos + 1]));
      break;
    case 112: // \p \P
    case 80:
      frame.items.push(classNode(parseUnicodeClass()));
      return;
    case 81: // \Q
      parseQuoted();
      return;
    default:
      pushLiteral(parseEscape());
      return;
  }
  pos += 2;
}

/** \Q...\E, or everything up to the end of the pattern. */
function parseQuoted() {
  for (pos += 2; pos < srcLength; pushLiteral(nextCodePoint()))
    if (src.startsWith('\\E', pos)) {
      pos += 2;
      return;
    }
}

/**
 * Parses a pattern in RE2 syntax. Returns {re, groupCount, groupNames, needsSizeCheck,
 * properties}; throws a SyntaxError with the message of the original for a pattern it would
 * reject. needsSizeCheck asks the caller for tooLarge(re), properties is for expandInternalSource.
 */
function parse(pattern, initialFlags) {
  const n = pattern.length;
  src = pattern;
  srcLength = n;
  pos = 0;
  flags = initialFlags;
  captureCount = 0;
  captureNames = null;
  frame = newFrame(0);
  frameStack = [];
  isTooDeep = false;
  isPosixEndAhead = true;
  properties = [];
  needsSizeCheck = n > UNCHECKED_LENGTH;
  countedRepeats = 0;
  unicodeRangeCount = 0;
  let lastRepeatStart = -1;
  try {
    while (pos < n) {
      let repeatStart = -1,
        c = pattern.charCodeAt(pos);
      switch (c) {
        default:
          if (c < 128) {
            // A whole run of plain characters, without a dispatch for each of them.
            const nodes = asciiNodes(),
              items = frame.items;
            let at = pos;
            do items.push(nodes[c]);
            while (++at < n && (c = pattern.charCodeAt(at)) < 128 && !IS_OPERATOR[c]);
            pos = at;
          } else pushLiteral(nextCodePoint());
          break;
        case 40: // (
          if (pattern.charCodeAt(pos + 1) === QUESTION_MARK) parsePerlGroup();
          else {
            openGroup(initialFlags & NEVER_CAPTURE ? -1 : ++captureCount);
            pos++;
          }
          break;
        case 124: // |
          (frame.alternatives ??= []).push(closeConcat(frame.items));
          frame.items = [];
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
    const re = isTooDeep ? null : closeFrame(frame);
    if (!re || (n > LONG_PATTERN && deeperThan(re, MAX_TREE_DEPTH)))
      fail('pattern nests too deeply');
    return { re, groupCount: captureCount, groupNames: captureNames, needsSizeCheck, properties };
  } finally {
    src = '';
    frame = frameStack = captureNames = properties = null;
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

// ---- the quick matcher -------------------------------------------------------------------------

/** The code point at i, U+FFFD for half of a surrogate pair. */
const codePointAt = (s, i) => {
  const c = s.charCodeAt(i);
  if (c < 0xd800 || c > 0xdfff) return c;
  const codePoint = s.codePointAt(i);
  return codePoint > 0xffff ? codePoint : 0xfffd;
};

const isInsidePair = (s, i) =>
  (s.charCodeAt(i) & 0xfc00) === 0xdc00 && (s.charCodeAt(i - 1) & 0xfc00) === 0xd800;

/** What a match begins with: a string (literal), one character of a set (ranges), or null. */
function firstCharHint(node) {
  while (node.op === OP_CAPTURE || node.op === OP_PLUS || (node.op === OP_REPEAT && node.min >= 1))
    node = node.subs[0];
  if (node.op === OP_CONCAT) {
    const { subs } = node,
      first = subs[0].op === OP_WORD_BOUNDARY ? 1 : 0;
    let prefix = '';
    for (let i = first; i < subs.length; i++) {
      let item = subs[i];
      while (item.op === OP_CAPTURE) item = item.subs[0];
      if (item.op !== OP_LITERAL || item.codePoint >= 0xd800) break;
      prefix += fromCharCode(item.codePoint);
    }
    return prefix ? { literal: prefix, ranges: null } : firstCharHint(subs[first]);
  }
  if (node.op === OP_LITERAL && node.codePoint < 0xd800)
    return { literal: fromCharCode(node.codePoint), ranges: null };
  if (node.op === OP_CLASS && node.ranges.length <= 32)
    return { literal: null, ranges: node.ranges };
  if (node.op === OP_ALTERNATE && node.subs.length <= 8) {
    const ranges = [];
    for (const sub of node.subs) {
      const hint = firstCharHint(sub);
      if (!hint) return null;
      if (hint.literal === null) ranges.push(...hint.ranges);
      else {
        const c = hint.literal.charCodeAt(0);
        ranges.push(c, c);
      }
    }
    return { literal: null, ranges: normalizeRanges(ranges) };
  }
  return null;
}

/**
 * Whether quickExec has to leave a tree to the real matchers: for \C, for a loop around something
 * that can be empty, and for \B in a pattern that can match nothing.
 */
function isTooSubtle(node, patternCanBeEmpty) {
  const { op, subs } = node;
  if (op === OP_ANY_BYTE) return true;
  if (op === OP_NO_WORD_BOUNDARY) return patternCanBeEmpty;
  if (subs === null) return false;
  if (isRepeat(op) && canBeEmpty(subs[0])) return true;
  for (const sub of subs) if (isTooSubtle(sub, patternCanBeEmpty)) return true;
  return false;
}

// What quickExec needs to know about a tree. Trees are immutable, so it is worked out once and
// kept on the root: a WeakMap costs more than it saves for a pattern that is used only once.
function quickInfo(re) {
  const anchored = anchoredAtStart(re);
  return (re._quickInfo = {
    unsupported: isTooSubtle(re, canBeEmpty(re)),
    anchored,
    hint: anchored ? null : firstCharHint(re),
    startsWithWordBoundary: re.op === OP_CONCAT && re.subs[0].op === OP_WORD_BOUNDARY,
  });
}

/** The first position from start on where a match can begin according to the hint, or -1. */
function nextCandidate({ hint, startsWithWordBoundary }, subject, start) {
  if (hint.literal !== null) return subject.indexOf(hint.literal, start);
  for (; start < subject.length; start++) {
    const isBoundary =
      !startsWithWordBoundary ||
      isWordChar(subject.charCodeAt(start - 1)) !== isWordChar(subject.charCodeAt(start));
    if (isBoundary && hasCodePoint(hint.ranges, codePointAt(subject, start))) return start;
  }
  return -1;
}

const QUICK_EXEC_MAX_LENGTH = 128,
  QUICK_EXEC_STEPS = 300,
  QUICK_EXEC_MAX_REPEAT = 256;

// What the matchers in quickExec return if it is not the end of a match.
const NO_MATCH = -1,
  GIVE_UP = -2,
  NOT_AN_ATOM = -3;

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
  const captures = new Array(2 * captureCount + 2).fill(-1);
  let budget = QUICK_EXEC_STEPS;

  /** The end of a single character or an assertion at a position. */
  const matchAtom = (node, at) => {
    const op = node.op;
    if (op === OP_LITERAL || op === OP_CLASS) {
      if (at >= n) return NO_MATCH;
      const c = codePointAt(subject, at),
        isHit = op === OP_LITERAL ? c === node.codePoint : hasCodePoint(node.ranges, c);
      return isHit ? at + (c > 0xffff ? 2 : 1) : NO_MATCH;
    }
    let holds;
    if (op === OP_EMPTY) holds = true;
    else if (op === OP_NO_MATCH) holds = false;
    else if (op === OP_BEGIN_TEXT) holds = !at;
    else if (op === OP_END_TEXT) holds = at === n;
    else if (op === OP_BEGIN_LINE) holds = !at || subject.charCodeAt(at - 1) === 10;
    else if (op === OP_END_LINE) holds = at === n || subject.charCodeAt(at) === 10;
    else if (op === OP_WORD_BOUNDARY || op === OP_NO_WORD_BOUNDARY) {
      const isBoundary =
        isWordChar(subject.charCodeAt(at - 1)) !== isWordChar(subject.charCodeAt(at));
      holds = isBoundary === (op === OP_WORD_BOUNDARY);
    } else return NOT_AN_ATOM;
    return holds ? at : NO_MATCH;
  };

  // Every matcher gets the rest of the pattern as a function, next(end). Backtracking is to call
  // it again with another end as long as it returns NO_MATCH.
  const matchNode = (node, at, next) => {
    if (--budget < 0) return GIVE_UP;
    const atomEnd = matchAtom(node, at);
    if (atomEnd !== NOT_AN_ATOM) return atomEnd === NO_MATCH ? NO_MATCH : next(atomEnd);
    if (node.op === OP_CONCAT) return matchItems(node.subs, 0, at, next);
    if (node.op === OP_CAPTURE) return matchCapture(node, at, next);
    if (node.op !== OP_ALTERNATE) return matchRepeat(node, at, next);
    for (const alt of node.subs) {
      const result = matchNode(alt, at, next);
      if (result !== NO_MATCH) return result;
    }
    return NO_MATCH;
  };
  const matchItems = (items, i, at, next) => {
    for (; i < items.length; i++) {
      const end = matchAtom(items[i], at);
      if (end === NO_MATCH) return NO_MATCH;
      if (end === NOT_AN_ATOM)
        return matchNode(items[i], at, (after) => matchItems(items, i + 1, after, next));
      at = end;
    }
    return next(at);
  };
  const matchCapture = (node, at, next) => {
    const slot = node.min * 2,
      oldStart = captures[slot],
      oldEnd = captures[slot + 1];
    captures[slot] = at;
    const result = matchNode(node.subs[0], at, (end) => {
      captures[slot + 1] = end;
      const rest = next(end);
      if (rest === NO_MATCH) captures[slot + 1] = oldEnd;
      return rest;
    });
    if (result === NO_MATCH) {
      captures[slot] = oldStart;
      captures[slot + 1] = oldEnd;
    }
    return result;
  };
  const matchRepeat = (node, at, next) => {
    const sub = node.subs[0],
      [min, max] = repeatBounds(node),
      limit = max < 0 ? QUICK_EXEC_MAX_REPEAT : max;
    if (node.flags & NON_GREEDY) {
      const lazy = (count, here) => {
        if (count >= min) {
          const result = next(here);
          if (result !== NO_MATCH) return result;
        }
        if (count >= limit) return NO_MATCH;
        return matchNode(sub, here, (end) => (end === here ? GIVE_UP : lazy(count + 1, end)));
      };
      return lazy(0, at);
    }
    if (sub.op === OP_LITERAL || sub.op === OP_CLASS) {
      // All characters first, then back one by one.
      const ends = [at];
      while (ends.length <= limit) {
        const end = matchAtom(sub, ends[ends.length - 1]);
        if (end === NO_MATCH) break;
        ends.push(end);
      }
      for (let count = ends.length - 1; count >= min; count--) {
        const result = next(ends[count]);
        if (result !== NO_MATCH) return result;
      }
      return NO_MATCH;
    }
    const greedy = (count, here) => {
      if (count < limit) {
        const result = matchNode(sub, here, (end) =>
          end === here ? GIVE_UP : greedy(count + 1, end),
        );
        if (result !== NO_MATCH) return result;
      }
      return count >= min ? next(here) : NO_MATCH;
    };
    return greedy(0, at);
  };

  const anchored = sticky || info.anchored;
  for (let start = from; start <= n; start++) {
    if (info.hint && !anchored) {
      start = nextCandidate(info, subject, start);
      if (start < 0) return null;
    }
    if (start > from && isInsidePair(subject, start)) continue;
    const end = matchNode(re, start, (end) => end);
    if (end === GIVE_UP) return;
    if (end !== NO_MATCH) {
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
  DEFAULT_INST_LIMIT = instLimit(((8 << 20) * 2) / 3);

const classSizeByText = new Map(),
  CLASS_SIZE_CACHE_SIZE = 256,
  classSizeByRanges = new WeakMap();

/** {insts, leaves, nops, lists} of a class, see buildClassProg and flattenClassProg. */
function classProgSize(ranges) {
  let size = classSizeByRanges.get(ranges);
  if (size) return size;
  const text = ranges.join();
  size = classSizeByText.get(text);
  if (!size) {
    const prog = buildClassProg(ranges);
    size = { insts: prog.count, ...flattenClassProg(prog) };
    if (classSizeByText.size < CLASS_SIZE_CACHE_SIZE) classSizeByText.set(text, size);
  }
  classSizeByRanges.set(ranges, size);
  return size;
}

/**
 * The instructions the original compiles for a class: {insts, root, count}. An instruction either
 * matches a byte in lo..hi and goes on at `out`, or it is a fork to `out` and `out1`. They refer
 * to each other by index; index 0 is the end. count leaves out those that lost their use.
 */
function buildClassProg(ranges) {
  const insts = [{ isFork: false, lo: 0, hi: 0, out: 0, out1: 0 }],
    sharedByKey = new Map(),
    shared = new Set();
  let count = 0,
    root = 0;
  const byteRange = (lo, hi, out) => {
    count++;
    return insts.push({ isFork: false, lo, hi, out, out1: 0 }) - 1;
  };
  // Instructions behind a varying byte are shared between all sequences with the same end.
  const sharedByteRange = (lo, hi, out) => {
    const key = out * 65536 + lo * 256 + hi;
    let id = sharedByKey.get(key);
    if (id === undefined) {
      id = byteRange(lo, hi, out);
      sharedByKey.set(key, id);
      shared.add(id);
    }
    return id;
  };
  const isSameByte = (a, b) =>
    !insts[a].isFork && insts[a].lo === insts[b].lo && insts[a].hi === insts[b].hi;

  // Adds a sequence to a tree of forks. The ranges come in order, so only the sequence added last
  // can have the same first byte. It is out1 of the topmost fork; then the rests are merged.
  const merge = (top, id) => {
    const fork = insts[top].isFork ? insts[top] : null;
    let last = fork ? fork.out1 : top;
    if (!isSameByte(last, id)) {
      count++;
      return insts.push({ isFork: true, lo: 0, hi: 0, out: top, out1: id }) - 1;
    }
    if (shared.has(last)) {
      // Others use it as well: change a copy.
      last = byteRange(insts[last].lo, insts[last].hi, insts[last].out);
      if (fork) fork.out1 = last;
      else top = last;
    }
    if (!shared.has(id)) count--;
    insts[last].out = merge(insts[last].out, insts[id].out);
    return top;
  };
  const addSequence = (id) => {
    root = root ? merge(root, id) : id;
  };
  const addRange = (length, lo, hi) => {
    if (length < 0) {
      // Everything outside ASCII, where the continuation bytes are always shared.
      const last = byteRange(0x80, 0xbf, 0);
      addSequence(byteRange(0xc2, 0xdf, last));
      const lastTwo = byteRange(0x80, 0xbf, last);
      addSequence(byteRange(0xe0, 0xef, lastTwo));
      addSequence(byteRange(0xf0, 0xf4, byteRange(0x80, 0xbf, lastTwo)));
      return;
    }
    let id = 0;
    for (let i = length - 1; i >= 0; i--) {
      const x = utf8Byte(lo, i, length),
        y = utf8Byte(hi, i, length),
        isShared = length > 1 && (i === length - 1 || (x < y && i > 0));
      id = isShared ? sharedByteRange(x, y, id) : byteRange(x, y, id);
    }
    addSequence(id);
  };

  // If a class has both cases of all its ASCII letters, A-Z are left to a flag of the instructions.
  let isFoldClosed = true;
  for (let c = 65; c <= 90 && isFoldClosed; c++)
    isFoldClosed = hasCodePoint(ranges, c) === hasCodePoint(ranges, c + 32);
  for (let i = 0; i < ranges.length; i += 2) {
    const isCapitals = ranges[i] >= 65 && ranges[i + 1] <= 90;
    if (!(isFoldClosed && isCapitals)) splitUtf8Range(ranges[i], ranges[i + 1], addRange);
  }
  return { insts, root, count };
}

/**
 * How the instructions of a class come out when the original flattens the program into lists: all
 * the byte ranges that can be reached through forks from one point make a list (`leaves` counts
 * them), and a jump to the start of another list takes a no-op.
 */
function flattenClassProg({ insts, root }) {
  const listStarts = new Set([0, root]),
    forksTo = new Map(), // instruction -> the forks that lead to it
    seen = new Set([0]),
    todo = [root];
  while (todo.length) {
    const id = todo.pop();
    if (seen.has(id)) continue;
    seen.add(id);
    const { isFork, out, out1 } = insts[id];
    if (!isFork) {
      listStarts.add(out);
      todo.push(out);
      continue;
    }
    for (const target of [out, out1]) {
      const forks = forksTo.get(target);
      if (forks) forks.push(id);
      else forksTo.set(target, [id]);
      todo.push(target);
    }
  }

  const listFrom = (first) => {
    const list = new Set(),
      stack = [first];
    while (stack.length) {
      const id = stack.pop();
      if (list.has(id)) continue;
      list.add(id);
      const goesOn = insts[id].isFork && (id === first || !listStarts.has(id));
      if (goesOn) stack.push(insts[id].out, insts[id].out1);
    }
    return list;
  };
  // What two lists would contain becomes a list of its own.
  for (const first of [...listStarts].sort((x, y) => y - x)) {
    const list = listFrom(first);
    for (const id of list)
      if (!listStarts.has(id) && forksTo.get(id)?.some((fork) => !list.has(fork)))
        listStarts.add(id);
  }
  let leaves = 0,
    nops = 0;
  for (const first of listStarts)
    if (first)
      for (const id of listFrom(first)) {
        if (id !== first && listStarts.has(id)) nops++;
        else if (!insts[id].isFork) leaves++;
      }
  return { leaves, nops, lists: listStarts.size - 1 };
}

/** The number of instructions of the program for a tree. */
function progSize(node) {
  const { op, subs, min, max } = node;
  switch (op) {
    case OP_NO_MATCH:
      return 0;
    case OP_LITERAL:
      return utf8Length(node.codePoint);
    case OP_CLASS:
      return classProgSize(node.ranges).insts;
    case OP_CONCAT:
    case OP_ALTERNATE: {
      let size = op === OP_ALTERNATE ? subs.length - 1 : 0;
      for (const sub of subs) size += progSize(sub);
      return size;
    }
    case OP_STAR:
      return progSize(subs[0]) + (canBeEmpty(subs[0]) ? 2 : 1);
    case OP_PLUS:
    case OP_QUEST:
      return progSize(subs[0]) + 1;
    case OP_CAPTURE:
      return progSize(subs[0]) + 2;
    case OP_REPEAT: {
      const size = progSize(subs[0]);
      return max < 0 ? size * Math.max(min, 1) + 1 : size * max + max - min;
    }
    default:
      return 1;
  }
}

/** A cheap upper bound on progSize; only trees above it are measured exactly. */
function progSizeBound(node) {
  let size = node.op === OP_CLASS ? classSizeBound(node.ranges) : 4;
  if (node.subs) for (const sub of node.subs) size += progSizeBound(sub);
  return node.op === OP_REPEAT ? size * Math.max(node.min, node.max, 1) + 2 : size;
}

const FOLDED_K = [75, 75, 107, 107, KELVIN_SIGN, KELVIN_SIGN],
  FOLDED_S = [83, 83, 115, 115, LONG_S, LONG_S];

function classSizeBound(ranges) {
  const last = ranges[ranges.length - 1];
  if (last < 0x80) return ranges.length;
  // Only these folded letters get the shortcut: a range may split into many UTF-8 sequences.
  if (sameRanges(ranges, FOLDED_K) || sameRanges(ranges, FOLDED_S)) return 6;
  return 16 * ranges.length;
}

const tooLarge = (node) =>
  progSizeBound(node) > DEFAULT_INST_LIMIT && progSize(coalesce(node)) + 4 > DEFAULT_INST_LIMIT;

const isStar = (node) =>
  node.op === OP_STAR || (node.op === OP_REPEAT && !node.min && node.max < 0);

// The size of a tree that cannot match: nothing is compiled for it.
const NO_SIZE = { insts: 0, nops: 0, lists: 0 };

/** The size of the flattened program for a tree: {insts, nops, lists}, NO_SIZE if none can match. */
function flatSize(node) {
  const { op, subs } = node;
  if (op === OP_NO_MATCH) return NO_SIZE;
  if (op === OP_EMPTY || (op === OP_REPEAT && !node.max)) return { insts: 1, nops: 0, lists: 0 };
  if (op === OP_CLASS) {
    const { leaves, nops, lists } = classProgSize(node.ranges);
    return { insts: leaves + nops, nops, lists };
  }
  if (!subs) {
    const size = progSize(node);
    return { insts: size, nops: 0, lists: size };
  }

  const sizes = subs.map(flatSize),
    isOptional = op === OP_STAR || op === OP_QUEST || (op === OP_REPEAT && !node.min),
    cannotMatch =
      op === OP_ALTERNATE
        ? sizes.every((size) => size === NO_SIZE)
        : !isOptional && sizes.includes(NO_SIZE);
  if (cannotMatch) return NO_SIZE;

  const total = { insts: isStarPlusQuest(op) ? 1 : 0, nops: 0, lists: 0 };
  for (const size of sizes) {
    total.insts += size.insts;
    total.nops += size.nops;
    total.lists += size.lists;
  }
  if (op === OP_ALTERNATE) {
    const stars = subs.filter(isStar).length;
    total.insts += stars;
    total.nops += stars;
    total.lists += stars - (subs.length - 1);
  }
  if (op !== OP_REPEAT) return total;
  const times = Math.max(node.min, node.max, 1);
  return { insts: total.insts * times, nops: total.nops * times, lists: total.lists * times };
}

/** Factor prefixes in the same order when sizing a set and when compiling it. */
function patternOrder(sources) {
  return sources
    .map((_, i) => i)
    .sort((a, b) => {
      if (sources[a] === sources[b]) return 0;
      return sources[a] < sources[b] ? -1 : 1;
    });
}

/** Whether a set of these patterns exceeds maxMem, as the original would find when it compiles. */
function setTooLarge(sources, trees, anchor, maxMem, Alphabet) {
  // The DFA of the original needs a fixed part, its program with work space for it, a stack for
  // the no-ops, and room for 20 states.
  const memory = (insts, nops, lists, byteClasses) =>
    596 + (insts > 512 ? 24 : 26) * insts + 4 * nops + 20 * (28 + 8 * byteClasses + 4 * lists);
  let bound = 8;
  for (const t of trees) bound += progSizeBound(t) + 2;
  if (memory(bound, bound, bound, 256) <= maxMem) return false;

  const order = patternOrder(sources),
    ending = anchor === 'both' ? [END_TEXT_NODE, EMPTY_NODE] : [EMPTY_NODE],
    alts = order.map((i) => tree(OP_CONCAT, 0, flattenConcats([trees[i], ...ending]))),
    all = alts.length
      ? coalesce(alternate(alts) ?? tree(OP_ALTERNATE, 0, alts))
      : leaf(OP_NO_MATCH, 0);
  if (progSize(all) + 4 > instLimit(maxMem)) return true;

  const { insts, nops, lists } = flatSize(all),
    startInsts = anchor === 'unanchored' ? 2 : 1,
    matchLists = Math.max(alts.length, 1),
    needed = (byteClasses) => memory(insts + startInsts, nops, lists + matchLists, byteClasses);
  // The number of byte classes takes work to find out, so first try the least and the most.
  if (needed(1) > maxMem) return true;
  if (needed(256) <= maxMem) return false;
  const alphabet = new Alphabet();
  addToAlphabet(alphabet, toBytePattern(all));
  alphabet.build();
  return needed(alphabet.classCount) > maxMem;
}

function addToAlphabet(alphabet, node) {
  if (node.op === OP_LITERAL) alphabet.add([node.codePoint, node.codePoint]);
  else if (node.op === OP_CLASS) alphabet.add(node.ranges);
  if (node.subs) for (const sub of node.subs) addToAlphabet(alphabet, sub);
}

module.exports = {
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
  convertAll,
  coalesce,
  groupAlternatives,
  simplify,
  parse,
  quickExec,
  progSize,
  progSizeBound,
  tooLarge,
  patternOrder,
  setTooLarge,

  MAX_CARRIER,
  utf8Length,
  utf8Byte,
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
};
