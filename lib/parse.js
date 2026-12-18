'use strict';

const { isAnyArrayBuffer } = require('node:util').types;

const { Buffer } = require('node:buffer');

const MAX_CODE_POINT = 0x10ffff;

const MAX_REPEAT = 1000;

const WORD_RANGES = [48, 57, 65, 90, 95, 95, 97, 122],
  DIGIT_RANGES = [48, 57],
  SPACE_RANGES = [9, 10, 12, 13, 32, 32];
const isHexDigit = (c) => (c ^ 48) <= 9 || ((c | 32) - 97) >>> 0 <= 5,
  isWordChar = (c) => ((c | 32) - 97) >>> 0 <= 25 || (c - 48) >>> 0 <= 9 || c === 95;
const fromCharCode = String.fromCharCode,
  fromCodePoint = String.fromCodePoint;

let tables, allCodePoints, runEnds, newCodePointRanges, foldTable, categoryByLongName;
const unicodeSetCache = new Map();
const loadTables = () => (tables ??= require('./tables.js')),
  unpack = (distances) => {
    let at = 0;
    return distances.map((d) => (at += d));
  },
  newCodePoints = () => (newCodePointRanges ??= unpack(loadTables().n));
const v8Knows = (property) => {
  try {
    RegExp(`\\p{${property}}`, 'u');
    return 1;
  } catch {
    return 0;
  }
};

function v8Ranges(classBody) {
  if (!allCodePoints) {
    const runs = unpack(loadTables().r),
      units = [];
    runEnds = new Map();
    for (let c = 0, run = 0; c <= MAX_CODE_POINT; c++) {
      const offset = c - 0x10000;
      if (offset < 0) units.push(c);
      else units.push(0xd800 | (offset >> 10), 0xdc00 | (offset & 1023));
      if (c === runs[run]) {
        runEnds.set(c, runs[run + 1]);
        c = runs[run + 1];
        run += 2;
      }
    }
    allCodePoints = Buffer.from(Uint16Array.from(units).buffer).toString('utf16le');
  }
  const re = RegExp(`[${classBody}]+`, 'gv'),
    ranges = [];
  for (let m; (m = re.exec(allCodePoints));) {
    const end = re.lastIndex,
      lastUnit = allCodePoints.charCodeAt(end - 1),
      last = lastUnit >> 10 === 55 ? allCodePoints.codePointAt(end - 2) : lastUnit;
    ranges.push(allCodePoints.codePointAt(m.index), runEnds.get(last) ?? last);
  }
  return ranges;
}

function v8Property(kind, name, t) {
  if (!/^\w+$/.test(name)) return null;
  if (kind === 'x') return !t.x.includes(name) && v8Knows('scx=' + name) ? 'scx=' + name : null;
  if (kind === 'b')
    return !t.x.includes(name) && v8Knows(name) && !v8Knows('gc=' + name) ? name : null;
  if (name.length < 3 && v8Knows('gc=' + name)) {
    if (name === 'Cn' || name === 'LC') return null;

    return name === 'C' ? 'C}--\\p{Cn' : 'gc=' + name;
  }
  return (name.length !== 4 || t.w.includes(name)) && !t.e.includes(name) && v8Knows('sc=' + name)
    ? 'sc=' + name
    : null;
}

function unicodeSet(kind, name) {
  const key = kind + name;
  if (unicodeSetCache.has(key)) return unicodeSetCache.get(key);
  const t = loadTables(),
    property = v8Property(kind, name, t);
  let ranges;
  if (property !== null) {
    ranges = v8Ranges(`\\p{${property}}`);
    if (kind === 'g') {
      ranges = intersectRanges(ranges, negateRanges(newCodePoints()));
      const fix = t.c[name];
      if (fix)
        ranges = intersectRanges(normalizeRanges(ranges.concat(fix[0])), negateRanges(fix[1]));
    }
  }
  unicodeSetCache.set(key, ranges);
  return ranges;
}

function caseFoldTable() {
  if (!foldTable) foldTable = encodeFoldOrbits(foldOrbits());
  return foldTable;
}

function foldOrbits() {
  const added = newCodePoints(),
    pairMatches = /^(.)\1$/iu,
    parent = new Map(),
    find = (x) => {
      for (let y; (y = parent.get(x)) !== x;) x = y;
      return x;
    },
    cased = v8Ranges('\\p{CWCM}'),
    byCaseForm = new Map();

  for (let i = 0; i < cased.length; i += 2)
    for (let c = cased[i]; c <= cased[i + 1]; c++) {
      const s = fromCodePoint(c);
      if (!hasCodePoint(added, c))
        for (const form of [s, s.toLowerCase(), s.toUpperCase()])
          byCaseForm.has(form) ? byCaseForm.get(form).push(c) : byCaseForm.set(form, [c]);
    }
  for (const group of byCaseForm.values())
    for (const x of group)
      for (const y of group)
        if (x < y && pairMatches.test(fromCodePoint(x) + fromCodePoint(y))) {
          parent.has(x) || parent.set(x, x);
          parent.has(y) || parent.set(y, y);
          parent.set(find(x), find(y));
        }
  const orbits = new Map();
  for (const x of parent.keys()) {
    const root = find(x);
    orbits.has(root) ? orbits.get(root).push(x) : orbits.set(root, [x]);
  }
  return orbits;
}

function encodeFoldOrbits(orbits) {
  const steps = [],
    table = [];
  for (const members of orbits.values()) {
    members.sort((a, b) => a - b);
    members.forEach((c, i) => steps.push([c, members[(i + 1) % members.length] - c]));
  }
  steps.sort((a, b) => a[0] - b[0]);
  for (const [c, step] of steps) {
    const delta = step * step === 1 && c & 1 ? -step : step,
      n = table.length;
    if (n && table[n - 2] === c - 1 && table[n - 1] === delta) table[n - 2] = c;
    else table.push(c, c, delta);
  }
  return table;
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

function simpleFold(c) {
  if (c < 128)
    return c === 107 ? 0x212a : c === 115 ? 0x17f : ((c | 32) - 97) >>> 0 <= 25 ? c ^ 32 : c;
  const table = caseFoldTable(),
    i = foldTableIndex(c);
  if (i >= table.length || c < table[i]) return c;
  const delta = table[i + 2];
  return delta === 1 ? c ^ 1 : delta === -1 ? ((c + 1) ^ 1) - 1 : c + delta;
}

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

  const packed = [];
  for (let i = 0; i < n; i += 2) packed.push(ranges[i] * 0x200000 + ranges[i + 1]);
  packed.sort((x, y) => x - y);
  const out = [];
  for (const v of packed) {
    const hi = v % 0x200000,
      lo = (v - hi) / 0x200000,
      z = out.length;
    if (z && lo <= out[z - 1] + 1) {
      if (hi > out[z - 1]) out[z - 1] = hi;
    } else out.push(lo, hi);
  }
  return out;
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

function foldRanges(ranges) {
  ranges = normalizeRanges(ranges);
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
        if (upperLo <= 75 && 75 <= upperHi) added.push(0x212a, 0x212a);
        if (upperLo <= 83 && 83 <= upperHi) added.push(0x17f, 0x17f);
      }
      if (lowerLo <= lowerHi) {
        added.push(lowerLo - 32, lowerHi - 32);
        if (lowerLo <= 107 && 107 <= lowerHi) added.push(0x212a, 0x212a);
        if (lowerLo <= 115 && 115 <= lowerHi) added.push(0x17f, 0x17f);
      }
    }
    return added.length ? normalizeRanges(ranges.concat(added)) : ranges;
  }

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
    const next = normalizeRanges(ranges.concat(added));
    if (next.length === ranges.length && next.every((v, i) => v === ranges[i])) break;
    ranges = next;
    todo = normalizeRanges(added);
  }
  return ranges;
}

const CATEGORY_LONG_NAMES =
  'Uppercase0 Lu Lowercase0 Ll Titlecase0 Lt Cased0 LC Modifier0 Lm Other0 Lo Letter L Nonspacing1 Mn Spacing1 Mc Enclosing1 Me Mark M Decimal2 Nd Letter2 Nl Other2 No Number N Connector3 Pc Dash3 Pd Open3 Ps Close3 Pe Initial3 Pi Final3 Pf Other3 Po Punctuation P Math4 Sm Currency4 Sc Modifier4 Sk Other4 So Symbol S Space5 Zs Line5 Zl Paragraph5 Zp Separator Z Control Cc Format Cf Surrogate Cs Private_Use Co Unassigned Cn Other C';
const CATEGORY_SUFFIXES = ['_Letter', '_Mark', '_Number', '_Punctuation', '_Symbol', '_Separator'];

const stripPrefix = (s, long, short) =>
  s.startsWith(long) && s.length > long.length
    ? s.slice(long.length)
    : s.startsWith(short) && s.length > short.length
      ? s.slice(short.length)
      : null;

function rangesSyntax(ranges, negated, inClass) {
  let s = '';
  const list = inClass && negated ? negateRanges(ranges) : ranges;
  for (let i = 0; i < list.length; i += 2) {
    const lo = `\\x{${list[i].toString(16).toUpperCase()}}`;
    s += list[i] === list[i + 1] ? lo : `${lo}-\\x{${list[i + 1].toString(16).toUpperCase()}}`;
  }
  return inClass ? s : (negated ? '[^' : '[') + s + ']';
}

function translateProperty(name, negated, inClass) {
  const extensionsOf = stripPrefix(name, 'Script_Extensions=', 'scx=');
  let ranges = extensionsOf === null ? undefined : unicodeSet('x', extensionsOf);
  if (ranges) return rangesSyntax(ranges, negated, inClass);
  name = stripPrefix(name, 'General_Category=', 'gc=') ?? name;
  ranges = unicodeSet('b', name);
  if (ranges) return rangesSyntax(ranges, negated, inClass);
  if (!categoryByLongName) {
    categoryByLongName = Object.create(null);
    const words = CATEGORY_LONG_NAMES.replace(/[0-5]/g, (d) => CATEGORY_SUFFIXES[d]).split(' ');
    for (let i = 0; i < words.length; i += 2) categoryByLongName[words[i]] = words[i + 1];
  }
  name = categoryByLongName[name] ?? stripPrefix(name, 'Script=', 'sc=') ?? name;
  return (negated ? '\\P' : '\\p') + (name.length === 1 && name < '\x80' ? name : `{${name}}`);
}

function translateJsPattern(pattern, multiline = 0) {
  const n = pattern.length;
  if (!n) return '(?:)';
  const prefix = multiline ? '(?m)' : '';
  let out = prefix,
    copiedTo = 0,
    inClass = 0;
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
          replacement = translateProperty(pattern.slice(i + 3, close), escaped === 80, inClass);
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
    } else if (c === 91) inClass = 1;
    else if (c === 93) inClass = 0;
    if (replacement !== null) {
      out += pattern.slice(copiedTo, i) + replacement;
      copiedTo = end;
    }
    i = end;
  }
  return copiedTo ? out + pattern.slice(copiedTo) : prefix + pattern;
}

const printablePattern = (pattern) =>
  pattern.isWellFormed()
    ? pattern
    : Array.from(pattern, (c) => (c.isWellFormed() ? c : '\ufffd\ufffd\ufffd')).join('');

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

const samePiece = (a, b) =>
  a === b ||
  (a.op === b.op &&
    (a.op === OP_LITERAL
      ? a.codePoint === b.codePoint
      : a.op === OP_CLASS
        ? a.ranges === b.ranges ||
          (a.ranges.length === b.ranges.length && a.ranges.every((v, i) => v === b.ranges[i]))
        : a.op === OP_REPEAT
          ? a.min === b.min && a.max === b.max && samePiece(a.subs[0], b.subs[0])
          : isEmptyWidth(a.op) || a.op === OP_ANY_BYTE));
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

function factorAlternatives(alts, depth) {
  if (depth > 100) return null;
  for (let round = 0; round < 2 && alts.length > 1; round++) {
    const out = [];
    for (let i = 0; i < alts.length;) {
      const first = alts[i];
      let prefixLength = 0,
        end = i + 1;
      if (!round) {
        const firstKey =
          first.start < first.items.length ? literalKey(first.items[first.start]) : -1;
        if (firstKey >= 0) {
          prefixLength = 1;
          while (first.start + prefixLength < first.items.length) {
            const key = literalKey(first.items[first.start + prefixLength]);
            if (key < 0 || (key & 1) !== (firstKey & 1)) break;
            prefixLength++;
          }
        }
        for (; prefixLength > 0 && end < alts.length; end++) {
          const other = alts[end];
          let shared = 0;
          while (
            shared < prefixLength &&
            other.start + shared < other.items.length &&
            literalKey(first.items[first.start + shared]) ===
              literalKey(other.items[other.start + shared])
          )
            shared++;
          if (!shared) break;
          prefixLength = shared;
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

const UTF8_LEAD_BITS = [0, 0, 0xc0, 0xe0, 0xf0],
  ANY_BYTE_CLASS = classNode([0, 255]),
  EMPTY_BUFFER = Buffer.alloc(0),
  MAX_CARRIER = 1 << 28,
  INVALID_UTF8 = '\udbff\udbff';

const utf8Byte = (c, i, length) =>
  !i
    ? UTF8_LEAD_BITS[length] | (c >> (6 * (length - 1)))
    : 0x80 | ((c >> (6 * (length - 1 - i))) & 63);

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

function pooled(pool, key, make) {
  if (typeof key !== 'string') key = key.map((n) => pool.get(n)).join('|');
  let node = pool.get(key);
  if (!node) {
    node = make();
    pool.set(key, node);
    pool.set(node, '#' + pool.size);
  }
  return node;
}

function byteSequenceTree(sequences, at, pool) {
  const headsByTail = new Map();
  for (let i = 0; i < sequences.length;) {
    const [lo, hi] = sequences[i][at];
    let end = i + 1;
    while (end < sequences.length && sequences[end][at][0] === lo && sequences[end][at][1] === hi)
      end++;
    const tail =
        at + 1 < sequences[i].length
          ? byteSequenceTree(sequences.slice(i, end), at + 1, pool)
          : null,
      heads = headsByTail.get(tail);
    if (!heads) headsByTail.set(tail, [lo, hi]);
    else heads.push(lo, hi);
    i = end;
  }
  const alts = [];
  for (const [tail, heads] of headsByTail) {
    const ranges = normalizeRanges(heads),
      head = pooled(pool, ranges.join(), () => classNode(ranges));
    alts.push(
      !tail
        ? head
        : pooled(pool, [head, tail], () =>
            tree(OP_CONCAT, 0, [head, ...(tail.op === OP_CONCAT ? tail.subs : [tail])]),
          ),
    );
  }
  return alts.length === 1 ? alts[0] : pooled(pool, alts, () => tree(OP_ALTERNATE, 0, alts));
}

function charsToBytes(node, pool) {
  const ranges = node.ranges ?? [node.codePoint, node.codePoint],
    byLength = [[], [], [], []],
    continuation = [0x80, 0xbf];
  for (let i = 0; i < ranges.length; i += 2)
    splitUtf8Range(ranges[i], ranges[i + 1], (length, lo, hi) => {
      if (length < 0) {
        byLength[1].push([[0xc2, 0xdf], continuation]);
        byLength[2].push([[0xe0, 0xef], continuation, continuation]);
        byLength[3].push([[0xf0, 0xf4], continuation, continuation, continuation]);
      } else if (length === 1) byLength[0].push([[lo, hi]]);
      else {
        const sequence = [];
        for (let k = 0; k < length; k++)
          sequence.push([utf8Byte(lo, k, length), utf8Byte(hi, k, length)]);
        byLength[length - 1].push(sequence);
      }
    });
  const alts = byLength.filter((l) => l.length).map((l) => byteSequenceTree(l, 0, pool));
  return alts.length === 1 ? alts[0] : tree(OP_ALTERNATE, 0, alts);
}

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

const textCarrier = (text) => {
  const bytes = Buffer.from(text, 'utf8');
  return bytes.length === text.length ? text : bytes.toString('latin1');
};

const utf16Width = (b) => (b < 0x80 ? 1 : b < 0xe0 ? 2 : b < 0xf0 ? 3 : 4),
  utf8Width = (b) => (b < 0xc0 ? 1 : b < 0xe0 ? 2 : b < 0xf0 ? 3 : 4);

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

function byteIndex(carrier, utf16Index, from = 0) {
  while (utf16Index > 0 && from < carrier.length) {
    const width = utf8Width(carrier.charCodeAt(from));
    from += width;
    utf16Index -= width === 4 ? 2 : 1;
  }
  return Math.min(from, carrier.length);
}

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

const bytesOf = (carrier) => {
  const n = carrier.length,
    bytes = Buffer.allocUnsafeSlow(n);
  if (n > 40) bytes.latin1Write(carrier, 0, n);
  else for (let i = 0; i < n; i++) bytes[i] = carrier.charCodeAt(i);
  return bytes;
};
const copyOf = (buffer, from, to) => {
  const n = to - from,
    copy = Buffer.allocUnsafeSlow(n);
  if (n > 40) buffer.copy(copy, 0, from, to);
  else for (let i = 0; i < n; i++) copy[i] = buffer[from + i];
  return copy;
};

const FOLDED_ASCII_LETTERS = Array.from({ length: 26 }, (_, i) => {
  const c = i + 97;
  return charClass(
    c === 107
      ? [75, 75, 107, 107, 0x212a, 0x212a]
      : c === 115
        ? [83, 83, 115, 115, 0x17f, 0x17f]
        : [c - 32, c - 32, c, c],
    0,
  );
});
const ASCII_LITERALS = Array.from({ length: 128 }, (_, c) => literal(c, 0)),
  ASCII_FOLDED_LITERALS = Array.from({ length: 128 }, (_, c) => literal(c, FOLD_CASE));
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
const CAPTURE_NAME_CHAR = /[\p{L}\p{Nl}\p{Mn}\p{Mc}\p{Nd}\p{Pc}]/u;

const fail = (message, part) => {
  if (part !== undefined) message += ': ' + printablePattern(part.replace(INVALID_UTF8, ''));
  throw new SyntaxError(message.split('\0', 1)[0]);
};
const failInvalidUtf8 = () => fail('invalid UTF-8'),
  checkUtf8 = (text) => (text.includes(INVALID_UTF8) ? failInvalidUtf8() : text);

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
    ranges = name === 'Any' ? [0, MAX_CODE_POINT] : unicodeSet('g', name);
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
        !CAPTURE_NAME_CHAR.test(fromCodePoint(codePoint)) ||
        hasCodePoint(newCodePoints(), codePoint)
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

let src = '',
  srcLength = 0,
  pos = 0,
  flags = 0,
  captureCount = 0,
  captureNames = null,
  frame = null,
  frameStack = null,
  needsSizeCheck = false,
  countedRepeats = 0;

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
  if (flags & FOLD_CASE) {
    if (c < 128) {
      const lower = c | 32;
      if (lower >= 97 && lower <= 122 && c >= 65) {
        frame.items.push(FOLDED_ASCII_LETTERS[lower - 97]);
        return;
      }
    } else {
      let other = simpleFold(c);
      if (other !== c) {
        const orbit = [c, c];
        for (; other !== c; other = simpleFold(other)) orbit.push(other, other);
        frame.items.push(charClass(normalizeRanges(orbit), 0));
        return;
      }
    }
  }
  frame.items.push(
    c < 128
      ? flags & FOLD_CASE
        ? ASCII_FOLDED_LITERALS[c]
        : ASCII_LITERALS[c]
      : literal(c, flags),
  );
}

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
  return (
    unicodeGroup(name, (flags & FOLD_CASE) !== 0, negated) ??
    fail('invalid character class range', src.slice(start, pos))
  );
}

function classCacheKey(close) {
  if (close <= pos + 1 || close - pos > 24) return null;
  for (let k = pos + 1; k < close; k++) {
    const c = src.charCodeAt(k);
    if (c >= 128 || c === 91 || (c === 92 && src.charCodeAt(k + 1) === 93)) return null;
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
      pos = close + 1;
      return cached;
    }
  }
  pos++;
  let negated = 0,
    isFirst = 1,
    ranges = [],
    done = [];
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
        done.push(...parseUnicodeClass());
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
  if (cacheKey !== null && classCache.size < 512) classCache.set(cacheKey, node);
  return node;
}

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
  needsSizeCheck = n > 4000;
  countedRepeats = 0;
  let lastRepeatStart = -1,
    maxDepth = 0;
  try {
    while (pos < n) {
      let repeatStart = -1;
      const c = pattern.charCodeAt(pos);
      switch (c) {
        default:
          if (c < 128) {
            pos++;
            if (flags & FOLD_CASE) {
              const lower = c | 32;
              frame.items.push(
                lower >= 97 && lower <= 122 && c >= 65
                  ? FOLDED_ASCII_LETTERS[lower - 97]
                  : ASCII_FOLDED_LITERALS[c],
              );
            } else frame.items.push(ASCII_LITERALS[c]);
          } else pushLiteral(nextCodePoint());
          break;
        case 40:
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
        case 124:
          (frame.alternatives ??= []).push(closeConcat(frame));
          pos++;
          break;
        case 41: {
          if (!frameStack.length) fail('unexpected )', pattern);
          let group = closeFrame(frame);
          flags = frame.outerFlags;
          if (frame.capture > 0) group = tree(OP_CAPTURE, 0, [group], frame.capture);
          frame = frameStack.pop();
          frame.items.push(group);
          pos++;
          break;
        }
        case 94:
          frame.items.push(flags & ONE_LINE ? BEGIN_TEXT_NODE : BEGIN_LINE_NODE);
          pos++;
          break;
        case 36:
          frame.items.push(flags & ONE_LINE ? END_TEXT_NODE : END_LINE_NODE);
          pos++;
          break;
        case 46:
          frame.items.push(flags & DOT_NL ? ANY_CHAR : ANY_CHAR_BUT_NL);
          pos++;
          break;
        case 91:
          frame.items.push(parseClass());
          break;
        case 42:
        case 43:
        case 63:
        case 123:
          repeatStart = parseRepetition(c, lastRepeatStart);
          break;
        case 92:
          parseBackslash();
      }
      lastRepeatStart = repeatStart;
    }
    if (frameStack.length) fail('missing )', pattern);
    const re = maxDepth > 250 ? null : closeFrame(frame);
    if (!re || (n > 2000 && deeperThan(re, 1200))) fail('pattern nests too deeply');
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
    for (const { subs: s } of level) if (s) next.push(...s);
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

function quickExec(re, captureCount, subject, from, sticky) {
  const n = subject.length;
  if (
    n - from > 128 ||
    containsOp(re, OP_ANY_BYTE) ||
    (containsOp(re, OP_NO_WORD_BOUNDARY) && canBeEmpty(re)) ||
    hasEmptyLoop(re)
  )
    return;
  const anchored = sticky || anchoredAtStart(re),
    info = (re._quickInfo ??= {
      hint: anchoredAtStart(re) ? null : firstCharHint(re),
      startsWithWordBoundary: re.op === OP_CONCAT && re.subs[0].op === OP_WORD_BOUNDARY,
    });
  const hint = anchored ? null : info.hint,
    startsWithWordBoundary = info.startsWithWordBoundary;
  let budget = 300;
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
        limit = maxCount < 0 ? 256 : maxCount;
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

const progSizeBound = (node) => {
  let size =
    node.op === OP_CLASS
      ? node.ranges[node.ranges.length - 1] < 0x80
        ? node.ranges.length
        : node.ranges.length <= 6 && node.ranges[node.ranges.length - 1] <= 0x212a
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
