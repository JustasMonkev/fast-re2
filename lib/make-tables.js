'use strict';

const fs = require('node:fs');
const path = require('node:path');

const source = process.argv[2] ?? path.join(__dirname, '../../node_modules/re2');
const read = (file) => fs.readFileSync(path.join(source, file), 'utf8');
const CODE_POINTS = 0x110000;

const pack = (ranges) => ranges.map((v, i) => v - (i ? ranges[i - 1] : 0));

function rangeArrays(text, re) {
  const found = new Map();
  for (const [, name, body] of text.matchAll(re))
    found.set(
      name,
      merge([...body.matchAll(/\{\s*(\w+),\s*(\w+)\s*\}/g)].flatMap((m) => [+m[1], +m[2]])),
    );
  return found;
}

function merge(ranges) {
  const pairs = [];
  for (let i = 0; i < ranges.length; i += 2) pairs.push([ranges[i], ranges[i + 1]]);
  pairs.sort((a, b) => a[0] - b[0]);
  const out = [];
  for (const [lo, hi] of pairs) {
    if (out.length && lo <= out[out.length - 1] + 1)
      out[out.length - 1] = Math.max(out[out.length - 1], hi);
    else out.push(lo, hi);
  }
  return out;
}

const toBits = (ranges) => {
  const bits = new Uint8Array(CODE_POINTS);
  for (let i = 0; i < ranges.length; i += 2) bits.fill(1, ranges[i], ranges[i + 1] + 1);
  return bits;
};
const toRanges = (bits) => {
  const out = [];
  for (let c = 0; c < bits.length; c++)
    if (bits[c]) {
      if (c && bits[c - 1]) out[out.length - 1] = c;
      else out.push(c, c);
    }
  return out;
};
const minus = (ranges, bits) => toRanges(toBits(ranges).map((v, c) => v & (1 - bits[c])));

function v8Set(classBody) {
  const re = new RegExp(`^[${classBody}]$`, 'v');
  const bits = new Uint8Array(CODE_POINTS);
  for (let c = 0; c < bits.length; c++) bits[c] = re.test(String.fromCodePoint(c)) ? 1 : 0;
  return toRanges(bits);
}

const groupsText = read('vendor/re2/re2/unicode_groups.cc');
const groupArrays = rangeArrays(groupsText, /URange(?:16|32) (\w+)\[\] = \{([^;]*)\};/g);
const groups = new Map();
for (const m of groupsText.matchAll(/\{ "(\w+)", \+1, (\w+), (\d+), (\w+), (\d+) \}/g))
  groups.set(m[1], merge([...(groupArrays.get(m[2]) ?? []), ...(groupArrays.get(m[4]) ?? [])]));

const propertiesText = read('lib/unicode_properties.h');
const propertyArrays = rangeArrays(propertiesText, /UnicodeRange (\w+)\[\] = \{([^;]*)\};/g);
function properties(list) {
  const out = new Map();
  const [, body] = propertiesText.match(new RegExp(list + '\\[\\] = \\{([^;]*)\\};'));
  for (const m of body.matchAll(/\{"(\w+)", (\w+), (\d+)\}/g))
    if (!out.has(m[1])) out.set(m[1], propertyArrays.get(m[2]));
  return out;
}
const binary = properties('kBinaryProperties');
const scriptExtensions = properties('kScriptExtensions');

const foldText = read('vendor/re2/re2/unicode_casefold.cc').split('unicode_tolower')[0];

const assignedInRe2 = toBits(
  merge(['C', 'L', 'M', 'N', 'P', 'S', 'Z'].flatMap((g) => groups.get(g))),
);
const added = toRanges(toBits(v8Set('\\p{Assigned}')).map((v, c) => v & (1 - assignedInRe2[c])));
const addedBits = toBits(added);

const v8Knows = (property) => {
  try {
    return (RegExp(`\\p{${property}}`, 'u'), true);
  } catch {
    return false;
  }
};
const fixes = {};

const border = new Uint8Array(CODE_POINTS + 1);
const markBorders = (ranges) => {
  for (let i = 0; i < ranges.length; i += 2) border[ranges[i]] = border[ranges[i + 1] + 1] = 1;
};
for (const [name, want] of groups) {
  const classBody =
    name.length < 3 && v8Knows('gc=' + name)
      ? name === 'C'
        ? '\\p{C}--\\p{Cn}'
        : `\\p{gc=${name}}`
      : `\\p{sc=${name}}`;
  const set = v8Set(classBody);
  markBorders(set);
  const got = minus(set, addedBits);
  const add = minus(want, toBits(got)),
    drop = minus(got, toBits(want));
  if (add.length || drop.length) fixes[name] = [add, drop];
}

for (const table of [binary, scriptExtensions])
  for (const ranges of table.values()) markBorders(ranges);
border[CODE_POINTS] = 1;
const runs = [];
for (let c = 1, start = 0; c <= CODE_POINTS; c++)
  if (border[c]) {
    if (c - start >= 256) runs.push(start, c - 1);
    start = c;
  }

const fourLetterGroups = [...groups.keys()].filter((n) => n.length === 4);
const ucd = process.argv[3];
const aliases = !ucd
  ? []
  : ['PropertyAliases.txt', 'PropertyValueAliases.txt'].flatMap((file) =>
      fs
        .readFileSync(path.join(ucd, file), 'utf8')
        .replace(/#.*/g, '')
        .split(/[;\n]/)
        .map((s) => s.trim()),
    );
const candidates = new Set([
  ...groups.keys(),
  ...binary.keys(),
  ...scriptExtensions.keys(),
  ...aliases,

  'WSpace',
  'Qaac',
  'Qaai',
  'Cn',
  'LC',
  'Letter',
  'digit',
  'Any',
  'Unknown',
  'Zzzz',
]);

const notScriptCode = (n) => n.length !== 4 || fourLetterGroups.includes(n);
const notGroups = [...candidates].filter(
  (n) => !groups.has(n) && notScriptCode(n) && v8Knows('sc=' + n),
);

const notProperties = [...candidates].filter(
  (n) =>
    (!scriptExtensions.has(n) && v8Knows('scx=' + n)) ||
    (!binary.has(n) && v8Knows(n) && !v8Knows('gc=' + n)),
);

fs.writeFileSync(
  path.join(__dirname, 'tables.js'),
  `module.exports=${JSON.stringify({ n: pack(added), r: pack(runs), c: fixes, w: fourLetterGroups, e: notGroups, x: notProperties })};\n`,
);

const { unicodeSet, simpleFold } = require('./parse.js');
const same = (a, b) =>
  (a ?? []).length === (b ?? []).length && (a ?? []).every((v, i) => v === b[i]);
for (const [kind, table] of [
  ['g', groups],
  ['b', binary],
  ['x', scriptExtensions],
])
  for (const name of candidates) {
    const want = table.get(name),
      got = unicodeSet(kind, name);
    if (!same(want, got))
      throw new Error(`${kind} ${name}: ${want?.length} ranges in re2, ${got?.length} made`);
  }

const foldEntries = [];
for (const m of foldText.matchAll(/\{ (\d+), (\d+), ([\w-]+) \}/g))
  foldEntries.push([+m[1], +m[2], m[3]]);
for (let c = 0, i = 0; c < CODE_POINTS; c++) {
  while (i < foldEntries.length && foldEntries[i][1] < c) i++;
  const [lo, , delta] = foldEntries[i] ?? [];
  const want = !(lo <= c)
    ? c
    : delta === 'EvenOdd'
      ? c % 2
        ? c - 1
        : c + 1
      : delta === 'OddEven'
        ? c % 2
          ? c + 1
          : c - 1
        : c + +delta;
  if (simpleFold(c) !== want)
    throw new Error(
      `fold of ${c.toString(16)}: ${want.toString(16)} in re2, ${simpleFold(c).toString(16)} made`,
    );
}
console.log('tables.js written and checked');
