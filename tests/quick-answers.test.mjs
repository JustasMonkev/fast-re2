// Cold shortcuts and warmed native or generated scanners must agree with the DFA.
import assert from 'node:assert/strict';
import { createRequire } from 'node:module';
import test from 'node:test';

import RE2 from '../re2.js';

const require = createRequire(import.meta.url);
const { Pattern } = require('../lib/fast.js');
const { Machine } = require('../lib/engine.js');

let seed = 7;
const random = (n) => {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return Math.floor((seed / 2 ** 32) * n);
};
const pick = (list) => list[random(list.length)];
const many = (n, make) => Array.from({ length: n }, make).join('');

const PIECES = [
  ...[
    'a',
    'b',
    'k',
    's',
    ' ',
    '"',
    'ab',
    'kas',
    '[ab]',
    '[^"]',
    '\\w',
    '\\d',
    '\\W',
    '.',
    'é',
    '日',
  ],
  ...[
    '\u{1f600}',
    '[^\u{1f600}]',
    '\\x{fffd}',
    '\\pL',
    '(?i:k)',
    '[}-\\x{85}]',
    '\\x7f',
    '[^\\s\\S]',
  ],
];
const ASSERTIONS = ['\\b', '\\B', '^', '$', '(?m:^)', '(?m:$)'];
const REPEATS = ['*', '+', '?', '{2}', '{1,3}', '{0,2}', '{2,}', '*?', '{0}', '{3,5}'];
const CHARACTERS = [
  ...['a', 'b', 'k', 's', 'K', 'S', ' ', '"', '1', '~', '\x7f', '\x80', '\n', 'é', '日', '\u212a'],
  ...['\u017f', '\u{1f600}', '\ud83d', '\ude00', '\ufffd'],
];

function randomPattern(depth) {
  const kind = random(depth > 0 ? 14 : 3);
  if (kind < 3) return pick(PIECES);
  if (kind < 7) return many(1 + random(5), () => randomPattern(depth - 1));
  if (kind < 9) return `(${randomPattern(depth - 1)}|${randomPattern(depth - 1)})`;
  if (kind < 11) return `(?:${randomPattern(depth - 1)})${pick(REPEATS)}`;
  if (kind < 12) return pick(ASSERTIONS);
  // Too many states for all of it
  const words = Array.from({ length: 2 + random(6) }, () =>
    many(1 + random(12), () => pick('absk')),
  );
  return `(?:${words.join('|')})`;
}

test('fast paths and the DFA give the same answers', () => {
  const seen = { native: 0, dfa: 0, matches: 0 };
  for (let i = 0; i < 20_000; i++) {
    const source = pick(['', '', '', '^']) + randomPattern(2 + random(2)) + pick(['', '', '', '$']);
    const pattern = new Pattern(source, { ignoreCase: random(3) === 0 });
    if (pattern.needsBytes) continue;
    const matcher = pattern.text;
    matcher.init();
    seen[matcher.nativeInfo() !== null || matcher.literal !== null ? 'native' : 'dfa']++;
    const machine = new Machine(pattern.re, pattern.groupCount);
    for (let j = 0; j < 6; j++) {
      const text = many(random(j < 3 ? 8 : 40), () => pick(CHARACTERS));
      const expected = machine.anchoredEndOnly
        ? machine.backDFA().searchBackward(text, text.length, 0, false) >= 0
        : machine.test(text, 0, false);
      if (expected) seen.matches++;
      const what = `${JSON.stringify(source)} on ${JSON.stringify(text)}`;
      assert.equal(matcher.test(text, 0), expected, what);
    }
  }
  for (const [what, count] of Object.entries(seen)) assert.ok(count > 500, `${what}: ${count}`);
});

test('answers stay the same while a pattern is used more and more', () => {
  const patterns = [
    'error',
    'err(or|ata) \\w+',
    '\\berror\\b',
    '"[^"]*error[^"]*"',
    '[^a-z]error$',
  ];
  const texts = [
    ['- link "an error page" [ref=e1]', [true, true, true, true, false]],
    ['- text: terrorists', [true, false, false, false, false]],
    ['- text: no match here', [false, false, false, false, false]],
    ['- text: ERRATA list, error', [true, false, true, false, true]],
    ['é'.repeat(5000) + ' error', [true, false, true, false, true]],
  ];
  patterns.forEach((source, which) => {
    const re = new RE2(source);
    for (let i = 0; i < 20_000; i++) {
      const [text, answers] = texts[i % 64 === 0 ? 4 : i % 4];
      if (re.test(text) !== answers[which]) assert.fail(`${source} on ${text}, call ${i}`);
    }
  });
});

test('literal filters stop at optional characters and respect case folding', () => {
  const patterns = ['ABC?def', 'abC*DE', 'fooX+bar', 'KeY42/Path', 'Ab\\.cd', 'bc[de]FG'];
  const texts = ['abdef', 'ABCDE', 'fooXXBAR', 'Key42/path', 'aB.Cd', 'bcDFg', 'abc'];
  const set = new RE2.Set(patterns, 'i');
  const native = patterns.map((p) => new RegExp(p, 'iu'));
  for (const text of texts) {
    const expected = native.flatMap((re, i) => (re.test(text) ? [i] : []));
    assert.deepEqual(set.match(text), expected);
    for (const [i, pattern] of patterns.entries())
      assert.equal(new RE2(pattern, 'i').test(text), expected.includes(i));
  }
  assert.equal(new RE2('abC{0,2}def').test('abdef'), true);
  assert.equal(new RE2('12Ab34\\d', 'i').test('12aB347'), true);
});

test('a Pattern that parses its own source knows its groups', () => {
  const pattern = new Pattern('(a)(?P<name>b)c', { ignoreCase: false });
  assert.equal(pattern.groupCount, 2);
  assert.deepEqual(pattern.groupNames, [['name', 2]]);
});
