// What upstream's tests do not cover: the documented differences, and bugs found by fuzzing.
import assert from 'node:assert/strict';
import test from 'node:test';

import RE2 from '../re2.js';

const LONE = '\ud800';

test('a lone surrogate is one U+FFFD, and the text behind it is searched', () => {
  const text = `ab${LONE}cd${LONE}${LONE}ef`;
  assert.equal(new RE2('ef').exec(text).index, 7);
  assert.equal(new RE2('ef$').test(text), true);
  assert.equal(new RE2('cd').test(text), true);
  assert.deepEqual(new RE2('\\x{FFFD}', 'g').match(text).length, 3);
  assert.equal(new RE2('^.{9}$').test(text), true);
  assert.equal(new RE2(LONE).source, '\ufffd');
  assert.equal(new RE2(LONE).test('\ufffd'), true);
});

test('replace and split keep lone surrogates they do not touch', () => {
  assert.equal(new RE2('b', 'g').replace(`ab${LONE}b`, '-'), `a-${LONE}-`);
  assert.deepEqual(new RE2(',').split(`a${LONE},\udc00b`), [`a${LONE}`, '\udc00b']);
});

test('nesting deeper than 250 is an error, not a crash', () => {
  const nest = (n) => '('.repeat(n) + 'a' + ')'.repeat(n);
  assert.equal(new RE2(nest(250)).exec('a').length, 251);
  for (const n of [251, 1e5]) assert.throws(() => new RE2(nest(n)), SyntaxError);
  assert.throws(() => new RE2('(?:'.repeat(1e5) + ')'.repeat(1e5)), SyntaxError);
});

test('binary replacer: Buffers in, strings or Buffers out', () => {
  const seen = [];
  const replacer = (...args) => {
    seen.push(args);
    return '-';
  };
  replacer.useBuffers = true;
  const out = new RE2('(é)b', 'g').replace(Buffer.from('aébéb'), replacer);
  assert.equal(out.toString(), 'a--');
  assert.ok(seen.every(([match, group]) => Buffer.isBuffer(match) && Buffer.isBuffer(group)));
  assert.deepEqual(
    seen.map((args) => args[2]),
    [1, 4], // byte offsets
  );
});

test('lastIndex behind the first half of a surrogate pair', () => {
  const re = new RE2('.', 'g');
  const found = [];
  for (const start of [0, 2, 4]) {
    re.lastIndex = start;
    found.push([re.exec('😀😁')?.[0], re.lastIndex]);
  }
  assert.deepEqual(found, [
    ['😀', 2],
    ['😁', 4],
    [undefined, 0],
  ]);

  // An interior start changes the cached position for subsequent calls on the same input.
  for (const start of [1, 3]) {
    const inside = new RE2('.', 'g');
    inside.lastIndex = start;
    if (start === 1) assert.equal(inside.exec('😀😁')[0], '😁');
    assert.equal(inside.exec('😀😁'), null);
    assert.equal(inside.lastIndex, 0);
  }
});

// Every stage of the engine has to agree, so the same call is made until all of them were used.
function always(re, text, expected) {
  for (let i = 0; i < 400; ++i) {
    re.lastIndex = 0;
    const match = re.exec(text);
    assert.deepEqual(match && [match.index, ...match], expected, `exec, call ${i}`);
    re.lastIndex = 0;
    assert.equal(re.test(text), expected !== null, `test, call ${i}`);
  }
}

test('same answer in the first call and after the engine has warmed up', () => {
  always(new RE2('a*\\z.*'), 'baa', [1, 'aa']);
  always(new RE2('(a+)(b+)?$'), 'xaabaab', [4, 'aab', 'aa', 'b']);
  always(new RE2('(\\w+)@(\\w+)\\.com'), '-- joe@example.com --', [
    3,
    'joe@example.com',
    'joe',
    'example',
  ]);
  always(new RE2('\\bfoo\\b'), 'foobar barfoo', null);
  always(new RE2('(?:a|ab)(?:c|bcd)(d*)'), 'xabcd', [1, 'abcd', '']);
  // characters have to be merged before they are split into bytes
  always(new RE2('(.*?.*?[-]?)+'), Buffer.from('ab-é'), [0, Buffer.from(''), Buffer.from('')]);
});

test('finds needles wherever they are in a long text', () => {
  const filler = 'the quick brown fox jumps over the lazy dog; ';
  const cases = [
    ['[a-z]+://[^\\s]+', 'https://x.example/a?b', 'https://x.example/a?b'],
    ['\\w+@\\w+', 'me@home', 'me@home'],
    ['Error: \\d+', 'Error: 42', 'Error: 42'],
    ['(?i)NEEDLE', 'nEeDlE', 'nEeDlE'],
    ['[0-9]{4}-[0-9]{2}', '2024-05', '2024-05'],
  ];
  for (const [pattern, needle, expected] of cases) {
    for (const before of [0, 1, 7, 100, 999]) {
      const head = filler.repeat(before);
      const text = head + needle + ' ' + filler.repeat(3);
      const match = new RE2(pattern).exec(text);
      assert.equal(match?.[0], expected, pattern);
      assert.equal(match.index, head.length, pattern);
      assert.equal(new RE2(pattern).test(text), true);
      assert.equal(new RE2(pattern).test(head), false);
    }
  }
});

test('a set reports the patterns that match, in order', () => {
  const set = new RE2.Set(['ba[rz]', '^foo', 'x{3}', '(?i)BAR$'], 'u');
  assert.deepEqual(set.match('foo bar'), [0, 1, 3]);
  assert.deepEqual(set.match('nothing'), []);
  assert.equal(set.test('xxx'), true);
});

test('long repetitions of a Unicode class on bytes, the largest programs there are', () => {
  const re = new RE2('x(\\p{P}{595,})y?');
  const marks = '-«.»'.repeat(200);
  for (let i = 0; i < 3; ++i) {
    const match = re.exec(Buffer.from(`é x${marks}yz`));
    assert.equal(match.index, 3);
    assert.equal(match[0].toString(), `x${marks}y`);
    assert.equal(match[1].toString(), marks);
    assert.equal(re.exec(Buffer.from(`x${marks.slice(0, 594)}y`)), null);
  }
});
