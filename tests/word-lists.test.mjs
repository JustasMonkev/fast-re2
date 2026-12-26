// Long lists of alternatives in any order: grouping them by their first characters (see
// groupAlternatives in lib/parse.js) may change the speed, but never what matches.
import assert from 'node:assert/strict';
import test from 'node:test';

import { Machine } from '../lib/engine.js';
import { Pattern } from '../lib/fast.js';
import { groupAlternatives } from '../lib/parse.js';
import RE2 from '../re2.js';

const random = (seed) => (n) => {
  seed = (seed * 48271) % 2147483647;
  return seed % n;
};
const machineFor = (source, options = {}) => {
  const { re, groupCount } = new Pattern(source, options);
  return new Machine(re, groupCount);
};

// pattern, text, the match and its groups as RegExp has them, too
const PRIORITY = [
  ['the first of two words wins', 'car|b1|c1|cart|d1|e1|f1|g1|h1', 'cart', ['car']],
  ['the longer word wins if it is first', 'cart|b1|c1|car|d1|e1|f1|g1|h1', 'cart', ['cart']],
  ['an empty alternative', '(?:ab|b1|c1|d1||abc|e1|f1|g1)$', 'abc', ['abc']],
  ['nothing moves past an empty one', 'xa|b1|c1|d1||ab|e1|f1|g1', 'ab', ['']],
  ['nor past overlapping classes', '[ab]c|e1|f1|g1|[bc]c|h1|i1|j1|[ab]cd|bcd', 'bcd', ['bc']],
  ['nor past a wide class', 'zz1|b1|[a-z]+|c1|d1|zz12|e1|f1|g1', 'zz12', ['zz1']],
  ['nor past a group', 'ab1|c1|(a)b|d1|e1|abc|f1|g1|h1', 'abc', ['ab', 'a']],
  ['nor past an assertion', 'ax|c1|\\bab|d1|e1|abc|f1|g1|h1', 'abc', ['ab']],
  [
    'groups behind the first character',
    'a(b)|c1|d1|a(bc)|e1|f1|g1|h1',
    'abc',
    ['ab', 'b', undefined],
  ],
  ['a lazy rest', 'ab+?|c1|d1|ab+|e1|f1|g1|h1', 'abbb', ['ab']],
  ['optional first characters', 'a?b|c1|d1|ab|e1|f1|abc|g1|h1', 'abc', ['ab']],
  ['a list in a list', 'a(?:b|c)|x1|y1|ac1|z1|ab1|w1|v1|u1', 'ac1', ['ac']],
  ['a word given twice', '(?:foo|b1|foo|c1|foobar|d1|e1|f1|g1)$', 'foobar', ['foobar']],
];

for (const [name, source, text, expected] of PRIORITY)
  test(`priority in a long list: ${name}`, () => {
    assert.deepEqual([...new RegExp(source).exec(text)], expected);
    const texts = [text, `-${text}-`, `${text}${text}`];
    for (const s of texts) {
      const want = new RegExp(source).exec(s);
      for (const input of [s, Buffer.from(s)]) {
        const got = new RE2(source).exec(input);
        assert.deepEqual(
          got && [got.index, ...got].map(String),
          want && [want.index, ...want].map(String),
        );
      }
      const { indices } = new RegExp(source, 'd').exec(s) ?? {};
      const slots = machineFor(source).exec(s, 0, false);
      assert.deepEqual(slots, indices ? indices.flatMap((pair) => pair ?? [-1, -1]) : null);
    }
  });

test('random long lists match as with RegExp', () => {
  const pick = random(11);
  const word = (letters) => {
    let w = '';
    for (let i = pick(5); i > 0; --i) w += letters[pick(letters.length)];
    return w;
  };
  const branch = (letters) => {
    const w = word(letters);
    switch (pick(12)) {
      case 0:
        return `${w}[ab]${word(letters)}`;
      case 1:
        return `[bc]${w}`;
      case 2:
        return `(${w})`;
      case 3:
        return `${w}(${word(letters)}|${word(letters)})`;
      case 4:
        return `${w}a*?${word(letters)}`;
      case 5:
        return `(?:${w}|${word(letters)}|${word(letters)})${word(letters)}`;
      default:
        return w;
    }
  };
  let grouped = 0;
  for (let i = 0; i < 1500; ++i) {
    const letters = ['ab', 'abc', 'abK', 'aé😀'].map((s) => [...s])[pick(4)];
    let source = Array.from({ length: 8 + pick(15) }, () => branch(letters)).join('|');
    if (pick(2)) source = `(?:${source})${['$', 'b', '\\b'][pick(3)]}`;
    const flags = pick(3) ? '' : 'i';
    const { re } = new Pattern(source, { ignoreCase: flags === 'i' });
    if (groupAlternatives(re) !== re) grouped++;
    const text = word(letters) + word(letters) + word(letters);
    // Without the u flag, RegExp would match halves of a surrogate pair.
    const want = new RegExp(source, `d${flags}u`).exec(text);
    const slots = machineFor(source, { ignoreCase: flags === 'i' }).exec(text, 0, false);
    assert.deepEqual(
      slots,
      want && want.indices.flatMap((pair) => pair ?? [-1, -1]),
      `${source} ${flags} ${text}`,
    );
  }
  assert.ok(grouped > 500, `only ${grouped} lists were grouped`);
});

test('a list that is repeated and can be empty has one alphabet for all programs', () => {
  // [xy] and [yx] are two lists of the same characters, of which grouping keeps one.
  const source = '(?:[xy]d1|a1|[yx]é1|b1|c1|e1|f1|g1|h1|){2,}';
  assert.deepEqual(machineFor(source).exec('xé1yd1', 0, false), [0, 6]);
  assert.equal(new RE2(source).exec('xé1yd1')[0], 'xé1yd1');
});

test('an unsorted word list needs no more states than a sorted one', () => {
  const pick = random(7);
  const word = () => {
    let w = '';
    for (let i = 5 + pick(6); i > 0; --i) w += String.fromCharCode(97 + pick(26));
    return w;
  };
  const words = Array.from({ length: 2000 }, word);
  // The beginnings of words, so that the automaton has something to follow.
  const text = Array.from({ length: 1500 }, () => words[pick(2000)].slice(0, 4) + word()).join(' ');
  const work = (list) => {
    const machine = machineFor(list.join('|'));
    assert.equal(machine.find(`${text} ${words[0]}`, 0, false) >= 0, true);
    const dfa = machine.searchDFA();
    return { size: dfa.prog.size, states: dfa.statesBuilt(), ids: dfa.states.idBytes() };
  };
  const sorted = work(words.toSorted()),
    unsorted = work(words);
  assert.ok(unsorted.size < sorted.size * 1.1, `${unsorted.size} and ${sorted.size} instructions`);
  assert.ok(
    unsorted.states < sorted.states * 1.1,
    `${unsorted.states} and ${sorted.states} states`,
  );
  assert.ok(unsorted.ids < sorted.ids * 1.5, `${unsorted.ids} and ${sorted.ids} bytes of threads`);
});

test('long shared beginnings and deep nesting do not exhaust the stack', () => {
  const nested = Array.from({ length: 900 }, (_, i) => (i % 2 ? 'a' : 'b').repeat((i >> 1) + 1));
  assert.deepEqual(
    machineFor(`(?:${nested.join('|')})$`).exec('-' + 'a'.repeat(440), 0, false),
    [1, 441],
  );
  const long = Array.from({ length: 200 }, (_, i) => (i % 2 ? 'p' : 'q').repeat(2000) + i);
  assert.deepEqual(machineFor(long.join('|')).exec(`-${long[199]}`, 0, false), [1, 2002]);
});
