// The reason this package exists: no pattern may make the running time explode.
import assert from 'node:assert/strict';
import test from 'node:test';

import { Machine } from '../lib/engine.js';
import { Pattern } from '../lib/fast.js';
import RE2 from '../re2.js';

// pattern, text of about n characters that nearly matches. Backtracking engines need exponential
// or at least cubic time for these.
const HARD = [
  ['^(a+)+$', (n) => 'a'.repeat(n) + '!'],
  ['^(a|aa)+$', (n) => 'a'.repeat(n) + '!'],
  ['^(a|a)*b$', (n) => 'a'.repeat(n) + '!'],
  ['(x+x+)+y', (n) => 'x'.repeat(n)],
  ['(.*)(.*)(.*)(.*)(.*)[^\\s\\S]?=$', (n) => 'ab'.repeat(n / 2) + '!'],
  ['^(([a-z])+.)+[A-Z]([a-z])+$', (n) => 'a'.repeat(n)],
  ['^([a-zA-Z0-9])(([\\-.]|[_]+)?([a-zA-Z0-9]+))*(@){1}[a-z0-9]+$', (n) => 'a'.repeat(n) + '!'],
  ['(?:a?){30}a{30}$', (n) => 'a'.repeat(n) + '!'],
  ['\\s+$', (n) => ' '.repeat(n) + 'x'],
  ['(a*)*\\b(a*)*!!', (n) => 'a'.repeat(n)],
];

const best = (fn) => {
  let least = Infinity;
  for (let i = 0; i < 3; ++i) {
    const start = process.cpuUsage();
    fn();
    const { user, system } = process.cpuUsage(start);
    least = Math.min(least, (user + system) / 1000);
  }
  return least;
};

for (const [pattern, text] of HARD) {
  test(`time grows with the length only: ${pattern}`, () => {
    const short = text(20_000);
    const long = text(320_000);
    const calls = {
      test: (s) => new RE2(pattern).test(s),
      exec: (s) => new RE2(pattern).exec(s),
      replace: (s) => new RE2(pattern, 'g').replace(s, '-'),
      'test on bytes': (s) => new RE2(pattern).test(Buffer.from(s)),
    };
    for (const [name, call] of Object.entries(calls)) {
      const small = best(() => call(short));
      const large = best(() => call(long));
      // 16 times the text; quadratic would be 256 times the time
      assert.ok(large < Math.max(small, 2) * 80, `${name}: ${small} ms, then ${large} ms`);
    }
  });
}

test('a set that can only match at the start of a text does not read all of it', () => {
  const text = 'POST body line x '.repeat(250_000);
  const names = Array.from({ length: 50 }, (_, i) => `/api/v${i}/items`);
  const calls = (patterns, anchor, subject) => {
    const set = new RE2.Set(patterns, 'u', { anchor });
    for (let i = 0; i < 40; ++i) {
      assert.equal(set.test(subject), false);
      assert.deepEqual(set.match(subject), []);
    }
    return best(() => {
      for (let i = 0; i < 100; ++i) set.match(subject);
    });
  };
  const caret = names.map((name) => '^' + name);
  // Reading 4 MB 100 times takes tens of milliseconds at least.
  assert.ok(calls(caret, 'unanchored', text) < 20);
  assert.ok(calls(names, 'start', text) < 20);
  assert.ok(calls(caret, 'unanchored', Buffer.from(text)) < 20);
});

test('very large automata stay within bounds', () => {
  // The DFA of this pattern has 2^30 states; only a bounded number may be kept.
  const source = '(?:a|b)*a(?:a|b){30}c';
  const re = new RE2(source);
  let text = '';
  for (let i = 1, x = 12345; i <= 200_000; ++i) {
    x = Math.imul(x, 1103515245) + 12345;
    text += x >>> 31 ? 'a' : 'b';
  }
  const hit = text + 'a' + 'b'.repeat(30) + 'c';
  const before = process.memoryUsage().arrayBuffers;
  assert.equal(re.test(text), false);
  assert.equal(re.test(hit), true);
  assert.ok(process.memoryUsage().arrayBuffers - before < 64 << 20);

  // The public fast paths can answer both questions without building a DFA.
  const pattern = new Pattern(source, {});
  const machine = new Machine(pattern.re, pattern.groupCount);
  assert.equal(machine.test(text, 0, false), false);
  assert.equal(machine.test(hit, 0, false), true);
  const dfa = machine.searchDFA();
  assert.ok(dfa.statesBuilt() > 200_000);
  assert.ok(dfa.statesDropped > 100_000);
  assert.ok((dfa.statesBuilt() - dfa.statesDropped) * dfa.stride <= dfa.maxCells);
});

test('patterns that would compile to something huge are refused', () => {
  assert.throws(() => new RE2('((a{100}){100}){100}'), SyntaxError);
  assert.throws(() => new RE2('a{1001}'), SyntaxError);
  assert.throws(() => new RE2('(?:(?:\\pL{100}){100}){9}'), SyntaxError);
});
