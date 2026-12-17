// The reason this package exists: no pattern may make the running time explode.
import assert from 'node:assert/strict';
import test from 'node:test';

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

test('very large automata stay within bounds', () => {
  // The DFA of this pattern has 2^30 states; only a bounded number may be kept.
  const re = new RE2('(?:a|b)*a(?:a|b){30}c');
  let text = '';
  for (let i = 1, x = 12345; i <= 200_000; ++i) {
    x = (x * 1103515245 + 12345) % 2147483648;
    text += x & 65536 ? 'a' : 'b';
  }
  const before = process.memoryUsage().arrayBuffers;
  assert.equal(re.test(text), false);
  assert.equal(re.test(text + 'a' + 'b'.repeat(30) + 'c'), true);
  assert.ok(process.memoryUsage().arrayBuffers - before < 64 << 20);
});

test('patterns that would compile to something huge are refused', () => {
  assert.throws(() => new RE2('((a{100}){100}){100}'), SyntaxError);
  assert.throws(() => new RE2('a{1001}'), SyntaxError);
  assert.throws(() => new RE2('(?:(?:\\pL{100}){100}){9}'), SyntaxError);
});
