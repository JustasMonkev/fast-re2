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

test('paths cost about the same with few or many globs in a set', () => {
  // Every pattern begins with the same loop. No path comes twice, so a cache of texts cannot help.
  const name = (i) => (i * 7919 + 100_003).toString(36);
  const cost = (count) => {
    const names = Array.from({ length: count }, (_, i) => name(i));
    const set = new RE2.Set(
      names.map((x) => `^(?:.*/)?${x}(?:/.*)?$`),
      'u',
    );
    const paths = Array.from({ length: 3000 }, (_, i) => `${name(i + 9000)}/${name(i)}/${i}.js`);
    assert.deepEqual(set.match(`a/${names[7]}/b`), [7]);
    for (const path of paths) set.match(path);
    return best(() => {
      for (const path of paths) set.match(path);
    });
  };
  const few = cost(25),
    many = cost(800);
  assert.ok(many < Math.max(few, 2) * 20, `${few} ms, then ${many} ms`);
});

test('texts cost about the same with few or many Chinese terms in a set', () => {
  // The terms begin with thousands of characters, but with few different first bytes.
  const char = (i) => String.fromCharCode(0x4e00 + ((i * 7919) % 3499));
  const term = (i) => char(i) + char(i * 3 + 1) + char(i * 5 + 2);
  const cost = (count) => {
    const set = new RE2.Set(Array.from({ length: count }, (_, i) => term(i)));
    const texts = Array.from({ length: 100 }, (_, i) =>
      Array.from({ length: 60 }, (_, k) => char(i * 60 + k)).join(''),
    );
    assert.deepEqual(set.match(`a${term(7)}b`), [7]);
    assert.deepEqual(set.match(Buffer.from(`a${term(7)}b`)), [7]);
    for (const text of texts) set.match(text);
    return best(() => {
      for (const text of texts) set.match(text);
    });
  };
  const few = cost(50),
    many = cost(3000);
  assert.ok(many < Math.max(few, 2) * 20, `${few} ms, then ${many} ms`);
});

// A tokenizer asks each rule for a match at one position after the other. No rule may read the rest
// of the text for that, neither to find one of its literals nor to see that it is missing.
const RULES = [
  '\\s+',
  '//[^\\n]*',
  '/\\*[\\s\\S]*?\\*/',
  '<!--([\\s\\S]*?)-->',
  '\\[([^\\]]+)\\]: (\\S+)',
  '\\d+\\.\\d+',
  '(\\w+)=>',
  '=>',
  '\\w+',
  '[^\\w\\s]',
];
const TOKENIZERS = {
  'sticky exec': (text) => {
    const rules = RULES.map((rule) => new RE2(rule, 'y'));
    let tokens = 0;
    for (let at = 0; at < text.length; ++tokens)
      at = rules.find((re) => ((re.lastIndex = at), re.exec(text))).lastIndex;
    return tokens;
  },
};
for (const method of ['exec', 'test', 'match', 'replace', 'search'])
  TOKENIZERS[`^ and slice, ${method}`] = (text) => {
    const rules = RULES.map((rule) => new RE2(`^(?:${rule})`));
    const matches = {
      replace: (re, rest) => re.replace(rest, '') !== rest,
      search: (re, rest) => re.search(rest) === 0,
    }[method];
    let tokens = 0;
    for (let rest = text; rest; ++tokens) {
      const rule = rules.find((re) => (matches ? matches(re, rest) : re[method](rest)));
      rest = rest.slice(rule.exec(rest)[0].length);
    }
    return tokens;
  };
TOKENIZERS['^ and subarray of a Buffer'] = (text) => {
  const rules = RULES.map((rule) => new RE2(`^(?:${rule})`));
  let tokens = 0;
  for (let rest = Buffer.from(text); rest.length; ++tokens)
    rest = rest.subarray(rules.find((re) => re.test(rest)).exec(rest)[0].length);
  return tokens;
};

// Count how far the literal searches travel. A short timing sample can be zero on Windows,
// and the tokenizer's own work can drown out a search that keeps reading the entire suffix.
function searchDistance(run) {
  let distance = 0;
  const strings = String.prototype.indexOf,
    bytes = Buffer.prototype.indexOf;
  const measure = (indexOf) =>
    function (needle, from = 0, ...rest) {
      const at = indexOf.call(this, needle, from, ...rest);
      distance += Math.max(0, (at < 0 ? this.length : at) - from);
      return at;
    };
  try {
    String.prototype.indexOf = measure(strings);
    Buffer.prototype.indexOf = measure(bytes);
    run();
  } finally {
    String.prototype.indexOf = strings;
    Buffer.prototype.indexOf = bytes;
  }
  return distance;
}

for (const [name, tokenize] of Object.entries(TOKENIZERS)) {
  test(`a tokenizer's literal searches grow at most linearly: ${name}`, () => {
    const line = 'const total = [a](3, beta) / <b> 12;\n';
    const lineTokens = tokenize(line);
    const cost = (n) =>
      searchDistance(() => assert.equal(tokenize(line.repeat(n)), n * lineTokens));
    const small = cost(128),
      large = cost(512);
    // Four times the text: scanning each remaining suffix would cost 16 times as much.
    assert.ok(large <= 8 * small, `${small} units, then ${large}`);
  });
}
