// One test for each bug that was found after the first version, most of them by people trying to break it.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import os from 'node:os';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import vm from 'node:vm';

import RE2 from '../re2.js';

const milliseconds = (f) => {
  const start = process.cpuUsage();
  f();
  const { user, system } = process.cpuUsage(start);
  return (user + system) / 1000;
};
// The limits below are about ten times what is needed, and a tenth of what the bug took.
const inTime = (limit, f) => {
  const ms = Math.min(milliseconds(f), milliseconds(f));
  assert.ok(ms < limit, `took ${ms} ms, at most ${limit} ms expected`);
};

test('a set with long counted repetitions keeps its states', () => {
  const set = new RE2.Set([1, 2, 3, 4, 5].map((i) => `[^,]{1000}${i}`));
  const text = ('lorem ipsum '.repeat(82) + ',').repeat(100);
  set.match(text);
  inTime(300, () => assert.deepEqual(set.match(text), []));
  assert.deepEqual(
    set.match(`,${'x'.repeat(1001)}4, ${'y'.repeat(999)}2,${'z'.repeat(998)}5`),
    [1, 3],
  );

  const words = new RE2.Set(Array.from({ length: 100 }, (_, i) => 'a'.repeat(190) + i));
  const almost = ('a'.repeat(180) + 'b').repeat(56);
  words.match(almost);
  inTime(300, () => words.match(almost));
  assert.deepEqual(words.match('a'.repeat(200) + '57'), [5, 57]);
});

test('a set takes unnamed groups for (?:...), which decides what fits into its memory', () => {
  assert.equal(new RE2.Set(['([\\D]|([\\PL])){718}']).size, 1);
  const named = ['([\\D]|(?<n>[\\PL])){718}'];
  assert.throws(() => new RE2.Set(named), { message: 'RE2.Set could not be compiled.' });
});

test('a set with large states does not build them again in every call', () => {
  const letters = ['ab', 'ac', 'ad', 'ae', 'af', 'ag', 'ah'];
  const set = new RE2.Set(letters.map((two, i) => `[${two}].{900}${i}`));
  const text = ('a'.repeat(895) + '\n').repeat(30);
  set.match(text);
  inTime(100, () => assert.deepEqual(set.match(text), []));
  assert.deepEqual(set.match('a'.repeat(901) + '3'), [3]);
});

test('sets share beginnings without mixing up the patterns', () => {
  const patterns = [
    'ab',
    'abc',
    'abd$',
    'ab',
    '(?i)ABC',
    '[ab]{2}x',
    '[ab]{2}y',
    'a|abq',
    '',
    'é1',
    'é2',
  ];
  const set = new RE2.Set(patterns, 'u');
  for (const text of ['ab', 'xabc', 'abd', 'abdx', 'ABC', 'bax', 'aay', 'q', 'é2']) {
    const expected = patterns.flatMap((p, i) => (new RE2(p, 'u').test(text) ? [i] : []));
    assert.deepEqual(set.match(text), expected, text);
    assert.deepEqual(set.match(Buffer.from(text)), expected, `${text}, as bytes`);
  }
});

test('adjacent matches of a large pattern', () => {
  const text = '- '.repeat(50_000);
  const pattern = '(?:(?:\\b|a)*){1000}';
  inTime(400, () => assert.equal(text.match(new RE2(pattern, 'g')).length, 100_001));
  inTime(400, () => assert.equal(text.match(new RE2(pattern + '[ -]', 'g')).length, 100_000));
  const groups = new RE2(`(${pattern})([ -])`, 'g');
  inTime(400, () => assert.equal(text.replace(groups, '.'), '.'.repeat(100_000)));
  // The answer is kept for each kind of character in front of the match.
  assert.deepEqual('a-a -\n-a'.match(new RE2('(?m:^|\\b)-|\\b', 'g')), [
    '',
    '-',
    '',
    '',
    '-',
    '',
    '',
  ]);
});

test('exec() and test() loops over a Buffer are linear', () => {
  const loops = {
    'test, g': [new RE2('a', 'g'), 'test'],
    'exec, g': [new RE2('\\w+ ?', 'g'), 'exec'],
    'exec with groups': [new RE2('(a)( )', 'g'), 'exec'],
    'test, y': [new RE2('a ', 'y'), 'test'],
    'rare text in the pattern': [new RE2('a|needle', 'g'), 'test'],
  };
  for (const [name, [re, method]] of Object.entries(loops)) {
    const count = (bytes) => {
      let n = 0;
      while (re[method](bytes)) ++n;
      return n;
    };
    const short = Buffer.from('a '.repeat(20_000));
    const long = new Uint8Array(Buffer.from('a '.repeat(320_000)));
    const least = (bytes, n) =>
      Math.min(...[1, 2, 3].map(() => milliseconds(() => assert.equal(count(bytes), n))));
    const small = least(short, 20_000);
    const large = least(long, 320_000);
    assert.ok(large < Math.max(small, 2) * 80, `${name}: ${small} ms, then ${large} ms`);
  }
});

test('one match does not cost a copy of the Buffer', () => {
  const bytes = Buffer.alloc(4 << 20, 'x');
  bytes.write('hello 42');
  const digits = new RE2('\\d+');
  const groups = new RE2('(\\d)(\\d)');
  const start = new RE2('^\\x89PNG');
  inTime(200, () => {
    for (let i = 0; i < 1000; ++i) {
      assert.equal(digits.exec(bytes).index, 6);
      assert.equal(groups.exec(bytes)[2][0], 50);
      assert.equal(start.test(bytes), false);
    }
  });
});

test('Buffers give the same matches as strings, also between two matches', () => {
  const patterns = [
    '\\b\\w+\\b',
    '^\\w+',
    '(?m)^(\\w)(\\w*)$',
    '(a+)(b)?$',
    '\\Bb+',
    'a|b|$',
    'ab',
    '(?:a|ab)(c|bcd)?',
    '\\z',
    'x*',
  ];
  const lines = ['ab abc', 'aab', '', 'bbb abcd ab', 'a-b', 'x'];
  for (const size of [1, 8, 60]) {
    const text = Array.from({ length: size * 6 }, (_, i) => lines[(i * i) % 6]).join('\n');
    const bytes = Buffer.from(text);
    for (const pattern of patterns) {
      for (const flags of ['g', 'gd']) {
        const byString = new RE2(pattern, flags);
        const byBytes = new RE2(pattern, flags);
        for (let at = 0; at <= text.length; at += 1 + (at % 5)) {
          byString.lastIndex = byBytes.lastIndex = at;
          const a = byString.exec(text);
          const b = byBytes.exec(bytes);
          assert.deepEqual(
            b && [b.index, ...Array.from(b, (x) => x?.toString())],
            a && [a.index, ...a],
          );
          assert.deepEqual(b?.indices, a?.indices);
          assert.equal(byBytes.lastIndex, byString.lastIndex);
          byString.lastIndex = byBytes.lastIndex = at;
          assert.equal(byBytes.test(bytes), byString.test(text));
        }
      }
      const sticky = [new RE2(pattern, 'y'), new RE2(pattern, 'y')];
      for (let at = 0; at <= text.length; at += 7) {
        sticky[0].lastIndex = sticky[1].lastIndex = at;
        assert.equal(sticky[1].exec(bytes)?.[0].toString(), sticky[0].exec(text)?.[0]);
      }
      assert.equal(new RE2(pattern).search(bytes), new RE2(pattern).search(text));
    }
  }
});

test('a Buffer may change between two calls', () => {
  const bytes = Buffer.from('a1 b2 c3');
  const re = new RE2('[a-z](\\d)', 'g');
  assert.equal(re.exec(bytes)[1].toString(), '1');
  bytes.write('x9', 3);
  assert.equal(re.exec(bytes)[1].toString(), '9');
});

test(
  'binary input and output longer than a string can be',
  { skip: os.totalmem() < 2 ** 33 },
  () => {
    const bytes = Buffer.alloc(2 ** 29, 'x'); // a string ends 24 units before
    bytes.write('needle');
    bytes.write('é!', bytes.length - 3);
    assert.equal(new RE2('needle').test(bytes), true);
    assert.equal(new RE2('(é)!$').exec(bytes).index, bytes.length - 3);
    assert.equal(new RE2('(n)e+').exec(bytes)[0].toString(), 'nee');
    assert.equal(new RE2('zzz').search(bytes), -1);
    assert.deepEqual(new RE2.Set(['needle', 'zzz', '!$']).match(bytes), [0, 2]);
    assert.deepEqual(
      new RE2.Set(['needle', 'zzz', '!$', 'y', '^x', '^n', 'é']).match(bytes),
      [0, 2, 5, 6],
    );
    assert.equal(RE2.getUtf16Length(bytes), bytes.length - 1);
    const shorter = new RE2('^n').replace(bytes, '');
    assert.equal(shorter.length, bytes.length - 1);
    assert.equal(shorter.subarray(0, 7).toString(), 'eedlexx');
    const longer = new RE2('x', 'g').replace(Buffer.alloc(2 ** 20, 'x'), 'y'.repeat(600));
    assert.equal(longer.length, 600 * 2 ** 20);
    assert.equal(longer.at(-1), 121);
  },
);

const inNewProcess = (code) =>
  execFileSync(process.execPath, ['-e', code], {
    cwd: fileURLToPath(new URL('..', import.meta.url)),
    encoding: 'utf8',
  }).trim();

test('patterns nested as deep as allowed do not overflow the stack', () => {
  const code = `
    const RE2 = require('./re2.js');
    const nest = (open, inner, close, n = 250) => open.repeat(n) + inner + close.repeat(n);
    for (const p of [
      nest('(a|', 'x', ')*b'),
      nest('(a?', 'x', ')*'),
      nest('(?:a|b', '(?:c[ab]){0,1000}z', ')*', 249),
      nest('(é|\\\\b', '[à-ü]', ')*é'),
      nest('(?:a|ab|abc|b', 'x', ')*?'),
    ]) {
      const text = 'abcabxé';
      for (const s of [text, Buffer.from(text), text.repeat(1000)]) {
        new RE2(p).test(s);
        new RE2(p).exec(s);
      }
      new RE2.Set([p, '1', '2', '3', '4', '5']).match(text);
    }
    console.log('done');`;
  assert.equal(inNewProcess(code), 'done');
  const tooDeep = { name: 'SyntaxError', message: 'pattern nests too deeply' };
  assert.throws(() => new RE2('(a|'.repeat(251) + 'x' + ')*b'.repeat(251)), tooDeep);
  // Shared beginnings nest too.
  const words = (n) => Array.from({ length: n }, (_, i) => 'a'.repeat(i + 1));
  assert.equal(new RE2(words(80).join('|') + '|b').exec('cb').index, 1);
  assert.throws(() => new RE2(words(2000).join('|')), tooDeep);
  assert.deepEqual(new RE2.Set(words(300)).match('baaa'), [0, 1, 2]);
});

test('counted repetitions do not nest', () => {
  const optional = new RE2('^(?:(a)(b)?){0,1000}c');
  assert.deepEqual([...optional.exec('ab'.repeat(999) + 'ac')].slice(1), ['a', 'b']);
  assert.equal(new RE2('x{0,3}?y').exec('xxxxy').index, 1);
  assert.equal(new RE2('(?:a*){2,5}b').exec(Buffer.from('caab')).index, 1);
});

// Scripts stopped by the timeout of node:vm leave the engine wherever it was.
function interrupted(rounds, script, context) {
  for (let i = 0; i < rounds; ++i) {
    const sandbox = { ...context };
    try {
      vm.runInNewContext(script, sandbox, { timeout: 1 + (i % 3) });
    } catch (error) {
      if (error.code !== 'ERR_SCRIPT_EXECUTION_TIMEOUT') throw error;
    }
    if (sandbox.re) context.check(sandbox.re);
  }
}

test('an object still works after a search in it was stopped', () => {
  const text = Array.from(
    { length: 6000 },
    (_, i) => 'abc'[(Math.imul(i * i + 7, 2654435761) >>> 13) % 3],
  ).join('');
  const makers = {
    'without groups': () => new RE2('(?:a[abc]{20}|b[abc]{21}|c[abc]{22})c', 'u'),
    'with groups': () => new RE2('(?:(a)|(b[abc]{3})|(c))+b[abc]{12}c', 'u'),
    set: () => new RE2.Set(['a[abc]{20}b', 'b[abc]{21}a', 'c[abc]{12}c', 'ab{7}', '[ac]{9}b'], 'u'),
  };
  for (const [name, make] of Object.entries(makers)) {
    for (const s of [text, Buffer.from(text)]) {
      const run = (re) =>
        JSON.stringify(re.match(s)?.map((x) => x?.toString())) + String(re.search?.(s));
      const expected = run(make());
      interrupted(60, 'for (;;) { re = make(); run(re); }', {
        make,
        run,
        check: (re) => assert.equal(run(re), expected, name),
      });
      assert.equal(run(make()), expected, `${name}, a new object`);
    }
  }
});

test('a timeout while code is generated for the first time does not matter to other patterns', () => {
  const code = `
    const vm = require('node:vm');
    const RE2 = require('./re2.js');
    const text = 'some words '.repeat(600);
    for (let i = 0; i < 100; i++) {
      const re = new RE2('(?:a[a-z]{20}|w[a-z ]{21})c', 'u');
      try {
        vm.runInNewContext('for (;;) re.exec(text)', { re, text }, { timeout: 1 });
      } catch {}
    }
    const other = new RE2('(a+)b', 'u');
    for (let i = 0; i < 5000; i++) if (other.exec('xaab').index !== 1) throw new Error('wrong');
    if (!new RE2('\\\\p{Lu}{1,3}').test('É')) throw new Error('wrong');
    console.log('done');`;
  for (let i = 0; i < 3; ++i) assert.equal(inNewProcess(code), 'done');
});

test('generated code does not repeat long attempts in a loop', () => {
  const text = 'a'.repeat(300_000); // enough to ask for generated code at once
  for (const pattern of ['(?:a{999}b|a)*', '(?:[a-z]{999}-|[a-z])*', '(?:a{998}b|a{997}c|[ad])*']) {
    inTime(100, () => assert.equal(new RE2(pattern, 'u').exec(text)[0].length, text.length));
  }
});

test('properties are defined, not assigned', () => {
  class Rule extends RE2 {
    get source() {
      return 'rule';
    }
    set global(value) {
      throw new Error('setter called');
    }
  }
  const rule = new Rule('a', 'g');
  assert.deepEqual([rule.source, rule.global, rule.test('a')], ['a', true, true]);
  class Rules extends RE2.Set {
    get size() {
      return 1;
    }
  }
  assert.equal(new Rules(['a', 'b']).size, 2);
  const code = `
    const RE2 = require('./re2.js');
    Object.freeze(RE2.prototype);
    Object.freeze(RE2.Set.prototype);
    console.log(new RE2('a').test('a'), new RE2.Set(['a']).test('a'));`;
  assert.equal(inNewProcess(code), 'true true');
  assert.equal(
    Object.keys(new RE2('a')).join(),
    'internalSource,lastIndex,hasIndices,sticky,unicode,dotAll,multiline,ignoreCase,global,flags,source',
  );
  assert.equal(Object.keys(new RE2.Set([])).join(), 'maxMem,anchor,size,source,sources,flags');
});

test('lastIndex and sources can be read through other objects', () => {
  const re = new RE2('a', 'g');
  re.lastIndex = 3;
  assert.equal(Object.create(re).lastIndex, 3);
  assert.equal(RE2.prototype.lastIndex, undefined);
  const set = new RE2.Set(['a']);
  assert.deepEqual(new Proxy(set, {}).sources, ['a']);
  set.sources = 7;
  assert.equal(set.sources, 7);
});

test('every Buffer in a result has memory of its own', () => {
  const bytes = Buffer.from('abc, ' + 'd'.repeat(100) + ', é');
  const results = [
    ...new RE2('b').exec(bytes),
    ...new RE2('b').match(bytes),
    ...new RE2('\\w+', 'g').match(bytes),
    ...new RE2(', ').split(bytes),
    new RE2('b').replace(bytes, 'x'),
    new RE2('none').replace(bytes, 'x'),
  ];
  for (const result of results) {
    assert.equal(result.byteOffset, 0);
    assert.equal(result.buffer.byteLength, result.length);
  }
});

test('a replacer may use the object it was called for', () => {
  const re = new RE2('(a)(b)?', 'g');
  const replaced = re.replace(Buffer.from('aaab'), (match) => {
    re.test('zzzab');
    return `<${match}>`;
  });
  assert.deepEqual(replaced, Buffer.from('<a><a><ab>'));
  const offsets = [];
  re.replace('xa\u00e9ab', (...args) => {
    offsets.push(args[3]);
    re.test('zzzab');
    return '';
  });
  assert.deepEqual(offsets, [1, 3]);
});

test('groups after "any text up to" are kept in patterns that are used often', () => {
  const cases = [
    ['a[^]*?(b)'.replace('[^]', '[\\s\\S]'), 'xa\n b', ['a\n b', 'b']],
    ['a([\\s\\S]*?)(bc)(d)?', 'a--bc', ['a--bc', '--', 'bc', undefined]],
    ['a([\\s\\S]*?)b(c)', 'a-b-bcc', ['a-b-bc', '-b-', 'c']],
  ];
  for (const [pattern, text, expected] of cases) {
    const re = new RE2(pattern);
    for (let i = 0; i < 5000; ++i) assert.deepEqual([...re.exec(text)], expected, `call ${i}`);
  }
});

test('lines: ^ and $ with the m flag, and text up to the next delimiter', () => {
  const text = '  b \na  \n\n \tb\n# x\n<!-- a\n-->c<!---->'.repeat(30);
  const cases = [
    ['^\\s*b', 'gm', 31],
    ['^#+ .*$', 'gm', 30],
    ['[ \\t]+$', 'gm', 60],
    ['[ ]*$', 'gm', 241],
    ['^$', 'gm', 30],
    ['<!--([\\s\\S]*?)-->', 'g', 60],
    ['a[\\s\\S]*?b', 'g', 59],
  ];
  for (const [pattern, flags, count] of cases) {
    const re = new RE2(pattern, flags);
    for (let i = 0; i < 100; ++i)
      assert.equal(text.match(re).length, count, `${pattern}, call ${i}`);
    assert.equal(re[Symbol.match](Buffer.from(text)).length, count, pattern);
    let found = 0;
    for (const bytes = Buffer.from(text); found < count && re.exec(bytes); re.lastIndex ||= 1)
      ++found;
    assert.ok(found > 0);
  }
});

test('a class of one letter in both cases next to another single character', () => {
  // RE2 reads [Kk] as a literal of either case and folds it when it joins it with a neighbour.
  for (const [pattern, text, expected] of [
    ['[Kk]', '\u212a', false],
    ['s|[Kk]', '\u212a', true],
    ['[kK]|\\d', '\u212a', true],
    ['x[b]|x[Ss]', 'x\u017f', true],
    ['a|[Ss]b', '\u017fb', false],
    ['a|[Aa]', '\u212a', false],
    ['a|[Kkq]', '\u212a', false],
  ]) {
    assert.equal(new RE2(pattern).test(text), expected, pattern);
    assert.equal(new RE2(pattern).test(Buffer.from(text)), expected, `${pattern}, bytes`);
  }
});

test('global searches with generated code do not read the same text again for every match', () => {
  const text = ('a'.repeat(1800) + '9').repeat(550);
  for (const [pattern, matches] of [
    ['[a-z]{4,}-|9', 550],
    ['(?:ab)+c|9', 550],
    ['a[a-z]*-|9', 550],
  ]) {
    for (const input of [text, Buffer.from(text)]) {
      const re = new RE2(pattern, 'g');
      const count = () => {
        let n = 0;
        while (re.exec(input) !== null) n++;
        return n;
      };
      for (let i = 0; i < 5; i++) count(); // until there is generated code
      inTime(150, () => assert.equal(count(), matches));
      inTime(150, () => assert.equal(input.toString().replace(re, '').length, text.length - 550));
    }
  }
});

test('neighbouring repetitions of the same class are merged before the size is measured', () => {
  const merged = ['\\pL+\\pL{0,900}', '\\p{L}*\\p{L}{1,1000}'];
  for (const pattern of merged) {
    assert.equal(new RE2(pattern).test('aaa'), true);
    assert.deepEqual(new RE2.Set([pattern]).match('aaa'), [0]);
  }
  assert.deepEqual(new RE2.Set(['\\w+\\w{0,900}'], 'u', { maxMem: 10000 }).match('aaa'), [0]);
  assert.throws(() => new RE2('\\pL{900}\\PL'), SyntaxError);
});
