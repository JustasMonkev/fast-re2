import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import os from 'node:os';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import vm from 'node:vm';

import RE2 from '../re2.js';
import { leastCpuMs } from './cpu-time.mjs';

const milliseconds = (f) => {
  const start = process.cpuUsage();
  f();
  const { user, system } = process.cpuUsage(start);
  return (user + system) / 1000;
};
// The limits below leave room for slow machines, and are well below what the bug took on a fast one.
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
  inTime(300, () => assert.deepEqual(set.match(text), []));
  assert.deepEqual(set.match('a'.repeat(901) + '3'), [3]);
});

test('the source of a set escapes a slash that is only inside a class', () => {
  const set = new RE2.Set(['a[/]', 'b/', '[/]c/']);
  assert.deepEqual(set.sources, ['a[\\/]', 'b\\/', '[\\/]c\\/']);
  assert.equal(set.source, new RE2('a[/]|b/|[/]c/').source);
  assert.deepEqual(set.match('a/c/'), [0, 2]);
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
    // Both read the same amount of text, so that Windows CPU time does not round one down to zero.
    const small = leastCpuMs(() => {
      for (let i = 0; i < 16; i++) assert.equal(count(short), 20_000);
    }, 3);
    const large = leastCpuMs(() => assert.equal(count(long), 320_000), 3);
    assert.ok(large < Math.max(small, 10) * 4, `${name}: ${small} ms, then ${large} ms`);
  }
});

test('one match does not cost a copy of the Buffer', () => {
  const bytes = Buffer.alloc(4 << 20, 'x');
  bytes.write('hello 42');
  const digits = new RE2('\\d+');
  const groups = new RE2('(\\d)(\\d)');
  const start = new RE2('^\\x89PNG');
  inTime(400, () => {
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
    const text = Array(size).fill(lines.join('\n')).join('\n');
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

const inNewProcess = (code, ...args) =>
  execFileSync(process.execPath, [...args, '-e', code], {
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

test('sets that can only match at the start of a text stop early with the same answers', () => {
  const lists = [
    ['^', '^$', '^a', '^b+$', '^\\b', '^\\B', '^(?:a|b)*c'],
    ['^get', '^get /bb', '^get /cc', '^get /cc$', '^get /ee', '^get /cc.'],
    ['^/x/one', '^/x/two', '^/x/tri', '^/x/for', '^/x/fiv', '^/x/.*six$'],
    ['(?m)^aaa', '^bbb', '^ccc', '^ddd', '^eee', '^fff'],
    ['^a', '$'],
    ['^a', '^b|c'],
    ['^a', '\\bb'],
    ['^a', '^b', ''],
    ['^é1', '^é2', '^\\n+b', '^中.*文'],
  ];
  const starts = ['', 'a', 'bbb', 'c', 'get /cc', 'get /q', '/x/two', '/x/', 'é2', '\n\nb', '中'],
    fills = ['', '\naaa', ' b', '/zz', ' six', '文', '.', '\ud83d\ude00'];
  for (const patterns of lists)
    for (const flags of ['u', 'mu', 'iu'])
      for (const anchor of ['unanchored', 'start', 'both']) {
        const set = new RE2.Set(patterns, flags, { anchor }),
          begin = anchor === 'unanchored' ? '' : '\\A',
          end = anchor === 'both' ? '\\z' : '',
          each = patterns.map((p) => new RE2(`${begin}(?:${p})${end}`, flags));
        for (const start of starts)
          for (const fill of fills)
            for (const pad of [0, 1030]) {
              const text = start + '-'.repeat(pad) + fill,
                expected = each.flatMap((re, i) => (re.test(text) ? [i] : [])),
                message = `${patterns} ${flags} ${anchor} ${JSON.stringify(start)} ${pad} ${fill}`;
              assert.deepEqual(set.match(text), expected, message);
              assert.equal(set.test(text), expected.length > 0, message);
              assert.deepEqual(set.match(Buffer.from(text)), expected, `${message}, as bytes`);
            }
      }
});

test('a set prefix hit does not hide later matches in the same anchored search', () => {
  const set = new RE2.Set(
    ['^get', '^get.*last$', '^get.*missing', '^post', '^put', '^delete'],
    'u',
  );
  const text = 'get' + '😀'.repeat(1024) + 'last';
  for (let i = 0; i < 40; ++i) assert.deepEqual(set.match('other'), []);
  assert.deepEqual(set.match(text), [0, 1]);
  assert.deepEqual(set.match(text + '!'), [0]);
  assert.deepEqual(set.match('!' + text), []);
});

test('patterns nested far too deeply are refused with a SyntaxError', () => {
  const nested = '(?:'.repeat(20_000) + 'a' + 'b)?'.repeat(20_000);
  const tooDeep = { name: 'SyntaxError', message: 'pattern nests too deeply' };
  assert.throws(() => new RE2(nested), tooDeep);
  // The check of nested counts goes through the whole group.
  assert.throws(() => new RE2(`(?:${nested}){2}`), tooDeep);
  assert.throws(() => new RE2('(?:(?:a{20}){20}){20}'), /invalid repetition size: \{20\}$/);
});

test('a class with more ranges than a call can take arguments is merged into another', () => {
  let members = '';
  for (let i = 0; i < 80_000; i++) members += String.fromCodePoint(0x20000 + 2 * i);
  const re = new RE2(`[${members}]|x`);
  assert.deepEqual(
    ['x', '\u{20002}', '\u{20003}'].map((s) => re.test(s)),
    [true, true, false],
  );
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
      } catch (error) {
        if (error.code !== 'ERR_SCRIPT_EXECUTION_TIMEOUT') throw error;
      }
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
    inTime(300, () => assert.equal(new RE2(pattern, 'u').exec(text)[0].length, text.length));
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
    console.log([new RE2('a').test('a'), new RE2.Set(['a']).test('a')].join(' '));`;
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
    ['a[\\s\\S]*?(b)', 'xa\n b', ['a\n b', 'b']],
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
    const bytes = Buffer.from(text);
    assert.equal(re[Symbol.match](bytes).length, count, pattern);
    let found = 0;
    for (let match; found <= count && (match = re.exec(bytes)); ++found) {
      if (!match[0].length) re.lastIndex++;
    }
    assert.equal(found, count, pattern);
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
  const text = ('a'.repeat(4000) + '9').repeat(3000);
  for (const pattern of ['[a-z]{4,}-|9', 'a[a-z]*-|9']) {
    for (const input of [text, Buffer.from(text)]) {
      // A new object each time, as one that has wasted too much stops using generated code.
      inTime(400, () => {
        const re = new RE2(pattern, 'g');
        const result = typeof input === 'string' ? input.replace(re, '') : re.replace(input, '');
        assert.equal(result.length, 12_000_000);
      });
      inTime(400, () => {
        const re = new RE2(pattern, 'g');
        let n = 0;
        while (re.exec(input) !== null) n++;
        assert.equal(n, 3000);
      });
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

test('source escapes a slash in a class and internalSource keeps the m flag', () => {
  assert.equal(new RE2('[/]').source, '[\\/]');
  assert.equal(new RE2('[!-/]x').source, '[!-\\/]x');
  assert.equal(new RE2('a', 'm').internalSource, '(?m)a');
  assert.equal(new RE2(new RE2('a', 'm'), 'i').internalSource, '(?m)a');
  assert.equal(new RE2(Buffer.from([0xed, 0xa0, 0x80])).source, '\ufffd'.repeat(3));
  assert.deepEqual(new RE2.Set([Buffer.from([0xed, 0xa0, 0x80])]).sources, ['\ufffd'.repeat(3)]);
});

test('internalSource shows a property behind a class with a range that ends at "["', () => {
  // The range is --[ and no name of the form [:alpha:] follows, so the class ends at the first "]".
  assert.equal(
    new RE2('[--[:alpha:]\\p{ASCII_Hex_Digit}x').internalSource,
    '[--[:alpha:][\\x{30}-\\x{39}\\x{41}-\\x{46}\\x{61}-\\x{66}]x',
  );
  assert.equal(
    new RE2('[[:alpha:]\\p{ASCII_Hex_Digit}x]').internalSource,
    '[[:alpha:]\\x{30}-\\x{39}\\x{41}-\\x{46}\\x{61}-\\x{66}x]',
  );
});

test('bad escapes and classes throw', () => {
  // Its lower 16 bits are those of "n".
  assert.throws(() => new RE2('\\\u{1006e}'), /invalid escape sequence: \\\u{1006e}$/u);
  assert.throws(() => new RE2('\\é'), /invalid escape sequence: \\é/);
  assert.throws(() => new RE2('\\u'), /invalid escape sequence: \\u$/);
  new RE2('[^]a]');
  assert.throws(() => new RE2('[^]'), /missing \]/);
  assert.equal(new RE2('[^]]').test('3'), true);
});

test('replace converts the replacer even when nothing matches', () => {
  const bad = {
    toString: () => {
      throw new RangeError('no');
    },
  };
  assert.throws(() => new RE2(']').replace('', bad), RangeError);
  assert.throws(() => new RE2('a', 'g').replace('b', Symbol()), TypeError);
});

test('a non-global exec from lastIndex reports indices like its index', () => {
  const re = new RE2('(a)(b)', 'd');
  re.lastIndex = 1;
  assert.deepEqual(
    [...re.exec('xab').indices],
    [
      [0, 2],
      [0, 1],
      [1, 2],
    ],
  );
  const empty = new RE2('', 'd');
  empty.lastIndex = 2;
  assert.deepEqual([...empty.exec('cc').indices], [[0, 0]]);
});

test('matching from lastIndex inside a run that a guard skips', () => {
  for (const flags of ['', 'g', 'y']) {
    const re = new RE2('^s|\\s+$', flags);
    re.lastIndex = 1;
    assert.equal(re.exec('\t\n')[0], '\n');
  }
  const re = new RE2('^s|\\s+$', 'g');
  re.lastIndex = 1;
  assert.deepEqual(
    [...'\t\n'.matchAll(re)].map((m) => m.index),
    [1],
  );
});

test('native regular expressions keep the meaning of the pattern', () => {
  assert.equal(new RE2('\\b\\W').exec('1-')[0], '-');
  assert.equal(new RE2('\\b.0').exec('a 0')[0], ' 0');
  const nul = new RE2('[\\x00\\w]');
  nul.test('');
  assert.equal(nul.exec('\x01'), null);
  assert.deepEqual([...''.match(new RE2('(?s:a+)*'))], ['']);
  const zero = new RE2('(a)(b){0}(c)');
  zero.split('');
  assert.deepEqual([...zero.exec('ac')], ['ac', 'a', undefined, 'c']);
});

test('functions have the names and lengths of re2', () => {
  assert.equal(RE2.length, 0);
  assert.deepEqual(
    ['test', 'match', 'toString'].map((k) => RE2.Set.prototype[k].name),
    ['test', 'match', 'toString'],
  );
  const d = Object.getOwnPropertyDescriptor(RE2.prototype, Symbol.matchAll);
  assert.deepEqual([d.value.name, d.value.length, d.enumerable], ['', 1, true]);
});

test('a case-insensitive word is found in a long text', () => {
  const re = new RE2('Zebra', 'i');
  const text = 'x'.repeat(1000);
  assert.equal(re.test(`${text}zEBRA`), true);
  assert.equal(re.test(text), false);
  assert.equal(re.test(`${text}ZEBRA`), true);
});

test('a sticky match does not stop a later split from searching', () => {
  const re = new RE2('()*', 'y');
  assert.deepEqual([...re.match('-')], ['', '']);
  assert.deepEqual(re.split('-'), ['-']);
  assert.deepEqual('-'.split(new RE2('()*', 'y')), ['-']);
});

test('a replacer that returns bytes which are not UTF-8 is called once per match', () => {
  let calls = 0;
  const bytes = ['80', 'e2', '82ac'];
  const out = new RE2('\\d', 'g').replace('1a23', () => Buffer.from(bytes[calls++], 'hex'));
  assert.deepEqual([out, calls], ['\ufffda\u20ac', 3]);
  calls = 0;
  assert.deepEqual(
    [new RE2('(e\\d)').replace('e2', () => (++calls, Buffer.from('80', 'hex'))), calls],
    ['\ufffd', 1],
  );
});

test('a lazy loop does not stop inside a surrogate pair', () => {
  assert.deepEqual(new RE2('.+?').split('😀'), ['', '']);
  const re = new RE2('[^a]+?', 'g');
  assert.deepEqual([...re.match('😀')], ['😀']);
  assert.equal(re.exec('a😀')[0], '😀');
});

test('a class that holds U+10FFFF matches it (V8 drops it from [^...-\\u{10fffe}])', () => {
  assert.equal(new RE2('[\\0\\x{10ffff}]').test('\u{10ffff}'), true);
  assert.deepEqual(new RE2('\\d(\\0|\\x{10ffff})').split('0\u{10ffff}'), ['', '\u{10ffff}', '']);
});

test('a greedy prefix that can contain the pivot literal runs on to its last copy', () => {
  const text = `${'b'.repeat(300)}cdefbcdef`;
  assert.equal(new RE2('b[^x]+cdef').exec(text)[0], text);
  assert.equal(new RE2('b[^x]+ΩÉ').replace(Buffer.from(`${'b'.repeat(60)}ΩÉbΩÉ`), '').length, 0);
});

test('a pattern with \\C tests a string without the code made for Buffers', () => {
  assert.equal(new RE2('\\C*\\d_').test('9_'), true);
  assert.equal(new RE2('(\\C)*\\d_').test('x9_'), true);
});

test('(?< inside a class becomes (?P< like in re2', () => {
  const re = new RE2('[(?<]');
  assert.equal(re.internalSource, '[(?P<]');
  assert.equal(re.test('P'), true);
});

test('a pivot literal is not used when the prefix can run past the delimiter after it', () => {
  const text = `a timeout x. y timeout z.${'q'.repeat(300)}`;
  assert.equal(new RE2('[^,]*timeout[^.]*\\.').exec(text)[0], 'a timeout x. y timeout z.');
});

test('a repeated class that ends at U+10FFFF works in a native regex without the u flag', () => {
  assert.equal(new RE2('[^\\0-Z]*', 'g').exec('0')[0], '');
  assert.equal(new RE2('[^\\0-Z]+', 'g').exec('a😀b')[0], 'a😀b');
});

test('a lazy loop after a pivot literal stays lazy on Buffers', () => {
  assert.equal(new RE2('z+:z*?').exec(Buffer.from('z:z'))[0].toString(), 'z:');
  assert.equal(new RE2('\\d+-x+?').exec(Buffer.from('1-xx'))[0].toString(), '1-x');
});

test('the DFA skip table does not reuse a stale character on a byte string', () => {
  const re = new RE2('(.*)*x', 'y');
  re.search(Buffer.from('éx'));
  assert.equal(re.replace(Buffer.from('éx'), '').length, 0);
  assert.equal(re.lastIndex, 3);
});

test('trailing blanks of each line are replaced when the class has more than space and tab', () => {
  const text = `ab \r\ncd\t \r\nx${'y'.repeat(300)}  \r\n`;
  assert.equal(new RE2('[ \\t\\r]+$', 'gm').replace(text, '#'), `ab#\ncd#\nx${'y'.repeat(300)}#\n`);
});

test('blanks before an anchored choice are not skipped when the choice begins with one', () => {
  assert.equal(new RE2('^\\s*(?: x|yz)').test('   x'), true);
  assert.equal(new RE2('^\\s*(?: x|yz)').test('   y'), false);
});

test('byte scanners never read Latin-1 strings as arrays of numeric bytes', () => {
  const re = new RE2('b$');
  for (const length of [128, 4]) {
    const prefix = Buffer.alloc(length, 97);
    const input = Buffer.concat([prefix, Buffer.from('b')]);
    for (let i = 0; i < 12; i++) {
      assert.deepEqual(re.replace(input, '!'), Buffer.concat([prefix, Buffer.from('!')]));
      assert.deepEqual(re.split(input), [prefix, Buffer.alloc(0)]);
    }
  }
});

test('case folding accounts for letters inside a range with punctuation endpoints', () => {
  const upper = new RE2('[0-`]', 'i');
  const lower = new RE2('[`-~]', 'i');
  assert.equal(upper.test('k'), true);
  assert.equal(upper.test('K'), true);
  assert.equal(lower.exec('A')[0], 'A');
  assert.equal(new RE2('[^0-`]', 'i').test('k'), false);
});

test('a non-word boundary cannot match inside a surrogate pair', () => {
  const re = new RE2('\\B');
  for (let i = 0; i < 12; i++) {
    assert.equal(re.exec('a😀 ').index, 3);
    assert.equal(re.exec('a😀b').index, 3);
  }
});

test('counted nullable repeats keep their preferred endpoint and captures', () => {
  const re = new RE2('a(-*|a){2,}');
  assert.equal(re.test('a-a'), true);
  assert.deepEqual([...re.exec('a-a')], ['a-', '']);
  assert.equal(re.replace('a-a', '!'), '!a');
  assert.deepEqual(re.split('a-a'), ['', '', '', '', '']);
  assert.equal(new RE2('a(?:-*|a){2,}').exec('a-a')[0], 'a-');
  assert.equal(re.exec(Buffer.from('a-a'))[0].toString(), 'a-');
});

test('a lazy separator leaves the following spaces in the field', () => {
  assert.deepEqual(new RE2('\\s*,\\s*?').split('a,  b'), ['a', '  b']);
  assert.deepEqual(new RE2('\\s*,\\s*?').split('a , b  , c', 2), ['a', ' b']);
});

test('lazy leading whitespace removes only the first space', () => {
  assert.equal(new RE2('^\\s+?|\\s+$', 'g').replace('   a   ', ''), '  a');
});

test('an end-anchored repeated capture returns the last whole match or undefined', () => {
  const re = new RE2('(a)*$', 'g');
  assert.deepEqual([...re.exec('x')], ['', undefined]);
  assert.deepEqual([...re.exec('xaa')], ['aa', 'a']);
  assert.deepEqual([...new RE2('([^a])+$', 'g').exec('x😀')], ['x😀', '😀']);
});

test('matchAll ignores literal hits inside the leading word', () => {
  const text = 'foox foo '.repeat(40) + '\nfoo bar ';
  const hits = [...text.matchAll(new RE2('^(\\S+) (foo|bar) ', 'gm'))];
  assert.deepEqual(
    hits.map((m) => [m.index, ...m]),
    [
      [0, 'foox foo ', 'foox', 'foo'],
      [text.indexOf('\n') + 1, 'foo bar ', 'foo', 'bar'],
    ],
  );
});

test('a case-insensitive range that starts at k or s keeps its other letters', () => {
  // Both classes fold to three ranges whose starts are those of k and s on their own.
  for (const [source, word] of [
    ['a[k-p]', 'al'],
    ['a[s-v]', 'at'],
  ]) {
    const text = `xx ${word} yy`;
    assert.equal(new RE2(source, 'i').test(text), true);
    assert.equal(new RE2(source, 'i').test(text.toUpperCase()), true);
    assert.equal(new RE2(source, 'i').exec('zz '.repeat(200) + text).index, 603);
    assert.deepEqual(text.match(new RE2(source, 'gi')), [word]);
  }
  assert.equal(new RE2('a[k-p]', 'i').test('a\u212a'), true);
  assert.equal(new RE2('a[s-v]', 'i').test('a\u017f'), true);
});

test('matchAll takes its line-start shortcut only for a first group that is \\S+', () => {
  // The negated class has as many ranges as \s and the same ends, but keeps \r.
  const text = 'zz qq\n'.repeat(60) + 'a\rb foo \nc bar \n';
  const hits = [...text.matchAll(new RE2('^([^\\t\\n\\x14 ]+) (foo|bar) ', 'gm'))];
  assert.deepEqual(
    hits.map((m) => [m.index, ...m]),
    [
      [360, 'a\rb foo ', 'a\rb', 'foo'],
      [369, 'c bar ', 'c', 'bar'],
    ],
  );
});

test('exec keeps a repeated group that can match nothing empty', () => {
  // A RegExp retries such a group for a longer match, RE2 takes the empty one.
  for (const [source, text, expected] of [
    ['(?:b??)?', 'b', ''],
    ['(?:(?:b??))?', 'b', ''],
    ['a(?:b??)?', 'ab', 'a'],
    ['(?:|b)?b', 'bb', 'b'],
    ['(?:^|b)?', 'b', ''],
    ['(?:\\b|b)?', 'b', ''],
    ['(?:b{0,1}?)?', 'b', ''],
    ['(?:[bc]??)?', 'b', ''],
    ['(?:b?)?', 'b', 'b'],
    ['(?:ab)?', 'ab', 'ab'],
  ]) {
    assert.deepEqual([...new RE2(source).exec(text)], [expected], source);
    assert.deepEqual([...text.match(new RE2(source))], [expected], source);
    assert.deepEqual([...new RE2(source).exec(Buffer.from(text))].map(String), [expected], source);
  }
});

test('a word boundary at the start of a match in a long text sees the character before', () => {
  const spaces = ' '.repeat(300);
  const match = new RE2('\\b\\w{0,5}-foo').exec('abcdefgh-foo' + spaces);
  assert.deepEqual([match.index, match[0]], [8, '-foo']);
  assert.deepEqual(('xfooyfoo foo' + spaces).match(new RE2('\\b\\w*?foo', 'g')), ['xfoo', 'foo']);
});

test('test() repeats a group as a whole', () => {
  const cases = [
    ['^(\\d+)?-x$', '-x', true],
    ['^v(\\d+)?\\.(\\d+)$', 'v.1', true],
    ['^(a+)?$', '', true],
    ['(\\d{2}){3}', '1234', false],
    ['(\\d{2}){3}', '123456', true],
    ['^([ab]{2})+$', 'abb', false],
    ['^#([0-9a-f]{3}){1,2}$', '#abcd', false],
    ['^#([0-9a-f]{3}){1,2}$', '#abcdef', true],
  ];
  for (const [source, text, expected] of cases) {
    const re = new RE2(source);
    // The way to answer changes after a few calls.
    for (let i = 0; i < 20; i++) assert.equal(re.test(text), expected, `${source} on ${text}`);
    assert.equal(re.exec(text) !== null, expected, `${source} on ${text}`);
  }
});

test('the last round of a loop does not reset the groups in it, however often it ran', () => {
  const cases = [
    ['^(?:x(a+)*)+z', 'xaaxz', 'aa'],
    ['^(?:(a+)*x)+$', 'aaxx', 'aa'],
    ['^(?:x(a+)+|y)+$', 'xay', 'a'],
  ];
  for (const [source, text, group] of cases) {
    const re = new RE2(source);
    for (let i = 0; i < 20; i++) assert.equal(re.exec(text)[1], group, `${source} on ${text}`);
  }
});

test('the newline after a match can begin the next one', () => {
  const text = '\nGET\nGET\n\nGET\n' + '-'.repeat(300);
  assert.deepEqual(text.match(new RE2('\\n+GET$', 'gm')), ['\nGET', '\nGET', '\n\nGET']);
});

test('a global search goes on inside of a run of characters outside of the BMP', () => {
  const text = '😀😀a😀😀😀b😀';
  const re = new RE2('😀{2,}[a-z]😀', 'g');
  const all = ['😀😀a😀', '😀😀b😀'];
  for (let i = 0; i < 20; i++) {
    assert.deepEqual([...text.matchAll(re)].flat(), all);
    assert.deepEqual([re.exec(text)[0], re.exec(text)[0], re.exec(text)], [...all, null]);
  }
});

test('a pattern whose end can fail behind an optional rest of the line takes linear time', () => {
  const re = new RE2('^(a+(?:a.*)?$)[bc]');
  const text = 'a'.repeat(60_000);
  re.exec(text);
  inTime(100, () => assert.equal(re.exec(text), null));
});

test('patterns too large for the stack of a native RegExp still match', () => {
  const loops = new RE2('x' + '[a-c]+[d-f]+'.repeat(1000));
  const text = 'x' + 'ad'.repeat(1000);
  for (const input of [text, text + 'ad'.repeat(100)]) {
    assert.equal(loops.test(input), true);
    assert.equal(loops.exec(input)[0].length, text.length);
  }
  assert.equal(loops.test(text.slice(0, -1)), false);

  let members = '';
  for (let i = 0; i < 90_000; i++) members += String.fromCodePoint(0x20000 + 2 * i);
  const re = new RE2(`[${members}]a+b`);
  assert.equal(re.test('\u{20002}aab'), true);
  assert.equal(re.test('\u{20003}aab'), false);
  assert.equal(re.exec('-\u{20002}aab').index, 1);
});

test('a replacement in a long text does not depend on the chunks that it is made in', () => {
  // The chunks end at multiples of 65,536 divided by the length of the replacement.
  for (const replacement of ['', '#', 'é', '--', '***', '1234', '12345', '日'])
    for (const run of [1, 5, 70_000])
      for (const offset of [-2, -1, 0]) {
        const chunk = Math.floor(65_536 / Math.max(1, replacement.length));
        const text = 'é'.repeat(chunk + offset) + '7'.repeat(run) + 'ab 12\n'.repeat(chunk / 3);
        for (const source of ['\\d+', '\\d']) {
          const expected = text.replace(new RegExp(source, 'g'), replacement);
          assert.ok(text.replace(new RE2(source, 'g'), replacement) === expected);
          const wide = `${text}日1`;
          assert.ok(
            wide.replace(new RE2(source, 'g'), replacement) === `${expected}日${replacement}`,
          );
        }
      }
});

test('a named group keeps its name behind an escaped parenthesis and a slash', () => {
  const source = '\\(?<a/(?<n>x)';
  const re = new RE2(source, 'g');
  assert.equal(re.source, '\\(?<a\\/(?<n>x)');
  assert.equal(re.internalSource, '\\(?<a\\/(?P<n>x)');
  // The flag g keeps the pattern from a native RegExp.
  const match = re.exec('-(<a/x');
  assert.deepEqual([match.index, ...match, match.groups.n], [1, '(<a/x', 'x', 'x']);
  assert.equal(new RE2(source).search('-<a/x'), 1);
});

test('the constructor refuses a group name that RE2 does not take', () => {
  for (const name of ['$', '$a', 'a$', 'a$b'])
    assert.throws(() => new RE2(`(?<${name}>x)y`), {
      name: 'SyntaxError',
      message: `invalid named capture group: (?P<${name}>`,
    });
});

test('a search between delimiters finds a literal that contains the delimiter', () => {
  const rest = '.'.repeat(300);
  for (const [source, text, index] of [
    ['aa[^-]*error-S[^-]*-', 'error-Saaerror-S -', 7],
    ['abc[^/]*errork/[^/]*/', 'errork/abcerrork/ /', 7],
    ['(a)[^-]*error-S[^-]*-', 'error-Serror-Saerror-S -', 14],
  ]) {
    for (const input of [text + rest, Buffer.from(text + rest)]) {
      assert.equal(new RE2(source).exec(input).index, index, source);
      assert.equal(new RE2(source).search(input), index, source);
    }
    assert.equal(
      (text + rest).replace(new RE2(source, 'g'), '#'),
      `${text.slice(0, index)}#${rest}`,
    );
  }
});

test('a native RegExp that could not be built does not hide a match', () => {
  const text = 'zzzzzzz://a0Zaa.-a--Z://x' + ' .'.repeat(200);
  const pieces = ['', '', ' .'.repeat(200)];
  const pattern = '[a-zA-Z0-9_.-]{7,}://[^"]?';
  assert.deepEqual(new RE2(pattern, 'g').split(text), pieces);
  // V8 throws when the stack is nearly full. Here only the sticky RegExp fails, only once.
  const code = `
    const NativeRegExp = RegExp;
    let failures = 0;
    const Failing = function (source, flags) {
      if (flags?.includes('y') && failures++ === 0) throw new RangeError('stack overflow');
      return new NativeRegExp(source, flags);
    };
    Failing.prototype = NativeRegExp.prototype;
    RegExp.prototype.constructor = Failing;
    const RE2 = require('./re2.js');
    const re = new RE2(${JSON.stringify(pattern)}, 'g');
    const first = re.split(${JSON.stringify(text)});
    console.log(JSON.stringify([failures > 0, first, re.split(${JSON.stringify(text)})]));
  `;
  assert.deepEqual(JSON.parse(inNewProcess(code)), [true, pieces, pieces]);
});

// Small patterns match Buffers as bytes and large ones decode UTF-8 in the engine. Both have to agree,
// so every check runs once in each mode.
for (const forced of ['0', '1'])
  test(`UTF-8 Buffer matching handles invalid, overlong, truncated, and mid-character boundaries (FAST_RE2_UTF8=${forced})`, () => {
    process.env.FAST_RE2_UTF8 = forced;
    try {
      // Invalid single bytes and truncated sequences fail classes, while unanchored search continues past them.
      for (const bad of [
        [0x80],
        [0xff],
        [0xc0, 0x80],
        [0xc1, 0xbf],
        [0xc2],
        [0xe2, 0x82],
        [0xf0, 0x9f, 0x98],
        [0xf5, 0x80, 0x80, 0x80],
      ]) {
        const buf = Buffer.from(bad);
        assert.equal(new RE2('.').exec(buf), null);
        assert.equal(new RE2('\\p{L}').exec(buf), null);
        const tail = Buffer.from([...bad, ...Buffer.from('Ža')]);
        const match = new RE2('(\\p{Lu}\\p{Ll}+)').exec(tail);
        assert.equal(match.index, bad.length);
        assert.equal(match[1].toString(), 'Ža');
      }

      // Truncated skippable lead bytes immediately before a valid match must not swallow the match.
      const word = new RE2('\\p{Lu}\\p{Ll}+');
      assert.equal(word.test(Buffer.from('日本語')), false); // warms skip table
      for (const bytes of [
        [0xe6, ...Buffer.from('Ža')],
        [0xe6, 0x97, ...Buffer.from('Ža')],
        [0xf1, 0x80, ...Buffer.from('Ža')],
        [0x80, 0xbf, ...Buffer.from('Ža')],
      ]) {
        const buf = Buffer.from(bytes);
        assert.equal(word.test(buf), true);
        const match = word.exec(buf);
        assert.equal(match[0].toString(), 'Ža');
      }

      // Trailing stray continuation byte after valid multi-byte characters stays separate forward & backward.
      for (const seq of [
        [0xc3, 0xa9, 0x80],
        [0xe2, 0x82, 0xac, 0x80],
        [0xf0, 0x9f, 0x98, 0x80, 0x80],
      ]) {
        const buf = Buffer.from(seq);
        const match = new RE2('(.+)').exec(buf);
        assert.equal(match.index, 0);
        assert.equal(match[0].length, seq.length - 1);
      }

      // Wide [0x80..0x10FFFF] classes match RE2's wide UTF-8 sequences; narrower classes reject them.
      for (const wide of [
        [0xe0, 0x80, 0x80],
        [0xf0, 0x80, 0x80, 0x80],
        [0xf4, 0x90, 0x80, 0x80],
      ]) {
        const buf = Buffer.from(wide);
        assert.equal(new RE2('.').exec(buf)[0].length, wide.length);
        assert.equal(new RE2('[^a]').exec(buf)[0].length, wide.length);
        assert.equal(new RE2('[\\x{80}-\\x{10ffff}]').exec(buf)[0].length, wide.length);
        assert.equal(new RE2('[\\x{00}-\\x{10fffe}]').exec(buf), null);
        assert.equal(new RE2('[\\x{81}-\\x{10ffff}]').exec(buf), null);
        assert.equal(new RE2('\\p{L}').exec(buf), null);
      }

      // Encoded surrogates match surrogate ranges and explicit escapes, not Unicode letter classes.
      const surrogate = Buffer.from([0xed, 0xa0, 0x80]);
      assert.equal(new RE2('\\x{d800}').exec(surrogate)[0].length, 3);
      assert.equal(new RE2('[\\x{d800}-\\x{dfff}]').exec(surrogate)[0].length, 3);
      assert.equal(new RE2('\\p{L}').exec(surrogate), null);

      // Mid-character lastIndex on a Buffer skips the orphan tail byte and finds the next valid char.
      const pair = Buffer.from('é€😀');
      const g = new RE2('(\\p{L}|\\p{S})', 'gd');
      g.lastIndex = 1;
      const hit = g.exec(pair);
      assert.equal(hit.index, 2);
      assert.equal(hit[1].toString(), '€');
      assert.deepEqual(
        [...hit.indices],
        [
          [2, 5],
          [2, 5],
        ],
      );
      const y = new RE2('\\p{L}', 'y');
      y.lastIndex = 1;
      assert.equal(y.exec(pair), null);
      assert.equal(y.lastIndex, 0);

      // Assertions, multiline, captures, replace, split, and non-Buffer binary views.
      const lines = Buffer.from('aé\n€😀\nÜber');
      assert.deepEqual(
        new RE2('^([^\\n]+)$', 'gm').match(lines).map((b) => b.toString()),
        ['aé', '€😀', 'Über'],
      );
      assert.equal(
        new RE2('(\\p{Lu}\\p{Ll}+)').replace(lines, '[$1]').toString(),
        'aé\n€😀\n[Über]',
      );
      assert.deepEqual(
        new RE2('\\n')
          .split(new DataView(lines.buffer, lines.byteOffset, lines.byteLength))
          .map((b) => b.toString()),
        ['aé', '€😀', 'Über'],
      );
    } finally {
      delete process.env.FAST_RE2_UTF8;
    }
  });

test('a repeat of what can be empty goes on after a character at the limit of the search', () => {
  process.env.FAST_RE2_UTF8 = '1';
  try {
    // The end of such a match is looked for in the next 256 bytes first, then in more. The limit must
    // not make the first bytes of a character count as invalid.
    for (const char of ['é', '日', '😀'])
      for (const start of ['', 'a', 'aa', 'aaa']) {
        const text = Buffer.from(start + char.repeat(700));
        const match = new RE2('(?:.?){3,}').exec(Buffer.concat([text, Buffer.from('\n')]));
        assert.deepEqual([match.index, match[0].length], [0, text.length], start + char);
      }
  } finally {
    delete process.env.FAST_RE2_UTF8;
  }
});

test('a pattern does not keep the texts it was used on', () => {
  // Each text is 2 MB, more than what is remembered on purpose, and used by a pattern of its own.
  const code = `
    const RE2 = require('./re2.js');
    const size = 1 << 21;
    const patterns = [',\\\\s*', '\\\\s+', '\\\\r?\\\\n', ', ', 'foo|bar', '(?i)foo', '(\\\\w+)=(\\\\w+)'];
    const calls = {
      split: (re, text) => re.split(text),
      splitLimit: (re, text) => re.split(text, 2),
      test: (re, text) => re.test(text),
      exec: (re, text) => re.exec(text),
      match: (re, text) => re.match(text),
      replace: (re, text) => re.replace(text, '-'),
      replaceFn: (re, text) => re.replace(text, () => '-'),
    };
    const used = () => {
      // One collection is not enough: the memory of Buffers is freed in the background.
      for (let i = 0; i < 4; i++) gc();
      const { heapUsed, external } = process.memoryUsage();
      return heapUsed + external;
    };
    const run = (call, re, isBuffer) => {
      const text = Buffer.alloc(size, 'foo=bar, 12\\r\\n' + 'x'.repeat(5000));
      call(re, isBuffer ? text : text.toString('latin1'));
    };
    const kept = [];
    const leaks = [];
    for (const [name, call] of Object.entries(calls))
      for (const isBuffer of [false, true]) {
        const res = patterns.map((source) => new RE2(source, name.startsWith('split') ? '' : 'g'));
        kept.push(res);
        const before = used();
        for (const re of res) run(call, re, isBuffer);
        const texts = (used() - before) / size;
        if (texts > 3) leaks.push(name + (isBuffer ? ' Buffer' : '') + ': ' + texts.toFixed(1));
      }
    console.log([leaks.join(', ') || 'none', kept.length].join(' '));
  `;
  assert.equal(inNewProcess(code, '--expose-gc'), 'none 14');
});

test('a pattern that is matched as UTF-8 does not keep a text after its last search', () => {
  const code = `
    const RE2 = require('./re2.js');
    const size = 1 << 20;
    const pairs = [];
    let patterns = [];
    const calls = {
      search: (re, text) => re.search(text),
      match: (re, text) => re.match(text),
      matchNothing: (re, text) => re.match(text.replaceAll('1', '2')),
      split: (re, text) => re.split(text),
      replace: (re, text) => re.replace(text, '-'),
      replaceFunction: (re, text) => re.replace(text, () => '-'),
      loop: (re, text) => {
        while (re.test(text));
      },
      insidePair: (re, text) => {
        re = pairs[re.flags.length + patterns.indexOf(re)] = new RE2('x*', 'g');
        re.lastIndex = text.length + 1;
        re.exec(text + '\\u{1F600}');
        re.lastIndex = 0;
      },
      execThenReset: (re, text) => {
        re.exec(text);
        re.lastIndex = 0;
      },
    };
    const used = () => {
      for (let i = 0; i < 4; i++) gc();
      const { heapUsed, external } = process.memoryUsage();
      return heapUsed + external;
    };
    const leaks = [];
    for (const call of Object.values(calls)) call(new RE2('\\\\C1', 'g'), 'é1'); // loads all code
    for (const [name, call] of Object.entries(calls))
      for (const flags of ['g', 'y']) {
        const res = Array.from({ length: 12 }, () => new RE2('\\\\C1', flags));
        patterns = res;
        const before = used();
        for (const re of res)
          call(re, 'é1' + Buffer.alloc(size, 'x' + res.indexOf(re) * 2 + 'y'.repeat(5000)).latin1Slice());
        const texts = (used() - before) / size;
        // V8 itself keeps up to three.
        if (texts > 6) leaks.push(name + ' ' + flags + ': ' + texts.toFixed(1));
      }
    console.log(leaks.join(', ') || 'none');
  `;
  assert.equal(inNewProcess(code, '--expose-gc'), 'none');
});

test('the first split of a pattern gives what later ones do', () => {
  for (const source of [',', ',\\s*', '\\s+', '\\r?\\n', 'foo|bar', '[a-z]+', '(,)'])
    for (const text of ['a, b,c', 'a\r\nb\nc', 'a\nb', 'xfooybarz', 'é, 🙂\r\nfoo', 'NONE'])
      for (const limit of [undefined, 1, 2]) {
        const expected = text.split(new RegExp(source, 'u'), limit);
        const re = new RE2(source);
        assert.deepEqual(re.split(text, limit), expected, `${source} ${text}`);
        re.split('other foo, text\r\n', 1);
        assert.deepEqual(re.split(text, limit), expected, `${source} ${text}`);
      }
});

test('patterns of a set that share loops in front are still told apart', () => {
  const patterns = [
    '^(?:.*/)?foo$',
    '^(?:.*/)?foo/[^/]*\\.js$',
    '^(?:.*/)?bar$',
    '^(?:.*/)??bar$',
    '^(?:.*/)?[^/]*\\.js$',
    '^(?:.*/)?',
    '^(?:.*/)?$',
    '^(?:.*/)+foo$',
    '^(?:.*/)*foo$',
    '^(?:[^/]*/)?foo$',
    '^(?:.*/)?foo$',
    '^(?:.*/)?\\bfoo\\b',
    '^(?:.*/)?(?:.*-)?a$',
    '^(?:.*/)?(?:.*-)?b$',
    '^x{2,3}y',
    '^x{2,3}z',
    '^x{2,4}z',
    '^(?:.*/)?(?i:k)1',
    '^(?:.*/)?[Kk]2',
    '^(?:.*/)?é',
    '^(?:.*/)?è',
    '(?s)^(?:.*/)?q$',
  ];
  const texts = [
    '',
    'foo',
    'a/foo',
    'a/b/foo/x.js',
    'foo/x.js',
    'bar',
    'z/bar',
    'xbar',
    'a/',
    '/foo',
  ];
  texts.push('p/c-a', 'c-b', 'a\n/foo', 'xxy', 'xxxz', 'xxxxz', 'a/\u212a1', 'a/\u212a2', 'K2');
  texts.push('a/é', 'è', '\n/q', 'a/foo-', '\ud83d\ude00/foo');
  for (const anchor of ['unanchored', 'start', 'both']) {
    const set = new RE2.Set(patterns, 'u', { anchor }),
      begin = anchor === 'unanchored' ? '' : '^',
      end = anchor === 'both' ? '$' : '',
      each = patterns.map((p) => new RE2(`${begin}(?:${p})${end}`, 'u'));
    for (const text of texts) {
      const expected = each.flatMap((re, i) => (re.test(text) ? [i] : []));
      assert.deepEqual(set.match(text), expected, `${anchor}: ${text}`);
      assert.deepEqual(set.match(Buffer.from(text)), expected, `${anchor}: ${text}, as bytes`);
      assert.equal(set.test(text), expected.length > 0);
    }
  }
  // More loops that nest than prefixes are shared.
  const loops = Array.from({ length: 130 }, (_, i) => '(?:a*b)?'.repeat(i) + 'c');
  assert.equal(new RE2.Set(loops, 'u', { anchor: 'both' }).match('abc').length, 129);
});

test('a set compares a literal that has been compiled with one that has not', () => {
  const set = new RE2.Set(['a|ω|[Ω]', '', 'a|']);
  assert.deepEqual(set.match(''), [1, 2]);
  assert.deepEqual(set.match(Buffer.from('')), [1, 2]);
  assert.deepEqual(set.match(Buffer.from('ω')), [0, 1, 2]);
});

test('match() keeps a whole line that begins at the newline inside the last match', () => {
  const lines = new RE2('^.*\\n.*$', 'gm');
  const long = 'x'.repeat(300);
  assert.deepEqual(lines.match(`${long}\n\nb`), [`${long}\n`, '\nb']);
  assert.deepEqual(lines.match('\n:c\n.\n\nerror'), ['\n:c', '.\n', '\nerror']);
  const blankLines = new RE2('^.*\\n\\n.*$', 'gm');
  assert.deepEqual(blankLines.match(`${long}\n\n\n\nb`), [`${long}\n\n`, '\n\nb']);
});

test('match() does not call an exec() of a subclass or of the object', () => {
  class Matching extends RE2 {
    exec(text) {
      return this.match(text);
    }
  }
  assert.deepEqual([...new Matching('a(b)?', 'd').exec('xab')], ['ab', 'b']);

  for (const [source, flags, text] of [
    ['a', 'd', 'xab'],
    ['(?:x+x+)+y', '', 'xxy'],
  ]) {
    const re = new RE2(source, flags);
    const expected = [...new RE2(source, flags).exec(text)];
    re.exec = () => ['replaced'];
    assert.deepEqual([...re.match(text)], expected);
    assert.deepEqual([...text.match(re)], expected);
  }
});

test('a negated property in a class gets its other cases after it is negated', () => {
  for (const [source, text, expected] of [
    ['[\\P{Uppercase}]', 'a', true],
    ['[\\P{Uppercase}]', 'A', true],
    ['[^\\P{Uppercase}]', 'a', false],
    ['[\\P{Lowercase}]', 'a', true],
    ['[\\P{scx=Greek}]', 'μ', true],
    ['\\P{Uppercase}', 'a', false],
    ['[\\P{Lu}]', 'a', false],
    ['[\\p{Uppercase}]', 'a', true],
  ]) {
    assert.equal(new RE2(source, 'iu').test(text), expected, `${source} on ${text}`);
    assert.equal(new RE2(source, 'iu').test(Buffer.from(text)), expected, `${source} on bytes`);
    assert.equal(new RE2.Set([source], 'iu').test(text), expected, `${source} in a set`);
  }
});

test('texts that are too long for the stack of a native RegExp still match', () => {
  const source = 'x(?:ab|c)+y',
    long = 'x' + 'c'.repeat(9_000_000) + 'y';
  // The texts are compared by length: a failed assertion would print them.
  const calls = {
    test: (re) => re.test(long) === true,
    exec: (re) => re.exec(long)[0].length === long.length,
    search: (re) => re.search(long) === 0,
    match: (re) => re.match(long)[0].length === long.length,
    split: (re) => re.split(long).join('') === '',
    replace: (re) => re.replace(long, '-') === '-',
    replaceTemplate: (re) => re.replace(long, '$&$&').length === long.length * 2,
    replaceNumber: (re) => re.replace(long, 0) === '0',
    replaceFunction: (re) => re.replace(long, () => '-') === '-',
  };
  for (const flags of ['', 'g', 'y', 'd']) {
    const shared = new RE2(source, flags);
    for (const [name, call] of Object.entries(calls)) {
      const re = new RE2(source, flags);
      for (const used of [re, re, shared]) {
        used.lastIndex = 0;
        assert.equal(call(used), true, `${name} with "${flags}"`);
      }
    }
    shared.lastIndex = 0;
    assert.equal(new RE2(shared).exec('xaby')[0], 'xaby');
  }
  const all = `xaby ${long} xcy`.matchAll(new RE2(source, 'g'));
  assert.deepEqual(
    Array.from(all, (match) => match.index),
    [0, 5, long.length + 6],
  );

  for (const [source, text] of [
    [`x${'('.repeat(50)}ab|c${')'.repeat(50)}+y`, 'x' + 'c'.repeat(300_000) + 'y'],
    ['^(?:%[0-9a-f]{2}|[\\w.-])*$', 'ab'.repeat(4_500_000)],
    ['^((\\d+)(,|;)\\s?)+$', '1,'.repeat(2_000_000)],
  ]) {
    const re = new RE2(source);
    assert.equal(re.test('?'), false);
    for (let i = 0; i < 2; i++) {
      assert.equal(re.test(text), true);
      assert.equal(re.exec(text)[0].length, text.length);
    }
    assert.equal(new RE2.Set([source, 'nothing']).test(text), true);
    assert.equal(new RE2.Set([source, 'nothing'], '', { anchor: 'start' }).test(text), true);
  }
});

test('a RangeError of a replacer is passed on, and it is not called again', () => {
  const text = 'ab '.repeat(1000);
  let calls = 0;
  assert.throws(
    () =>
      new RE2('(?:a|b)+', 'g').replace(text, () => {
        calls++;
        throw new RangeError('mine');
      }),
    { message: 'mine' },
  );
  assert.equal(calls, 1);
});

test('a sticky replace() passes on that its result is too long', () => {
  const re = new RE2('(a+)', 'y');
  assert.throws(() => re.replace('a'.repeat(300_000), '$1'.repeat(2000)), {
    message: 'Invalid string length',
  });
});

test('escaped surrogates in a pattern match nothing, whatever the method', () => {
  for (const source of [
    '\\uD83D\\uDE00',
    '\\uD83D\\uDE00+',
    'x?\\uD83D\\uDE00',
    '(\\uD83D)(\\uDE00)',
    '[\\uD83D][\\uDE00]',
    '\\uD83D',
  ])
    for (const flags of ['', 'g', 'i', 'y'])
      for (const text of ['😀', 'a😀b', 'x😀'.repeat(200)]) {
        const re = new RE2(source, flags);
        for (let i = 0; i < 3; i++) {
          assert.equal(re.test(text), false, `test of ${source} with "${flags}"`);
          assert.equal(re.exec(text), null);
          assert.equal(re.search(text), -1);
          assert.equal(re.match(text), null);
          assert.deepEqual(re.split(text), [text]);
          assert.equal(re.replace(text, '!'), text);
          assert.equal(re.replace(Buffer.from(text), '!').toString(), text);
        }
      }
  const hearts = new RE2(/(?:\uD83D\uDC4D|\u2764\uFE0F?)/g);
  assert.equal('ok 👍 ❤'.replace(hearts, '_'), 'ok 👍 _');
  assert.equal(new RE2('\\u{1F600}').test('a😀b'), true);
});

test('RE2 works after it has replaced the global RegExp', () => {
  const code = `
    const RE2 = require('./re2.js');
    globalThis.RegExp = RE2;
    const long = 'x '.repeat(400);
    const results = [];
    for (const [source, flags] of [['foo\\\\d+'], ['foo|bar'], ['foo', 'i'], ['^\\\\w+$'], ['a.*b'], ['(\\\\w+)@(\\\\w+)', 'g']]) {
      const re = new RE2(source, flags);
      for (const text of ['foo12', 'xx foo', 'a FOO b', 'abc', 'me@home', long + 'foo1'])
        for (let i = 0; i < 20; i++) {
          re.lastIndex = 0;
          results.push(re.test(text), re.search(text), re.match(text), text.split(re), text.replace(re, 'X'));
        }
    }
    const set = new RE2.Set(['foo', 'bar', 'x+y', 'foo\\\\d'], 'i');
    for (let i = 0; i < 40; i++) results.push(set.match(long + 'foo1'));
    console.log(JSON.stringify(results));
  `;
  const expected = inNewProcess(code.replace('globalThis.RegExp = RE2;', ''));
  assert.equal(inNewProcess(code) === expected, true);
});

test('a bounded repeat behind a loop is not read again from every start', () => {
  const slashes = '/'.repeat(1_000_000) + ' .php';
  inTime(700, () => assert.equal(new RE2('/\\d*[a-z/_-]{0,1000}\\.php').test(slashes), false));
  inTime(700, () => assert.equal(new RE2('/\\d*[a-z/_-]{0,1000}\\.php').exec(slashes), null));
  const letters = 'a'.repeat(1_000_000) + 'dc';
  inTime(700, () => assert.equal(new RE2('a\\d*[ab]{0,1000}c').test(letters), false));
  assert.equal(new RE2('/\\d*[a-z/_-]{0,1000}\\.php').search('//12a/x.php'), 1);
  inTime(700, () => assert.equal(new RE2('[a-z](?:\\w{0,1000}[/:])+').exec(letters), null));
});
