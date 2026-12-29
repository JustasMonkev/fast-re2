import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

import RE2 from '../re2.js';

function assertCpuBelow(start, limit) {
  const { user, system } = process.cpuUsage(start);
  assert.ok(user + system < limit, `took ${(user + system) / 1000} ms of CPU time`);
}

test('global searches reuse a failed continuation instead of rescanning the suffix', () => {
  const text = 'a'.repeat(64_000);
  const re = new RE2('a.*[0-9]|a', 'g');
  const start = process.cpuUsage();
  assert.equal(re.match(text).length, text.length);
  assert.equal(re.replace(text, '-'), '-'.repeat(text.length));
  assert.equal(re.split(text).length, text.length + 1);
  assertCpuBelow(start, 500_000);
  assert.deepEqual(re.match(text + '7'), [text + '7']);
});

test('global exec, test and matchAll reuse failed continuations on strings', () => {
  const text = 'a'.repeat(32_000);
  const re = new RE2('a.*[0-9]|a', 'g');
  const capRe = new RE2('(a).*[0-9]|(a)', 'g');
  const start = process.cpuUsage();
  let execCount = 0;
  while (re.exec(text)) execCount++;
  assert.equal(execCount, text.length);
  let testCount = 0;
  while (re.test(text)) testCount++;
  assert.equal(testCount, text.length);
  let matchAllCount = 0;
  for (const m of text.matchAll(capRe)) {
    assert.equal(m[2], 'a');
    matchAllCount++;
  }
  assert.equal(matchAllCount, text.length);
  // Zero-length matches advance lastIndex in matchAll without discarding the generator-local tail.
  let emptyCount = 0;
  for (const _ of text.matchAll(new RE2('a.*[0-9]|', 'g'))) emptyCount++;
  assert.equal(emptyCount, text.length + 1);
  assertCpuBelow(start, 500_000);
  // Switching to a different string or adding a matching tail must never reuse stale checkpoints.
  assert.equal(re.exec(text + '7')[0], text + '7');
  re.lastIndex = 0;
  assert.equal(re.test(text + '7'), true);
  assert.equal([...(text + '7').matchAll(capRe)][0][0], text + '7');
});

test('a loop that steps over empty matches reuses failed continuations', () => {
  const text = 'a'.repeat(32_000);
  const start = process.cpuUsage();
  for (const source of ['a.*[0-9]|', 'a(?:aa)*b|']) {
    const re = new RE2(source, 'g');
    let count = 0;
    for (let match; (match = re.exec(text)); count++)
      if (match.index === re.lastIndex) re.lastIndex++;
    assert.equal(count, text.length + 1);
    // What is known about one text must not be used for another, nor after going back.
    const other = `${text}ab7`;
    re.lastIndex = text.length - 5;
    re.exec(text);
    for (const lastIndex of [text.length - 4, 2]) {
      re.lastIndex = lastIndex;
      assert.equal(
        re.exec(other)[0],
        other.slice(lastIndex, source === 'a.*[0-9]|' ? undefined : -1),
      );
    }
  }
  assertCpuBelow(start, 500_000);
});

test('non-DFA global patterns skip tail caching and manual lastIndex resets release cached strings', () => {
  const prefix = Buffer.alloc(500_000, 120).toString('latin1');
  const first = prefix + 'a';
  const second = prefix + 'b';
  first.indexOf('?');
  second.indexOf('?');
  const start = process.cpuUsage();
  for (const pattern of ['x', '[xy]']) {
    const re = new RE2(pattern, 'g');
    for (let i = 0; i < 8000; i++) assert.equal(re.test(i & 1 ? first : second), true);
  }
  assertCpuBelow(start, 100_000);

  const script = `
    const RE2 = require('./re2.js');
    const measure = (use) => {
      global.gc();
      global.gc();
      const before = process.memoryUsage().heapUsed;
      const keep = [];
      for (let i = 0; i < 20; i++) {
        keep.push(use(Buffer.alloc(1_000_000, 97).toString('latin1')));
      }
      global.gc();
      global.gc();
      return [process.memoryUsage().heapUsed - before, keep.length];
    };
    const [afterReset] = measure((input) => {
      const re = new RE2('a.*[0-9]|a', 'g');
      re.exec(input);
      re.lastIndex = 0;
      return re;
    });
    const [literalNoReset] = measure((input) => {
      const re = new RE2('a', 'g');
      re.test(input);
      return re;
    });
    console.log(JSON.stringify({ afterReset, literalNoReset }));
  `;
  const { afterReset, literalNoReset } = JSON.parse(
    execFileSync(process.execPath, ['--expose-gc', '-e', script], {
      cwd: fileURLToPath(new URL('..', import.meta.url)),
      encoding: 'utf8',
    }),
  );
  assert.ok(
    afterReset < 8 << 20,
    `retained ${(afterReset / (1 << 20)).toFixed(2)} MiB after reset`,
  );
  assert.ok(
    literalNoReset < 8 << 20,
    `retained ${(literalNoReset / (1 << 20)).toFixed(2)} MiB for literal`,
  );
});

test('global searches reuse multi-state periodic failed continuations', () => {
  const text = 'a'.repeat(32_000);
  const re = new RE2('a(?:aa)*b|a', 'g');
  const start = process.cpuUsage();
  assert.equal(re.match(text).length, text.length);
  assert.equal(re.replace(text, '-'), '-'.repeat(text.length));
  assert.equal(re.split(text).length, text.length + 1);
  let matchAllCount = 0;
  for (const _ of text.matchAll(re)) matchAllCount++;
  assert.equal(matchAllCount, text.length);
  assertCpuBelow(start, 500_000);
  // Parity check: odd count of 'a' before 'b' matches the whole run; even count leaves one 'a'.
  assert.deepEqual(re.match('aaaab'), ['a', 'aaab']);
  assert.deepEqual(re.match('aaaaab'), ['aaaaab']);
});

// Searches that go on in vain after every match, from states that take long or never to agree.
for (const [pattern, part] of [
  ['/\\*[\\s\\S]*?\\*/|[/*]', 'src/*.js, lib/*.ts; '],
  ['\\[([^\\]]*)\\]\\(([^)]*)\\)|\\[', '- [ ](todo item number one\n'],
  ['<!--\\[if[\\s\\S]*?\\]>[\\s\\S]*?<!\\[endif\\]-->|<!--', '<!--[if IE]> x '],
  ['(?:\\d{1,3}\\.){3,}\\d+:|\\d+', '10.'],
  ['a(?:a{9})*b|a', 'a'],
  ['é(?:é{9})*😀|é', 'é'],
]) {
  test(`loops do not read the rest of the text for every match: ${pattern}`, () => {
    const text = part.repeat(200_000 / part.length);
    const re = new RE2(pattern, 'g');
    const start = process.cpuUsage();
    const { length } = re.match(text);
    assert.ok(length > 7000);
    assert.ok(re.split(text).length > length);
    let count = 0;
    re.replace(text, () => count++);
    assert.equal(count, length);
    for (count = 0; re.exec(text);) count++;
    assert.equal(count, length);
    for (count = 0; re.test(text);) count++;
    assert.equal(count, length);
    assertCpuBelow(start, 1_000_000);
  });
}

test('an exec loop over more than 2^20 characters does not start over at every match', () => {
  const text = 'a'.repeat((1 << 20) + 10);
  const re = new RE2('a.*[0-9]|a', 'g');
  const start = process.cpuUsage();
  for (let i = 0; i < 5000; i++) assert.equal(re.exec(text).index, i);
  assertCpuBelow(start, 1_000_000);
});

test('a loop finds the same matches as searches that share nothing', () => {
  let seed = 1;
  const random = (n) => (seed = (seed * 48271) % 2147483647) % n;
  const makeText = (chars, last) => {
    let text = 'xxxx';
    while (text.length < 2500) text += chars[random(chars.length)];
    return text + last + text.slice(0, 1200);
  };
  // Every x reads the whole text in vain, so what the rest of it allows is known from the third on.
  for (const [pattern, flags, chars, last] of [
    ['a[^z]*z|.', 'g', ['a', 'b', '\n'], 'z'],
    ['a(?:a{9})*b|a', 'g', ['a'], 'b'],
    // Pairs and lone surrogates, also where a block of the backward reading starts.
    ['😀(?:é|😀)*z|[^a]', 'gu', ['😀', '😀', 'é', 'é', '\ud83d', '\ude00', 'a'], '😀é😀é😀z'],
    // Assertions that depend on a neighbour, on the end of a line or on the end of the text.
    ['a[^z]*\\bz\\b|\\w', 'g', ['a', 'b', ' ', '-'], ' z '],
    ['a[^z]*\\Bz$|b$|a', 'gm', ['a', 'b', '\n'], 'bz\n'],
    ['(a)[^z]*[ac]$|(a)|', 'g', ['a', 'c'], 'z'],
    ['a[ab]*a[ab]{8}z|a|b', 'g', ['a', 'b'], 'z'],
  ].map(([pattern, ...rest]) => [`x[^!]*!|x|${pattern}`, ...rest])) {
    const text = makeText(chars, last),
      looping = new RE2(pattern, flags),
      single = new RE2(pattern, flags);
    for (let match; (match = looping.exec(text));) {
      const from = single.lastIndex;
      // Going to 0 drops what is known about the text.
      single.lastIndex = 0;
      single.lastIndex = from;
      assert.deepEqual(match, single.exec(text), `${pattern} from ${from}`);
      if (!match[0]) single.lastIndex = ++looping.lastIndex;
    }
  }
});

test('exec and test loops over a Buffer do not search the rest of it for every match', () => {
  const buffer = Buffer.from('<ab '.repeat(40_000));
  const start = process.cpuUsage();
  for (const pattern of ['<[^>]*>|<|\\w+', '<([^>]*)>|<|\\w+']) {
    const re = new RE2(pattern, 'g');
    let count = 0;
    while (re.test(buffer)) count++;
    assert.equal(count, 80_000);
    // A new view for every call, as of a Uint8Array
    for (count = 0; re.exec(new Uint8Array(buffer.buffer, buffer.byteOffset, buffer.length));)
      count++;
    assert.equal(count, 80_000);
  }
  assertCpuBelow(start, 2_000_000);
});

test('a loop over a Buffer sees every change of its bytes', () => {
  const size = 4000;
  for (const memory of [new ArrayBuffer(size + 8), new SharedArrayBuffer(size + 8)]) {
    const bytes = new Uint8Array(memory, 8);
    for (const input of [Buffer.from(memory, 8), bytes]) {
      const re = new RE2('<[^>]*>|<|\\w', 'g');
      const next = () => {
        const match = re.exec(input);
        return [match.index, match[0].length];
      };
      const begin = () => {
        bytes.fill(60);
        re.lastIndex = 0;
        // Long enough for the loop to rely on a copy of the bytes.
        for (let i = 0; i < 100; i++) assert.deepEqual(next(), [i, 1]);
      };
      begin();
      // Changes behind the loop do not matter, those at the end of the text do.
      bytes[3] = 62;
      assert.deepEqual(next(), [100, 1]);
      bytes[size - 1] = 62;
      assert.deepEqual(next(), [101, size - 101]);

      begin();
      bytes[2000] = 62;
      assert.equal(re.test(input), true);
      assert.equal(re.lastIndex, 2001);
      assert.deepEqual(next(), [2001, 1]);
      // Going back to where the bytes are as they were, then to before the copy
      bytes[2000] = 60;
      for (const at of [500, 50, 0, 1]) {
        re.lastIndex = at;
        for (let i = at; i < at + 100; i++) assert.deepEqual(next(), [i, 1]);
      }

      begin();
      const other = Buffer.alloc(size, 60);
      other[size - 1] = 62;
      assert.equal(re.exec(other)[0].length, size - 100);
    }
  }
});

test('a loop over a Buffer keeps neither the Buffer nor a copy once it ends', () => {
  const script = `
    const RE2 = require('./re2.js');
    const used = () => {
      global.gc();
      global.gc();
      const { heapUsed, arrayBuffers } = process.memoryUsage();
      return heapUsed + arrayBuffers;
    };
    const loop = (length) => {
      const input = Buffer.alloc(length, 97);
      const re = new RE2('a[^!]*!|a', 'g');
      for (let i = 0; i < 5; i++) re.exec(input);
      re.lastIndex = length - 100;
      while (re.exec(input));
      return re;
    };
    loop(1000);
    const before = used();
    const keep = Array.from({ length: 8 }, () => loop(4_000_000));
    console.log(JSON.stringify([used() - before, keep.length]));
  `;
  const [retained] = JSON.parse(
    execFileSync(process.execPath, ['--expose-gc', '-e', script], {
      cwd: fileURLToPath(new URL('..', import.meta.url)),
      encoding: 'utf8',
    }),
  );
  assert.ok(retained < 10 << 20, `retained ${retained} bytes`);
});

test('byte literal search bails out when the rare byte repeats throughout a Buffer', () => {
  const re = new RE2('aaaaaa@aaaaaaa');
  const repeated = Buffer.alloc(256_000, 64);
  const start = process.cpuUsage();
  for (let i = 0; i < 10; i++) assert.equal(re.test(repeated), false);
  assertCpuBelow(start, 50_000);
  const withHit = Buffer.concat([repeated, Buffer.from('aaaaaa@aaaaaaa')]);
  assert.equal(re.test(withHit), true);
  assert.equal(re.exec(withHit).index, repeated.length);
});

test('BMP non-Latin-1 DFA matches mixed ASCII, BMP and surrogate strings accurately', () => {
  const re = new RE2('(?:а+б|аб+)+[0-9A-Z_\\p{Lu}]');
  const base = 'аб'.repeat(20_000);
  assert.equal(re.test(base), false);
  assert.equal(re.test(base + 'Я'), true);
  assert.equal(re.test(base + '😀Я'), false);
  assert.equal(re.test(base + 'аб😀' + 'абЯ'), true);
  assert.equal(re.test('аб\ud800абЯ'), true);
});

test('long bounded alternation with a small required class rejects quickly', () => {
  const re = new RE2('(?:a[ab]|b[ab]){8}[cd]');
  const text = 'ab'.repeat(50_000);
  const start = process.cpuUsage();
  for (let i = 0; i < 20; i++) assert.equal(re.test(text), false);
  assertCpuBelow(start, 50_000);
  assert.equal(re.test(text + 'c'), true);
  assert.equal(re.test('ababababababababc'), true);
  assert.equal(re.test('abababababababab'), false);
});

test('a failed suffix is specific to its DFA state, position and input', () => {
  const prefix = 'a'.repeat(300);
  const re = new RE2('a.*z|b.*x$|.', 'g');
  assert.deepEqual(re.match(prefix + 'bbbx'), [...prefix, 'bbbx']);
  assert.deepEqual(re.match(prefix + '\nabbz'), [...prefix, 'abbz']);
  assert.deepEqual(re.match(prefix + 'bbbz'), [prefix + 'bbbz']);
  const emoji = '😀'.repeat(200);
  assert.deepEqual(new RE2('.*z|.', 'g').match(emoji), [...emoji]);
  assert.equal(new RE2('.*z|', 'g').match(emoji).length, 201);
});

test('nested replacements keep separate continuations and capture groups', () => {
  const re = new RE2('(a.*z)|(a)', 'g');
  const text = 'a'.repeat(300);
  const result = re.replace(text, (match, long, short, index) => {
    if (index === 1) assert.equal(re.replace(text + 'z', '<$1>'), '<' + text + 'z>');
    assert.equal(long, undefined);
    assert.equal(short, 'a');
    return '-';
  });
  assert.equal(result, '-'.repeat(text.length));
  assert.equal(re.lastIndex, 0);
});

// In each case the old scan restarted an unbounded search at every candidate.
for (const [pattern, method, makeText] of [
  ['a.*[bc]', 'test', () => 'a\n'.repeat(128_000) + 'b'],
  ['[ab]*b[ab]{2}', 'exec', () => 'aaac'.repeat(32_000) + 'b'],
  ['[ab]x[^!]*!', 'test', () => 'ax'.repeat(256_000)],
]) {
  test(`${method} scans past failed candidates only once: ${pattern}`, () => {
    const re = new RE2(pattern);
    const text = makeText();
    const start = process.cpuUsage();
    assert.equal(re[method](text), method === 'exec' ? null : false);
    assertCpuBelow(start, 250_000);
  });
}

test('line scans resume at the start of the next line with a possible suffix', () => {
  const re = new RE2('a.*[bc]');
  assert.equal(re.test('a\na\nb a\na\nac'), true);
  assert.equal(re.test('a\na\nb a\na\n'), false);
  assert.equal(re.test('a\na\n'), false);
  assert.equal(re.test('ab'), true);
  assert.equal(new RE2('ab?.*[bc]').test('ab'), true);
  assert.equal(new RE2('ab*.*[bc]').test('ab'), true);
});

test('a dot-plus gap consumes a complete code point and never a newline', () => {
  const re = new RE2('a.+😀');
  assert.equal(re.test('a😀'), false);
  assert.equal(re.test('a\n😀'), false);
  assert.equal(re.test('a\na😀😀'), true);
});

test('bounded scans still find the last valid pivot and keep earlier replacements', () => {
  assert.equal(new RE2('[ab]*b[ab]{2}').exec('aaacababbba')[0], 'ababbba');
  assert.equal(new RE2('[ab]x[^!]*!', 'g').replace('ax!ax', '-'), '-ax');
  assert.equal(new RE2('([ab])x[^!]*!', 'g').replace('ax!ax', '$1'), 'aax');
});

test('backward scans allow shorter runs to satisfy a boundary or an earlier token', () => {
  assert.equal(new RE2('\\ba?!', 'g').replace('ba!', '-'), 'ba-');
  assert.equal(new RE2('\\ba*!', 'g').replace('ba!', '-'), 'ba-');
  assert.equal(new RE2('\\b[ab.!]+x', 'g').replace('gab.ax', '-'), 'gab-');
  assert.equal(new RE2('a[bc]{0,1}a{0,2}x').test('aax'), true);
  assert.equal(new RE2('a[bc]*a*$').test('aa'), true);
});

test('a failed run window can be followed immediately by the first valid run', () => {
  for (const width of [4, 9]) {
    for (const pattern of [`[a-z]{${width}}`, `[a-z]{${width},}?`, `\\b[a-z]{${width},}\\b`]) {
      const re = new RE2(pattern, 'g');
      const testOnly = new RE2(pattern);
      for (let gap = 0; gap < width; gap++) {
        const miss = ('a'.repeat(gap) + '!').repeat(20);
        const text = miss + 'b'.repeat(width + 2);
        assert.equal(testOnly.test(miss), false);
        assert.equal(testOnly.test(text), true);
        assert.equal(testOnly.test(Buffer.from(text)), true);
        assert.deepEqual(re.match(text), text.match(new RegExp(pattern, 'gu')));
      }
    }
  }
});

test('a complete window still needs its requested word boundaries', () => {
  for (const [pattern, miss, hit] of [
    ['\\b\\d{5,}', 'x123456', ' 123456'],
    ['\\d{5,}\\b', '123456x', '123456 '],
  ]) {
    const re = new RE2(pattern);
    const text = (miss + ' ').repeat(100);
    for (const subject of [text, Buffer.from(text)]) assert.equal(re.test(subject), false);
    for (const subject of [text + hit, Buffer.from(text + hit)])
      assert.equal(re.test(subject), true);
  }
});

test('global bounded runs consume only the match, including whole code points', () => {
  for (const pattern of ['[a-z]{4}', '[a-z]{4,}?', '[a-z]{4,6}', '[a-z]{4,6}?']) {
    const re = new RE2(pattern, 'g');
    const text = 'a'.repeat(96_000);
    const start = process.cpuUsage();
    const hits = re.match(text);
    const { user, system } = process.cpuUsage(start);
    assert.equal(hits.length, pattern === '[a-z]{4,6}' ? 16_000 : 24_000);
    assert.equal(hits.join(''), text);
    assert.ok(user + system < 300_000, `${pattern} took ${(user + system) / 1000} ms`);
  }
  assert.deepEqual(new RE2('[^x]{4}', 'g').match('a😀bb😀aa'), ['a😀bb']);
  assert.deepEqual(new RE2('[a-z]{4}\\b', 'g').match('abcdefghijk'), ['hijk']);
  assert.deepEqual(new RE2('[a-z]{4,6}?\\b', 'g').match('abcdefghijk'), ['fghijk']);
  assert.deepEqual(new RE2('\\b[a-z]{4}\\b', 'g').match('abcdef xyz abcd'), ['abcd']);
  assert.deepEqual(new RE2('\\b[a-z]{4}', 'g').match('0abcdef abcde'), ['abcd']);
});

test('quoted words and multiline prefixes skip rejected spans', () => {
  const words = new RE2('"\\w+ \\w{2,}"');
  const quotes = '"aaaaa'.repeat(140_000);
  const lines = new RE2('^[a\\n]*x[^!]*!', 'gm');
  const rejected = 'bx'.repeat(220_000);
  const start = process.cpuUsage();
  assert.equal(words.test(quotes), false);
  assert.equal(words.test(quotes + '"a bb"'), true);
  assert.equal(lines.match(rejected), null);
  assert.deepEqual(lines.match(rejected + '\naaax!'), ['aaax!']);
  const { user, system } = process.cpuUsage(start);
  assert.ok(user + system < 300_000, `took ${(user + system) / 1000} ms`);
});

test('pivot windows preserve boundaries, indices and the start of a rejected prefix', () => {
  const re = new RE2('[^;]XYZ', 'dg');
  const text = '🦄XYZ' + 'xXYZ'.repeat(28_000);
  const first = re.exec(text);
  assert.equal(first[0], '🦄XYZ');
  assert.deepEqual(first.indices[0], [0, 5]);
  let count = 0;
  const start = process.cpuUsage();
  while (re.exec(text)) count++;
  const { user, system } = process.cpuUsage(start);
  assert.equal(count, 28_000);
  assert.ok(user + system < 300_000, `took ${(user + system) / 1000} ms`);
  const delimited = new RE2('[^!]*\\bXYZ[^!]*!', 'g');
  assert.deepEqual(delimited.match('aXYZ XYZ!'.repeat(40)), Array(40).fill('aXYZ XYZ!'));
  assert.deepEqual(new RE2('[^X]*XYZ[^!]*!', 'g').match('XYZ!'.repeat(80)), Array(80).fill('XYZ!'));
});

test('Set scans raw bytes, including sliced views and repeated transitions', () => {
  const input = Buffer.alloc(1 << 20);
  input.write('éabc');
  input.latin1Slice = () => assert.fail('should not materialize a copy of the input');
  const set = new RE2.Set(['é', 'abc', '^abc']);
  assert.equal(set.test(input), true);
  assert.deepEqual(set.match(input), [0, 1]);
  assert.deepEqual(set.match(new Uint8Array(input.buffer, input.byteOffset + 2, 3)), [1, 2]);
  const duplicates = new RE2.Set([...Array(1000).fill('a'), 'z']);
  const expected = Array.from({ length: 1000 }, (_, i) => i);
  const text = 'a'.repeat(500_000);
  assert.deepEqual(duplicates.match(text), expected);
  assert.deepEqual(duplicates.match('z'), [1000]);
  assert.deepEqual(duplicates.match(text + 'z'), [...expected, 1000]);
});

test('large replacements do not reserve input length times replacement length', () => {
  const re = new RE2('[a-z]+', 'g');
  const input = Buffer.alloc(256 * 1024, 48);
  const replacement = 'x'.repeat(128);
  const before = process.memoryUsage().arrayBuffers;
  assert.deepEqual(re.replace(input, replacement), input);
  assert.ok(process.memoryUsage().arrayBuffers - before < 16 << 20);
  assert.equal(re.replace(Buffer.from('abc'), '🎉').toString(), '🎉');
  const longer = Buffer.alloc(300_000, 97);
  assert.equal(re.replace(longer, '🎉').toString(), '🎉');
});

test('long flat patterns fall back without generating a huge scanner', () => {
  const literal = 'a'.repeat(150_000);
  const re = new RE2(literal + '$');
  assert.equal(re.test(literal), true);
  assert.equal(re.test(literal + 'b'), false);
});

test('Unicode class repetitions on Buffers avoid byte-level DFA thrashing', () => {
  const punct = '-«.»'.repeat(200);
  const punctBuf = Buffer.from(`é x${punct}yz`);
  const punctRe = new RE2('x(\\p{P}{595,})y?', 'd');
  const letters = 'aéЖ日'.repeat(60);
  const lettersBuf = Buffer.from(`012 ${letters} 9`);
  const lettersRe = new RE2('(\\p{L}{200,})');
  const alnum = 'aé0५'.repeat(35);
  const alnumBuf = Buffer.from(`---${alnum}---`);
  const alnumRe = new RE2('(?:\\p{L}|\\p{N}){100,}', 'g');

  const start = process.cpuUsage();
  for (let i = 0; i < 50; i++) {
    const m1 = punctRe.exec(punctBuf);
    assert.equal(m1.index, 3);
    assert.equal(m1[1].toString(), punct);
    assert.deepEqual(m1.indices[0], [3, 3 + Buffer.byteLength(`x${punct}y`)]);
    const m2 = lettersRe.exec(lettersBuf);
    assert.equal(m2.index, 4);
    assert.equal(m2[1].toString(), letters);
    assert.equal(lettersRe.test(lettersBuf), true);
    alnumRe.lastIndex = 0;
    const m3 = alnumRe.exec(new Uint8Array(alnumBuf));
    assert.equal(m3.index, 3);
    assert.equal(m3[0].toString(), alnum);
  }
  const { user, system } = process.cpuUsage(start);
  // Matching these as bytes took about 25 s of CPU time, so a wide budget still catches it.
  assert.ok(user + system < 2_000_000, `took ${(user + system) / 1000} ms of CPU time`);
  assert.equal(punctRe.exec(Buffer.from(`x${punct.slice(0, 594)}y`)), null);

  // Non-ASCII Buffer test/search must still avoid materializing a Latin-1 copy.
  const large = Buffer.alloc(1 << 20, 0x20);
  large.write('Žalias', 1024);
  large.latin1Slice = () => assert.fail('should not materialize a copy of the input');
  const word = new RE2('\\p{Lu}\\p{Ll}+');
  assert.equal(word.test(large), true);
  assert.equal(word.search(large), 1024);
});

test('a class that a pattern uses many times is merged into its alphabet once', () => {
  const source = Array(80).fill('\\p{Lu}\\p{Ll}+').join(' ');
  const hit = Array(80).fill('Žalias').join(' ');
  const { flat } = Array.prototype;
  let longest = 0;
  // The ranges of all classes are joined before they are sorted, which was the slow part.
  Array.prototype.flat = function (...args) {
    const joined = flat.apply(this, args);
    longest = Math.max(longest, joined.length);
    return joined;
  };
  try {
    const re = new RE2(source);
    assert.equal(re.test(hit), true);
    assert.equal(re.test(hit.replace('Ž', 'ž')), false);
    assert.equal(re.test(Buffer.from(hit)), true);
    assert.deepEqual([...re.exec(`- ${hit}`)], [hit]);
  } finally {
    Array.prototype.flat = flat;
  }
  // The two classes have some 2600 bounds between them. Without generated code there is no need to
  // join any.
  assert.ok(longest > 0 || process.env.FAST_RE2_CODEGEN === '0');
  assert.ok(longest < 10_000, `${longest} bounds were joined`);
});

test('a long fixed repeat is not read again from every start of a search', () => {
  // V8 reads up to 200 characters from each of these starts, the engine one.
  const hex = Buffer.alloc(2_000_000, '0123456789abcdef').toString('latin1');
  const words = Buffer.alloc(1_000_000, 'ab cde f ').toString('latin1');
  for (const [source, text] of [
    ['[0-9a-f]{200}[g-z]', hex],
    ['([0-9a-f]{200})([g-z])', hex],
    ['(?:[0-9a-f]{100}){2}[ \\t]+[*]?[\\w.]+', hex],
    ['\\w+(?:\\s\\w+){150}[#%]', words],
    ['\\b\\w+(?:\\s\\w+){150}[#%]', words],
  ]) {
    const start = process.cpuUsage();
    assert.equal(new RE2(source).exec(text), null);
    assert.equal(new RE2(source, 'g').match(text), null);
    assert.equal(new RE2(source, 'g').replace(text, 'x'), text);
    assertCpuBelow(start, 500_000);
  }
});

test('long fixed repeats find what a RegExp finds', () => {
  const sha = '0123456789abcdef0123456789abcdef01234567';
  const texts = [
    '',
    sha.slice(1),
    sha,
    `${sha}  a.js`,
    `x ${sha}${sha}\t*b.js\n${sha} c.js`,
    `sha1:${sha} \u{1f600}${sha}  \u{1f600}d ${sha}  e`,
    'one two three four five six# seven',
    '1:22:333:4444:5555:6666:abcd:ef01 tail',
  ];
  for (const source of [
    '[0-9a-f]{40}',
    '(?<sum>[0-9a-f]{40})[ \\t]+[*]?(?<file>[\\w.]+)',
    '^[0-9a-f]{40}$',
    '\\b[0-9a-f]{40}\\b',
    'sha1:([0-9a-f]{40})',
    '(0[0-9a-f]{39})\\s',
    '(?:sha1:)?[0-9a-f]{40}',
    '(\\w+)(?:\\s(\\w+)){5}[#%]',
    '\\b\\w+(?:\\s\\w+){5}[#%]',
    '(?:[0-9a-f]{1,4}:){7}[0-9a-f]{1,4}',
  ])
    for (const flags of ['', 'd', 'g', 'y', 'm', 'gm']) {
      const ours = new RE2(source, flags);
      const native = new RegExp(source, flags + 'u');
      for (const text of texts)
        for (const lastIndex of [0, 3]) {
          if (lastIndex > text.length) continue;
          const at = `/${source}/${flags} from ${lastIndex} in ${JSON.stringify(text)}`;
          ours.lastIndex = native.lastIndex = /[gy]/.test(flags) ? lastIndex : 0;
          const found = ours.exec(text);
          const expected = native.exec(text);
          assert.deepEqual(found && [...found], expected && [...expected], at);
          assert.equal(found?.index, expected?.index, at);
          assert.deepEqual(
            found?.indices && [...found.indices],
            expected?.indices && [...expected.indices],
            at,
          );
          ours.lastIndex = native.lastIndex = 0;
          assert.equal(ours.test(text), native.test(text), at);
          ours.lastIndex = native.lastIndex = 0;
          assert.equal(ours.replace(text, '<$&>'), text.replace(native, '<$&>'), at);
          assert.equal(String(ours.replace(Buffer.from(text), '-')), text.replace(native, '-'), at);
        }
    }
});

test('a search for an unbounded match before $ does not read the whole text', () => {
  const line = '2026-12-11 10:10:01 INFO worker-7 GET /api/v1/users/9123/file.txt took 91ms\n';
  // Separate strings, so that no answer can be remembered from the call before.
  const texts = Array.from({ length: 20 }, (_, i) =>
    Buffer.from(`${line.repeat(13_000)}${i} a.log`).toString('latin1'),
  );
  const file = new RE2(/(\w+)\.(txt|log|gz)$/),
    words = new RE2(/(\w+)\s+(\S+)$/),
    path = new RE2(/([^/]+)\.(\w+)$/);
  const start = process.cpuUsage();
  for (let round = 0; round < 8; round++)
    for (const text of texts) {
      assert.deepEqual([...file.exec(text)], ['a.log', 'a', 'log']);
      assert.equal(words.search(text), text.lastIndexOf('\n') + 1);
      assert.equal(path.test(text), true);
    }
  assertCpuBelow(start, 300_000);
});

test('a match before $ is the leftmost one, wherever it starts', () => {
  const file = /(\w+)\.(txt|log)$/;
  for (const length of [1, 250, 251, 252, 253, 300, 5000]) {
    const name = 'a'.repeat(length),
      text = `${'- '.repeat(400)}${name}.log`;
    for (const flags of ['', 'g', 'd']) {
      const match = new RE2(file, flags).exec(text);
      assert.deepEqual([match.index, match[1].length, match[2]], [800, length, 'log']);
    }
    assert.equal(new RE2(file).test(text), true);
    assert.equal(new RE2(file).replace(text, '<$1>'), `${'- '.repeat(400)}<${name}>`);
    assert.equal(new RE2(file).exec(`${text}\n`), null);
    assert.equal(new RE2(file).test(`${text}!`), false);
  }
});

test('an empty match at the end of a long text is a match', () => {
  const text = `${'z'.repeat(600)} `;
  const re = new RE2(/(x+)?\B$/);
  assert.equal(re.test(text), true);
  assert.equal(re.search(text), text.length);
  assert.deepEqual([...re.exec(text)], ['', undefined]);
  assert.equal(re.test('z'.repeat(600)), false);
  assert.equal(re.exec('z'.repeat(600)), null);
});

test('a search back from $ keeps surrogate pairs whole', () => {
  // The position 256 units before the end is once between two pairs and once inside of one.
  for (const tail of ['.log', 'a.log'])
    for (const count of [120, 125, 126, 127, 200]) {
      const name = '😀'.repeat(count),
        text = `${'- '.repeat(400)}${name}${tail}`;
      const match = new RE2(/([^\s-]+)\.(txt|log)$/).exec(text);
      assert.equal(match.index, 800);
      assert.equal(match[0], name + tail);
      // Without an end of the run: only the last pair can come before the point.
      const last = new RE2(/(\p{So}|\w)\.(txt|log)\n*$/).exec(text);
      assert.equal(last[0], tail === '.log' ? '😀.log' : 'a.log');
    }
});

test('a search back from $ respects lastIndex, multiline and \\z', () => {
  const text = `a.txt\n${'- '.repeat(400)}abcdef.log`;
  const re = new RE2(/(\w+)\.(txt|log)$/g);
  for (const [lastIndex, index] of [
    [0, 806],
    [7, 806],
    [806, 806],
    [809, 809],
  ]) {
    re.lastIndex = lastIndex;
    assert.equal(re.exec(text).index, index);
    assert.equal(re.lastIndex, text.length);
  }
  re.lastIndex = 812;
  assert.equal(re.exec(text), null);
  assert.equal(new RE2(/(\w+)\.(txt|log)$/m).exec(text).index, 0);
  assert.equal(new RE2(/(\w+)\.(txt|log)$/y).exec(text), null);
  assert.equal(new RE2('(\\w+)\\.(txt|log)\\z', 'm').exec(text).index, 806);
});

test(
  'long runs are found without reading them again from every start, whatever the call',
  { skip: process.env.FAST_RE2_CODEGEN === '0' },
  () => {
    const line = '2026-12-11 10:10:01 INFO worker-7 GET /api/v1/users/9123/file.txt took 91ms\n',
      token = 'ab12'.repeat(10);
    // Separate strings, so that no answer can be remembered from the call before.
    const texts = Array.from({ length: 5 }, (_, i) =>
      Buffer.from(`${line.repeat(13_000)}${i} ${token}`).toString('latin1'),
    );
    const at = texts[0].length - token.length,
      start = process.cpuUsage();
    for (const source of ['[A-Za-z0-9]{32,}', '([A-Za-z0-9]{32,})', '\\b(?<id>[a-z0-9]{40})\\b'])
      for (const flags of ['', 'g'])
        for (const text of texts) {
          const re = new RE2(source, flags);
          assert.equal(re.exec(text).index, at);
          re.lastIndex = 0;
          assert.equal(re.test(text), true);
          assert.equal(re.match(text)[0], token);
          assert.equal(re.search(text), at);
          assert.equal(re.replace(text, '').length, at);
          assert.equal(re.split(text)[0].length, at);
        }
    assertCpuBelow(start, 400_000);
  },
);

test('a cached run scanner keeps the position adjusted past a surrogate pair', () => {
  for (const text of ['😀abcdefghijklmno', '😀abcdefghijklmnop']) {
    const re = new RE2('([a-z]{8})', 'g');
    re.exec(''); // Install the scanner before entering the pair.
    re.lastIndex = 1;
    const first = re.exec(text);
    assert.deepEqual([first.index, first[1], re.lastIndex], [1, 'abcdefgh', 9]);
    if (text.endsWith('p')) {
      const second = re.exec(text);
      assert.deepEqual([second.index, second[1], re.lastIndex], [9, 'ijklmnop', 17]);
    }
    assert.equal(re.exec(text), null);
    assert.equal(re.lastIndex, 0);
  }
});

test('a group around a long run is the match, and other groups stay unset', () => {
  const id = 'abcdef0123',
    text = `x ${id}, ${id}é`;
  const re = new RE2('(z){0}\\b(?<id>[a-z0-9]{8,10})\\b', 'g');
  for (const input of [text, Buffer.from(text)]) {
    re.lastIndex = 0;
    for (const index of [2, 14]) {
      const match = re.exec(input);
      assert.deepEqual(
        [match.index, ...match.map((v) => v && String(v))],
        [index, id, undefined, id],
      );
      assert.equal(String(match.groups.id), id);
      if (typeof input !== 'string') assert.notEqual(match[0], match[2]);
    }
    assert.equal(re.exec(input), null);
    assert.equal(re.lastIndex, 0);
  }
  assert.equal(re.replace(text, '<$2$1>'), `x <${id}>, <${id}>é`);
  assert.deepEqual(re.split(text), ['x ', undefined, id, ', ', undefined, id, 'é']);
  assert.deepEqual(new RE2('([a-z0-9]{8,}?)', 'd').exec(text).indices[1], [2, 10]);
  const sticky = new RE2('([a-z0-9]{8,})', 'y');
  assert.equal(sticky.exec(text), null);
  sticky.lastIndex = 2;
  assert.deepEqual([...sticky.exec(text)], [id, id]);
});

test('a Buffer search skips the bytes between literal prefixes', () => {
  const line = '2024-01-02 INFO user=alice@example.com path=/api/v1/items took 153ms "ok done"\n',
    hit = '2024-01-02 ERROR code=503 host=db-7\n',
    input = Buffer.from((line.repeat(500) + hit).repeat(4));
  // Count individual byte reads by the matcher, not bytes skipped by Buffer.indexOf().
  let reads = 0;
  const buf = new Proxy(input, {
    get(target, key) {
      if (typeof key === 'string' && /^\d+$/.test(key)) reads++;
      const value = target[key];
      return typeof value === 'function' ? value.bind(target) : value;
    },
  });
  for (const [source, count] of [
    ['ERROR (code|status)=5\\d\\d', 4],
    ['ERROR (code|status)=5\\d\\d\\b', 4],
    ['ERROR (code|status)=4\\d\\d', 0],
  ]) {
    reads = 0;
    const re = new RE2(source, 'g');
    let found = 0;
    while (re.test(buf)) found++;
    assert.equal(found, count);
    assert.equal(new RE2(source).search(buf), count ? input.indexOf('ERROR') : -1);
    assert.equal(new RE2(source).test(buf), count > 0);
    // Each gap alone is over 39,000 bytes. Only the four candidates need a close look.
    assert.ok(reads < 2_000, `${source}: read ${reads} bytes`);
  }
});

test('the text that every match begins with is found at any place and in cut Buffers', () => {
  const pad = 'é-'.repeat(200);
  for (const [source, text, expected] of [
    ['abab(c|d)+', `${pad}ababababcd`, 'ababcd'],
    ['\\Babab(c|d)', `${pad} ababc xababd`, 'ababd'],
    ['žą(\\w|ž)*?;', `${pad}žžąbž;`, 'žąbž;'],
    ['ab(c|(d))[^é]*$', `${pad}abc é abd..`, 'abd..'],
    ['(?m)ab(c|d)$', `${pad}abce\nabcd\nabd`, 'abd'],
    ['ab(.|\\n)*?yz', `${pad}ab\n\nabyz`, 'ab\n\nabyz'],
  ])
    for (const flags of ['', 'g']) {
      const buf = Buffer.from(text),
        at = Buffer.from(text).lastIndexOf(expected);
      for (const input of [text, buf]) {
        assert.equal(String(new RE2(source, flags).exec(input)[0]), expected);
        assert.equal(new RE2(source, flags).test(input), true);
      }
      assert.equal(new RE2(source, flags).search(buf), at);
      // A chunk may end in the text or in one of its characters, and begin in a character.
      for (let end = at; end < at + 3; end++) {
        const chunk = buf.subarray(1, end);
        assert.equal(new RE2(source, flags).search(chunk), -1);
        assert.equal(new RE2(source, flags).test(chunk), false);
      }
      const late = new RE2(source, 'g');
      late.lastIndex = at + 1;
      assert.notEqual(late.exec(buf)?.index, at);
    }
});

test('a pattern that begins with a text and ends in $ is searched for from the end', () => {
  const line = 'worker-7 GET /items took 91ms\n';
  // Separate strings, so that no answer can be remembered from the call before.
  const texts = Array.from({ length: 20 }, (_, i) =>
    Buffer.from(`${line.repeat(35_000)}${i} job=ab1`).toString('latin1'),
  );
  const re = new RE2(/job=(\w+|-)$/),
    start = process.cpuUsage();
  for (let round = 0; round < 400; round++)
    for (const text of texts) assert.equal(re.search(text), text.length - 7);
  assertCpuBelow(start, 60_000);
});
