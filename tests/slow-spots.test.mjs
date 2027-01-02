// Searches that once read the same text many times, or read text that could be skipped.
import assert from 'node:assert/strict';
import { createRequire } from 'node:module';
import test from 'node:test';

import RE2 from '../re2.js';
import { assertCpuBelow } from './cpu-time.mjs';

const require = createRequire(import.meta.url);
const { Machine } = require('../lib/engine.js');
const { Pattern } = require('../lib/fast.js');

const PROSE = 'The quick brown fox, he said, jumps over "a lazy" dog. <b>Union</b> x=12 \n'.repeat(
  40,
);

/** The matches of a pattern in a text, by every kind of call, compared with those of a RegExp. */
function checkLikeNative(source, flags, text) {
  const native = new RegExp(source, `${flags}gu`),
    ours = new RE2(source, `${flags}g`),
    name = `/${source}/${flags}`,
    all = (re) => Array.from(text.matchAll(re), (match) => [match.index, ...match]);
  assert.deepEqual(ours.match(text), text.match(native), name);
  assert.deepEqual(all(ours), all(native), name);
  assert.equal(ours.replace(text, '[$&]'), text.replace(native, '[$&]'), name);
  assert.deepEqual(ours.split(text), text.split(native), name);
  assert.equal(new RE2(source, flags).test(text), new RegExp(source, `${flags}u`).test(text), name);
  const buffer = Buffer.from(text),
    inBuffer = ours.match(buffer);
  assert.deepEqual(inBuffer && inBuffer.map(String), text.match(native), name);
}

test('matches next to each other and far apart are those of a RegExp', () => {
  const texts = [
    PROSE,
    'x'.repeat(700) + PROSE,
    'é日'.repeat(200) + PROSE + '\u{1f600}'.repeat(150),
  ];
  for (const source of [
    '[\\s\\S]{1,100}',
    '.{1,40}(?:\\s|$)',
    '(.{1,40})(?:\\s+|$)',
    '\\b.{1,40}\\b',
    '(?:\\w{1,20} ){1,6}\\w{1,20}',
    '.*(?:fox|dog|zebra).*',
    '[^.,\\s][^.,]*(?:[.,][^.,]*)*[.,]?',
    '"(?:[^"\\\\]|\\\\.)*"|[a-z]+|\\s+|[^\\s\\w]',
    '</?[a-z][a-z0-9]*[^<>]*>',
    '".*?"',
    'union.{0,30}x',
    '(?:fox|lazy).{0,30}(?:dog|said)',
    '\\bfox\\b.{0,40}\\bdog\\b',
    '^the .{20,60}said',
    '[a-z][\\w.+-]{0,62}=',
    '\\w{1,4}\\w{1,4}[\\w-]{3}[\\w-]{3}#',
  ])
    for (const flags of ['', 'i', 'm'])
      for (const text of texts) checkLikeNative(source, flags, text);
});

test('a start of a search does not read a long repeat again', () => {
  // V8 alone takes some 30 to 400 ns for each character of these texts.
  const hex = '0123456789abcdef'.repeat(65_536);
  for (const [source, text] of [
    ['[a-zA-Z0-9][\\w.+-]{0,62}@', hex],
    ['\\w{1,4}\\w{1,4}[\\w-]{15}[\\w-]{15}[\\w-]{15}#', hex],
    ['\\w{15}\\w{15}\\w{15}\\w{15}#', hex],
    ['(?:[a-zA-Z]{2,9}[a-zA-Z]{30}[a-zA-Z]{20}){2}[0-9]', 'deadbeef'.repeat(131_072)],
    // The second branch looks rare in prose, but succeeds at every start here.
    ['(?:ab|[a-z]q)[a-z]{50}!', 'q'.repeat(1 << 20)],
    ['(?:ab|\\w7)\\w{50}!', '7'.repeat(1 << 20)],
    ['(?:ab|[a-z]q)[a-z]{50}[!?]', 'q'.repeat(1 << 20)],
  ]) {
    // What follows the repeat is in the text, so that its absence is not the answer.
    const input = `# @ 0 ${text} !`,
      start = process.cpuUsage();
    assert.equal(new RE2(source, 'g').match(input), null);
    assert.deepEqual(new RE2(source, 'g').split(input), [input]);
    assertCpuBelow(start, 60_000);
  }
});

test('a fixed-offset literal finds the first valid window, even after a false hit', () => {
  const gap = 'q'.repeat(500),
    text = '😀' + gap + ' !!' + gap + '!' + 'ab' + 'x'.repeat(50) + '!';
  for (const source of [
    '(?:ab|[a-z]q)[a-z]{50}!',
    '(ab|[a-z]q)([a-z]{50})!',
    '(?:ab|[a-z]q)[a-z]{50}![a-z]',
    '(?:a|[a-z]q)[a-z]{50}!',
    '(?:ab|[a-z]q)[^ ]{50}!',
  ])
    checkLikeNative(source, '', text);
});

test('a bounded run counts characters, even across a window ending inside a pair', () => {
  const text = [
    'Привет мир быстрая лиса',
    '😀'.repeat(9),
    'a'.repeat(9) + '😀',
    'b'.repeat(29) + '😀' + 'c'.repeat(10),
    '😀'.repeat(61),
    '漢字'.repeat(30),
  ].join(' ');
  for (const source of ['\\S{10,30}', '(\\S{10})', '[^ ]{10,30}?', '[^ ]{10,}?'])
    checkLikeNative(source, '', text);
});

test('long runs take optional padding only after the minimum, including adjacent runs', () => {
  const run = 'aB09+/'.repeat(7).slice(0, 40);
  const text = [run.slice(1) + '==', run + '=' + run + '===', run.repeat(10), run].join(' ');
  for (const suffix of ['', '=?', '={0,2}', '={0,2}?', '(=)?', 'a?'])
    checkLikeNative('[A-Za-z0-9+/]{40,}' + suffix, '', text);
  checkLikeNative('[a-z]{8,}=?', '', 'a abc dddddddd=eeeeeeee ffffffff==');
});

test('padded runs switch between adjacent matches and gaps without losing the padding', () => {
  for (const [source, width, pad] of [
    ['[A-Za-z0-9+/]{40,}={0,2}', 40, '=='],
    ['[0-9a-f]{64,}h?', 64, 'h'],
    ['[a-f]{65,}\\*{0,2}', 65, '**'],
  ]) {
    const run = 'f'.repeat(width),
      hit = run + pad,
      short = run.slice(1) + pad,
      text = hit + hit + ' ' + hit + '😀' + short + '   ' + hit + ' ' + run + 'fff',
      expected = [hit, hit, hit, hit, run + 'fff'],
      re = new RE2(source, 'g');
    assert.deepEqual(re.match(text), expected);
    checkLikeNative(source, '', text);
    for (const replacement of ['!', '', '🟢']) {
      for (const input of [text, short, '___' + hit, text]) {
        re.lastIndex = 2;
        assert.equal(
          re.replace(input, replacement),
          input.replace(new RegExp(source, 'gu'), replacement),
        );
        assert.equal(re.lastIndex, 0);
      }
    }
    // A cached plain replacement must not take over templates or callbacks.
    assert.equal(re.replace(hit, '[$&]'), '[' + hit + ']');
    assert.equal(
      re.replace(hit, (match) => String(match.length)),
      String(hit.length),
    );
    assert.equal(new RE2(source).replace(hit + hit, '!'), '!' + hit);
  }
});

test('a literal inside a fixed run can start several matches before the next delimiter', () => {
  const text = ['a'.repeat(40), 'ba'.repeat(75), 'a'.repeat(82), 'b'.repeat(42)].join('!');
  checkLikeNative('a[ab]{40}', '', text);
  const re = new RE2('a[ab]{40}', 'g');
  re.lastIndex = 43;
  assert.equal(re.exec(text).index, 44);
  assert.equal(re.lastIndex, 85);
});

test(
  'split starting inside a pair preserves the adjusted position for a later exec',
  {
    skip: process.env.FAST_RE2_CODEGEN === '0',
  },
  () => {
    const text = '😀abcdefghijklmnop';
    for (const [source, expected] of [
      ['[^0]{8,10}', 'defghijklm'],
      ['[a-z]{8,}=?', 'defghijklmnop'],
    ]) {
      const re = new RE2(source, 'g');
      re.lastIndex = 1;
      re.split(text);
      re.lastIndex = 4;
      assert.equal(re.exec(text)[0], expected);
    }
  },
);

test('a search for a literal that is missing ends match() and split()', () => {
  const text = 'deadbeef '.repeat(200_000);
  const start = process.cpuUsage();
  assert.equal(new RE2('[a-z][a-z0-9_]{2,4}@', 'g').match(text), null);
  assert.deepEqual(new RE2('[a-z][a-z0-9_]{2,4}@').split(text), [text]);
  assertCpuBelow(start, 10_000);
});

test('matches of a repeat of something that can be empty take linear time', () => {
  // Each match once took reading to the end of the text.
  const text = 'user=123&'.repeat(10_000);
  const start = process.cpuUsage();
  assert.equal(new RE2('(?:\\w*|[^a]){2,}', 'g').match(text).length, 40_001);
  assert.equal(
    new RE2('(?:\\s*|,){2,}', 'g').replace(' , '.repeat(20_000), ''),
    ','.repeat(20_000),
  );
  assertCpuBelow(start, 500_000);
});

test('the DFA goes back to the search for a start, and gives up where that does not pay', () => {
  const { re } = new Pattern('<[a-z]+ [^>]*>', {}),
    hit = '<a b>';
  for (const [text, mostCalls] of [
    ['<'.padEnd(2000, '.').repeat(30), 40], // each call skips 2000 characters
    ['< b'.repeat(20_000), 100], // or 3
  ])
    for (const input of [text + hit, Buffer.from(text + hit)]) {
      let calls = 0;
      const machine = new Machine(re, 0, false, (subject, from) => {
        calls++;
        return subject.indexOf('<', from);
      });
      assert.equal(machine.find(input, 0, false), text.length);
      assert.equal(machine.lastEnd, input.length);
      assert.ok(calls > 10 && calls < mostCalls, `${calls} calls`);
    }
});

test('Buffers are searched for common bytes, letters of any case and single characters', () => {
  const line = '{"id":48213,"name":"ann","ok":true} 2024-01-02 time-out xo- rest\n',
    text = line.repeat(3000);
  for (const [source, flags, hit] of [
    ['id": ', '', 'id": '],
    ['ok": false', '', 'ok": false'],
    ['timeout', 'i', 'TimeOut'],
    ['name.{0,9}zed', 'i', 'NAME = zeD'],
    ['x[0-9]{4}', '', 'x1234'],
    ['xox[bap]-[0-9a-z-]{10,48}', '', 'xoxb-0123456789'],
    ['q{3}', 'i', 'QqQ'],
  ])
    for (const at of [0, 900, 1023, 1024, 70_000, text.length]) {
      const input = Buffer.from(text.slice(0, at) + hit + text.slice(at)),
        re = new RE2(source, flags);
      assert.equal(re.test(Buffer.from(text)), false, source);
      assert.equal(re.test(input), true, source);
      assert.equal(re.exec(input).index, at, source);
      assert.equal(re.exec(input.toString('latin1')).index, at, source);
    }
});

test('a literal is found in texts where its characters are rare, common and both in turn', () => {
  for (const literal of ['=>', '-->', 'ok": false', 'xox', '\u{1f600}x', 'жук', 'ab'.repeat(20)]) {
    const chars = [...literal],
      texts = [
        'plain words '.repeat(300),
        chars.at(-1).repeat(900) + chars[0].repeat(900),
        `${literal.slice(0, -1)} ${literal.slice(1)}`.repeat(200),
      ];
    texts.push(texts.join(''), texts.join(literal), texts.toReversed().join(literal + literal));
    // One object for all texts, as it goes by what it has seen.
    const re = new RE2(literal, 'g');
    for (const text of [...texts, ...texts]) {
      const places = [];
      for (let at = text.indexOf(literal); at >= 0; at = text.indexOf(literal, at + literal.length))
        places.push(at);
      assert.deepEqual(
        Array.from(text.matchAll(re), (match) => match.index),
        places,
        literal,
      );
      assert.equal(text.split(re).length, places.length + 1, literal);
      assert.equal(re.match(Buffer.from(text))?.length ?? 0, places.length, literal);
    }
  }
});

test('what a match begins with is searched without trying all ways through alternatives', () => {
  for (const [source, flags, text] of [
    ['(?:(q)|[qz]){8}'.repeat(4) + '@', '', `${'a'.repeat(300)}${'q'.repeat(31)}.@`],
    ['(?:(z)|(Z))'.repeat(28) + ':', 'i', `  ${'z'.repeat(27)}${' '.repeat(200)}:`],
    ['(?:(?:#[#*]|[#*]#){4}){6}!', '', `  ${'#'.repeat(47)}${' '.repeat(200)}!`],
  ]) {
    const start = process.cpuUsage(),
      re = new RE2(source, flags);
    for (const input of [text, Buffer.from(text)]) assert.equal(re.exec(input), null, source);
    assertCpuBelow(start, 500_000);
  }
});

test('a match in a Buffer is found where the part that is searched at once ends in it', () => {
  // The second alternative starts in the first one, and is shorter.
  for (const [source, match] of [
    ['<!--|!-', '<!--'],
    ['(?:<!--|!\\d*>)\\s*\\w+', '<!-- ok'],
    ['zqx#jkv|#', 'zqx#jkv'],
  ]) {
    const re = new RE2(source);
    for (let at = 240; at < 1600; at++) {
      const found = re.exec(Buffer.from(`${'a'.repeat(at)}${match} `));
      assert.deepEqual([found?.index, String(found?.[0])], [at, match], source);
    }
  }
});
