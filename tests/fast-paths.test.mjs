// Copyright (c) 2026, the fast-re2 authors. All rights reserved.
// SPDX-License-Identifier: BSD-3-Clause
import assert from 'node:assert/strict';
import os from 'node:os';
import test from 'node:test';

import { Matcher, Pattern } from '../lib/fast.js';
import RE2 from '../re2.js';
import parse from '../lib/parse.js';

const padding = 'z'.repeat(300);

test('line-start matchAll keeps captures within the choice, even when absent', () => {
  const text = 'x GET \ny POST \n' + padding;
  const re = new RE2(/^(\S+) ((GET)|POST) /gm);
  assert.deepEqual(
    Array.from(text.matchAll(re), (m) => [m.index, ...m]),
    [
      [0, 'x GET ', 'x', 'GET', 'GET'],
      [7, 'y POST ', 'y', 'POST', undefined],
    ],
  );
});

test('a prefix of the second alternative is not the whole literal', () => {
  const text = 'x POST \ny POST1 \n' + padding;
  const re = new RE2(/^(\S+) (GET|POST\d) /gm);
  assert.deepEqual(
    Array.from(text.matchAll(re), (m) => m[0]),
    ['y POST1 '],
  );
});

test('delimited matches compare both sides of word boundaries', () => {
  for (const [pattern, text] of [
    [/[^"]*\b!fo[^"]*"/g, '!fo"x!fo"'],
    [/[^"]*abc!\b[^"]*"/g, 'abc!"abc!x"'],
    [/[^"]*\bfoo\b[^"]*"/g, 'foo"xfoo"foox"'],
  ]) {
    const re = new RE2(pattern);
    for (const input of [text + padding, text])
      assert.deepEqual(input.match(re), input.match(pattern));
  }
});

test('generated replacements invoke the function without looking up its call property', () => {
  for (const [pattern, args, expected] of [
    [/[a-z]+/g, ['a', 1, '1a@'], '1ok@'],
    [/([a-z]+)@/g, ['a@', 'a', 1, '1a@'], '1ok'],
  ]) {
    const re = new RE2(pattern);
    function replace(...actual) {
      assert.equal(this, globalThis);
      assert.deepEqual(actual, args);
      return 'ok';
    }
    replace.call = () => 'wrong';
    assert.equal(re.replace('1a@', replace), expected);
    replace.call = null;
    assert.equal(re.replace('1a@', replace), expected);
  }
});

test('matchAll reads lastIndex on first next and then advances independently', () => {
  for (const [pattern, text, start, indices] of [
    [/a/g, 'aaaa baz', 4, [6]],
    [/a/dg, 'aaaa baz', 4, [6]],
    [/a/g, '😀aaa', 1, [1, 2, 3]],
    [/^(\S+) (GET|POST) /gm, 'a GET \nb POST \nc GET \n' + padding, 7, [7, 15]],
  ]) {
    const re = new RE2(pattern);
    const matches = text.matchAll(re);
    re.lastIndex = start;
    assert.equal(matches.next().value.index, indices[0]);
    re.lastIndex = 0;
    assert.deepEqual(
      Array.from(matches, (m) => m.index),
      indices.slice(1),
    );
    assert.equal(re.lastIndex, 0);
  }
});

test('matchAll on an invalid receiver still throws only when iterated', () => {
  const matches = RE2.prototype[Symbol.matchAll].call({ global: true }, 'a');
  assert.throws(() => matches.next(), TypeError);
});

test('native split limits larger than uint32 do not wrap', () => {
  for (const [pattern, text] of [
    [/,/, 'a,b,c'],
    [/\r?\n/, 'a\nb\r\nc'],
  ]) {
    const re = new RE2(pattern);
    for (const limit of [2 ** 32, 2 ** 32 + 1, Number.MAX_SAFE_INTEGER])
      assert.deepEqual(re.split(text, limit), ['a', 'b', 'c']);
    assert.deepEqual(re.split(text, 2), ['a', 'b']);
  }
});

test(
  'raw Buffer replacement decodes callback arguments but preserves copied bytes',
  {
    skip: os.totalmem() < 2 ** 33,
  },
  () => {
    const bytes = Buffer.alloc(parse.MAX_CARRIER + 1);
    bytes.write('😀é');
    bytes[6] = 0xff;
    bytes[bytes.length - 1] = 0xfe;
    const re = new RE2('(é)');
    const out = re.replace(bytes, (match, group, offset, input) => {
      assert.equal(input, bytes);
      assert.deepEqual([match, group, offset], ['é', 'é', 2]);
      return 'x';
    });
    assert.equal(out.length, bytes.length - 1);
    assert.deepEqual(out.subarray(0, 6), Buffer.from([0xf0, 0x9f, 0x98, 0x80, 120, 0xff]));
    assert.equal(out.at(-1), 0xfe);
    const expanded = re.replace(bytes, '$1$`');
    assert.equal(expanded.length, bytes.length + 4);
    assert.deepEqual(expanded.subarray(0, 10), Buffer.from('😀é😀'));
    assert.equal(expanded[10], 0xff);
    assert.equal(expanded.at(-1), 0xfe);
  },
);

test('a repeated class matches the same however it is written out for V8', () => {
  const classes = ['[ab]', '[0-9a-fA-F]', '[^\\n,;:]', '\\w', '[éàb]', '[a😀]'];
  const counts = ['{1}', '{2}', '{7}', '{8}', '{9}', '{2,}', '{8,}', '{9,}', '{2,3}', '{8,9}'];
  counts.push('{3,20}', '{0,3}', '{2,}?', '{2,9}?', '{8,10}?', '{12}?');
  const texts = [0, 1, 2, 3, 7, 8, 9, 10, 12, 21].map((n) => 'bA'.repeat(11).slice(0, n));
  texts.push('é'.repeat(9), '😀a'.repeat(5), 'ab,ab:AB12ef-ab12', '\nabababababab\nab');
  for (const cls of classes)
    for (const count of counts)
      for (const source of [
        `${cls}${count}`,
        `(${cls}${count})-?`,
        `(?:${cls}${count},?)+$`,
        `x|^${cls}${count}b`,
      ])
        for (const flags of ['g', 'gi']) {
          const re = new RE2(source, flags),
            native = new RegExp(source, `${flags}u`);
          for (const text of texts) {
            const expected = text.replace(native, '<$&>');
            assert.equal(text.replace(re, '<$&>'), expected, `${source} ${flags} ${text}`);
            assert.equal(re.replace(Buffer.from(text), '<$&>').toString(), expected);
          }
        }
});

test('a long pattern of repeated classes keeps a short source', () => {
  // Written out, these would be longer than what V8 is used for.
  const field = '[0-9a-fA-F]{12}';
  for (const n of [3, 5, 10, 150]) {
    const source = Array(n).fill(field).join('-'),
      text = Array(n).fill('0123456789Ab').join('-');
    const matcher = new Matcher(new Pattern(source, {}).re, 0);
    assert.ok(matcher.trimmedInfo().source.length < Math.max(512, n * 20));
    const re = new RE2(source);
    assert.equal(re.test(`-${text}-`), true);
    assert.equal(re.test(text.slice(1)), false);
    assert.deepEqual([...re.exec(`-${text}-`)], [text]);
  }
});

test(
  'V8 can skip ahead in a search for fields of a class with a longer source',
  { skip: process.env.FAST_RE2_CODEGEN === '0' && 'does not use V8 for them' },
  () => {
    let text = '';
    for (let i = 0, x = 1; i < 400_000; i += 8) {
      x = Math.imul(x, 1103515245) + 12345;
      text += (x >>> 0).toString(16).padStart(8, '0') + (i % 64 ? '' : '\n');
    }
    const least = (call) => {
      let ms = Infinity;
      for (let i = 0; i < 8; ++i) {
        const start = process.cpuUsage();
        call();
        const { user, system } = process.cpuUsage(start);
        ms = Math.min(ms, (user + system) / 1000);
      }
      return ms;
    };
    const cls = '[0-9a-fA-F]',
      fields = [8, 4, 4, 4, 12],
      writtenOut = new RegExp(fields.map((n) => cls.repeat(n)).join('-'), 'g'),
      re = new RE2(fields.map((n) => `${cls}{${n}}`).join('-'), 'g');
    const reference = least(() => assert.equal(text.match(writtenOut), null)),
      ms = least(() => assert.equal(text.match(re), null));
    // About 1 to 2 times as long; without the copies it was some 30 times.
    assert.ok(ms < Math.max(reference, 0.2) * 10, `${ms} ms, ${reference} ms written out`);
  },
);

test('a match that must start at a position is found in a long text like in a short one', () => {
  const far = 'x'.repeat(1500);
  const patterns = [
    '=>',
    '\\d+\\.\\d+',
    '\\bfoo=(\\w+)',
    '\\Bfoo=(\\w+)',
    '"(?:[^"\\\\]|\\\\.)*"',
    '/\\*([\\s\\S]*?)\\*/',
    '(x*)END',
    '(x*)(?:END)?$',
    '(?:x|y)*!!',
    '(\u{1F600}*)END',
    '(?:[^\\n]*)END',
    '(?:x|y)*y(?:x|y){12}END', // more states than are worth building
  ];
  const texts = [
    `foo=bar /*${far}*/ xfoo=1 => 1.5 "a\\"b" 12 ${far}END`,
    `xEND ${far}END xxyxxxxxxxxxxxxEND ${'xy'.repeat(700)}!! END`,
    // Pairs and halves of them, also where the first look ends.
    `\u{1F600}END x${'\u{1F600}'.repeat(800)}END ${'\u{1F600}'.repeat(800)}`,
    `END ${'xyyx'.repeat(900)}END`,
    `${far}\n1.5 foo=\n${far}`,
  ];
  for (const source of patterns)
    for (const text of texts) {
      const sticky = new RE2(source, 'y');
      const anchored = new RE2(`^(?:${source})`);
      const expected = new RegExp(source, 'uy');
      // Often enough for every way to match to take over, and near the end of the text too.
      for (let i = 0; i < 120; ++i) {
        const at = i < 60 ? i : text.length - 30 * (i - 59);
        if (at < 0 || /^[\uDC00-\uDFFF]/.test(text.slice(at))) continue;
        const where = `${source} at ${at} of ${text.slice(0, 12)}`;
        expected.lastIndex = sticky.lastIndex = at;
        const match = expected.exec(text);
        assert.deepEqual(sticky.exec(text)?.slice(), match?.slice(), where);
        assert.equal(sticky.lastIndex, expected.lastIndex, where);

        const rest = text.slice(at);
        expected.lastIndex = 0;
        const first = expected.exec(rest);
        assert.deepEqual(anchored.exec(rest)?.slice(), first?.slice(), where);
        assert.equal(anchored.test(rest), first !== null, where);
        assert.equal(anchored.search(rest), first ? 0 : -1, where);
        assert.deepEqual(anchored.match(rest)?.slice(), first?.slice(), where);
        const bytes = Buffer.from(rest);
        assert.equal(anchored.test(bytes), first !== null, where);
        assert.deepEqual(
          anchored.exec(bytes)?.map((piece) => piece?.toString()),
          first?.slice(),
          where,
        );
        const replaced = first ? `-${rest.slice(first[0].length)}` : rest;
        assert.equal(anchored.replace(rest, '-'), replaced, where);
      }
    }
});
