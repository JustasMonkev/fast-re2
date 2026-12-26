// Copyright (c) 2026, the fast-re2 authors. All rights reserved.
// SPDX-License-Identifier: BSD-3-Clause
import assert from 'node:assert/strict';
import os from 'node:os';
import test from 'node:test';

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
