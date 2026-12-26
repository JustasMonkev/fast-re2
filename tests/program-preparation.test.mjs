// Copyright (c) 2026, the fast-re2 authors. All rights reserved.
// Use of this source code is governed by the BSD-3-Clause license in LICENSE.
import assert from 'node:assert/strict';
import test from 'node:test';

import { Machine } from '../lib/engine.js';
import { ONE_LINE, parse } from '../lib/parse.js';
import RE2 from '../re2.js';

test('multi-byte class ranges count all their UTF-8 sequences toward the program limit', () => {
  const block = '[Ā-ʫЃ-ӭॱ-K]{1000}';
  // 28 instructions per class: 672,000 fit, 700,000 do not.
  assert.doesNotThrow(() => new RE2(block.repeat(24), 'u'));
  assert.throws(() => new RE2(block.repeat(25), 'u'), {
    name: 'SyntaxError',
    message: 'pattern too large - compile failed',
  });
});

test('Set translates (?< inside classes even when literal shortcuts are enabled', () => {
  const pattern = '[(?<]abc';
  for (const maxMem of [1 << 20, 8 << 20]) {
    const set = new RE2.Set([pattern], 'u', { maxMem });
    assert.deepEqual(set.sources, [pattern]);
    assert.equal(set.test('Pabc'), true);
    assert.deepEqual(set.match(Buffer.from('Pabc')), [0]);
  }
});

test('Set infers flags and compiles from the same fixed-length array snapshot', () => {
  let reads = 0;
  const patterns = [null];
  Object.defineProperty(patterns, 0, {
    get() {
      patterns.push('extra');
      return ++reads === 1 ? /a/iu : /b/u;
    },
  });
  const set = new RE2.Set(patterns);
  assert.equal(reads, 1);
  assert.equal(set.flags, 'iu');
  assert.deepEqual(set.sources, ['a']);
  assert.equal(set.test('A'), true);
  assert.equal(set.test('B'), false);
});

test('Set honors a custom array iterator without reading it twice', () => {
  const patterns = ['unused'];
  let reads = 0;
  Object.defineProperty(patterns, Symbol.iterator, {
    get() {
      reads++;
      return function* () {
        assert.equal(this, patterns);
        yield /custom/iu;
      };
    },
  });
  const set = new RE2.Set(patterns);
  assert.equal(reads, 1);
  assert.deepEqual(set.sources, ['custom']);
  assert.equal(set.test('CUSTOM'), true);
});

test('Set validates options before reading entries and handles throwing getters as iteration errors', () => {
  const patterns = [null];
  Object.defineProperty(patterns, 0, {
    get() {
      throw new Error('unreadable');
    },
  });
  assert.throws(() => new RE2.Set(patterns, { maxMem: 0 }), /Invalid maxMem/);
  assert.throws(() => new RE2.Set(patterns), {
    name: 'TypeError',
    message: 'Expected an iterable of patterns as the 1st argument.',
  });
});

test('Set keeps duplicate ids through lazy matching, DFA promotion and filtering', () => {
  const lazy = new RE2.Set(['abc', 'ab', 'abc'], 'u', { anchor: 'both' });
  for (const text of ['abc', Buffer.from('abc'), 'abc', 'abc', 'abc'])
    assert.deepEqual(lazy.match(text), [0, 2]);
  const filtered = new RE2.Set(['abc', '', '[^\\s\\S]', 'ab', 'abc'], 'u', { maxMem: 10000 });
  for (const text of ['abc', Buffer.from('abc'), { toString: () => 'abc' }])
    assert.deepEqual(filtered.match(text), [0, 1, 3, 4]);
});

test('Set.toString rejects unbranded receivers, including proxies', () => {
  const set = new RE2.Set(['abc'], 'u');
  for (const receiver of [null, 1, Object.create(set), new Proxy(set, {})])
    assert.throws(() => set.toString.call(receiver), {
      name: 'TypeError',
      message: 'Illegal invocation',
    });
});

function machineFor(pattern) {
  const { re, groupCount } = parse(pattern, ONE_LINE);
  return new Machine(re, groupCount);
}

test('sticky and ordinary searches share states only for anchored programs, including after reset', () => {
  const anchored = machineFor('^(a+)(b|c)');
  assert.deepEqual(anchored.exec('aaab', 0, true), [0, 4, 0, 3, 3, 4]);
  const built = anchored.statesBuilt();
  assert.ok(built > 0);
  assert.deepEqual(anchored.exec('aaab', 0, false), [0, 4, 0, 3, 3, 4]);
  assert.equal(anchored.statesBuilt(), built);
  anchored.searchDFA().reset();
  assert.equal(anchored.exec('baaab', 1, true), null);
  assert.deepEqual(anchored.exec('ac', 0, false), [0, 2, 0, 1, 1, 2]);
  assert.ok(anchored.statesBuilt() > built);

  const unanchored = machineFor('(a+)(b|c)');
  assert.equal(unanchored.exec('baaab', 0, true), null);
  assert.deepEqual(unanchored.exec('baaab', 0, false), [1, 5, 1, 4, 4, 5]);
  assert.equal(unanchored.exec('baaab', 0, true), null);
});

test('collapsed nullable repeats retain their outer bounds and exact capture priorities', () => {
  const machine = machineFor('((a?){3,}x){2,4}b');
  assert.equal(machine.exec('xb', 0, true), null);
  assert.equal(machine.exec('xxxxxb', 0, true), null);
  assert.deepEqual(machine.exec('aaxaxb', 0, false), [0, 6, 3, 5, 4, 4]);
  assert.deepEqual(machine.exec('xxxxb', 0, true), [0, 5, 3, 4, 3, 3]);
});
