// Copyright (c) 2026, the fast-re2 authors. All rights reserved.
// SPDX-License-Identifier: BSD-3-Clause
import assert from 'node:assert/strict';
import test from 'node:test';
import RE2 from '../re2.js';

test('Set forwards options through calls, constructors and subclasses', () => {
  class Rules extends RE2.Set {}
  const args = [['a+b'], 'iu', { anchor: 'both' }];
  const derived = new Rules(...args);
  assert.ok(derived instanceof Rules);
  assert.equal(derived.constructor, Rules);
  for (const set of [RE2.Set(...args), new RE2.Set(...args), derived]) {
    assert.ok(set instanceof RE2.Set);
    assert.deepEqual(set.match('AAB'), [0]);
    assert.equal(set.test('xAAB'), false);
  }
  const inner = Object.getPrototypeOf(RE2.Set([]));
  for (const proto of [inner, RE2.Set.prototype]) {
    assert.deepEqual(Object.keys(proto), ['test', 'match', 'toString']);
    assert.deepEqual(Object.getOwnPropertyDescriptor(proto, 'constructor'), {
      value: RE2.Set,
      writable: true,
      configurable: true,
      enumerable: false,
    });
  }
});

test('out-of-range replace keeps Buffer identity and returns bytes for other binary inputs', () => {
  const re = RE2('a', 'g');
  re.lastIndex = 3;
  const bytes = Uint8Array.of(0, 0xff, 97, 0);
  const shared = new SharedArrayBuffer(2);
  new Uint8Array(shared).set(bytes.subarray(1, 3));
  const buf = Buffer.from('a');
  assert.equal(re.replace(buf, 'x'), buf);
  for (const input of [
    shared,
    bytes.slice(1, 3).buffer,
    bytes.subarray(1, 3),
    new DataView(bytes.buffer, 1, 2),
  ]) {
    for (const replacement of ['x', () => assert.fail('unexpected callback')]) {
      const result = re.replace(input, replacement);
      assert.deepEqual(result, Buffer.from([0xff, 97]));
      assert.equal(re.lastIndex, 3);
    }
  }
});

test('lastIndex ignores non-numeric writes only on valid receivers', () => {
  const re = RE2('a', 'g');
  re.lastIndex = 3.9;
  re.lastIndex = '1';
  assert.equal(re.lastIndex, 3);
  assert.throws(() => (Object.create(re).lastIndex = '1'), /invalid RE2 object/);
  re.lastIndex = NaN;
  assert.equal(re.lastIndex, 0);
});

test('named captures and indices survive repeated global matches and misses', () => {
  const re = RE2('(?<z>a)(?<a>b)?', 'dg');
  for (let i = 0; i < 12; i++) {
    const match = re.exec('a');
    assert.deepEqual(Object.keys(match.groups), ['z', 'a']);
    assert.deepEqual(match.groups, { __proto__: null, z: 'a', a: undefined });
    assert.deepEqual(match.indices.groups, { __proto__: null, z: [0, 1], a: undefined });
    assert.equal(re.exec('a'), null);
    assert.equal(re.lastIndex, 0);
  }
  assert.equal(
    re.replace('a', (...args) => Object.keys(args.at(-1)).join()),
    'a,z',
  );
});
