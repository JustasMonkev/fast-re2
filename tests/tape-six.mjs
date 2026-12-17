// Upstream's tests are written for the test runner tape-six. This module has the few of its functions that they use,
// on top of node:test, so that the tests run without anything installed. tests/run.mjs puts it in its place.
import assert from 'node:assert/strict';
import { test as nodeTest } from 'node:test';

const checks = {
  ok: assert.ok,
  notOk: (value, message) => assert.ok(!value, message),
  equal: assert.equal,
  notEqual: assert.notEqual,
  // tape-six does not look at prototypes, nor at other properties of arrays, such as `index` of a match.
  deepEqual: (a, b, ...message) => assert.deepEqual(plain(a), plain(b), ...message),
  throws: assert.throws,
  fail: assert.fail,
};

const plain = (value) => {
  if (Array.isArray(value)) return Array.from(value, plain);
  return value && Object.getPrototypeOf(value) === null ? { ...value } : value;
};

const test = (name, body) => nodeTest(name, () => body(checks));

export default test;
export { test };
