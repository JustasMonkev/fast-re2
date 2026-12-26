// Copyright (c) 2026, the fast-re2 authors. All rights reserved.
// SPDX-License-Identifier: BSD-3-Clause
import assert from 'node:assert/strict';
import test from 'node:test';

import { selfTestPassed } from './fuzz/differential.mjs';
import { compare, runCase } from './fuzz/run-case.mjs';

function summary(...examples) {
  const classes = new Map(examples.map((example, i) => [i, { count: 1, examples: [example] }]));
  return { classes, fatal: [] };
}

test('a self-test needs the intended difference and a working harness', () => {
  const clean = summary();
  assert.ok(selfTestPassed(clean));
  clean.fatal.push('worker did not start');
  assert.ok(!selfTestPassed(clean));

  const slow = { expected: { op: 'time', value: '1 ms' }, actual: { op: 'time', value: '500 ms' } };
  const crash = { actual: { op: 'process', how: 'crashes' } };
  const noisy = summary(slow, crash);
  assert.ok(!selfTestPassed(noisy, 'none'));
  assert.ok(!selfTestPassed(noisy, 'hangs on one pattern'));
  assert.ok(selfTestPassed(noisy, 'crashes on one pattern'));
  assert.ok(!selfTestPassed(noisy, 'useBuffers ignored'));

  const replacement = { op: 'String.replaceAll', value: 'x' };
  const detected = summary(slow, {
    expected: { ...replacement, calls: 'Buffer(61)' },
    actual: { ...replacement, calls: '"a"' },
  });
  assert.ok(selfTestPassed(detected, 'useBuffers ignored'));
  assert.ok(!selfTestPassed(detected, 'template $10 reads group 10 only'));
  detected.fatal.push('worker did not start');
  assert.ok(!selfTestPassed(detected, 'useBuffers ignored'));
});

test('a surface check distinguishes a thrown error from its returned text', () => {
  class SwallowsError extends RegExp {
    [Symbol.replace](text, by) {
      return typeof by === 'function' ? 'RangeError: stop' : super[Symbol.replace](text, by);
    }
  }
  const spec = { type: 'surface', name: 'replacer throws' };
  const difference = compare(runCase(RegExp, spec), runCase(SwallowsError, spec));
  assert.equal(difference?.key, 'surface: replacer throws: value');
});

test('replacer arguments are bounded but extra calls still differ', () => {
  const run = (count) =>
    runCase(
      class extends RegExp {
        replace(text, callback) {
          for (let i = 0; i < count; ++i) callback(text);
          return text;
        }
      },
      {
        type: 'regex',
        pattern: { k: 'string', v: 'a' },
        ops: [
          {
            op: 'replace',
            text: { k: 'string', v: 'a' },
            replacer: { k: 'function', returns: { k: 'echo' }, useBuffers: { k: 'missing' } },
          },
        ],
      },
    );
  const expected = run(201);
  const actual = run(202);
  assert.equal(actual.at(-1).calls.split('\n').length, 200);
  assert.equal(compare(expected, actual)?.key, 'replace: calls');
});
