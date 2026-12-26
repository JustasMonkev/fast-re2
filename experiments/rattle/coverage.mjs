// Untimed path coverage. Never use this instrumented copy for timing.
import { readFileSync, writeFileSync, cpSync, mkdtempSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
import { createRequire } from 'node:module';
import assert from 'node:assert/strict';
const [build, workloads, output] = process.argv.slice(2).map((p) => resolve(p));
const { ROWS } = await import(pathToFileURL(workloads));
const scratch = mkdtempSync(join(tmpdir(), 'fast-re2-counters-'));
cpSync(build, scratch, { recursive: true });
const counters = [];
function mark(file, markers) {
  const path = join(scratch, file);
  let src = readFileSync(path, 'utf8');
  for (const [key, anchor] of Object.entries(markers)) {
    assert.equal(src.split(anchor).length, 2, anchor);
    counters.push(key);
    src = src.replace(anchor, 'globalThis.__tick("' + key + '");' + anchor);
  }
  writeFileSync(path, src);
}
mark('re2.js', {
  literal: 'while((i<n)){let k=(KIND[pattern.charCodeAt(i)]|0);if(((k!==1)',
  simple: 'while((i<n)){let k=(KIND[pattern.charCodeAt(i)]|0);if((((k===0)',
  required_end: 'if((((next===42)',
});
mark('lib/engine.js', {
  join: 'if(((i>pos)||((pos-i)>budget)))',
  set_span: 'while((i<length)){let k=(kinds[source.charCodeAt(i)]|0);',
});
mark('lib/fast.js', {
  window: 'while(((a>(q-${min-1}))',
  enough: 'const isWindowEnough = ((isTest&&!(isWide))&&!(wordRight));',
});
let seen = {};
globalThis.__tick = (k) => (seen[k] = (seen[k] || 0) + 1);
const R = createRequire(import.meta.url)(join(scratch, 're2.js'));
const rows = ROWS.map(({ group, name, prepare }) => {
  seen = {};
  const { input, run } = prepare(R),
    setup = seen;
  seen = {};
  for (let i = 0; i < 4; i++) run(input(i));
  const warm = seen;
  seen = {};
  for (let i = 4; i < 20; i++) run(input(i));
  return { group, name, setup, warm, hot: seen };
});
for (const k of [...counters, 'any']) {
  const n = (phase) =>
    rows.filter((r) => (k === 'any' ? Object.keys(r[phase]).length : r[phase][k])).length;
  console.log(k, 'setup', n('setup'), 'warm', n('warm'), 'hot', n('hot'));
}
// Positive controls outside the measured workloads: each insertion must
// actually execute, including the code inside the generated run scanner.
seen = {};
assert.equal(new R('a.*[0-9]|a', 'g').match('a'.repeat(5000)).length, 5000);
assert.deepEqual(new R.Set(['ab/c?', 'abcd']).match('ab/'), [0]);
assert.equal(new R('abcd?').test('abc'), true);
assert.equal(new R('xyz').test('xyz'), true);
const run = new R('[a-z]{5,}');
const text = 'abc1'.repeat(1000) + 'abcde';
for (let i = 0; i < 10; i++) assert.equal(run.test(text), true);
for (const key of counters) assert(seen[key] > 0, 'Unused specialization: ' + key);
console.log('Outside suite: suffix reuse path ran', seen.join, 'times');
writeFileSync(output, JSON.stringify(rows, null, 2));
