#!/usr/bin/env node
// Differential fuzzer: the same random calls go to the original re2 and to another module with the
// same API, and everything a caller can see is compared.
//
//   node differential.mjs [module] [options]      module defaults to ../../re2.js
//
//   --original <path>   the judge (default: the installed "re2")
//   --cases <n>         number of random cases (default 20000)
//   --seed <n>          default 1; the same seed always gives the same cases
//   --case=<i>          run only case i and print both sides in full; needs the same --seed and
//                       --surrogates as the run that found it (fixed checks: negative numbers)
//   --jobs <n>          child processes (default: CPU cores - 2, at most 8)
//   --surrogates        also use strings with lone surrogates (a documented difference)
//   --skip-mid-pair     ignore calls made while lastIndex is inside a surrogate pair
//   --strict            count the cosmetic surface checks as failures too
//   --no-surface        skip the fixed checks of surface.mjs
//   --no-shrink         report cases as generated
//   --examples <n>      examples printed per class (default 2)
//   --json <file>       write all classes and examples to a file
//   --self-test         prove that the fuzzer works: original against itself must be clean, and
//                       every bug of broken-re2.cjs must be found
//
// Exit code: 0 no differences, 1 differences, 2 the fuzzer itself failed.

import { fork } from 'node:child_process';
import fs from 'node:fs';
import { createRequire } from 'node:module';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';

import { makeCase } from './generate.mjs';
import { compare, runCase } from './run-case.mjs';
import { SURFACE } from './surface.mjs';

const SELF = fileURLToPath(import.meta.url);
const HERE = path.dirname(SELF);
const require = createRequire(import.meta.url);

const SLOW_MS = 250; // a case this slow is timed again, see isSlow
const SLOW_FACTOR = 20;

// ---- worker ----------------------------------------------------------------------------------

/** Smaller variants of a case, most promising first. */
function* smaller(spec) {
  const without = (list, at) => list.filter((_, i) => i !== at);
  if (spec.ops) {
    for (let i = 0; i < spec.ops.length; ++i) yield { ...spec, ops: without(spec.ops, i) };
    for (let i = 0; i < spec.ops.length; ++i) {
      const op = spec.ops[i];
      if (op.times > 1) {
        for (const times of [1, op.times >> 1, op.times - 1]) {
          yield { ...spec, ops: spec.ops.with(i, { ...op, times }) };
        }
      }
      if (op.limit && op.limit.k !== 'missing') {
        yield { ...spec, ops: spec.ops.with(i, { ...op, limit: { k: 'missing' } }) };
      }
      if (op.replacer && op.replacer.k !== 'string') {
        yield { ...spec, ops: spec.ops.with(i, { ...op, replacer: { k: 'string', v: 'x' } }) };
      }
    }
  }
  for (const key of ['patterns', 'texts']) {
    const list = spec[key];
    if (!list) continue;
    for (let size = list.length >> 1; size > 0; size >>= 1) {
      for (let i = 0; i < list.length; i += size) {
        yield { ...spec, [key]: list.toSpliced(i, size) };
      }
    }
  }
  if (spec.withNew === false) yield { ...spec, withNew: true };
  if (spec.options && spec.options.k !== 'missing') yield { ...spec, options: { k: 'missing' } };
  if (spec.flags && spec.flags.k !== 'missing') yield { ...spec, flags: { k: 'missing' } };
  yield* smallerValues(spec);
}

/** Shortens every text, pattern, template and flag string in place, one at a time. */
function* smallerValues(spec) {
  // structuredClone keeps shared value specs shared, which keeps "the same string again" intact
  const find = (root) => {
    const found = new Set();
    const walk = (node) => {
      if (!node || typeof node !== 'object') return;
      if (typeof node.k === 'string' && (typeof node.v === 'string' || 'f' in node))
        found.add(node);
      for (const child of Object.values(node)) walk(child);
    };
    walk(root);
    return [...found];
  };
  const count = find(spec).length;
  for (let n = 0; n < count; ++n) {
    const node = find(spec)[n];
    const edit = (change) => {
      const copy = structuredClone(spec);
      Object.assign(find(copy)[n], change);
      return copy;
    };
    const text = node.k === 'string' || node.k === 'String' || node.k === 'toString';
    const isBinary = !text && node.k !== 'RegExp' && node.k !== 'RE2';
    if (isBinary) yield edit({ k: 'string', v: Buffer.from(node.v, 'hex').toString() });
    if (node.k === 'RegExp' || node.k === 'RE2') {
      yield edit({ k: 'string' });
      for (let i = 0; i < node.f.length; ++i) {
        yield edit({ f: node.f.slice(0, i) + node.f.slice(i + 1) });
      }
    }
    // whole characters, so that shrinking never creates a lone surrogate; bytes for binary
    const units = isBinary ? (node.v.match(/../g) ?? []) : [...node.v];
    for (let size = units.length; size > 0; size >>= 1) {
      for (let i = 0; i < units.length; i += size) {
        yield edit({ v: units.toSpliced(i, size).join('') });
      }
    }
  }
}

function shrink(spec, difference, check) {
  const deadline = performance.now() + 4000;
  let best = { spec, difference };
  for (let progress = true; progress;) {
    progress = false;
    for (const candidate of smaller(best.spec)) {
      if (performance.now() > deadline) return best;
      const found = check(candidate);
      if (found && found.key === difference.key) {
        best = { spec: candidate, difference: found };
        progress = true;
        break;
      }
    }
  }
  return best;
}

function timed(f) {
  const start = performance.now();
  f();
  return performance.now() - start;
}

function worker(task) {
  const Original = require(task.original);
  const Candidate = require(task.module);
  const progress = fs.openSync(task.progress, 'w');
  // The parent reads this file to see which engine was busy when a worker died or hung
  const mark = (index, phase, originalMs = 0) =>
    fs.writeSync(progress, `${index} ${phase} ${Math.ceil(originalMs)}`.padEnd(60), 0);
  const report = (line) => fs.appendFileSync(task.report, JSON.stringify(line) + '\n');

  const check = (spec) => compare(runCase(Original, spec), runCase(Candidate, spec));
  const isSlow = (spec, candidateMs, originalMs) =>
    candidateMs > SLOW_MS &&
    candidateMs > SLOW_FACTOR * originalMs &&
    // timed again twice, so that a pause of the machine is not reported
    Math.min(
      timed(() => runCase(Candidate, spec)),
      timed(() => runCase(Candidate, spec)),
    ) > Math.max(SLOW_MS, SLOW_FACTOR * originalMs);

  const shrunk = new Map();
  let compared = 0;
  let matched = 0;
  for (let index = task.from; index < task.to; index += task.step) {
    const spec = caseAt(task, index);
    let expected;
    let actual;
    mark(index, 'original');
    const originalMs = timed(() => (expected = runCase(Original, spec)));
    mark(index, 'candidate', originalMs);
    const candidateMs = timed(() => (actual = runCase(Candidate, spec)));
    compared += expected.length;
    if (expected.some((x) => x.value && /index: |^true|^\["|^\[\d/.test(x.value))) ++matched;
    let found = compare(expected, actual);
    if (found?.midPair && task.skipMidPair) found = null;
    if (!found && isSlow(spec, candidateMs, originalMs)) {
      const ms = (x) => ({ op: 'time', value: `${x.toFixed(1)} ms` });
      const key = `more than ${SLOW_FACTOR}x slower than the original`;
      found = { class: key, key, slow: true, expected: ms(originalMs), actual: ms(candidateMs) };
    }
    if (!found) continue;
    const times = shrunk.get(found.class) ?? 0;
    shrunk.set(found.class, times + 1);
    const line = { index, class: found.class, cosmetic: found.cosmetic };
    if (times < task.examples) {
      Object.assign(line, { spec, expected: found.expected, actual: found.actual });
      report(line); // first as generated, in case the engine dies while the case is shrunk
      if (task.shrink && !found.slow && spec.type !== 'surface') {
        mark(index, 'shrinking');
        const best = shrink(spec, found, check);
        const { expected, actual } = best.difference;
        report({ index, class: found.class, shrunk: true, spec: best.spec, expected, actual });
      }
    } else {
      report(line);
    }
  }
  mark(task.to, 'done');
  report({ done: true, compared, matched });
}

// ---- parent ----------------------------------------------------------------------------------

/** Case 0 and up are random, the fixed checks have negative numbers. */
function caseAt({ seed, surrogates }, index) {
  if (index < 0) return { type: 'surface', name: SURFACE[index + SURFACE.length][0] };
  return makeCase(seed, index, { surrogates });
}

function runWorker(task, hangMs, env, onDeath) {
  return new Promise((resolve) => {
    const start = (from) => {
      const child = fork(SELF, ['--worker', JSON.stringify({ ...task, from })], {
        env: { ...process.env, ...env },
        stdio: ['ignore', 'ignore', 'pipe', 'ipc'],
      });
      let stderr = '';
      child.stderr.on('data', (data) => (stderr = (stderr + data).slice(-2000)));
      let last = '';
      let since = Date.now();
      let hung = false;
      const read = () => {
        try {
          return fs.readFileSync(task.progress, 'utf8').trim();
        } catch {
          return '';
        }
      };
      const timer = setInterval(() => {
        const now = read();
        if (now !== last) {
          last = now;
          since = Date.now();
        } else if (
          Date.now() - since >
          Math.max(hangMs, SLOW_FACTOR * Number(now.split(' ')[2] ?? 0))
        ) {
          // a case that is slow for the original as well gets more time
          hung = true;
          child.kill('SIGKILL');
        }
      }, 500);
      child.on('exit', (code, signal) => {
        clearInterval(timer);
        const [index, phase] = read().split(' ');
        if (code === 0 && phase === 'done') return resolve();
        if (!index) {
          onDeath({ fatal: `worker did not start (${code ?? signal}): ${stderr}` });
          return resolve();
        }
        onDeath({ index: Number(index), phase, how: hung ? 'hangs' : 'crashes', stderr });
        fs.writeFileSync(task.progress, '');
        start(Number(index) + task.step);
      });
    };
    start(task.from);
  });
}

async function runAll(options, env = {}) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'fast-re2-fuzz-'));
  const base = {
    original: options.original,
    module: options.module,
    seed: options.seed,
    surrogates: options.surrogates,
    skipMidPair: options.skipMidPair,
    shrink: options.shrink,
    examples: options.examples,
    step: options.jobs,
    to: options.cases,
  };
  const classes = new Map();
  const add = (name, cosmetic) => {
    if (!classes.has(name))
      classes.set(name, { count: 0, cosmetic: Boolean(cosmetic), examples: [] });
    return classes.get(name);
  };
  const summary = { classes, originalFailures: [], fatal: [], compared: 0, matched: 0 };
  const onDeath = (death) => {
    if (death.fatal) {
      // every worker fails in the same way, one message is enough
      if (!summary.fatal.length) summary.fatal.push(death.fatal);
      return;
    }
    // dying while shrinking loses nothing: the case was reported before
    if (death.phase === 'shrinking') return;
    if (death.phase === 'original') return summary.originalFailures.push(death);
    const entry = add(
      `the process ${death.how === 'hangs' ? 'gives no answer in time (hangs or is very slow)' : death.how}`,
    );
    ++entry.count;
    const spec = caseAt(base, death.index);
    const actual = {
      op: 'process',
      how: death.how,
      value: death.stderr.split('\n').slice(0, 3).join(' '),
    };
    entry.examples.push({ index: death.index, spec, actual });
  };
  const first = options.surface ? -SURFACE.length : 0;
  const jobs = [];
  for (let job = 0; job < options.jobs; ++job) {
    const progress = path.join(dir, `progress-${job}`);
    const report = path.join(dir, `report-${job}`);
    fs.writeFileSync(progress, '');
    fs.writeFileSync(report, '');
    jobs.push(
      runWorker({ ...base, from: first + job, progress, report }, options.hangMs, env, onDeath),
    );
  }
  await Promise.all(jobs);
  for (let job = 0; job < options.jobs; ++job) {
    for (const text of fs.readFileSync(path.join(dir, `report-${job}`), 'utf8').split('\n')) {
      if (!text) continue;
      const line = JSON.parse(text);
      if (line.done) {
        summary.compared += line.compared;
        summary.matched += line.matched;
        continue;
      }
      const entry = add(line.class, line.cosmetic);
      if (line.shrunk) {
        Object.assign(
          entry.examples.find((x) => x.index === line.index),
          line,
        );
      } else {
        ++entry.count;
        if (line.spec) entry.examples.push(line);
      }
    }
  }
  fs.rmSync(dir, { recursive: true });
  const size = (example) => JSON.stringify(example.spec).length;
  for (const entry of classes.values()) entry.examples.sort((a, b) => size(a) - size(b));
  return summary;
}

// ---- output ----------------------------------------------------------------------------------

const clip = (text, length) =>
  text.length > length ? `${text.slice(0, length)}… (${text.length} characters)` : text;

const observation = (x) =>
  !x
    ? 'nothing'
    : [
        x.threw ? `threw ${x.threw}` : x.value,
        x.lastIndex === undefined ? '' : `lastIndex=${x.lastIndex}`,
        x.calls ? `calls: ${x.calls.replaceAll('\n', ' then ')}` : '',
      ]
        .filter(Boolean)
        .join('  ');

function printSummary(summary, options) {
  const all = [...summary.classes].sort((a, b) => b[1].count - a[1].count);
  for (const cosmetic of [true, false]) {
    const list = all.filter(([, entry]) => entry.cosmetic === cosmetic);
    if (!list.length) continue;
    console.log(cosmetic ? '\nCosmetic differences (see surface.mjs):' : '\nDifferences:');
    for (const [name, entry] of list) {
      console.log(`\n  ${String(entry.count).padStart(6)} x  ${name}`);
      for (const example of entry.examples.slice(0, options.examples)) {
        console.log(
          `            case ${example.index}: ${clip(JSON.stringify(example.spec), 900)}`,
        );
        if (example.expected) {
          console.log(`            original: ${clip(observation(example.expected), 500)}`);
        }
        console.log(`            got:      ${clip(observation(example.actual), 500)}`);
      }
    }
  }
  for (const death of summary.originalFailures) {
    console.log(`\n  note: the original itself ${death.how} on case ${death.index} (skipped)`);
  }
  for (const text of summary.fatal) console.log(`\n  FATAL: ${text}`);
}

const failures = (summary, strict) =>
  [...summary.classes.values()]
    .filter((entry) => strict || !entry.cosmetic)
    .reduce((sum, entry) => sum + entry.count, 0);

// Match observations, not the wording or input tags of a reported class.
function changed(method, ...fields) {
  const methods = [method, `String.${method}`];
  if (method === 'replace') methods.push('String.replaceAll');
  return ({ expected, actual }) =>
    methods.includes(expected?.op) &&
    expected.op === actual?.op &&
    !expected.threw &&
    !actual.threw &&
    fields.some((field) => expected[field] !== actual[field]);
}

const evidence = {
  'index counts code points': changed('exec', 'value'),
  'lastIndex survives a failed exec': changed('exec', 'lastIndex'),
  'unmatched group is an empty string': changed('exec', 'value'),
  'groups has a prototype': changed('exec', 'value'),
  'indices missing with y': changed('exec', 'value'),
  'result is a Uint8Array': changed('match', 'value'),
  'template $10 reads group 10 only': changed('replace', 'value'),
  'useBuffers ignored': changed('replace', 'calls', 'value'),
  'split limit off by one': changed('split', 'value'),
  'wrong only after 64 calls': changed('test', 'value'),
  'search ignores sticky': changed('search', 'value'),
  'error text differs': ({ expected, actual }) =>
    expected?.op === 'construct' &&
    actual?.op === 'construct' &&
    expected.threw &&
    actual.threw &&
    expected.threw !== actual.threw,
  'one bad pattern accepted': ({ expected, actual }) =>
    expected?.op === 'construct' && expected.threw && actual?.op === 'construct' && !actual.threw,
  'hangs on one pattern': ({ actual }) => actual?.op === 'process' && actual.how === 'hangs',
  'crashes on one pattern': ({ actual }) => actual?.op === 'process' && actual.how === 'crashes',
  'Set.match misses the last pattern': changed('Set.match', 'value'),
  'getUtf16Length counts bytes': changed('getUtf16Length', 'value'),
};

export function selfTestPassed(summary, bug = 'none') {
  if (summary.fatal.length) return false;
  if (bug === 'none') return failures(summary, true) === 0;
  for (const entry of summary.classes.values()) {
    if (entry.examples.some(evidence[bug])) return true;
  }
  return false;
}

async function selfTest(options) {
  const { BUGS } = require('./broken-re2.cjs');
  const broken = path.join(HERE, 'broken-re2.cjs');
  const clean = await runAll({ ...options, module: options.original });
  const count = failures(clean, true);
  let ok = selfTestPassed(clean);
  console.log(`${ok ? 'ok  ' : 'FAIL'} original against itself: ${count} differences`);
  if (!ok) printSummary(clean, options);
  for (const bug of Object.keys(BUGS)) {
    // one example per class is enough here; the fixed checks would find the wrapper itself
    const settings = { ...options, module: broken, surface: false, examples: 1, hangMs: 2000 };
    const summary = await runAll(settings, { BROKEN_RE2: bug });
    const found = failures(summary, true);
    const passed = selfTestPassed(summary, bug);
    ok &&= passed;
    const [first] = [...summary.classes].sort((a, b) => b[1].count - a[1].count);
    const verdict = passed ? 'ok  ' : 'FAIL';
    console.log(
      `${verdict} bug "${bug}": ${found} differences${first ? `, mostly "${first[0]}"` : ''}`,
    );
    for (const text of summary.fatal) console.log(`     FATAL: ${text}`);
  }
  console.log(ok ? '\nself-test passed' : '\nself-test FAILED');
  return ok ? 0 : 2;
}

async function main() {
  const { values, positionals } = parseArgs({
    allowPositionals: true,
    options: {
      original: { type: 'string' },
      cases: { type: 'string', default: '20000' },
      seed: { type: 'string', default: '1' },
      case: { type: 'string' },
      jobs: { type: 'string' },
      surrogates: { type: 'boolean', default: false },
      'skip-mid-pair': { type: 'boolean', default: false },
      strict: { type: 'boolean', default: false },
      'no-surface': { type: 'boolean', default: false },
      'no-shrink': { type: 'boolean', default: false },
      examples: { type: 'string', default: '2' },
      json: { type: 'string' },
      'self-test': { type: 'boolean', default: false },
    },
  });
  const modulePath = positionals[0]
    ? path.resolve(positionals[0])
    : path.resolve(HERE, '../../re2.js');
  const options = {
    module: modulePath,
    original: values.original ? path.resolve(values.original) : require.resolve('re2'),
    cases: Number(values.cases),
    seed: Number(values.seed),
    jobs: Number(values.jobs ?? Math.max(1, Math.min(8, os.availableParallelism() - 2))),
    surrogates: values.surrogates,
    skipMidPair: values['skip-mid-pair'],
    surface: !values['no-surface'],
    shrink: !values['no-shrink'],
    examples: Number(values.examples),
    hangMs: 20000, // no progress for this long means an endless loop
  };
  if (values['self-test']) return selfTest(options);

  if (values.case !== undefined) {
    const spec = caseAt(options, Number(values.case));
    console.log(JSON.stringify(spec, null, 2));
    const expected = runCase(require(options.original), spec);
    const actual = runCase(require(options.module), spec);
    for (let i = 0; i < Math.max(expected.length, actual.length); ++i) {
      const [a, b] = [observation(expected[i]), observation(actual[i])];
      console.log(`${a === b ? ' ' : '!'} ${(expected[i] ?? actual[i]).op}`);
      console.log(`    original: ${a}`);
      if (a !== b) console.log(`    got:      ${b}`);
    }
    return compare(expected, actual) ? 1 : 0;
  }

  const start = performance.now();
  const summary = await runAll(options);
  printSummary(summary, options);
  if (summary.fatal.length) {
    console.log('\nThe run is incomplete and proves nothing.');
    return 2;
  }
  const count = failures(summary, values.strict);
  const seconds = ((performance.now() - start) / 1000).toFixed(1);
  console.log(
    `\nseed ${options.seed}: ${options.cases} random cases` +
      `${options.surface ? ` + ${SURFACE.length} fixed checks` : ''}, ` +
      `${summary.compared} observations compared, ${summary.matched} cases with a match, ` +
      `${seconds} s\n` +
      `${count} cases differ in ${summary.classes.size} classes` +
      `${summary.originalFailures.length ? `, ${summary.originalFailures.length} crashes of the original` : ''}`,
  );
  if (values.json) {
    const classes = Object.fromEntries(summary.classes);
    fs.writeFileSync(values.json, JSON.stringify({ ...summary, classes }, null, 2));
  }
  return count ? 1 : 0;
}

if (import.meta.main) {
  if (process.argv[2] === '--worker') worker(JSON.parse(process.argv[3]));
  else process.exitCode = await main();
}
