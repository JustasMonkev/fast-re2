#!/usr/bin/env node
// Speed of fast-re2 against the original re2 through the public API.
//
//   node bench/compare.mjs [module] [options]     module defaults to ../re2.js
//
//   --original <path>   the engine to compare with (default: the installed "re2")
//   --group <text>      only groups whose name contains the text
//   --rounds <n>        processes per engine and group (default 3, the engines take turns)
//   --budget <ms>       timed milliseconds per row and process (default 100)
//   --quick             same as --rounds 1 --budget 40
//   --out <file>        where to write the JSON (default results.json next to this file; a run with
//                       --group or --quick writes nothing unless --out is given)
//
// Each engine runs in its own child process, one process per group and round. A row is warmed up,
// then timed over many rounds with new texts; the result is the median of the rounds. The answers
// of both engines are compared as well: a fast wrong answer is an error, not a result.
// A full run takes about eight minutes. Comparing the original with itself gives 1.00x overall and
// mostly 0.95x to 1.05x per row, so differences of that size mean nothing.

import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import { createRequire } from 'node:module';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';

import { ROWS } from './workloads.mjs';

const SELF = fileURLToPath(import.meta.url);
const HERE = path.dirname(SELF);
const require = createRequire(import.meta.url);

const median = (list) => {
  const sorted = list.toSorted((a, b) => a - b);
  const half = sorted.length >> 1;
  return sorted.length % 2 === 1 ? sorted[half] : (sorted[half - 1] + sorted[half]) / 2;
};
const mean = (list) => list.reduce((a, b) => a + b, 0) / list.length;
const geometricMean = (list) => Math.exp(mean(list.map(Math.log)));

// ---- child -----------------------------------------------------------------------------------

let sink = 0;

function measure(row, RE2, budget) {
  const { input, run } = row.prepare(RE2);
  const answers = [run(input(0)), run(input(1)), run(input(2))];
  let round = 3;
  const sample = () => {
    const value = input(round++);
    const start = process.hrtime.bigint();
    sink += run(value);
    return Number(process.hrtime.bigint() - start);
  };
  // Building the texts is not timed but takes time too, so both phases also end by the clock
  const warm = performance.now() + budget * 3;
  for (let spent = 0; spent < budget * 0.6e6 && performance.now() < warm;) spent += sample();
  const samples = [];
  const deadline = performance.now() + budget * 5;
  for (let spent = 0; spent < budget * 1e6 || samples.length < 7;) {
    const ns = sample();
    spent += ns;
    samples.push(ns);
    if (samples.length >= 7 && performance.now() > deadline) break;
  }
  return {
    ns: median(samples) / row.ops,
    mean: mean(samples) / row.ops, // includes garbage collection pauses
    answers,
  };
}

function child({ module, group, budget }) {
  const RE2 = require(module);
  const out = {};
  for (const row of ROWS) {
    if (row.group !== group) continue;
    try {
      out[row.name] = measure(row, RE2, budget);
    } catch (error) {
      out[row.name] = { error: `${error.name}: ${error.message}` };
    }
  }
  if (sink === 0.5) console.error(sink);
  process.stdout.write(JSON.stringify(out));
}

// ---- package load time -----------------------------------------------------------------------

const LOAD_ROWS = {
  'require()': 'const R = require(process.argv[1]);',
  'require() and first answer': 'const R = require(process.argv[1]); new R("(a+)b").test("xaab");',
};

function loadTimes(modules, repeat) {
  return Object.entries(LOAD_ROWS).map(([name, code]) => {
    const script = `const t = performance.now(); ${code} console.log(performance.now() - t)`;
    const times = modules.map(() => []);
    for (let i = 0; i < repeat; ++i) {
      modules.forEach((module, which) => {
        const text = execFileSync(process.execPath, ['-e', script, module], { encoding: 'utf8' });
        times[which].push(Number(text) * 1e6);
      });
    }
    const [original, fast] = times.map(median);
    const [originalMean, fastMean] = times.map(mean);
    return { group: 'package load', name, original, fast, originalMean, fastMean };
  });
}

// ---- cold process ----------------------------------------------------------------------------

const COLD_COUNTS = [1, 10, 100];

/** The first requests of a new process: every one compiles a pattern and tests the lines with it. */
function cold({ module, lines }) {
  const start = performance.now();
  const RE2 = require(module);
  let spent = performance.now() - start;
  const requests = ROWS.filter((row) => row.name.endsWith(`, ${lines} lines`)).map((row) =>
    row.prepare(RE2),
  );
  const times = [];
  for (let i = 0; i < COLD_COUNTS.at(-1); ++i) {
    const { input, run } = requests[i % requests.length];
    const value = input(i);
    const before = performance.now();
    sink += run(value);
    spent += performance.now() - before;
    if (COLD_COUNTS.includes(i + 1)) times.push(spent * 1e6);
  }
  process.stdout.write(JSON.stringify(times));
}

function coldTimes(modules, repeat) {
  return [50, 500].flatMap((lines) => {
    const runs = modules.map(() => []);
    for (let i = 0; i < repeat; ++i) {
      modules.forEach((module, which) => {
        const args = [SELF, '--cold', JSON.stringify({ module, lines })];
        runs[which].push(JSON.parse(execFileSync(process.execPath, args, { encoding: 'utf8' })));
      });
    }
    return COLD_COUNTS.map((count, at) => {
      const [original, fast] = runs.map((list) => median(list.map((times) => times[at])));
      const [originalMean, fastMean] = runs.map((list) => mean(list.map((times) => times[at])));
      const requests = count === 1 ? 'first browser_find request' : `first ${count} requests`;
      const name = `require() and ${requests}, ${lines} lines each`;
      return { group: 'cold process', name, original, fast, originalMean, fastMean };
    });
  });
}

// ---- size ------------------------------------------------------------------------------------

const packageRoot = (file) => {
  for (let dir = path.dirname(file); ; dir = path.dirname(dir)) {
    if (fs.existsSync(path.join(dir, 'package.json'))) return dir;
  }
};

function installedSize(dir) {
  let bytes = 0;
  for (const entry of fs.readdirSync(dir, { withFileTypes: true, recursive: true })) {
    if (entry.isFile()) bytes += fs.statSync(path.join(entry.parentPath, entry.name)).size;
  }
  return bytes;
}

/** Bytes on disk after an install: what npm would pack when the package is still a work tree. */
function installSize(file) {
  const root = packageRoot(file);
  if (root.split(path.sep).includes('node_modules')) return installedSize(root);
  const args = ['pack', '--dry-run', '--json', '--ignore-scripts'];
  const text = execFileSync('npm', args, { cwd: root, encoding: 'utf8', stdio: 'pipe' });
  const report = JSON.parse(text);
  return Object.values(report)[0].unpackedSize;
}

// ---- parent ----------------------------------------------------------------------------------

function runGroup(module, group, budget) {
  const args = [SELF, '--child', JSON.stringify({ module, group, budget })];
  return JSON.parse(execFileSync(process.execPath, args, { maxBuffer: 1 << 28, encoding: 'utf8' }));
}

const time = (ns) => {
  if (ns < 1e3) return `${ns.toFixed(1)} ns`;
  if (ns < 1e6) return `${(ns / 1e3).toFixed(2)} us`;
  return `${(ns / 1e6).toFixed(2)} ms`;
};
const factor = (x) => `${x >= 100 ? x.toFixed(0) : x.toFixed(2)}x`;
const clip = (text, length) => (text.length > length ? `${text.slice(0, length - 1)}…` : text);

function printTable(rows) {
  let group;
  for (const row of rows) {
    if (row.group !== group) {
      group = row.group;
      console.log(
        `\n${group.padEnd(74)}${'re2'.padStart(11)}${'fast-re2'.padStart(11)}${'speedup'.padStart(10)}`,
      );
    }
    const name = `  ${clip(row.name, 70)}`.padEnd(74);
    if (row.error) console.log(`${name}${row.error}`);
    else {
      const numbers = time(row.original).padStart(11) + time(row.fast).padStart(11);
      console.log(`${name}${numbers}${factor(row.speedup).padStart(10)}`);
    }
  }
}

function printSummary(rows, sizes) {
  const good = rows.filter((row) => !row.error);
  if (good.length) {
    console.log('\nGeometric mean of the speedups');
    const groups = Map.groupBy(good, (row) => row.group);
    for (const [name, list] of groups) {
      const value = geometricMean(list.map((row) => row.speedup));
      const least = Math.min(...list.map((row) => row.speedup));
      console.log(
        `  ${name.padEnd(44)}${factor(value).padStart(10)}   lowest ${factor(least).padStart(8)}   ${list.length} rows`,
      );
    }
    const sorted = good.map((row) => row.speedup).sort((a, b) => a - b);
    const all = geometricMean(sorted);
    // A few rows are hundreds of times as fast and lift the mean, so look at the middle too
    const cut = Math.floor(sorted.length / 10);
    const middle = geometricMean(sorted.slice(cut, sorted.length - cut));
    const byGroup = geometricMean(
      [...groups.values()].map((list) => geometricMean(list.map((row) => row.speedup))),
    );
    console.log(`  ${'all rows'.padEnd(44)}${factor(all).padStart(10)}`);
    console.log(
      `  ${'all rows but the best and worst 10%'.padEnd(44)}${factor(middle).padStart(10)}`,
    );
    console.log(`  ${'median row (not a mean)'.padEnd(44)}${factor(median(sorted)).padStart(10)}`);
    console.log(`  ${'all groups, equal weight'.padEnd(44)}${factor(byGroup).padStart(10)}`);
    const count = (limit) => good.filter((row) => row.speedup >= limit).length;
    const meanCount = good.filter((row) => row.speedupByMean >= 5).length;
    console.log(
      `\n${count(5)} of ${rows.length} rows >= 5x (${meanCount} when means are compared)`,
    );
    console.log(`${count(1)} of ${rows.length} rows >= 1x`);
    const below = (low, high) =>
      good
        .filter((row) => row.speedup >= low && row.speedup < high)
        .sort((a, b) => a.speedup - b.speedup);
    for (const [title, list] of [
      ['Rows below 1x', below(0, 1)],
      ['Rows from 1x to 5x', below(1, 5)],
    ]) {
      console.log(`\n${title}: ${list.length || 'none'}`);
      for (const row of list) {
        console.log(`  ${factor(row.speedup).padStart(7)}  ${row.group}: ${row.name}`);
      }
    }
  }
  const bad = rows.filter((row) => row.error);
  if (bad.length) {
    console.log(`\nERRORS: ${bad.length}`);
    for (const row of bad) console.log(`  ${row.group}: ${row.name}: ${row.error}`);
  }
  if (sizes) {
    const kb = (x) => `${(x / 1024).toFixed(0)} KB`;
    console.log(
      `\nInstall size: re2 ${kb(sizes.original)} without its dependencies, ` +
        `fast-re2 ${kb(sizes.fast)} (${factor(sizes.original / sizes.fast)} smaller)`,
    );
  }
}

function combine(row, originals, fasts) {
  const { group, name } = row;
  const failed = [...originals, ...fasts].find((x) => x.error);
  if (failed) return { group, name, error: failed.error };
  const answers = (x) => JSON.stringify(x.answers);
  if (new Set([...originals, ...fasts].map(answers)).size > 1) {
    const error = `WRONG ANSWER: ${answers(originals[0])} expected, got ${answers(fasts[0])}`;
    return { group, name, error };
  }
  return {
    group,
    name,
    original: median(originals.map((x) => x.ns)),
    fast: median(fasts.map((x) => x.ns)),
    originalMean: median(originals.map((x) => x.mean)),
    fastMean: median(fasts.map((x) => x.mean)),
  };
}

function main() {
  const { values, positionals } = parseArgs({
    allowPositionals: true,
    options: {
      original: { type: 'string' },
      group: { type: 'string', default: '' },
      rounds: { type: 'string' },
      budget: { type: 'string' },
      quick: { type: 'boolean', default: false },
      out: { type: 'string' },
    },
  });
  const original = values.original ? path.resolve(values.original) : require.resolve('re2');
  const fast = require.resolve(path.resolve(positionals[0] ?? path.join(HERE, '../re2.js')));
  const rounds = Number(values.rounds ?? (values.quick ? 1 : 3));
  const budget = Number(values.budget ?? (values.quick ? 40 : 100));
  const loadBefore = os.loadavg()[0];

  const rows = [];
  for (const group of new Set(ROWS.map((row) => row.group))) {
    if (!group.includes(values.group)) continue;
    const results = { original: [], fast: [] };
    for (let i = 0; i < rounds; ++i) {
      // every other round starts with the other engine
      const order = [
        ['original', original],
        ['fast', fast],
      ];
      for (const [name, module] of i % 2 ? order.reverse() : order) {
        process.stderr.write(`\r${`${group}, round ${i + 1}/${rounds}, ${name}`.padEnd(78)}`);
        results[name].push(runGroup(module, group, budget));
      }
    }
    for (const row of ROWS) {
      if (row.group !== group) continue;
      const pick = (list) => list.map((result) => result[row.name]);
      rows.push(combine(row, pick(results.original), pick(results.fast)));
    }
  }
  process.stderr.write(`\r${' '.repeat(78)}\r`);
  let sizes;
  if ('cold process'.includes(values.group)) {
    rows.push(...coldTimes([original, fast], values.quick ? 3 : 11));
  }
  if ('package load'.includes(values.group)) {
    rows.push(...loadTimes([original, fast], values.quick ? 5 : 21));
    sizes = { original: installSize(original), fast: installSize(fast) };
  }
  for (const row of rows) {
    if (row.error) continue;
    row.speedup = row.original / row.fast;
    row.speedupByMean = row.originalMean / row.fastMean;
  }

  printTable(rows);
  printSummary(rows, sizes);
  const environment = {
    date: new Date().toISOString(),
    node: process.version,
    platform: `${os.platform()} ${os.arch()}`,
    cpu: os.cpus()[0].model,
    original: require(path.join(packageRoot(original), 'package.json')).version,
    rounds,
    budget,
    loadAverage: [loadBefore, os.loadavg()[0]].map((x) => Number(x.toFixed(1))),
  };
  console.log(`\n${JSON.stringify(environment)}`);
  if (environment.loadAverage[0] > os.availableParallelism() / 2) {
    console.log('Note: the machine was busy, the numbers are noisy.');
  }
  const full = !values.group && !values.quick;
  const out = values.out ?? (full ? path.join(HERE, 'results.json') : null);
  if (out) fs.writeFileSync(out, JSON.stringify({ environment, sizes, rows }, null, 2) + '\n');
  if (rows.some((row) => row.error)) process.exitCode = 1;
}

if (process.argv[2] === '--child') child(JSON.parse(process.argv[3]));
else if (process.argv[2] === '--cold') cold(JSON.parse(process.argv[3]));
else main();
