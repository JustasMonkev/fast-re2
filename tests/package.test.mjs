// The package as its users see it: how it loads, what it contains, that nothing native is needed.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import { createRequire } from 'node:module';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

import RE2 from '../re2.js';
import { RE2 as named } from '../re2.js';

const require = createRequire(import.meta.url);
const root = fileURLToPath(new URL('..', import.meta.url));
const manifest = require('../package.json');

test('import, named import and require give the same class', () => {
  assert.equal(named, RE2);
  assert.equal(require('../re2.js'), RE2);
  assert.equal(require('../re2.js').RE2, RE2);
});

test('the package can be loaded by its own name, package.json included', () => {
  assert.equal(require('fast-re2'), RE2);
  assert.equal(require('fast-re2/package.json').name, 'fast-re2');
});

test('nothing to install, build or download', () => {
  assert.equal(manifest.dependencies, undefined);
  assert.equal(manifest.optionalDependencies, undefined);
  for (const script of ['preinstall', 'install', 'postinstall', 'prepare', 'prepublish']) {
    assert.equal(manifest.scripts[script], undefined, script);
  }
});

test('the library needs only its own files and node', () => {
  const files = fs
    .readdirSync(path.join(root, 'lib'))
    .filter((name) => name !== 'make-tables.js')
    .map((name) => path.join(root, 'lib', name));
  for (const file of [path.join(root, 're2.js'), ...files]) {
    const text = fs.readFileSync(file, 'utf8');
    for (const [, name] of text.matchAll(/require\(([^)]*)\)/g)) {
      assert.match(name, /^'(\.{1,2}\/[\w/.-]+|node:\w+)'$/, `${file}: require(${name})`);
    }
    assert.doesNotMatch(text, /WebAssembly|process\.dlopen|\.node'/, file);
  }
});

const run = (code, { args = [], env = {} } = {}) =>
  execFileSync(process.execPath, [...args, '-e', code], {
    cwd: root,
    encoding: 'utf8',
    env: { ...process.env, ...env },
  }).trim();

// Long and repeated enough for every stage of the engine to take over.
const WORK = `
  const RE2 = require('./re2.js');
  const text = 'lorem ipsum 2024-05-17 dolor, '.repeat(400);
  const re = new RE2('(\\\\d+)-(?<month>\\\\d+)', 'g');
  let found = 0;
  for (let i = 0; i < 20; ++i) found += text.match(re).length;
  const last = [...text.matchAll(re)].at(-1);
  // One string, because numbers and booleans are coloured in a terminal.
  console.log([found, last.index, last.groups.month, text.replace(re, '$2/$1').length,
    new RE2('dolor$').test(text), new RE2('DOLOR, $', 'i').test(text)].join(' '));`;
const WORK_RESULT = '8000 11982 05 12000 false true';

test('works with generated code, without it, and where node forbids it', () => {
  assert.equal(run(WORK), WORK_RESULT);
  assert.equal(run(WORK, { env: { FAST_RE2_CODEGEN: '0' } }), WORK_RESULT);
  assert.equal(run(WORK, { args: ['--disallow-code-generation-from-strings'] }), WORK_RESULT);
});

test('FAST_RE2_CODEGEN=0 never evaluates a string', () => {
  const check = `
    let attempts = 0;
    globalThis.Function = new Proxy(Function, {
      construct() { attempts++; throw new Error('generated code'); }
    });
    ${WORK}
    // The engine catches the trap's error and falls back, so check the count after the work.
    const assert = require('node:assert/strict');
    if (process.env.FAST_RE2_CODEGEN === '1') assert.ok(attempts > 0);
    else assert.equal(attempts, 0);`;
  assert.equal(run(check, { env: { FAST_RE2_CODEGEN: '1' } }), WORK_RESULT);
  assert.equal(run(check, { env: { FAST_RE2_CODEGEN: '0' } }), WORK_RESULT);
});

test('the first answers of a process need no more than the parser', () => {
  const [first, isLoadedAtFirst, later, isLoadedLater] = JSON.parse(
    run(`
      const RE2 = require('./re2.js');
      const texts = ['12-ab', 'x 12-ab', '', '\\ud83d-é9'];
      const patterns = [['^(\\\\d+)-\\\\w+$'], ['é\\\\d|^$', 'i'], ['\\\\p{So}|[^\\\\s\\\\S]'], ['\\\\Bb$']];
      const list = patterns.map(([source, flags]) => new RE2(source, flags));
      const answers = () => list.map((re) => texts.map((text) => Number(re.test(text))).join(''));
      const isLoaded = () => Object.keys(require.cache).some((file) => file.endsWith('fast.js'));
      const first = [answers(), isLoaded()];
      for (let i = 0; i < 20; i++) answers();
      console.log(JSON.stringify([...first, answers(), isLoaded()]));`),
  );
  assert.deepEqual(first, ['1000', '0011', '0001', '1100']);
  assert.equal(isLoadedAtFirst, false);
  assert.deepEqual(later, first);
  assert.equal(isLoadedLater, true);
});

test('a file whose first load was stopped half-way is loaded again', () => {
  // What a timeout of node:vm leaves behind: a module in the cache without its exports.
  const setup = `
    const RE2 = require('./re2.js');
    const { Module } = require('node:module');
    const leaveHalfLoaded = (file) => {
      const id = require.resolve(file);
      require.cache[id] = new Module(id);
    };`;
  const parser = `leaveHalfLoaded('./lib/parse.js');
    console.log('a+b'.replace(new RE2('a', 'g'), 'x'), new RE2('a+b', 'g').exec('xaab')[0]);`;
  assert.equal(run(setup + parser), 'x+b aab');
  // The constructor needs the parser only, exec() needs fast.js, which takes its functions from it.
  const fast = `leaveHalfLoaded('./lib/parse.js');
    console.log(RE2.prototype.exec.call(new RE2('a+b', 'g'), 'xaab')[0]);`;
  assert.equal(run(setup + fast), 'aab');
  const tables = `leaveHalfLoaded('./lib/tables.js');
    console.log(new RE2('é+x', 'i').test('aÉx') ? 'yes' : 'no');`;
  assert.equal(run(setup + tables), 'yes');
  const memo = `leaveHalfLoaded('./lib/memo.js');
    const text = 'x'.repeat(300) + 'ab';
    console.log([new RE2('ab').test(text), RE2.prototype.exec.call(new RE2('a+b', 'g'), text)[0]].join(' '));`;
  assert.equal(run(setup + memo), 'true ab');
  const set = `leaveHalfLoaded('./lib/parse.js');
    console.log(new RE2.Set(['a+b']).match('aab').join());`;
  assert.equal(run(setup + set), '0');
  const chain = `
    const root = require('node:path').dirname(require.resolve('./re2.js'));
    const ids = [root + '-sibling/in-progress.js', root + '/tests/in-progress.js'];
    const pending = ids.map(id => require.cache[id] = new Module(id));
    for (const name of ['parse', 'memo', 'fast', 'engine']) leaveHalfLoaded('./lib/' + name + '.js');
    console.log([RE2.Set(['a+b']).test('aab'), ids.every((id, i) => require.cache[id] === pending[i])].join(' '));`;
  assert.equal(run(setup + chain), 'true true');
});

test('a bundle, which has no files to look up, can load every part', () => {
  const bundle = `
    const fs = require('node:fs');
    const path = require('node:path');
    const modules = {};
    const load = (request) => {
      if (request.startsWith('node:')) return require(request);
      const name = path.basename(request);
      if (!modules[name]) {
        const module = (modules[name] = { exports: {} });
        const code = fs.readFileSync(name === 're2.js' ? name : 'lib/' + name, 'utf8');
        new Function('module', 'exports', 'require', code)(module, module.exports, load);
      }
      return modules[name].exports;
    };
    const RE2 = load('./re2.js');
    console.log(JSON.stringify([
      new RE2('(?:a|b)*c+$').exec('xabcc')[0],
      new RE2('\\\\p{Lu}(\\\\C)', 'g').exec(Buffer.from('aBc')).index,
      new RE2.Set(['a+b', 'c{2}']).match('aabcc'),
      Object.keys(modules).sort(),
    ]));`;
  assert.deepEqual(JSON.parse(run(bundle)), [
    'abcc',
    1,
    [0, 1],
    ['engine.js', 'fast.js', 'memo.js', 'parse.js', 're2.js', 'tables.js'],
  ]);
});
