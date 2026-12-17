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
  assert.equal(RE2.RE2, RE2);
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
  const trap = `globalThis.Function = new Proxy(Function, {
    construct() { throw new Error('generated code'); } });`;
  assert.equal(run(trap + WORK, { env: { FAST_RE2_CODEGEN: '0' } }), WORK_RESULT);
});
