import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

import RE2 from '../re2.js';

const root = fileURLToPath(new URL('..', import.meta.url));

test('case-insensitive literal scanner stays linear on repeated anchors in strings and Buffers', () => {
  const pat = 'z'.repeat(8000) + '!';
  const text = 'z'.repeat(80_000);
  const buf = Buffer.from(text);
  const re = new RE2(pat, 'i');

  // Warm up lazy engine/scanner initialization and JIT before timing the scan itself.
  assert.equal(re.test('z'.repeat(100)), false);
  assert.equal(re.test(Buffer.from('z'.repeat(100))), false);

  const start = process.cpuUsage();
  assert.equal(re.test(text), false);
  assert.equal(re.test(buf), false);
  const { user, system } = process.cpuUsage(start);
  assert.ok(user + system < 300_000, `took ${(user + system) / 1000} ms of CPU time`);

  // Correctness after bailout: mixed case, overlapping prefix, non-ASCII, and Buffer match.
  const hitText = 'İ' + 'z'.repeat(20_000) + 'Z'.repeat(4000) + 'z'.repeat(4000) + '!';
  assert.equal(re.test(hitText), true);
  assert.equal(re.test(hitText.slice(0, -1)), false);
  const hitBuf = Buffer.concat([
    Buffer.from([0xc3, 0xa9]),
    Buffer.from('z'.repeat(20_000) + 'Z'.repeat(8000) + '!'),
  ]);
  assert.equal(re.test(hitBuf), true);
  assert.equal(re.test(hitBuf.subarray(0, -1)), false);

  // Overlapping periodic prefix where KMP fallback must backtrack via LPS accurately.
  const periodic = new RE2('ab'.repeat(200) + 'ac', 'i');
  const periodicInput = 'aB'.repeat(4000) + 'AB'.repeat(200) + 'Ac';
  assert.equal(periodic.test(periodicInput), true);
  assert.equal(periodic.test(Buffer.from(periodicInput)), true);
  assert.equal(periodic.search(periodicInput), periodicInput.length - 402);
  assert.equal(periodic.test('aB'.repeat(4000) + 'ax'), false);
});

test('repeated binary and scx Unicode properties avoid textual expansion blowup', () => {
  // Warm up Unicode tables before timing compilation.
  assert.equal(new RE2('\\p{ID_Continue}').test('a'), true);

  const inClass = '[' + '\\p{ID_Continue}'.repeat(500) + ']';
  const start = process.cpuUsage();
  const re = new RE2(inClass);
  const { user, system } = process.cpuUsage(start);
  assert.ok(user + system < 300_000, `took ${(user + system) / 1000} ms of CPU time`);
  assert.ok(
    re.internalSource.length < 32_768,
    `internalSource expanded to ${re.internalSource.length} chars`,
  );
  assert.equal(re.test('a'), true);
  assert.equal(re.test(' '), false);
  // Normal binary/scx properties keep expanded RE2 range internalSource for node-re2 compatibility.
  assert.equal(new RE2('\\p{ASCII}').internalSource, '[\\x{0}-\\x{7F}]');
  assert.equal(new RE2('\\P{ASCII}').internalSource, '[^\\x{0}-\\x{7F}]');
  assert.ok(new RE2('\\p{Emoji}').internalSource.startsWith('[\\x{'));
  assert.ok(new RE2('\\p{scx=Latn}').internalSource.startsWith('[\\x{'));
  // Even sequences just under the program size limit stay bounded in internalSource.
  const manySeq = new RE2('\\p{ID_Continue}'.repeat(300));
  assert.ok(
    manySeq.internalSource.length <= 65_536,
    `internalSource expanded to ${manySeq.internalSource.length} chars`,
  );

  // Repeated outside a class must still enforce the program size limit quickly without blowing up,
  // including short aliases and cached character classes whose compact length is <= 4000.
  const seqStart = process.cpuUsage();
  assert.throws(() => new RE2('\\p{ID_Continue}'.repeat(500)), /pattern too large/);
  assert.throws(() => new RE2('\\p{IDC}'.repeat(400)), /pattern too large/);
  assert.throws(() => new RE2('[\\p{IDC}]'.repeat(400)), /pattern too large/);
  // Re-check with pre-warmed classCache entries whose compact pattern length stays <= 4000.
  assert.equal(new RE2('[\\p{IDC}]').test('a'), true);
  assert.throws(() => new RE2('[\\p{IDC}]'.repeat(400)), /pattern too large/);
  assert.equal(new RE2('[\\p{L}]').test('a'), true);
  assert.throws(() => new RE2('[\\p{L}]'.repeat(500)), /pattern too large/);
  const seqCpu = process.cpuUsage(seqStart);
  assert.ok(
    seqCpu.user + seqCpu.system < 300_000,
    `size check took ${(seqCpu.user + seqCpu.system) / 1000} ms of CPU time`,
  );

  // RE2.Set must also avoid expansion blowup.
  const set = new RE2.Set([inClass, '\\p{scx=Latn}']);
  assert.equal(set.test('a'), true);
  assert.deepEqual(set.match('a'), [0, 1]);
});

test('the time to compile a pattern grows with its length only', () => {
  assert.equal(new RE2('[[:alpha:]]\\p{Lu}').test('aA'), true); // loads what is loaded once
  const n = 60_000;
  const start = process.cpuUsage();
  // A "[:" without a ":]" in the same class or in one of many.
  assert.equal(new RE2(`[${'[:'.repeat(n)}a]`).test(':'), true);
  assert.equal(new RE2('[[:a]?'.repeat(n / 3)).test(''), true);
  assert.equal(new RE2(`[${'[:'.repeat(n)}a]\\p{Alphabetic}`).test(':b'), true);
  assert.throws(() => new RE2('\\p{'.repeat(n)), /invalid character class range/);
  assert.throws(() => new RE2('(?:'.repeat(n) + 'a' + 'b)'.repeat(n)), /nests too deeply/);
  assert.throws(() => new RE2('(?:'.repeat(n) + 'a.' + '|b.)'.repeat(n)), /nests too deeply/);
  const { user, system } = process.cpuUsage(start);
  assert.ok(user + system < 1_500_000, `took ${(user + system) / 1000} ms of CPU time`);
});

test('character classes with POSIX brackets or leading ] keep Unicode property semantics', () => {
  const posixClass = new RE2('[[:alpha:]\\P{ASCII}]');
  assert.equal(posixClass.test('é'), true);
  assert.equal(posixClass.test('1'), false);
  assert.equal(posixClass.internalSource, '[[:alpha:]\\x{80}-\\x{10FFFF}]');
  const leadingClose = new RE2('[]\\P{ASCII}]');
  assert.equal(leadingClose.test('é'), true);
  assert.equal(leadingClose.test(']'), true);
  assert.equal(leadingClose.test('a'), false);
  assert.equal(leadingClose.internalSource, '[]\\x{80}-\\x{10FFFF}]');
  assert.equal(new RE2('[^]\\p{ASCII}]').test('é'), true);
  assert.equal(new RE2('[^]\\p{ASCII}]').test(']'), false);
  assert.equal(new RE2('[[:digit:]\\p{Emoji_Presentation}]').test('🚀'), true);
  assert.equal(new RE2('[[:digit:]\\p{Emoji_Presentation}]').test('5'), true);
  assert.equal(new RE2('[[:digit:]\\p{Emoji_Presentation}]').test('a'), false);
  assert.equal(new RE2('[\\p{^ASCII}]').test('é'), true);
  assert.equal(new RE2('[\\p{^ASCII}]').test('a'), false);
  // RE2.Set shares translateJsPattern + parse.
  assert.equal(new RE2.Set(['[[:alpha:]\\P{ASCII}]', '[]\\P{ASCII}]']).test('é'), true);
});

test('unique replacement strings on JS_PIVOT_EXEC do not trigger unbounded JIT codegen', () => {
  // Directly count Function constructions in an isolated process so the check is deterministic
  // regardless of CPU speed or cold JIT startup.
  const script = `
    let compiled = 0;
    const OrigFunction = globalThis.Function;
    globalThis.Function = new Proxy(OrigFunction, {
      construct(target, args, newTarget) {
        compiled++;
        return Reflect.construct(target, args, newTarget);
      },
      apply(target, thisArg, args) {
        compiled++;
        return Reflect.apply(target, thisArg, args);
      },
    });
    const RE2 = require('./re2.js');
    const re = new RE2('(\\\\w+)=(\\\\w+)', 'g');
    const beforePlain = compiled;
    for (let i = 0; i < 2000; i++) {
      if (re.replace('a=1 b=2', 'val_' + i) !== 'val_' + i + ' val_' + i) throw new Error('plain');
    }
    const afterPlain = compiled;
    for (let i = 0; i < 1000; i++) {
      if (re.replace('a=1 b=2', '$2:' + i + ':$1') !== '1:' + i + ':a 2:' + i + ':b')
        throw new Error('unique template');
    }
    const afterUniqueTemplates = compiled;
    const hugeRep = '$1_' + 'x'.repeat(20_000);
    if (re.replace('a=1', hugeRep) !== 'a_' + 'x'.repeat(20_000)) throw new Error('huge1');
    if (re.replace('a=1', hugeRep) !== 'a_' + 'x'.repeat(20_000)) throw new Error('huge2');
    const afterHuge = compiled;
    for (let i = 0; i < 25; i++) {
      const tpl = '$2[' + i + ']=$1';
      if (re.replace('a=1 b=2', tpl) !== '1[' + i + ']=a 2[' + i + ']=b') throw new Error('rep1');
      if (re.replace('a=1 b=2', tpl) !== '1[' + i + ']=a 2[' + i + ']=b') throw new Error('rep2');
    }
    const afterRepeated = compiled;
    console.log(JSON.stringify({
      beforePlain,
      afterPlain,
      afterUniqueTemplates,
      afterHuge,
      afterRepeated,
    }));
  `;
  const counts = JSON.parse(
    execFileSync(process.execPath, ['-e', script], {
      cwd: root,
      encoding: 'utf8',
      env: { ...process.env, FAST_RE2_CODEGEN: '1' },
    }),
  );
  // Plain replacements compile only the fixed JS_PIVOT_EXEC functions once, never per string.
  assert.ok(counts.afterPlain - counts.beforePlain <= 5, `plain compiled ${counts.afterPlain}`);
  // Unique $-templates and oversized templates compile 0 functions.
  assert.equal(counts.afterUniqueTemplates, counts.afterPlain);
  assert.equal(counts.afterHuge, counts.afterPlain);
  // Distinct repeated short templates are capped at 16 compilations per instance.
  assert.equal(counts.afterRepeated - counts.afterHuge, 16);

  // Repeated short templates, $$, lone surrogates, and functional replacers stay accurate.
  const re = new RE2('(\\w+)=(\\w+)', 'g');
  for (let i = 0; i < 5; i++) assert.equal(re.replace('a=1 b=2', '$2=$1'), '1=a 2=b');
  assert.equal(re.replace('a=1 b=2', '$$'), '$ $');
  assert.equal(re.replace('a=1', '\ud800'), '\ufffd');
  assert.equal(
    re.replace('a=1 b=2', (_m, k, v) => `${v}:${k}`),
    '1:a 2:b',
  );
  // Non-global replacement still replaces only the first match.
  const single = new RE2('(\\w+)=(\\w+)');
  assert.equal(single.replace('a=1 b=2', 'X'), 'X b=2');
  assert.equal(single.replace('a=1 b=2', 'Y'), 'Y b=2');
  assert.equal(single.replace('a=1 b=2', '$2=$1'), '1=a b=2');
  assert.equal(single.replace('a=1 b=2', '$2=$1'), '1=a b=2');
});
