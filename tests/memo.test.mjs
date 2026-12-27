// test() remembers its last answer for a long text; lib/memo.js keeps those texts.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createRequire } from 'node:module';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

import RE2 from '../re2.js';

const require = createRequire(import.meta.url);
// A copy of its own, without the texts of the other tests: the package loads its copy later.
const { rememberText } = require('../lib/memo.js');
delete require.cache[require.resolve('../lib/memo.js')];
const LIMIT = 8;

const longText = (words, length = 300) => words.padEnd(length, ' some words of text');

test('many patterns keep only a few of the texts they tested', () => {
  // Each text is a short slice of a text of 1 MB, all of which it keeps in memory.
  const code = `
    const RE2 = require('./re2.js');
    const size = 1 << 20;
    const slice = (tag = '') =>
      Buffer.alloc(size, 'some words of text ' + tag).toString('latin1').slice(5, 405);
    const used = () => {
      for (let i = 0; i < 4; i++) gc();
      const { heapUsed, external } = process.memoryUsage();
      return heapUsed + external;
    };
    const testOwnText = (re, times) => {
      const text = slice();
      for (let i = 0; i < times; i++) re.test(text);
    };
    const patterns = (source) => Array.from({ length: 40 }, (_, i) => new RE2(source + i));
    const kept = [patterns('needle'), patterns('\\\\d{5,}'), patterns('needle')];
    for (const re of kept.flat()) for (let i = 0; i < 30; i++) re.test('short ' + i);
    const before = used();
    for (const re of kept[2]) testOwnText(re, 1);
    const once = Math.round((used() - before) / size);
    for (const re of [...kept[0], ...kept[1]]) testOwnText(re, 3);
    const often = Math.round((used() - before) / size);
    // Warm up a different slice per pattern, then switch to new parents. Neither the copies
    // nor their replacements should hold onto any parents outside the original eight slots.
    const rotate = (res) => {
      const texts = res.map((_, i) => slice(i));
      for (let pass = 0; pass < 200; pass++)
        for (let i = 0; i < res.length; i++) res[i].test(texts[i]);
    };
    rotate(kept[2]);
    const rotating = Math.round((used() - before) / size);
    for (const [i, re] of kept[2].entries()) re.test(slice('new' + i));
    const changed = Math.round((used() - before) / size);
    console.log(JSON.stringify([once, often, rotating, changed, kept.length]));`;
  const [once, often, rotating, changed] = JSON.parse(
    execFileSync(process.execPath, ['--expose-gc', '-e', code], {
      cwd: fileURLToPath(new URL('..', import.meta.url)),
      encoding: 'utf8',
    }),
  );
  // Some room for what else is allocated; it was 40 and 120.
  assert.ok(once <= 3, `${once} texts kept after one test() each`);
  assert.ok(often <= LIMIT + 4, `${often} texts kept`);
  assert.ok(rotating <= LIMIT + 4, `${rotating} parents kept after rotation`);
  assert.ok(changed <= LIMIT + 4, `${changed} parents kept after switching texts`);
});

test('answers are right whatever is tested in between', () => {
  // Two literals, one of them not ASCII, and a scanner: each has a way of its own to remember.
  const sources = ['needle', 'é1', '\\d{5,}'];
  const res = [...sources, ...sources, ...sources, ...sources].map((source) => [
    new RE2(source),
    new RegExp(source),
  ]);
  const texts = [];
  for (const length of [300, 301, 1 << 18, (1 << 18) + 1])
    for (const words of ['no', 'needle', 'é1', '12345', 'needle é1 12345', 'needl e1 1234'])
      texts.push(longText(words, length));
  for (const [re, expected] of res)
    for (const text of texts)
      for (const other of texts)
        for (const tested of [text, text, other, text])
          assert.equal(re.test(tested), expected.test(tested), `${re} ${text.slice(0, 20)}`);
  // One pattern after another, more texts than there is room for.
  for (let i = 0; i < 2000; i++) {
    const [re, expected] = res[i % res.length];
    const text = texts[(i * 5 + (i >> 4)) % texts.length];
    assert.equal(re.test(text), expected.test(text), `${re} ${text.slice(0, 20)}`);
  }
});

test('patterns share a text, and a new one takes the place of only one other', () => {
  const texts = Array.from({ length: LIMIT + 1 }, (_, i) => longText(`text ${i}`));
  const first = rememberText(texts[0], null);
  assert.equal(first.text, null);
  const entries = texts.slice(0, LIMIT).map((text) => rememberText(text, first));
  assert.deepEqual(
    entries.map((entry) => entry.text),
    texts.slice(0, LIMIT),
  );
  for (const [i, entry] of entries.entries())
    assert.equal(rememberText(longText(`text ${i}`), first), entry);

  // The other user of a text keeps it; without one, the next text takes its place.
  const moved = rememberText(texts[LIMIT], entries[0]);
  assert.equal(moved.text, texts[LIMIT]);
  const kept = [...entries, moved].filter((entry) => entry.text !== null);
  assert.equal(kept.length, LIMIT);
  assert.equal(rememberText(longText('another'), moved), moved);
  assert.equal(moved.text, longText('another'));

  // A text that is too long is not kept, nor is the one before it.
  assert.equal(rememberText('x'.repeat((1 << 18) + 1), moved).text, null);
  assert.equal(moved.text, null);
});

test('rotating patterns recover their texts within both copy limits', () => {
  const all = [];
  const rotate = (count, length) => {
    // Equal prefixes, different endings, and lone surrogates that a UTF-8 copy would lose.
    const texts = Array.from({ length: count }, (_, i) =>
      ('\ud800x\u0000' + (all.length + i) + '\udfff').padStart(length, 'a'),
    );
    const entries = Array(count).fill(null);
    for (let pass = 0; pass < 200; pass++) {
      let missed = false;
      for (const [i, text] of texts.entries()) {
        if (entries[i]?.text === text) continue;
        entries[i] = rememberText(text, entries[i]);
        missed = true;
      }
      if (!missed) break;
    }
    assert.deepEqual(
      entries.map((entry) => entry.text),
      texts,
    );
    all.push(...entries);
    return all.filter((entry) => entry.text !== null).length;
  };
  for (let i = 0; i < 4; i++) assert.ok(rotate(50, 400) <= LIMIT + 128);
  // Only eight maximum-length copies fit in 4 MiB, besides the original eight slots.
  for (let i = 0; i < 2; i++) assert.equal(rotate(16, 1 << 18), LIMIT + 8);
});

test('a stream of different texts rarely samples and never promotes a mismatch', () => {
  const entries = Array(50).fill(rememberText('first', null));
  let samples = 0;
  for (let i = 0; i < 10000; i++) {
    const text = String(i).padStart(400, 'x');
    const k = i % entries.length;
    const entry = (entries[k] = rememberText(text, entries[k]));
    if (entry.text === null) samples++;
    else assert.equal(entry.text, text);
  }
  assert.ok(samples > 0 && samples <= 6, `${samples} samples`);
});

test('a rotation too large for the copies backs off without freezing a new rotation', () => {
  const short = longText('other');
  const tooLong = longText('other', (1 << 18) + 1);
  const rotation = (count, noisy = false) => {
    const texts = Array.from({ length: count }, (_, i) => longText(`doc ${count}.${i}!`, 200_000));
    const entries = Array(count).fill(null);
    let other = null,
      pass = 0;
    return () => {
      // Regularly dropping an unrelated pattern's text must not restart sampling.
      if (noisy) other = rememberText(pass++ % 2 ? short : tooLong, other);
      let misses = 0,
        samples = 0;
      for (const [i, text] of texts.entries()) {
        if (entries[i]?.text === text) continue;
        misses++;
        entries[i] = rememberText(text, entries[i]);
        if (entries[i].text === null) samples++;
      }
      return { misses, samples };
    };
  };
  // Eight original texts plus ten copies fit. With the extra pattern resetting the backoff,
  // the next 200 passes used to allocate 50 temporary buffers (20 MB).
  const crowded = rotation(20, true);
  for (let pass = 0; pass < 200; pass++) crowded();
  let samples = 0;
  for (let pass = 0; pass < 200; pass++) samples += crowded().samples;
  assert.ok(samples <= 2, `${samples} samples after warmup`);

  const fits = rotation(16);
  for (let pass = 0; pass < 200; pass++) fits();
  assert.equal(fits().misses, 0);
});

test('cheap searches need no copies and do not keep the next pattern from getting one', () => {
  // An early literal or scanner hit, or a two-byte literal absent from a one-byte text.
  for (const probe of ['found', (prefix) => prefix.includes('found'), '世']) {
    const entries = Array(16).fill(null);
    for (const mixed of [false, true]) {
      // Alternating cheap and expensive searches put a cheap one at every sixteenth position.
      // Sampling the same positions on each pass would never get to the expensive misses.
      const texts = entries.map((_, i) =>
        longText('a'.repeat(512) + `${!mixed || i % 2 ? 'found' : 'absent'} ${i}!`, 2048),
      );
      for (let pass = 0; pass < 250; pass++)
        for (const [i, text] of texts.entries())
          if (entries[i]?.text !== text)
            entries[i] = rememberText(text, entries[i], !mixed || i % 2 ? probe : null);
      if (!mixed) assert.ok(entries.filter((entry) => entry.text !== null).length <= LIMIT);
      else {
        for (let i = 0; i < entries.length; i += 2) assert.equal(entries[i].text, texts[i]);
      }
    }
  }
});

test('a scanner that can skip most of the text does not copy fresh slices', (t) => {
  const patterns = Array.from({ length: 16 }, () => new RE2('[A-Z]{1000}'));
  const docs = patterns.map((_, i) => longText(`...doc ${i}!`, 16_384));
  const from = t.mock.method(Buffer, 'from');
  for (let pass = 0; pass < 200; pass++)
    for (const [i, re] of patterns.entries()) assert.equal(re.test(docs[i].slice(3)), false);
  const copies = from.mock.calls.filter(({ arguments: args }) => args[1] === 'utf16le');
  assert.equal(copies.length, 0);
});

test('public test() avoids copy churn on early hits, absent wide literals and crowded rotations', (t) => {
  const utf16Copies = (mock) =>
    mock.calls.filter(({ arguments: args }) => args[1] === 'utf16le').length;

  // Early literal hits (including freshly recreated equal slices) and absent two-byte literals
  // on ASCII inputs should never allocate detached UTF-16 copies.
  const from = t.mock.method(Buffer, 'from');
  const earlyRes = Array.from({ length: 20 }, (_, i) => new RE2(`foo${i}!`));
  const earlyDocs = earlyRes.map((_, i) => `foo${i}!`.padEnd(4096, 'x'));
  for (let pass = 0; pass < 200; pass++)
    for (let i = 0; i < earlyRes.length; i++) assert.equal(earlyRes[i].test(earlyDocs[i]), true);

  const wideRes = Array.from({ length: 16 }, (_, i) => new RE2(`世${i}`));
  const asciiDocs = wideRes.map((_, i) => `doc-${i} `.padEnd(4096, 'a'));
  for (let pass = 0; pass < 200; pass++)
    for (let i = 0; i < wideRes.length; i++) assert.equal(wideRes[i].test(asciiDocs[i]), false);

  const sliceRes = Array.from({ length: 16 }, () => new RE2('found'));
  const sliceParents = sliceRes.map(
    (_, i) => `zzz${String(i).padStart(2, '0')}${'世'.repeat(512)}found${'世'.repeat(3500)}zzz`,
  );
  for (let pass = 0; pass < 200; pass++)
    for (let i = 0; i < sliceRes.length; i++)
      assert.equal(sliceRes[i].test(sliceParents[i].slice(3, -3)), true);

  assert.equal(utf16Copies(from.mock), 0, 'cheap or early-hit searches copied buffers');

  // A rotation larger than the 4 MiB copy budget must stay backed off even when an unrelated
  // pattern alternates short and oversized texts alongside it.
  const crowdedRes = Array.from({ length: 20 }, () => new RE2('late-needle'));
  const crowdedDocs = crowdedRes.map(
    (_, i) => `${String(i).padStart(2, '0')}${'a'.repeat(199_980)}late-needle`,
  );
  const noisy = new RE2('late-needle');
  const shortDoc = 'late-needle'.padEnd(500, 'a');
  const hugeDoc = 'late-needle'.padEnd(270_000, 'a');
  const runCrowded = (passes) => {
    for (let pass = 0; pass < passes; pass++) {
      assert.equal(noisy.test(pass % 2 ? shortDoc : hugeDoc), true);
      for (let i = 0; i < crowdedRes.length; i++)
        assert.equal(crowdedRes[i].test(crowdedDocs[i]), true);
    }
  };
  runCrowded(200);
  const before = utf16Copies(from.mock);
  runCrowded(200);
  const after = utf16Copies(from.mock) - before;
  assert.ok(after <= 2, `copied ${after} buffers during steady oversized rotation`);
});

test('rotating more than eight patterns stops rescanning long strings', (t) => {
  // Covers every memoized public test() path: plain and keyed ASCII literals (re2.js),
  // non-ASCII literals (lib/fast.js), and compiled run scanners (when codegen is enabled).
  const cases = [
    ['foo1', 'foo1'],
    ['aaaaaz503', 'aaaaaz503'],
    ['é_503', 'é_503'],
    ...(process.env.FAST_RE2_CODEGEN === '0' ? [] : [['\\d{7,}', '1234567']]),
  ];
  const count = 20;
  for (const [source, hit] of cases) {
    const patterns = Array.from({ length: count }, () => new RE2(source));
    const texts = patterns.map((_, i) => {
      const tag = `doc-${i} `;
      const tail = i % 3 === 0 ? hit : 'end';
      return tag + 'a'.repeat(2048 - tag.length - tail.length) + tail;
    });
    const expectedHits = Math.ceil(count / 3);
    // Enough passes to clear any prior backoff and promote every pattern past the eight slots.
    for (let pass = 0; pass < 250; pass++) {
      let hits = 0;
      for (let i = 0; i < count; i++) hits += +patterns[i].test(texts[i]);
      assert.equal(hits, expectedHits);
    }
    // After warmup, rotating calls must hit the cache instead of rescanning the strings.
    const includes = t.mock.method(String.prototype, 'includes');
    const indexOf = t.mock.method(String.prototype, 'indexOf');
    const charCodeAt = t.mock.method(String.prototype, 'charCodeAt');
    let hits = 0;
    for (let pass = 0; pass < 5; pass++)
      for (let i = 0; i < count; i++) hits += +patterns[i].test(texts[i]);
    const scans =
      includes.mock.callCount() + indexOf.mock.callCount() + charCodeAt.mock.callCount();
    // Prove the spy observes an uncached scan on a brand-new string.
    const unseen = patterns[0].test('z'.repeat(2048));
    const uncachedScans =
      includes.mock.callCount() + indexOf.mock.callCount() + charCodeAt.mock.callCount() - scans;
    includes.mock.restore();
    indexOf.mock.restore();
    charCodeAt.mock.restore();
    assert.equal(hits, expectedHits * 5);
    assert.equal(unseen, false);
    assert.ok(uncachedScans > 0, `${source}: spy did not observe an uncached scan`);
    assert.equal(scans, 0, `${source}: rescanned ${scans} times across ${count} rotating texts`);
  }
});
