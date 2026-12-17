// Benchmark rows. A row is {group, name, ops, prepare(RE2) -> {input(round), run(input)}}.
//
// input(round) builds the texts of one round and is not timed. The content depends only on the round
// number, so both engines see the same texts, and every round has new string objects with new
// content. That matters because the original keeps the last string it converted to UTF-8: calling it
// again with the same string object is much cheaper for it. Rows of the group "same string again"
// measure exactly that case; all others use each string once, as a server does.
//
// run(input) is timed. It makes `ops` calls and returns a number computed from the answers, which
// keeps the calls alive and lets compare.mjs check that both engines answered the same.

import { makeRng } from '../tests/fuzz/generate.mjs';

// ---- texts -----------------------------------------------------------------------------------

/** A new flat string object with the same content. */
const fresh = (text) => {
  for (let i = 0; i < text.length; ++i) {
    if (text.charCodeAt(i) > 255) return Buffer.from(text, 'utf16le').toString('utf16le');
  }
  return Buffer.from(text, 'latin1').toString('latin1');
};

const WORDS = (
  'account address article author basket button catalog checkout comment contact content country ' +
  'customer delivery details discount download error example feature footer gallery guide header ' +
  'history image invoice language library link login message navigation newsletter order password ' +
  'payment price privacy product profile project report result review search section service ' +
  'settings shipping status submit summary support system table team title update upload user video'
).split(' ');
const NAMES = ['anna', 'bob.smith', 'carol', 'dmitri', 'eve_w', 'j.doe', 'lin', 'omar', 'zoe99'];
const HOSTS = [
  'example.com',
  'mail.example.org',
  'shop.test',
  'cdn.assets.example.net',
  'a11y.dev',
];

const number = (rng, digits) => String(rng.int(10 ** digits)).padStart(digits, '0');
const words = (rng, n) => Array.from({ length: n }, () => rng.pick(WORDS)).join(' ');
const date = (rng) =>
  `${2015 + rng.int(12)}-${number(rng, 1)}${1 + rng.int(9)}-${rng.int(3)}${rng.int(10)}`;
const email = (rng) => `${rng.pick(NAMES)}@${rng.pick(HOSTS)}`;
const ip = (rng) => [0, 0, 0, 0].map(() => rng.int(256)).join('.');
const version = (rng) =>
  `${rng.int(20)}.${rng.int(40)}.${rng.int(99)}${rng.chance(0.3) ? `-beta.${rng.int(9)}` : ''}`;

function path(rng) {
  const id = rng.int(100000);
  return rng.pick([
    '/',
    '/about/team',
    `/blog/${2015 + rng.int(12)}/${10 + rng.int(3)}/${rng.pick(WORDS)}-${id}`,
    `/shop/${rng.pick(WORDS)}-${id}?color=red&size=${rng.int(9)}`,
    `/admin/users/${id}/edit`,
    `/files/report-${id}.pdf`,
    `/products/page/${id}?utm_source=mail`,
    `/en/docs/${rng.pick(WORDS)}/getting-started-${id}`,
    `/account/${rng.pick(WORDS)}?returnTo=%2F${rng.pick(WORDS)}%2F${id}`,
    `/static/js/${rng.pick(WORDS)}.${id.toString(16)}.js`,
  ]);
}

const url = (rng) => `https://${rng.pick(HOSTS)}${rng.chance(0.3) ? ':8080' : ''}${path(rng)}`;

function logLine(rng) {
  const time = `${date(rng)}T${10 + rng.int(14)}:${10 + rng.int(50)}:${10 + rng.int(50)}.${number(rng, 3)}Z`;
  return rng.pick([
    `${time} INFO  [http] ${ip(rng)} GET ${path(rng)} 200 ${rng.int(900)}ms`,
    `${time} INFO  [http] ${ip(rng)} POST ${path(rng)} 201 ${rng.int(900)}ms`,
    `${time} WARN  [auth] login failed for ${email(rng)} from ${ip(rng)}`,
    `${time} ERROR [db] query timeout after ${rng.int(9000)}ms: ${words(rng, 6)}`,
    `${time} DEBUG [cache] ${words(rng, 4)} key=${number(rng, 8)} ttl=${rng.int(3600)}`,
    `${time} INFO  [deploy] released ${rng.pick(WORDS)} v${version(rng)}`,
  ]);
}

// Lines of a Playwright accessibility snapshot, which is what browser_find searches.
function snapshotLine(rng) {
  const indent = '  '.repeat(1 + rng.int(8));
  const ref = `[ref=e${rng.int(20000)}]`;
  return rng.pick([
    `${indent}- link "${words(rng, 1 + rng.int(6))}" ${ref} [cursor=pointer]:`,
    `${indent}- link "${words(rng, 3)}" ${ref} [cursor=pointer]:`,
    `${indent}- generic ${ref}:`,
    `${indent}- listitem ${ref}:`,
    `${indent}- text: ${words(rng, 3 + rng.int(12))}`,
    `${indent}- /url: ${path(rng)}`,
    `${indent}- heading "${words(rng, 4)}" [level=${1 + rng.int(6)}] ${ref}`,
    `${indent}- button "${words(rng, 2)}" ${ref} [cursor=pointer]`,
    `${indent}- textbox "${words(rng, 2)}" ${ref}: ${email(rng)}`,
    `${indent}- img "${words(rng, 3)}" ${ref}`,
  ]);
}

const UNICODE = [
  'Žalias ąžuolas auga prie kelio',
  '日本語のテキスト',
  'Größe und Maße',
  'Привет, мир',
  'Ελληνικά',
  '🌳 🎉 done',
  'naïve café',
  'plain english words',
];
const unicodeLine = (rng) =>
  `  - text: "${rng.pick(UNICODE)} № ${rng.int(10000)} ${rng.pick(UNICODE)}" [ref=e${rng.int(9999)}]`;

const userAgent = (rng) =>
  rng.pick([
    `Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/${90 + rng.int(50)}.0.${rng.int(9999)}.${rng.int(200)} Safari/537.36`,
    `Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/${14 + rng.int(6)}.${rng.int(7)} Safari/605.1.15`,
    `Mozilla/5.0 (X11; Linux x86_64; rv:${100 + rng.int(40)}.0) Gecko/20100101 Firefox/${100 + rng.int(40)}.0`,
    `curl/${version(rng)}`,
    `Mozilla/5.0 (compatible; Googlebot/2.${rng.int(9)}; +http://www.google.com/bot.html)`,
  ]);

const csvLine = (rng) =>
  Array.from({ length: 8 }, () => words(rng, 1 + rng.int(2))).join(rng.pick([',', ', ', ' , ']));

// Writing texts is slow compared with matching them, so the content repeats after this many rounds.
// The string objects never do.
const CONTENTS = 16;

/** Calls make(rng) for a round and remembers the result for later rounds with the same content. */
function perRound(seed, make) {
  const made = [];
  return (round) => (made[round % CONTENTS] ??= make(makeRng(seed, round % CONTENTS)));
}

/** A list of `count` new strings for every round. */
function listOf(makeLine, count) {
  const lines = perRound(77, (rng) => Array.from({ length: count }, () => makeLine(rng)));
  return (round) => lines(round).map(fresh);
}

/** Text of about `size` characters made of lines; only its first line changes between rounds. */
function longText(makeLine, size, lastLine = '') {
  let base;
  return (round) => {
    if (!base) {
      const rng = makeRng(78, size);
      const lines = [];
      for (let length = 0; length < size; length += lines.at(-1).length + 1)
        lines.push(makeLine(rng));
      base = lines.join('\n') + lastLine;
    }
    return fresh(`${round}\n${base}`);
  };
}

// ---- calls; each returns a number that depends on the whole answer ---------------------------

// charCodeAt makes V8 join a string that was built by concatenation, so that work left for later
// is paid inside the timed part
const textSum = (text) => (text ? text.length + text.charCodeAt(text.length >> 1) : 0);
const listSum = (list) => {
  if (!list) return -1;
  let sum = list.length;
  for (let i = 0; i < list.length; ++i) if (list[i] !== undefined) sum += list[i].length;
  return sum;
};

const test = (re, text) => (re.test(text) ? 1 : 0);
const exec = (re, text) => {
  const match = re.exec(text);
  return match ? match.index + listSum(match) : -1;
};
const match = (re, text) => listSum(re.match(text));
const search = (re, text) => re.search(text);
const split = (re, text) => listSum(re.split(text));
const replaceBy = (by) => (re, text) => textSum(re.replace(text, by));
const matchAll = (re, text) => {
  let sum = 0;
  for (const found of text.matchAll(re)) sum += found.index + found[0].length;
  return sum;
};
const execLoop = (re, text) => {
  let sum = 0;
  re.lastIndex = 0;
  for (let found; (found = re.exec(text));) sum += found.index + found[0].length;
  return sum;
};

// ---- rows ------------------------------------------------------------------------------------

export const ROWS = [];
const row = (group, name, ops, prepare) => ROWS.push({ group, name, ops, prepare });

/** One compiled pattern, many different texts. */
function onTexts(group, verb, call, pattern, flags, makeLine, what, count = 400) {
  row(group, `${verb} /${pattern}/${flags} on ${what}`, count, (RE2) => {
    const re = new RE2(pattern, flags);
    const input = listOf(makeLine, count);
    const run = (texts) => {
      let sum = 0;
      for (let i = 0; i < texts.length; ++i) sum = (sum * 31 + call(re, texts[i])) | 0;
      return sum;
    };
    return { input, run };
  });
}

const LOG = [logLine, 'log lines'];
const SNAPSHOT = [snapshotLine, 'snapshot lines'];
const URLS = [url, 'URLs'];
const AGENTS = [userAgent, 'user agents'];

{
  const group = 'test, short lines';
  const add = (...args) => onTexts(group, 'test', test, ...args);
  add('error', 'i', ...LOG);
  add('(error|warn(ing)?|fatal)', 'i', ...LOG);
  add('\\[ref=e\\d+\\]', '', ...SNAPSHOT);
  add('heading "[^"]*"', '', ...SNAPSHOT);
  add('^\\s*- (button|textbox|link) ', '', ...SNAPSHOT);
  add('[\\w.+-]+@[\\w-]+\\.[\\w.-]+', '', ...LOG);
  add('\\d{4}-\\d{2}-\\d{2}', '', ...LOG);
  add('\\b(?:\\d{1,3}\\.){3}\\d{1,3}\\b', '', ...LOG);
  add('\\bv?\\d+\\.\\d+\\.\\d+(?:-[\\w.]+)?\\b', '', ...LOG);
  add('chrome|firefox|version/\\d+.*safari', 'i', ...AGENTS);
  add('bot|crawler|spider|curl|wget', 'i', ...AGENTS);
  add('\\btimeout after \\d{4,}ms', '', ...LOG);
}
{
  const group = 'exec, short lines';
  const add = (...args) => onTexts(group, 'exec', exec, ...args);
  add('(link|button|heading) "([^"]*)" \\[ref=(e\\d+)\\]', '', ...SNAPSHOT);
  add('(\\d{4})-(\\d{2})-(\\d{2})T(\\d{2}):(\\d{2})', '', ...LOG);
  add('(?<year>\\d{4})-(?<month>\\d{2})-(?<day>\\d{2})', '', ...LOG);
  add('^(\\S+) (\\w+) +\\[(\\w+)\\] (.*)$', '', ...LOG);
  add('^(https?)://([^/:]+)(?::(\\d+))?(/[^?]*)?(?:\\?(.*))?$', '', ...URLS);
  add('(?:Chrome|Firefox|Version)/(\\d+)\\.(\\d+)', '', ...AGENTS);
  add('([\\w.+-]+)@([\\w-]+\\.[\\w.-]+)', '', ...LOG);
  add('v(\\d+)\\.(\\d+)\\.(\\d+)(?:-([\\w.]+))?', '', ...LOG);
  add('ERROR', '', ...LOG);
  add('key=(\\d+)', 'd', ...LOG);
}
{
  const group = 'match, matchAll, search';
  onTexts(group, 'match', match, 'error|warn', 'i', ...LOG);
  onTexts(group, 'match', match, '\\d+', 'g', ...LOG);
  onTexts(group, 'match', match, '"([^"]*)"', '', ...SNAPSHOT);
  onTexts(group, 'match', match, '[a-z]+', 'gi', ...SNAPSHOT);
  onTexts(group, 'matchAll', matchAll, '(\\w+)=(\\w+)', 'g', ...URLS);
  onTexts(group, 'matchAll', matchAll, '\\[(\\w+)=(\\w+)\\]', 'g', ...SNAPSHOT);
  onTexts(group, 'exec loop', execLoop, '\\b\\w{6,}\\b', 'g', ...LOG);
  onTexts(group, 'search', search, '\\[ref=', '', ...SNAPSHOT);
  onTexts(group, 'search', search, '\\d{3}ms$', '', ...LOG);
}
{
  const group = 'replace, split';
  const add = (verb, by, ...args) => onTexts(group, verb, replaceBy(by), ...args);
  add('replace "***"', '***', '[\\w.+-]+@[\\w-]+\\.[\\w.-]+', 'g', ...LOG);
  add('replace "$3/$2/$1"', '$3/$2/$1', '(\\d{4})-(\\d{2})-(\\d{2})', '', ...LOG);
  add('replace "-"', '-', '[^a-z0-9]+', 'gi', ...SNAPSHOT);
  add('replace ""', '', '^\\s+|\\s+$', 'g', ...SNAPSHOT);
  add('replace "$<b>=$<a>"', '$<b>=$<a>', '(?<a>\\w+)=(?<b>\\w+)', 'g', ...URLS);
  add('replace function', (x) => `<${x}>`, '\\d+', 'g', ...LOG);
  add('replace function', (all, a, b) => b + a, '(\\w+)-(\\w+)', '', ...URLS);
  add('replace (no match)', 'x', 'password=\\S+', 'g', ...LOG);
  onTexts(group, 'split', split, '\\s*,\\s*', '', csvLine, 'CSV lines');
  onTexts(group, 'split', split, '\\s+', '', ...LOG);
  onTexts(group, 'split', split, '[/?&=]', '', ...URLS);
}

// auditSite.ts: excludePathPatterns compiled once with "i", then
// patterns.some(p => p.test(url.pathname + url.search)) for every URL of the crawl.
{
  const group = 'URL exclusion (auditSite)';
  const patterns = [
    '^/admin',
    '\\.(pdf|zip|docx?)$',
    '/page/\\d+',
    '[?&]utm_',
    '^/(de|fr|es)/',
    '/logout$',
    '/\\d{4}/\\d{2}/',
    '/account/.*returnTo=',
    '^/static/.*\\.(js|css)$',
    'session=[0-9a-f]{16,}',
  ];
  const parsed = perRound(79, (rng) => Array.from({ length: 400 }, () => new URL(url(rng))));
  const addresses = (round) =>
    parsed(round).map(({ pathname, search }) => ({
      pathname: fresh(pathname),
      search: fresh(search),
    }));
  const count = (regexes, urls) => {
    let excluded = 0;
    for (const { pathname, search } of urls) {
      if (regexes.some((re) => re.test(pathname + search))) ++excluded;
    }
    return excluded;
  };
  for (const pattern of patterns.slice(0, 7)) {
    row(group, `one pattern /${pattern}/i`, 400, (RE2) => {
      const regexes = [new RE2(pattern, 'i')];
      return { input: addresses, run: (urls) => count(regexes, urls) };
    });
  }
  for (const n of [3, 10]) {
    row(group, `some() over ${n} patterns`, 400, (RE2) => {
      const regexes = patterns.slice(0, n).map((p) => new RE2(p, 'i'));
      return { input: addresses, run: (urls) => count(regexes, urls) };
    });
  }
  row(group, 'whole crawl: compile 5 patterns, 400 URLs', 1, (RE2) => ({
    input: (round) => ({
      urls: addresses(round),
      own: patterns.slice(0, 5).with(0, `^/x${round}`),
    }),
    run: ({ urls, own }) =>
      count(
        own.map((p) => new RE2(p, 'i')),
        urls,
      ),
  }));
}

// snapshot.ts (browser_find): compile the pattern of the request, test every line of the snapshot.
// The time is for the whole request. Patterns differ between rounds, as requests do.
for (const lines of [50, 500, 5000]) {
  const group = 'browser_find (compile once, test N lines)';
  const requests = [
    [
      'word',
      (round) => [`${WORDS[round % WORDS.length]} ${WORDS[(round * 7) % WORDS.length]}`, ''],
    ],
    ['word, i', (round) => [`${WORDS[round % WORDS.length]}`, 'i']],
    ['role and name', (round) => [`button "[^"]*${WORDS[round % WORDS.length]}[^"]*"`, '']],
    ['ref', (round) => [`\\[ref=e${round}\\d*\\]`, '']],
    ['no literal', (round) => [`"\\w+ \\w{${3 + (round % 6)},}"`, '']],
    [
      'alternatives, i',
      (round) => [`(${WORDS[round % 60]}|${WORDS[(round + 9) % 60]}) \\w+"`, 'i'],
    ],
  ];
  const snapshots = perRound(80, (rng) =>
    Array.from({ length: lines }, () => snapshotLine(rng)).join('\n'),
  );
  for (const [what, request] of requests) {
    row(group, `${what}, ${lines} lines`, 1, (RE2) => ({
      input: (round) => {
        return { lines: fresh(snapshots(round)).split('\n'), request: request(round) };
      },
      run: ({ lines, request: [pattern, flags] }) => {
        const re = new RE2(pattern, flags);
        let found = 0;
        for (const line of lines) {
          re.lastIndex = 0;
          if (re.test(line)) ++found;
        }
        return found;
      },
    }));
  }
}

// No fixed text a fast string search could look for.
{
  const group = 'patterns without a literal';
  const add = (...args) => onTexts(group, 'test', test, ...args);
  add('\\d{5,}', '', ...SNAPSHOT);
  add('[A-Z]\\w+', '', ...SNAPSHOT);
  add('\\w+\\s\\w+\\s\\w+', '', ...SNAPSHOT);
  add('^\\S+$', '', ...URLS);
  add('[a-z]+\\d+', 'i', ...LOG);
  add('\\b[a-f\\d]{8}\\b', '', ...LOG);
  add('^[^\\[]*$', '', ...SNAPSHOT);
  add('(\\w)+\\W+(\\w+)$', '', ...LOG);
  const groups = (...args) => onTexts(group, 'exec', exec, ...args);
  groups('(\\d+)\\D+(\\d+)$', '', ...LOG);
  groups('([A-Z])([a-z]+)', '', ...AGENTS);
  groups('(\\w+)\\W+(\\w+)\\W+(\\w+)$', '', ...SNAPSHOT);
  groups('[^\\w\\s]{2,}', '', ...LOG);
}
{
  const group = 'non-ASCII text';
  const UNI = [unicodeLine, 'Unicode lines'];
  onTexts(group, 'test', test, 'ąžuolas', 'i', ...UNI);
  onTexts(group, 'test', test, '\\p{Lu}\\p{Ll}+', '', ...UNI);
  onTexts(group, 'test', test, '[^\\x00-\\x7f]+ \\d+', '', ...UNI);
  onTexts(group, 'exec', exec, '№ (\\d+) (\\S+)', '', ...UNI);
  onTexts(group, 'exec', exec, '🌳 .', '', ...UNI);
  onTexts(group, 'exec', exec, '\\[ref=(e\\d+)\\]$', '', ...UNI);
  onTexts(group, 'replace', replaceBy('_'), '\\p{L}+', 'g', ...UNI);
  onTexts(group, 'split', split, '\\s', '', ...UNI);
}

// One text per call, each a new string. Short calls are timed in batches, because the clock only
// resolves about 40 ns.
function onBatch(group, name, count, call, pattern, flags, makeText) {
  row(group, name, count, (RE2) => {
    const re = new RE2(pattern, flags);
    const input = (round) => Array.from({ length: count }, (_, i) => makeText(round * count + i));
    const run = (texts) => {
      let sum = 0;
      for (let i = 0; i < texts.length; ++i) sum = (sum * 31 + call(re, texts[i])) | 0;
      return sum;
    };
    return { input, run };
  });
}

function onLongText(group, verb, call, pattern, flags, makeLine, what, size, lastLine) {
  const label = size < 1e6 ? `${size / 1000} KB` : `${size / 1e6} MB`;
  const name = `${verb} /${pattern}/${flags} on ${label} ${what}`;
  const count = Math.max(1, 2e5 / size);
  onBatch(group, name, count, call, pattern, flags, longText(makeLine, size, lastLine));
}
for (const size of [1e4, 1e5, 1e6]) {
  const group = 'long text';
  const add = (...args) => onLongText(group, ...args);
  add('test', test, 'no such words', '', ...LOG, size);
  add('test', test, '[a-z]+@[a-z]+\\.invalid', '', ...LOG, size);
  add('test', test, '\\b\\d{9,}\\b', '', ...LOG, size);
  add('exec', exec, 'the (very) last (line)$', '', ...LOG, size, '\nthe very last line');
  add('exec', exec, '(\\d+)-([A-F]+)$', '', ...LOG, size, '\norder 4711-ABC');
  add('match', match, 'ERROR.*$', 'gm', ...LOG, size);
  add('replace "#"', replaceBy('#'), '\\d+', 'g', ...LOG, size);
}
onLongText('long text', 'test', test, 'Zebra', 'i', ...SNAPSHOT, 1e5);
onLongText('long text', 'split', split, '\\r?\\n', '', ...SNAPSHOT, 1e5);
onLongText('long text', 'test', test, 'ąžuolynas', 'i', unicodeLine, 'Unicode lines', 1e5);
onLongText('long text', 'matchAll', matchAll, '(\\w+)@(\\w+)', 'g', ...LOG, 1e5);

// Patterns that work line by line in one text, with the flag m
for (const size of [1e4, 1e5]) {
  const group = 'lines of a long text (gm)';
  const add = (...args) => onLongText(group, ...args);
  add('match', match, '^\\s*- button "([^"]*)"', 'gm', ...SNAPSHOT, size);
  add('replace ""', replaceBy(''), '[ \\t]+$', 'gm', ...SNAPSHOT, size);
  add('matchAll', matchAll, '^(\\S+) (ERROR|WARN) ', 'gm', ...LOG, size);
  add('match', match, '^.*timeout.*$', 'gm', ...LOG, size);
  add('match', match, '\\d+ms$', 'gm', ...LOG, size);
}

// Patterns for which a DFA has to visit many states, or cannot skip any text
{
  const group = 'state-heavy searches';
  const add = (verb, call, pattern, flags, makeLine, what) =>
    onLongText(group, verb, call, pattern, flags, makeLine, what, 1e5);
  const letters = perRound(84, (rng) =>
    Array.from({ length: 1e5 }, () => 'ab'[rng.int(2)]).join(''),
  );
  const random = (round) => fresh(letters(round));
  onBatch(
    group,
    'exec /[ab]*a[ab]{14}/ on 100 KB of a and b',
    2,
    exec,
    '[ab]*a[ab]{14}',
    '',
    random,
  );
  onBatch(group, 'match /a[ab]{9}a/g on 100 KB of a and b', 2, match, 'a[ab]{9}a', 'g', random);
  add('match', match, '\\b(\\w+ ){3}failed', 'g', ...LOG);
  add('match', match, '[^.]*\\btimeout\\b[^.]*\\.', 'g', ...LOG);
  add('match', match, '[[:alnum:]._-]{20,}', 'g', ...LOG);
  add('test', test, '[0-9a-f]{32}|[0-9a-f]{40}|[0-9a-f]{64}', 'i', ...LOG);
  add('test', test, '[^\\n]{300,}', '', ...LOG);
  add('exec', exec, '(?:\\w+\\s+){5,9}\\w+\\.', '', ...LOG);
}

// The same string object again and again: the best case of the original, which then skips the
// conversion to UTF-8.
{
  const group = 'same string again';
  const again = (verb, call, pattern, flags, makeInput, what, calls) =>
    row(group, `${verb} /${pattern}/${flags} on one ${what}`, calls, (RE2) => {
      const re = new RE2(pattern, flags);
      const run = (text) => {
        let sum = 0;
        for (let i = 0; i < calls; ++i) sum = (sum * 31 + call(re, text)) | 0;
        return sum;
      };
      return { input: makeInput, run };
    });
  const one = (makeLine) => (round) => listOf(makeLine, 1)(round)[0];
  again('test', test, 'error', 'i', one(logLine), 'log line', 400);
  again('test', test, '\\d{2}:\\d{2}', '', one(logLine), 'log line', 400);
  again('test', test, '[A-Z]\\w+$', '', one(snapshotLine), 'snapshot line', 400);
  again('exec', exec, '(\\w+) "([^"]*)"', '', one(snapshotLine), 'snapshot line', 400);
  again('test', test, 'no such words', '', longText(logLine, 1e5), '100 KB text', 5);
  again('test', test, '\\b\\d{9,}\\b', '', longText(logLine, 1e5), '100 KB text', 5);
  row(group, 'exec loop /\\w+=\\w+/g over one 10 KB text', 1, (RE2) => {
    const re = new RE2('\\w+=\\w+', 'g');
    return { input: longText(logLine, 1e4), run: (text) => execLoop(re, text) };
  });
}
{
  const group = 'Buffers';
  const bytes = (verb, call, pattern, flags, makeLine, what) =>
    row(group, `${verb} /${pattern}/${flags} on ${what}`, 200, (RE2) => {
      const re = new RE2(pattern, flags);
      const make = listOf(makeLine, 200);
      const run = (list) => {
        let sum = 0;
        for (const buffer of list) sum = (sum * 31 + call(re, buffer)) | 0;
        return sum;
      };
      return { input: (round) => make(round).map((text) => Buffer.from(text)), run };
    });
  const bytesOut = (re, buffer) => {
    const out = re.replace(buffer, '#');
    return out.length + out[out.length >> 1];
  };
  bytes('test', test, 'error', 'i', ...LOG);
  bytes('test', test, '\\d{5,}', '', ...SNAPSHOT);
  bytes('exec', exec, '(\\d{4})-(\\d{2})-(\\d{2})', '', ...LOG);
  bytes('match', match, '\\w+', 'g', ...URLS);
  bytes('replace', bytesOut, '\\d+', 'g', ...LOG);
  bytes('split', split, '\\s+', '', ...LOG);
  bytes('test', test, '\\p{Lu}\\p{Ll}+', '', unicodeLine, 'Unicode lines');
  const long = (verb, call, pattern, size) =>
    row(group, `${verb} /${pattern}/ on a ${size / 1000} KB Buffer`, 1, (RE2) => {
      const re = new RE2(pattern);
      const make = longText(logLine, size);
      return { input: (round) => Buffer.from(make(round)), run: (buffer) => call(re, buffer) };
    });
  long('test', test, 'no such words', 1e5);
  long('test', test, '\\b\\d{9,}\\b', 1e5);
  long('exec', exec, '(nobody)@(\\w+)', 1e6);
  row(group, 'test /\\d+/ on a 1 MB Buffer that begins with a match', 200, (RE2) => {
    const re = new RE2('\\d+');
    const make = longText(logLine, 1e6);
    const run = (buffer) => {
      let sum = 0;
      for (let i = 0; i < 200; ++i) sum += test(re, buffer);
      return sum;
    };
    return { input: (round) => Buffer.from(make(round)), run };
  });
  for (const pattern of ['\\w+=\\w+', '(\\d+)-(\\d+)']) {
    row(group, `exec loop /${pattern}/g over one 100 KB Buffer`, 1, (RE2) => {
      const re = new RE2(pattern, 'g');
      const make = longText(logLine, 1e5);
      return { input: (round) => Buffer.from(make(round)), run: (buffer) => execLoop(re, buffer) };
    });
  }
}
for (const size of [10, 100, 1000]) {
  const group = 'RE2.Set';
  // path rules, words and id formats, all different
  const patterns = (round) => {
    const rng = makeRng(81, round);
    return Array.from({ length: size }, (_, i) => {
      const word = `${rng.pick(WORDS)}${i}`;
      return rng.pick([
        `^/${word}/`,
        `/${word}-\\d+`,
        `${word}\\.(js|css)$`,
        `[?&]${word}=`,
        `\\b${word} failed\\b`,
        rng.pick(WORDS) + rng.int(10),
      ]);
    });
  };
  const sets = (name, call, makeLine, what) =>
    row(group, `${name}, ${size} patterns, ${what}`, 200, (RE2) => {
      const set = new RE2.Set(patterns(0), 'i');
      const run = (texts) => {
        let sum = 0;
        for (const text of texts) sum = (sum * 31 + call(set, text)) | 0;
        return sum;
      };
      return { input: listOf(makeLine, 200), run };
    });
  const indexes = (set, text) => set.match(text).reduce((sum, i) => sum + i + 1, 0);
  const hit = (rng) => `/${rng.pick(WORDS)}${rng.int(size)}/x?${rng.pick(WORDS)}${rng.int(size)}=1`;
  sets('test', test, ...URLS);
  sets('test', test, hit, 'matching paths');
  sets('match', indexes, ...URLS);
  sets('match', indexes, hit, 'matching paths');
  row(group, `compile and first match, ${size} patterns`, 1, (RE2) => ({
    input: (round) => ({ patterns: patterns(round), text: listOf(url, 1)(round)[0] }),
    run: ({ patterns, text }) => indexes(new RE2.Set(patterns, 'i'), text),
  }));
}

// An application with 500 patterns of its own, each used for one text after the other, so that no
// pattern is called twice in a row.
{
  const shapes = [
    (word) => [`^/${word}/([^/]+?)/?$`, 'i', exec, url],
    (word) => [`^https?://[^/]+/(\\w+)/${word}[/?]`, '', exec, url],
    (word) => [`\\b${word}\\b.*(?:failed|timeout)`, 'i', test, logLine],
    (word) => [`(?:${word}|user)=(\\d+)`, '', exec, logLine],
    (word) => [`"[^"]*${word}[^"]*" \\[ref=(e\\d+)\\]`, '', exec, snapshotLine],
  ];
  row('500 patterns in turn', 'test or exec, 500 different patterns', 500, (RE2) => {
    const list = Array.from({ length: 500 }, (_, i) => {
      const [pattern, flags, call, makeLine] = shapes[i % 5](`${WORDS[i % WORDS.length]}${i >> 7}`);
      return { re: new RE2(pattern, flags), call, makeLine };
    });
    const texts = perRound(83, (rng) => list.map(({ makeLine }) => makeLine(rng)));
    const run = (input) => {
      let sum = 0;
      for (let i = 0; i < 500; ++i) sum = (sum * 31 + list[i].call(list[i].re, input[i])) | 0;
      return sum;
    };
    return { input: (round) => texts(round).map(fresh), run };
  });
}

// Every compiled pattern is new; `@` is replaced by a word that is different each time. The third
// column is a text the pattern matches. It is used for every other first match, so that an engine
// cannot win by noticing that a fixed part of the pattern is missing from the text.
{
  const compiled = [
    ['@', '', '@'],
    ['@', 'i', '@'],
    ['^/@/\\d+', 'i', '/@/123'],
    ['(link|button) "([^"]*)@"', '', 'button "Save @"'],
    ['[\\w.+-]+_@[\\w-]+\\.[\\w.-]+', '', 'anna_@-mail.example.com'],
    ['(?<year>\\d{4})-(?<month>\\d{2})@', '', '2026-12@'],
    ['@|\\p{Lu}\\p{Ll}+', 'i', 'Hello'],
    ['^(https?)://([^/:]+)(?::(\\d+))?(/[^?]*@)?(?:\\?(.*))?$', '', 'https://a.example/b/@?c=d'],
    ['\\b(?:@|error|warn(?:ing)?|fatal)\\b.{0,20}\\d+', 'i', 'Error in line 12'],
  ];
  const word = (round, i) => `w${(round * 50 + i).toString(36)}`;
  const make = (pattern) => (round) =>
    Array.from({ length: 50 }, (_, i) => pattern.replace('@', word(round, i)));
  for (const [pattern, flags] of compiled) {
    row('compile only', `new RE2(/${pattern}/${flags})`, 50, (RE2) => ({
      input: make(pattern),
      run: (list) => {
        let sum = 0;
        for (const source of list) sum += new RE2(source, flags).source.length;
        return sum;
      },
    }));
  }
  for (const [pattern, flags, matching] of compiled) {
    row('compile + first match', `new RE2(/${pattern}/${flags}).exec(line)`, 50, (RE2) => {
      const sources = make(pattern);
      const lines = listOf(logLine, 50);
      const texts = (round) =>
        lines(round).map((line, i) =>
          i % 2 ? line : fresh(matching.replace('@', word(round, i))),
        );
      return {
        input: (round) => ({ sources: sources(round), texts: texts(round) }),
        run: ({ sources, texts }) => {
          let sum = 0;
          for (let i = 0; i < sources.length; ++i) {
            sum = (sum * 31 + exec(new RE2(sources[i], flags), texts[i])) | 0;
          }
          return sum;
        },
      };
    });
  }
  // What a server does that gets a new pattern and a few texts with each request. The patterns take
  // turns, so nothing in the engine can adapt to one shape.
  row('compile + 10 texts', 'the patterns above in turn', 400, (RE2) => {
    const usual = compiled.filter(([pattern]) => !pattern.includes('\\p')); // slow to compile in re2
    const lines = listOf(logLine, 400);
    const input = (round) => ({
      list: usual.flatMap(([pattern, flags], k) =>
        make(pattern)(round * 8 + k)
          .slice(0, 5)
          .map((source) => [source, flags]),
      ),
      texts: lines(round),
    });
    const run = ({ list, texts }) => {
      let sum = 0;
      for (let i = 0; i < 40; ++i) {
        const re = new RE2(...list[(i * 7) % 40]);
        for (let j = 0; j < 10; ++j) sum = (sum * 31 + exec(re, texts[i * 10 + j])) | 0;
      }
      return sum;
    };
    return { input, run };
  });
}

// Patterns that take exponential or polynomial time in a backtracking engine. The texts contain the
// fixed characters of the patterns, again so that their absence is not the answer.
{
  const group = 'ReDoS patterns';
  const evil = (pattern, make, size, call = test, verb = 'test') => {
    const name = `${verb} /${pattern}/ on ${size / 1000} KB`;
    const makeText = (n) => fresh(make(size + (n % 16)));
    onBatch(group, name, 1e5 / size, call, pattern, '', makeText);
  };
  const as = (n) => 'a'.repeat(n) + '!';
  evil('(a+)+$', as, 5000);
  evil('(a+)+$', as, 50000);
  evil('(a|aa)+$', as, 5000);
  evil('^(.*)*x$', (n) => `x${'a'.repeat(n)}`, 5000);
  evil('(x+x+)+y', (n) => `y${'x'.repeat(n)}`, 5000);
  evil('^a*a*a*a*a*b$', (n) => `${'a'.repeat(n)}!b`, 5000);
  evil('(a?){20}a{20}$', as, 5000);
  evil('^(([a-z])+.)+[A-Z]([a-z])+$', (n) => 'a'.repeat(n), 5000);
  evil('\\s+$', (n) => `${' '.repeat(n)}x`, 5000);
  evil('^([a-zA-Z0-9]+([-_.]?[a-zA-Z0-9])*)@x$', (n) => `${'a1'.repeat(n / 2)} @x`, 5000);
  evil('(a+)+(b+)*$', (n) => 'a'.repeat(n), 5000, exec, 'exec');
  evil('<([a-z]+)[^>]*>.*</([a-z]+)>', (n) => '<a '.repeat(n / 3), 5000, exec, 'exec');
  // A short pattern with a large counted repetition has many states. The time includes compiling,
  // because building those states on the first call is the expensive part.
  const counted = (pattern, letters) =>
    row(group, `compile + exec /${pattern}/ on 1 KB`, 1, (RE2) => ({
      input: (round) => {
        const rng = makeRng(82, round);
        return fresh(Array.from({ length: 1000 }, () => letters[rng.int(letters.length)]).join(''));
      },
      run: (text) => exec(new RE2(pattern), text),
    }));
  counted('x.{900}y', 'xab,');
  counted('([a-z]?|_?[ -~](b*)[0-9]*){800,}b', 'ab_ 09');
  counted('[^yA-Z]{2,}.?x(.*y?[,.]{900}?\\W|y+)/', 'abx,. ');
  counted('(\\w+\\s?){50,900}!', 'ab c');
}
