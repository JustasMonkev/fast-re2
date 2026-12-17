// Random test cases for the differential fuzzer.
//
// A case is plain JSON, so it can be printed, stored, replayed and shrunk. Anything that is not a
// plain string (a Buffer, a RegExp, undefined, ...) is written as a "value spec" {k: kind, v: data};
// run-case.mjs turns specs into real values separately for each engine.

export function makeRng(seed, index) {
  // mulberry32; every case has its own stream, so any single case can be replayed on its own
  let a = (Math.imul(seed ^ 0x9e3779b9, 0x85ebca6b) ^ Math.imul(index + 1, 0xc2b2ae35)) | 0;
  const next = () => {
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
  const int = (n) => Math.floor(next() * n);
  const pick = (list) => list[int(list.length)];
  const chance = (p) => next() < p;
  const weighted = (table) => {
    let total = 0;
    for (const [weight] of table) total += weight;
    let x = next() * total;
    for (const [weight, value] of table) if ((x -= weight) < 0) return value;
    return table[table.length - 1][1];
  };
  return { next, int, pick, chance, weighted };
}

const chars = (text) => [...text];

// Small alphabets make overlaps and ambiguity likely; that is where engines disagree.
const THEMES = [
  [30, chars('abc')],
  [12, chars('abAB01_ ')],
  [8, chars('ab\n')],
  [8, chars('xyz-.,:/ ')],
  [8, chars('kKsSſ\u212aßẞiİıI')], // characters with surprising case folding
  [8, chars('aéÉžŽωΩ')],
  [8, chars('a日本語😀🌳b')],
  [4, chars('a\r\n\t \u00a0\u2028\v\f')],
  [4, chars('\0\x01\x7f\x80\xffa\ufffd\uffff\u{10ffff}')],
];

const ANY_CHARS = chars('abcxyzABCXYZ0189_ -.,:;/\\\'"()[]{}<>@#$%^&*+=?!|~\n\t\réßžΩ日😀\u00a0');

const CLASS_SAMPLES = {
  d: '0123456789',
  D: 'ab -é',
  w: 'azAZ09_',
  W: ' -.é日',
  s: ' \t\n\r\f',
  S: 'a0-é日',
};

const POSIX = {
  alpha: 'azAZ',
  digit: '09',
  alnum: 'aZ5',
  upper: 'AQZ',
  lower: 'aqz',
  space: ' \t\n\v',
  blank: ' \t',
  punct: '!-_~',
  xdigit: '0aF',
  word: 'a_9',
  cntrl: '\x01\x7f',
  graph: '!a~',
  print: ' a~',
  ascii: 'a\x7f',
};

const PROPERTIES = [
  ['L', 'aéЖ日'],
  ['Lu', 'AÉΩЖ'],
  ['Ll', 'aéω'],
  ['N', '0५Ⅷ'],
  ['Nd', '09५'],
  ['P', '.-«'],
  ['S', '+$€😀'],
  ['Z', ' \u00a0\u2028'],
  ['Cc', '\x01\n'],
  ['Greek', 'αΩ'],
  ['Cyrillic', 'жЖ'],
  ['Han', '日本'],
  ['Latin', 'aéſ'],
  ['Letter', 'aé日'],
  ['Uppercase_Letter', 'AÉ'],
  ['gc=Lu', 'AÉ'],
  ['General_Category=Decimal_Number', '09'],
  ['Script=Greek', 'αΩ'],
  ['sc=Latin', 'aé'],
  ['Script_Extensions=Hani', '日本〆'],
  ['scx=Grek', 'αΩ'],
  ['scx=Greek', 'αΩ'],
  ['Emoji', '😀1#'],
  ['Emoji_Presentation', '😀🌳'],
  ['Alphabetic', 'aé日'],
  ['ASCII', 'a0~'],
  ['ASCII_Hex_Digit', 'aF0'],
  ['White_Space', ' \n\u00a0'],
  ['ID_Start', 'aé日'],
  ['Uppercase', 'AΩ'],
  ['Any', 'a😀'],
  ['^Lu', 'a1'],
];

const ESCAPED_LITERALS = [
  ['\\n', '\n'],
  ['\\t', '\t'],
  ['\\r', '\r'],
  ['\\f', '\f'],
  ['\\v', '\v'],
  ['\\a', '\x07'],
  ['\\.', '.'],
  ['\\/', '/'],
  ['/', '/'],
  ['\\-', '-'],
  ['\\\\', '\\'],
  ['\\[', '['],
  ['\\$', '$'],
  ['\\x41', 'A'],
  ['\\x{e9}', 'é'],
  ['\\x{1F600}', '😀'],
  ['\\u0041', 'A'],
  ['\\u00e9', 'é'],
  ['\\u{61}', 'a'],
  ['\\u{1F600}', '😀'],
  ['\\cA', '\x01'],
  ['\\cJ', '\n'],
  ['\\101', 'A'],
  ['\\0', '\0'],
  ['\\012', '\n'],
];

// Accepted by V8 and refused by RE2, refused by both, or easy to get wrong.
const ODD_SYNTAX = [
  '(?=a)',
  '(?!a)',
  '(?<=a)',
  '(?<!a)',
  '\\1',
  '\\8',
  '\\k<x>',
  'a**',
  'a+*',
  '*a',
  '+',
  '(',
  ')',
  '[',
  ']',
  '[]',
  '[]a]',
  '[^]a]',
  '[^]',
  '[b-a]',
  '[a-\\d]',
  '[[:foo:]]',
  '[[:^alpha:]]',
  '[[=a=]]',
  '[a',
  'a{1001}',
  'a{2,1}',
  'a{,3}',
  'a{2',
  'a{}',
  '{',
  '}',
  '{1}',
  '\\',
  '\\x',
  '\\xZ',
  '\\x{110000}',
  '\\x{D800}',
  '\\u',
  '\\u00',
  '\\u{',
  '\\c',
  '\\ca',
  '\\p',
  '\\p{',
  '\\p{}',
  '\\pX',
  '\\P{Foo}',
  '[\\p{Nope}]',
  '\\p{L&}',
  '\\p{scx=Nope}',
  '\\Z',
  '\\G',
  '\\X',
  '\\R',
  '\\q',
  '\\e',
  '\\_',
  '\\é',
  '(?P<n>a)(?P<n>b)',
  '(?<n>a)(?<n>b)',
  '(?P<>a)',
  '(?P<1a>a)',
  '(?P<a b>a)',
  '(?P<é>a)',
  '(?P=n)',
  '(?P<n',
  '(?<n',
  '(?',
  '(?z)',
  '(?i',
  '(?i-)',
  '(?-)',
  '(?--i)',
  '(?i-s:a)',
  '(?#c)',
  '(?>a)',
  '(?|a)',
  '(a|*)',
  '|',
  '||',
  '(|)',
  '^*',
  '$+',
  '\\b+',
  '(?:^)*',
  '((a{100}){100}){100}',
  '(a{1000}){3}',
  '\\pN+?',
  '\\Qa.b',
  '\\Q\\E',
  '\\E',
];

const GROUP_NAMES = ['x', 'y', 'name', 'n1', '_z', 'Ab', 'é', '日'];

/** Builds a random pattern together with a function that writes texts the pattern should match. */
function makeGrammar(rng) {
  const theme = rng.weighted(THEMES);
  const literal = (c) => ({ p: /[\\^$.|?*+()[\]{}]/.test(c) ? '\\' + c : c, s: () => c });
  const fixed = (p, samples) => ({ p, s: () => rng.pick(chars(samples)) });
  const empty = (p) => ({ p, s: () => '' });
  const anyChar = () => (rng.chance(0.6) ? rng.pick(theme) : rng.pick(ANY_CHARS));

  function charClass() {
    if (rng.chance(0.2)) {
      // One letter in both cases, which RE2 does not treat as a class
      const c = rng.pick(theme);
      const other = c === c.toUpperCase() ? c.toLowerCase() : c.toUpperCase();
      if (/\p{L}/u.test(c)) return { p: `[${c}${other}]`, s: () => rng.pick([c, rng.pick(theme)]) };
    }
    const negated = rng.chance(0.25);
    const picks = [];
    let p = negated ? '[^' : '[';
    for (let i = 1 + rng.int(4); i > 0; --i) {
      const kind = rng.int(10);
      if (kind < 4) {
        const c = rng.pick(theme);
        p += /[\\\]^\-[]/.test(c) ? '\\' + c : c;
        picks.push(c);
      } else if (kind < 6) {
        const [lo, hi] = rng.pick(
          [
            'az',
            'AZ',
            '09',
            'ac',
            'af',
            ' ~',
            '!/',
            'à\u00ff',
            'αω',
            '一龥',
            '\x00\x7f',
            '\x80\u{10ffff}',
            '😀😂',
            'Zz',
          ].map(chars),
        );
        p += `${lo}-${hi}`;
        picks.push(lo, hi);
      } else if (kind === 6) {
        const name = rng.pick(Object.keys(CLASS_SAMPLES));
        p += '\\' + name;
        picks.push(...CLASS_SAMPLES[name]);
      } else if (kind === 7) {
        const name = rng.pick(Object.keys(POSIX));
        p += rng.chance(0.2) ? `[:^${name}:]` : `[:${name}:]`;
        picks.push(...POSIX[name]);
      } else if (kind === 8) {
        const [name, samples] = rng.pick(PROPERTIES);
        p += `\\${rng.chance(0.2) ? 'P' : 'p'}{${name}}`;
        picks.push(...samples);
      } else {
        const [src, c] = rng.pick(ESCAPED_LITERALS);
        p += src;
        picks.push(c);
      }
    }
    if (rng.chance(0.05)) p += '-';
    return { p: p + ']', s: () => (negated ? anyChar() : rng.pick(picks)) };
  }

  function group(depth) {
    const inner = alternation(depth - 1);
    const kind = rng.int(20);
    if (kind < 8) return { p: `(${inner.p})`, s: inner.s };
    if (kind < 12) return { p: `(?:${inner.p})`, s: inner.s };
    if (kind < 14) return { p: `(?P<${rng.pick(GROUP_NAMES)}>${inner.p})`, s: inner.s };
    if (kind < 17) return { p: `(?<${rng.pick(GROUP_NAMES)}>${inner.p})`, s: inner.s };
    const flags = rng.pick(['i', 's', 'm', 'U', 'is', '-i', '-s', '-m', 'i-s', 'mi', 's-mU']);
    if (kind === 17) return { p: `(?${flags})${inner.p}`, s: inner.s };
    return { p: `(?${flags}:${inner.p})`, s: inner.s };
  }

  function atom(depth) {
    const kind = rng.int(depth > 0 ? 100 : 72);
    if (kind < 34) return literal(rng.pick(theme));
    if (kind < 40) return { p: '.', s: anyChar };
    if (kind < 48) {
      const name = rng.pick(Object.keys(CLASS_SAMPLES));
      return fixed('\\' + name, CLASS_SAMPLES[name]);
    }
    if (kind < 56) return charClass();
    if (kind < 60) {
      const [p, c] = rng.pick(ESCAPED_LITERALS);
      return { p, s: () => c };
    }
    if (kind < 63) {
      const [name, samples] = rng.pick(PROPERTIES);
      if (name.length === 1 && rng.chance(0.5)) return fixed('\\p' + name, samples);
      return rng.chance(0.25) ? { p: `\\P{${name}}`, s: anyChar } : fixed(`\\p{${name}}`, samples);
    }
    if (kind < 70)
      return empty(rng.pick(['^', '$', '\\b', '\\b', '\\B', '\\A', '\\z', '(?:)', '()']));
    if (kind < 71) {
      const text = rng.pick(['a.b', 'x*', '(', '日', 'a']);
      return { p: `\\Q${text}\\E`, s: () => text };
    }
    if (kind < 72) return { p: '\\C', s: anyChar };
    return group(depth);
  }

  function repetition(depth) {
    const inner = atom(depth);
    if (!rng.chance(0.35)) return inner;
    let min = 0;
    let max = 3;
    let mark = rng.weighted([
      [10, '*'],
      [10, '+'],
      [8, '?'],
      [4, 'n'],
    ]);
    if (mark === '+') min = 1;
    else if (mark === '?') max = 1;
    else if (mark === 'n') {
      min = rng.chance(0.03) ? 50 + rng.int(950) : rng.int(4);
      const form = rng.int(3);
      max = form === 0 ? min : min + rng.int(4);
      mark = form === 0 ? `{${min}}` : form === 1 ? `{${min},}` : `{${min},${max}}`;
    }
    const p = inner.p + mark + (rng.chance(0.25) ? '?' : '');
    const s = () => {
      let text = '';
      for (let n = min + rng.int(max - min + 1); n > 0; --n) text += inner.s();
      return text;
    };
    return { p, s };
  }

  function sequence(depth) {
    const parts = [];
    for (let n = rng.chance(0.04) ? 0 : 1 + rng.int(4); n > 0; --n) parts.push(repetition(depth));
    return { p: parts.map((x) => x.p).join(''), s: () => parts.map((x) => x.s()).join('') };
  }

  function alternation(depth) {
    const branches = [];
    const count = rng.chance(0.75) ? 1 : 2 + rng.int(3);
    const branch = rng.chance(0.2) ? atom : sequence; // RE2 joins neighbours of one character
    for (let n = count; n > 0; --n) branches.push(branch(depth));
    return { p: branches.map((x) => x.p).join('|'), s: () => rng.pick(branches).s() };
  }

  return { theme, anyChar, alternation };
}

// Patterns people really write, each with texts that match or nearly match.
const REALISTIC = [
  ['error', ['error', 'an Error occurred', 'terrors']],
  ['(error|warn(ing)?|fatal)', ['error', 'warning: disk', 'fatal']],
  ['^\\[(\\w+)\\]\\s+(.*)$', ['[info] started', '[warn]  x', 'info started']],
  ['(\\d{4})-(\\d{2})-(\\d{2})', ['2026-12-17', 'on 1999-01-31 and 2001-02-03']],
  ['(?<year>\\d{4})-(?<month>\\d{2})', ['2026-12', 'x 2026-1']],
  ['\\d{2}:\\d{2}:\\d{2}(?:\\.\\d+)?', ['12:34:56', '12:34:56.789']],
  ['[\\w.+-]+@[\\w-]+\\.[\\w.-]+', ['jane.doe+tag@mail.example.com', 'a@b', 'x@y.zz, p@q.rr']],
  ['https?://[^\\s/$.?#].[^\\s]*', ['see https://example.com/a?b=c#d now', 'http://x.y']],
  ['^(https?)://([^/:]+)(?::(\\d+))?(/.*)?$', ['https://example.com:8080/a/b', 'http://h']],
  ['\\bv?(\\d+)\\.(\\d+)\\.(\\d+)(?:-([\\w.]+))?\\b', ['v1.2.3-beta.4', '10.20.30', '1.2']],
  ['[a-z]+[0-9]+', ['abc123', 'a1b22c333']],
  ['^\\s*- (button|link|textbox) "([^"]*)"', ['  - button "Submit" [ref=e12]', '- link ""']],
  ['\\[ref=(e\\d+)\\]', ['- link "Home" [ref=e42]', '[ref=e1][ref=e2]']],
  ['heading "[^"]*" \\[level=[1-6]\\]', ['- heading "Title" [level=2] [ref=e3]']],
  ['\\.(pdf|zip|docx?)$', ['/files/a.pdf', '/x.doc', '/x.docx', '/x.doc?y']],
  ['^/(en|de|fr)(/|$)', ['/en/docs', '/de', '/english']],
  ['/page/\\d+', ['/page/12', '/blog/page/3?x=1']],
  ['[?&]utm_[a-z]+=[^&]*', ['?utm_source=a&utm_medium=b', '?a=1&utm_x=']],
  ['\\b(?:\\d{1,3}\\.){3}\\d{1,3}\\b', ['192.168.0.1', 'ip 10.0.0.255 ok', '1.2.3']],
  ['#(?:[0-9a-f]{3}){1,2}\\b', ['#fff', 'color:#A1B2C3;', '#12345']],
  ['<([a-z][a-z0-9]*)\\b[^>]*>(.*?)</', ['<b>bold</b>', '<a href="x">y</a><i>z</i>']],
  ['"(?:[^"\\\\]|\\\\.)*"', ['say "hi \\"you\\"" ok', '""', '"open']],
  ['^\\s+|\\s+$', ['  trim me  ', '\t\n', 'x']],
  ['\\s*,\\s*', ['a , b,c ,  d', ',']],
  ['(a+)+$', ['aaaa', 'aaaa!', 'baaa']],
  ['(a|aa)+$', ['aaaaa', 'aaaab']],
  ['(.*)*x', ['xxx', 'abc', 'abcx']],
  ['\\w(?s:.*?)(b)', ['a b', 'a\\nbb', 'ab ab ab', 'bb']],
  ['<!--((?s:.*?))(-->)', ['<!-- a -->b', '<!--\\n--> <!---->', '<!-->']],
  ['(\\w+)\\s(\\w+)', ['hello world', 'John Smith x']],
  ['([A-Z])(?:[a-z]+)', ['Hello World', 'camelCaseWord']],
  ['\\p{Lu}\\p{Ll}+', ['Žalias Ąžuolas', 'Éa É']],
  ['[^\\x00-\\x7f]+', ['abc日本語def', 'é', '😀😀']],
  ['Mozilla/(\\d+)\\.(\\d+) \\(([^)]*)\\)', ['Mozilla/5.0 (X11; Linux x86_64) Gecko']],
  ['(?i)chrome|safari|firefox', ['Chrome/120 Safari/537', 'firefox']],
  ['^$', ['', 'a', '\n']],
  ['', ['', 'abc', '😀é']],
  ['\\b', ['ab cd', '', 'é']],
  ['(?m)^(.+)$', ['a\nb\nc', 'one\r\ntwo']],
  ['\\$(\\d+)(?:\\.(\\d\\d))?', ['$12.50', 'cost $7', '$.5']],
  ['(?:(?:a|b)|c)*d', ['abcabcd', 'abc', 'd']],
  ['x*', ['', 'aaa', 'xxaxx', '日x本']],
].map(([p, samples]) => ({ p, samples }));

const FLAG_LETTERS = 'gimsuyd';

export function randomFlags(rng) {
  let flags = '';
  for (const c of FLAG_LETTERS) {
    if (rng.chance(c === 'g' || c === 'y' ? 0.3 : c === 'u' ? 0.4 : 0.22)) flags += c;
  }
  if (rng.chance(0.03)) flags += rng.pick(['x', 'v', 'gg', 'G', ' ']);
  return flags;
}

const codePointSlice = (text, from, to) => chars(text).slice(from, to).join('');

/** One pattern plus a text maker. */
export function randomPattern(rng) {
  const grammar = makeGrammar(rng);
  let pattern;
  let sample;
  if (rng.chance(0.02)) {
    // enough groups for $10, $11 and for engines that pack few groups specially
    const parts = [];
    for (let n = 9 + rng.int(30); n > 0; --n) {
      const c = rng.pick(chars('abc.'));
      parts.push([`(${c})${rng.pick(['', '', '?', '*'])}`, c]);
    }
    pattern = parts.map((x) => x[0]).join('');
    sample = () => parts.map((x) => x[1]).join('');
  } else if (rng.chance(0.2)) {
    const real = rng.pick(REALISTIC);
    pattern = real.p;
    sample = () => rng.pick(real.samples);
  } else {
    const node = grammar.alternation(1 + rng.int(3));
    pattern = node.p;
    sample = node.s;
  }
  if (rng.chance(0.06)) {
    const at = rng.int(pattern.length + 1);
    const odd = rng.pick(ODD_SYNTAX);
    // an odd piece can split a surrogate pair of the pattern; toWellFormed keeps the rule "no lone
    // surrogates unless asked for"
    pattern = (pattern.slice(0, at) + odd + pattern.slice(at)).toWellFormed();
  }
  if (rng.chance(0.03)) {
    const at = rng.int(pattern.length + 1);
    pattern = (pattern.slice(0, at) + pattern.slice(at + 1)).toWellFormed();
  }

  const noise = (n) => {
    let text = '';
    for (; n > 0; --n) text += grammar.anyChar();
    return text;
  };
  const flipCase = (text) => {
    let out = '';
    for (const c of text) {
      if (!rng.chance(0.4)) out += c;
      else out += c === c.toLowerCase() ? c.toUpperCase() : c.toLowerCase();
    }
    return out;
  };
  const mutate = (text) => {
    const at = rng.int(chars(text).length + 1);
    const middle = rng.chance(0.5) ? grammar.anyChar() : '';
    return codePointSlice(text, 0, at) + middle + codePointSlice(text, at + rng.int(2));
  };
  const text = () => {
    const out = rng.weighted([
      [6, () => sample()],
      [10, () => noise(rng.int(5)) + sample() + noise(rng.int(5))],
      [6, () => sample() + sample() + noise(rng.int(3)) + sample()],
      [5, () => mutate(sample())],
      [4, () => flipCase(sample())],
      [5, () => noise(rng.int(12))],
      [1, () => ''],
      [2, () => `${noise(2)}\n${sample()}\n${sample()}`],
      // long texts, because engines switch strategy with size
      [0.7, () => noise(1 + rng.int(8)).repeat(1 + rng.int(800)) + sample() + noise(3)],
      [0.3, () => (sample() + noise(1)).repeat(1 + rng.int(300))],
    ])();
    return out.length > 60000 ? codePointSlice(out, 0, 20000) : out;
  };
  return { pattern, text };
}

// ---- inputs other than well-formed strings ---------------------------------------------------

const hex = (bytes) => Buffer.from(bytes).toString('hex');

const BAD_UTF8 = [
  '80',
  'bf',
  'c3',
  'c0af',
  'c1bf',
  'e0a0',
  'e2',
  'e282',
  'eda080',
  'edb080',
  'f0',
  'f09f',
  'f09f98',
  'f4908080',
  'f8888080',
  'fe',
  'ff',
  '00',
].map((x) => Buffer.from(x, 'hex'));

function randomBytes(rng, text, corrupt) {
  const bytes = [...Buffer.from(text)];
  if (corrupt) {
    for (let n = 1 + rng.int(3); n > 0; --n) {
      const at = rng.int(bytes.length + 1);
      if (rng.chance(0.7)) bytes.splice(at, 0, ...rng.pick(BAD_UTF8));
      else if (rng.chance(0.5)) bytes.splice(at, 1);
      else bytes.length = at; // a text cut in the middle of a character
    }
  }
  return bytes;
}

const BINARY_KINDS = [
  [10, 'Buffer'],
  [2, 'Uint8Array'],
  [2, 'OffsetView'],
  [1, 'Uint16Array'],
  [1, 'DataView'],
  [1, 'ArrayBuffer'],
  [1, 'SharedArrayBuffer'],
];

export const str = (v) => ({ k: 'string', v });
const binary = (rng, text, corrupt) => ({
  k: rng.weighted(BINARY_KINDS),
  v: hex(randomBytes(rng, text, corrupt)),
});

const WEIRD = [
  { k: 'undefined' },
  { k: 'null' },
  { k: 'number', v: 42 },
  { k: 'number', v: -1.5 },
  { k: 'boolean', v: true },
  { k: 'symbol' },
  { k: 'plain' },
  { k: 'throwing' },
  { k: 'missing' },
];

const addSurrogate = (rng, text) => {
  const at = rng.int(text.length + 1);
  return text.slice(0, at) + rng.pick(['\ud83d', '\ude00', '\ud800', '\udfff']) + text.slice(at);
};

function randomText(rng, makeText, options) {
  return rng.weighted([
    [
      78,
      () => str(options.surrogates && rng.chance(0.5) ? addSurrogate(rng, makeText()) : makeText()),
    ],
    [8, () => binary(rng, makeText(), false)],
    [8, () => binary(rng, makeText(), true)],
    [2, () => ({ k: 'String', v: makeText() })],
    [2, () => ({ k: 'toString', v: makeText() })],
    [2, () => rng.pick(WEIRD)],
  ])();
}

// ---- operations ------------------------------------------------------------------------------

const TEMPLATE_PARTS =
  "$1 $2 $3 $10 $11 $01 $0 $00 $9 $99 $& $` $' $$ $$$ $ $<x> $<y> $<name> $<é> $<nope> $<> $< < > x é 😀 - $a $é"
    .split(' ')
    .concat(' ');

function randomTemplate(rng) {
  let text = '';
  for (let n = rng.int(5); n > 0; --n) text += rng.pick(TEMPLATE_PARTS);
  return text;
}

const USE_BUFFERS = [
  { k: 'missing' },
  { k: 'missing' },
  { k: 'missing' },
  { k: 'boolean', v: true },
  { k: 'boolean', v: true },
  { k: 'boolean', v: false },
  { k: 'number', v: 1 },
  { k: 'number', v: 0 },
  { k: 'string', v: '' },
  { k: 'string', v: 'yes' },
  { k: 'null' },
  { k: 'plain' },
];

function randomReplacer(rng) {
  return rng.weighted([
    [10, () => str(randomTemplate(rng))],
    [2, () => binary(rng, randomTemplate(rng), rng.chance(0.3))],
    [1, () => rng.pick(WEIRD)],
    [
      8,
      () => ({
        k: 'function',
        returns: rng.weighted([
          [8, { k: 'echo' }], // returns <argument 0>, so that the matched text is in the result too
          [3, str(rng.pick(['', '$1', '$&', 'é😀', 'x']))],
          [1, str('a\0b')],
          [2, binary(rng, 'é$1', rng.chance(0.3))],
          [2, rng.pick(WEIRD)],
        ]),
        useBuffers: rng.pick(USE_BUFFERS),
      }),
    ],
  ])();
}

// Infinity and values above 2^31 are left out: the original casts them with undefined behaviour,
// so its answer depends on the CPU.
const ODD_INDEXES = [
  { k: 'number', v: -1 },
  { k: 'number', v: 1.7 },
  { k: 'number', v: 0.5 },
  { k: 'number', v: 1000 },
  { k: 'number', v: 2147483647 },
  { k: 'NaN' },
  { k: 'string', v: '2' },
  { k: 'undefined' },
  { k: 'null' },
  { k: 'toString', v: '1' },
];

function randomIndex(rng, textLength) {
  if (rng.chance(0.2)) return rng.pick(ODD_INDEXES);
  return { k: 'number', v: rng.chance(0.5) ? rng.int(4) : rng.int(textLength + 2) };
}

const LIMITS = [
  { k: 'missing' },
  { k: 'missing' },
  { k: 'number', v: 0 },
  { k: 'number', v: 1 },
  { k: 'number', v: 2 },
  { k: 'number', v: 3 },
  { k: 'number', v: 100 },
  { k: 'number', v: 1.5 },
  { k: 'number', v: 0.5 },
  { k: 'string', v: '2' },
  { k: 'undefined' },
  { k: 'null' },
];

const METHODS = [
  [10, 'exec'],
  [6, 'test'],
  [6, 'match'],
  [4, 'search'],
  [8, 'replace'],
  [6, 'split'],
  [5, 'matchAll'],
  [2, 'String.match'],
  [2, 'String.search'],
  [2, 'String.replace'],
  [2, 'String.replaceAll'],
  [2, 'String.split'],
  [2, 'String.matchAll'],
];

function randomOperations(rng, makeText, options) {
  const texts = [];
  for (let n = 1 + rng.int(3); n > 0; --n) texts.push(randomText(rng, makeText, options));
  const length = (text) => (typeof text.v === 'string' ? text.v.length : 4);
  const ops = [];
  for (let n = 1 + rng.int(6); n > 0; --n) {
    const text = rng.pick(texts);
    if (rng.chance(0.15)) {
      ops.push({ op: 'lastIndex=', value: randomIndex(rng, length(text)) });
      continue;
    }
    const op = { op: rng.weighted(METHODS), text };
    if (op.op.includes('eplace')) op.replacer = randomReplacer(rng);
    if (op.op.includes('plit')) op.limit = rng.pick(LIMITS);
    // Repeat one call so that the lastIndex chain of g and y is followed to its end.
    if ((op.op === 'exec' || op.op === 'test') && rng.chance(0.4)) op.times = 2 + rng.int(5);
    ops.push(op);
  }
  // Engines may compile a pattern after many calls; make them do it, then compare again.
  if (rng.chance(0.12)) {
    const first = { op: rng.pick(['exec', 'test', 'search', 'match']), text: texts[0], times: 70 };
    ops.splice(rng.int(ops.length + 1), 0, first);
    ops.push({ op: 'lastIndex=', value: { k: 'number', v: 0 } });
    for (const text of texts) ops.push({ op: first.op, text });
  }
  return ops;
}

// ---- whole cases -----------------------------------------------------------------------------

function patternValue(rng, pattern) {
  return rng.weighted([
    [70, () => str(pattern)],
    [7, () => binary(rng, pattern, rng.chance(0.15))],
    [
      8,
      () => ({
        k: 'RegExp',
        v: pattern,
        f: randomFlags(rng).replace(/[^gimsuyd]|(.)(?=.*\1)/g, ''),
      }),
    ],
    [8, () => ({ k: 'RE2', v: pattern, f: randomFlags(rng) })],
    [1, () => ({ k: 'String', v: pattern })],
    [1, () => rng.pick(WEIRD)],
  ])();
}

function flagsValue(rng) {
  return rng.weighted([
    [70, () => str(randomFlags(rng))],
    [20, () => ({ k: 'missing' })],
    [5, () => binary(rng, randomFlags(rng), false)],
    [2, () => rng.pick(WEIRD)],
  ])();
}

function setCase(rng, options) {
  const makers = [];
  for (let n = rng.chance(0.05) ? 30 + rng.int(100) : rng.int(6); n >= 0; --n) {
    makers.push(randomPattern(rng));
  }
  // One odd pattern makes the whole constructor fail, so most sets keep only patterns V8 accepts
  // too. That is a filter for the generator, the engines never see a RegExp because of it.
  const keepAll = rng.chance(0.05);
  const patterns = makers.filter(({ pattern }) => {
    if (keepAll) return true;
    try {
      new RegExp(pattern.replace(/\(\?P</g, '(?<'));
      return true;
    } catch {
      return false;
    }
  });
  const shared = randomFlags(rng).replace(/[^gimsuyd]|(.)(?=.*\1)/g, '');
  const plain = rng.chance(0.75);
  const specs = patterns.map(({ pattern }) => {
    if (plain) return str(pattern);
    const value = patternValue(rng, pattern);
    if ('f' in value && rng.chance(0.8)) value.f = shared;
    return value;
  });
  if (rng.chance(0.02)) specs.push(rng.pick(WEIRD.filter((x) => x.k !== 'missing')));
  const texts = [];
  for (let n = 1 + rng.int(4); n > 0; --n) {
    const maker = makers[rng.int(makers.length)];
    texts.push(randomText(rng, maker.text, options));
  }
  const setOptions = rng.weighted([
    [5, { k: 'missing' }],
    [1, { k: 'undefined' }],
    [1, { k: 'null' }],
    [1, str(rng.pick(['start', 'both', 'unanchored', 'start', 'nope']))],
    [
      6,
      {
        k: 'options',
        anchor: rng.chance(0.04)
          ? rng.pick(['bad', '', 1, {}])
          : rng.pick([undefined, null, 'unanchored', 'start', 'start', 'both', 'both']),
        maxMem: rng.chance(0.06)
          ? rng.pick([0, -1, 1.5, '9', true, 2 ** 53])
          : rng.pick([undefined, undefined, null, 16777216, 8388608]),
      },
    ],
  ]);
  const flags = rng.weighted([
    [5, str(rng.chance(0.9) ? shared : randomFlags(rng))],
    [4, { k: 'missing' }],
    [1, binary(rng, shared, false)],
    [0.5, rng.pick(WEIRD)],
  ]);
  return {
    type: 'set',
    list: rng.weighted([
      [20, 'array'],
      [3, 'generator'],
      [2, 'Set'],
      [1, 'iterable-string'],
      [0.5, 'not-iterable'],
    ]),
    patterns: specs,
    flags,
    options: setOptions,
    withNew: rng.chance(0.85),
    texts,
  };
}

function lengthCase(rng, options) {
  const { text } = randomPattern(rng);
  const value = randomText(rng, text, options);
  return { type: 'length', value: rng.chance(0.5) ? binary(rng, text(), true) : value };
}

export function makeCase(seed, index, options) {
  const rng = makeRng(seed, index);
  const type = rng.int(100);
  if (type < 8) return setCase(rng, options);
  if (type < 10) return lengthCase(rng, options);
  const { pattern, text } = randomPattern(rng);
  return {
    type: 'regex',
    pattern: patternValue(rng, pattern),
    flags: flagsValue(rng),
    withNew: rng.chance(0.85),
    ops: randomOperations(rng, text, options),
  };
}
