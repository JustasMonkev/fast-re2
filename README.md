# fast-re2

A drop-in replacement for [`re2`](https://www.npmjs.com/package/re2) (node-re2 1.27.0), written in plain JavaScript.

Regular expressions that come from users can hang a Node.js process, because `RegExp` backtracks. `re2` solves
that with Google's RE2 in a native addon. `fast-re2` gives the same API, the same syntax and the same answers
without native code: nothing is compiled or downloaded when it is installed, it has no dependencies, and the same
files work on every system.

## Install

```sh
npm install fast-re2
```

Node.js 22 or newer.

## Use

```js
const RE2 = require('fast-re2');
// or: import RE2 from 'fast-re2';

const re = new RE2('(\\w+)@(\\w+)\\.com', 'g');
re.test('joe@example.com'); // true
'joe@example.com'.replace(re, '$2'); // 'example'

// Many patterns at once
const set = new RE2.Set(['^/admin', '\\.pdf$', '/logout'], 'i');
set.match('/admin/report.pdf'); // [0, 1]
```

To move from `re2`, change the name in `package.json` and in the import. Everything in the
[documentation of node-re2](https://github.com/uhop/node-re2#readme) applies: flags, named groups, the `String`
methods, `Buffer` support, `RE2.Set`, `RE2.unicodeWarningLevel`, `RE2.getUtf8Length()` and
`RE2.getUtf16Length()`. Type definitions are included. Like RE2, it has no backreferences and no lookaround.

## Speed

<!-- bench:begin -->

In a process that has warmed up, fast-re2 is typically 5 to 10 times as fast as `re2` on short strings: log lines,
URLs, lines of a snapshot. In a process that has just started it is slower, and there are kinds of work in which it
gains little or nothing.

`npm run bench` measures 212 rows. This is the result on an Apple M4 Pro with Node.js v26.5.0 and re2 1.27.0. The median
row is **5.9 times** as fast, and so is the geometric mean. It is 5.8 without the best and the worst tenth of the
rows. 129 rows are at least 5 times as fast, 16 are slower.

| Group                      | Rows | Geometric mean | Median | Lowest | Highest |
| -------------------------- | ---: | -------------: | -----: | -----: | ------: |
| test, short lines          |   12 |           7.5x |   7.7x |   3.0x |   19.3x |
| exec, short lines          |   10 |          10.7x |  12.0x |   3.3x |   17.2x |
| match, matchAll, search    |    9 |          10.5x |  10.8x |   5.4x |     27x |
| replace, split             |   11 |           6.9x |   6.5x |   4.0x |   15.5x |
| URL exclusion lists        |   10 |           9.5x |   9.5x |   6.9x |   11.9x |
| compile once, test N lines |   18 |           7.3x |   7.0x |   5.4x |   10.6x |
| patterns without a literal |   12 |           7.5x |   8.8x |   2.9x |   17.4x |
| non-ASCII text             |    8 |           9.3x |  10.5x |   3.5x |   17.5x |
| long text                  |   25 |          11.7x |   8.4x |   2.0x |    302x |
| lines of a long text (gm)  |   10 |           4.7x |   7.6x |   0.9x |   10.9x |
| state-heavy searches       |    8 |           1.1x |   0.9x |   0.3x |    8.8x |
| same string again          |    7 |           4.0x |   3.1x |   1.8x |   18.6x |
| Buffers                    |   13 |           2.3x |   2.0x |   1.0x |    6.1x |
| RE2.Set                    |   15 |           3.5x |   4.5x |   1.1x |    6.7x |
| 500 patterns in turn       |    1 |           4.7x |   4.7x |   4.7x |    4.7x |
| compile only               |    9 |          10.5x |   6.3x |   4.6x |    307x |
| compile + first match      |    9 |           5.8x |   4.0x |   1.9x |    179x |
| compile + 10 texts         |    1 |           2.7x |   2.7x |   2.7x |    2.7x |
| ReDoS patterns             |   16 |           8.5x |   2.5x |   0.7x |   2277x |
| cold process               |    6 |           0.5x |   0.4x |   0.3x |    1.6x |
| package load               |    2 |           0.3x |   0.3x |   0.3x |    0.3x |

<!-- bench:end -->

To run it or `npm run fuzz`, install `re2` first. It is not a dependency, not even for development:

```sh
npm install --no-save re2@1.27.0
npm explore re2 -- npm run install # npm 12 does not do this by itself
```

Both engines get the same texts, and their answers are compared as well.

Where it is not faster:

- **The start of a process.** Loading the package takes about 6 ms instead of 2 ms, once, and the first calls
  are slow because V8 has not compiled the JavaScript yet. The first pattern tested on 50 lines takes 1 to 2 ms
  instead of 0.1 ms. How long it takes until `re2` is overtaken, loading not counted, depends on the work: with 50
  lines for each new pattern 200 to more than 300 patterns, with 500 lines 20 to 200. A script that runs for a few
  milliseconds is better off with `re2`.
- **Many patterns, each used rarely.** With 500 patterns that take turns, the first call of each takes about 7 times as
  long as in `re2`, the next nine about as long, and calls 11 to 100 about 2.6 times as long. After that fast-re2 is
  ahead.
- **`Buffer`s.** A `test()` on a short one runs at 0.6 to 1.3 times the speed of `re2`, all in all it is 2 times.
- **Searches that have to look at every character of a long text**, or that go through many states of the automaton, such
  as `(\w+ ){3}failed` or `[0-9a-f]{32}|[0-9a-f]{40}`: 0.3 to 1.3 times the speed of `re2`, which has a tight loop in
  C++ for them.
- **Building a `RE2.Set`** takes about as long.
- **Patterns close to the size limit**, which compile to ten thousand instructions or more, such as `\p{Latin}{815,}`.
  The first search with one can take a quarter of a second, where `re2` needs 15 to 50 ms. Searches can take 5 to 20
  times as long as in `re2` when the text does match for long stretches, and `replace()` with groups 3 times. The time
  still grows only with the length of the text.

## How the time stays linear

No pattern is ever given to `RegExp`. A pattern is parsed by a port of RE2's parser and then run by automata:

1. A lazy DFA reads the text once and finds out whether and where there is a match. Its states are built when they
   are needed and kept in a cache of limited size.
2. Groups are found by a second DFA that runs back from the end of the match, or by an NFA simulation when that
   would need too much memory.
3. Patterns that are used often get their own JavaScript function. Such a function counts its steps. When it has
   wasted more than a fixed multiple of the length of the text, or in a later search of the same text of the distance
   it got, it stops and the DFA answers instead.

Before that, `test()` on texts of up to 4096 characters takes a shortcut for new patterns: a bit mask of up to 32
active positions, updated once per character. It needs next to no preparation. When a pattern does not fit, the
mask answers for a simpler one that matches more, and the automata check what it lets through.

The time of every search is therefore bound by the length of the text times the size of the pattern. As in `re2`,
the size is limited: larger patterns are refused with the same `SyntaxError`.

This is a promise about one search. `replace()`, `split()`, `match()` with the flag `g`, `matchAll()` and `exec()`
loops search once for every match, and each of these searches may have to read to the end of the text. With a
pattern like `a.*[0-9]|a` on `'a'.repeat(n)` the time grows with n², here and in `re2`. If both the pattern and a
long text come from users, use `test()`, `search()` or a single `exec()`, or limit the length of the text.

### Generated code

The functions of step 3 are made with `new Function`, from the parsed pattern. What comes from the pattern gets into
them only as a number or as a string literal written by `JSON.stringify`. To do without them, set the environment variable `FAST_RE2_CODEGEN=0`. They are also left out when Node
runs with `--disallow-code-generation-from-strings`. The answers are the same, but searches are slower.

## Differences from re2

Found by comparing both on many millions of random patterns and texts:

- **Lone surrogates.** A JavaScript string can contain half of a surrogate pair. `re2` then silently drops
  characters from the end of the text, so a match there is missed. Here a lone surrogate counts as one U+FFFD and
  the whole text is searched, and the same goes for one in a pattern. `replace()` and `split()` keep lone surrogates
  they do not touch.
- **Nesting.** Groups can be nested 250 deep. Beyond that the pattern is refused with a `SyntaxError`, and so are
  more than 100 alternatives that each begin with the one before, as in `a|aa|aaa|…`. (A `RE2.Set` takes any number
  of such patterns.)
- **`lastIndex` inside a surrogate pair.** Both continue behind the pair, but the results of `re2` then also
  depend on when the garbage collector runs.
- **`RE2.Set` near its memory limit.** RE2's memory use is computed, not measured. For sets that need nearly all of
  `maxMem` (in tests up to a fifth less or more), one of the two may refuse what the other accepts.
- **Patterns given as binary data that is not UTF-8** are refused by both, but the message can differ. A
  surrogate pair encoded as six bytes (CESU-8) is taken for the character it stands for.
- **`lastIndex` is an accessor** of every object. `console.log(re)` shows it as `[Getter/Setter]`, it is `undefined`
  through a `Proxy`, and it cannot be assigned on an object made with `Object.create(re)`.
  A subclass must not declare a field of that name, which would hide the real one.
- **`sources` of a `RE2.Set`** is the same array each time, not a new copy.
- **`RE2.unicodeWarningLevel`** is also an accessor, and every worker thread has its own.
- **A replacer function that uses the object it was called for** gets the right offsets. `re2` then counts some of
  them in bytes.
- **Strings of more than about 180 to 530 million characters** (it depends on the characters) cannot be searched with
  patterns that contain `\C`. Use a `Buffer`, whose size is not limited.

## Development

```sh
npm test            # unit tests, including those of node-re2; nothing to install
npm run test:types  # type tests
npm run fuzz        # random comparison with the installed re2; see tests/fuzz/differential.mjs
npm run bench
```

## License

BSD-3-Clause. Parts are ported from [node-re2](https://github.com/uhop/node-re2) and
[RE2](https://github.com/google/re2); see [LICENSE](LICENSE).
