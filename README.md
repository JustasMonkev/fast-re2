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

Node.js 24.15 or newer, except 25.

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

On an Apple M4 Pro running Node.js 26.15.1, the geometric mean speedup over `re2` 1.27.0
was **13.4x** across 212 benchmark cases. The median was **12.0x**. These numbers describe
this workload, not a minimum speedup for every pattern.

| Selected workloads                        | Cases | Geometric mean vs. re2 |
| ----------------------------------------- | ----: | ---------------------: |
| test, short lines                         |    12 |                  10.8x |
| exec, short lines                         |    10 |                  15.9x |
| replace, split                            |    11 |                  11.7x |
| URL exclusion (auditSite)                 |    10 |                  11.5x |
| browser_find (compile once, test N lines) |    18 |                  12.5x |
| long text                                 |    25 |                  18.0x |
| state-heavy searches                      |     8 |                   9.9x |
| Buffers                                   |    13 |                   5.0x |
| RE2.Set                                   |    15 |                   7.4x |
| compile + first match                     |     9 |                  18.3x |
| cold process                              |     6 |                   1.9x |
| package load                              |     2 |                   2.1x |

These results use the [benchmark harness](https://github.com/JustasMonkev/fast-re2/tree/cbe3725d2c0f6606c5344c7d78cb227ad5f74355/bench)
in `--quick` mode: one process per engine per group, with a 40 ms target per timed case.
The harness compares answers before timing warmed-up calls. Cold-process and package-load
cases use fresh Node.js processes.
Large counted repetitions and patterns that visit many automaton states can still be expensive.
Measure your own patterns and inputs when choosing an engine.

## How the time stays linear

The engine chooses a search strategy based on the pattern:

1. Simple patterns can use literal searches or a native `RegExp`. For more complex patterns, the parser
   builds a syntax tree and checks whether the native engine can search without unbounded backtracking.
2. Specialized scanners handle runs of characters, delimiters, line boundaries and anchors. For example,
   `a.*[bc]` can skip lines with no possible suffix rather than searching to the end from every `a`.
3. The general fallback is a lazy DFA with a bounded state cache. A reverse search or an NFA simulation
   recovers capture groups when needed. `RE2.Set` can search many patterns with one DFA.

The engine loads the same packed Unicode ranges on every Node.js version. It decodes individual tables
as needed, rather than reconstructing them by testing the host's Unicode properties.

The linear-time guarantee applies to one search with a fixed pattern. `replace()`, `split()`, global
`match()`, `matchAll()`, `exec()` and `test()` loops search once for every match, and each search may
read on after its match to look for a longer one. On strings, once the DFA has done so in vain for as
long as the rest of the text, it reads the rest backward to learn where another match can still
follow, and later searches stop where none can. For example, `/\*[\s\S]*?\*/|[/*]` and
`a(?:a{9})*b|a` then take linear time in a loop.

This does not guarantee linear time for every loop. A Buffer can change between two calls of `exec()`
or `test()`, so these compare the rest of it with a copy each time, or search it again if it is longer
than 16 MB. Patterns that repeat something that can be empty at least twice, and that are large with
all required copies written out, such as `(?:\w*,?){100,}!|\w`, still read on to choose their match. If
both the pattern and a long text come from users, use `test()`, `search()` or a single `exec()`, or
limit the length of the text.

### Generated code

Some specialized scanners use `new Function` to generate JavaScript from the parsed pattern.
Pattern data enters the generated code only as numbers or strings escaped with `JSON.stringify`.
To disable generated scanners, set `FAST_RE2_CODEGEN=0` or run Node with
`--disallow-code-generation-from-strings`. This does not disable native `RegExp` searches.

## Differences from re2

Found by comparing both on many millions of random patterns and texts:

- **Lone surrogates.** A JavaScript string can contain half of a surrogate pair. `re2` then silently drops
  characters from the end of the text, so a match there is missed. Here a lone surrogate counts as one U+FFFD and
  the whole text is searched, and the same goes for one in a pattern. `replace()` and `split()` keep lone surrogates
  they do not touch, except with a replacer that has `useBuffers` and for patterns that are matched as bytes (`\C`,
  and some with `\B`).
- **Nesting.** Groups can be nested 250 deep. Beyond that the pattern is refused with a `SyntaxError`, and so are
  more than 100 alternatives that each begin with the one before, as in `a|aa|aaa|…`. (A `RE2.Set` takes some
  hundreds of such patterns, `re2` thousands.)
- **`lastIndex` inside a surrogate pair.** Both continue behind the pair, but the results of `re2` then also
  depend on when the garbage collector runs.
- **`RE2.Set` near its memory limit.** RE2's memory use is computed, not measured. For sets that need nearly all of
  `maxMem` (in tests up to a fifth less or more), one of the two may refuse what the other accepts.
- **Patterns given as binary data that is not UTF-8** are refused by both, but the message can differ. A
  surrogate pair encoded as six bytes (CESU-8) is taken for the character it stands for.
- **Repeated groups that can be empty.** For `(?:|a+)*` and the like, what `re2` matches depends on what
  stands before the group: `(?:|a+)*` matches nothing of `aa`, but `((?:|a+)*)` all of it. Here both match nothing.
- **Classes with both `[:alpha:]` and a property that RE2 does not know**, as in `[[:digit:]\p{ASCII}]`, work here.
  `re2` closes such a class too early.
- **`RegExp.$1` to `$9`, `RegExp.lastMatch`** and the like can change, because some searches use a native `RegExp`.
- **Stricter types.** In TypeScript an `RE2` is not a `RegExp`, because it has no `compile()`, and the pieces of
  `split()` can be `undefined`, as those of a group that did not match are. Code that compiled with `re2` may need a
  cast: `re as unknown as RegExp`, `text.split(re) as string[]`.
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
npm install
npm test            # unit tests, including those of node-re2
npm run test:types  # type tests
npm run npm-publish # runs both, then publishes
```

`npm run fuzz` compares the answers with those of `re2` on random patterns, see `tests/fuzz/differential.mjs`. It needs
`re2`, which is not a dependency:

```sh
npm install --no-save re2@1.27.0
npm explore re2 -- npm run install # npm 12 does not do this by itself
npm run fuzz
```

## License

BSD-3-Clause. Parts are ported from [node-re2](https://github.com/uhop/node-re2) and
[RE2](https://github.com/google/re2); see [LICENSE](LICENSE).
