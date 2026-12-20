# Rattle experiment for fast-re2

This is an opt-in **source experiment**, not the package build. It targets the
checkout with the failed-suffix, run-window and literal-span changes. It creates
a separate directory, not an in-place replacement. No new dependency is needed
to run fast-re2.

## What runs

- `kernels.rt` contains the DFA checkpoint replay, character-window skip and
  early answer, ASCII classification, plain-literal rejection, simple-pattern
  and Set span scans, and the optional-atom rule.
- The [Rattle reference front end](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/reference)
  runs through AnTT. These are freestanding scalar functions, in a module in
  the first crate, with no standard library. The driver calls `compile_crate`
  and only emits functions for an accepted crate.
- `Emit.antt` walks the parsed bodies of those items to produce JavaScript.
  This custom emitter is **not** Rattle's native backend. It only covers this
  small subset (bounded integer indices, booleans, branches, loops, host reads).
  No overflow or general Rust semantics are emulated. The build evaluates the
  classifier to generate the ASCII table. The other functions are specialized
  into the host by `build.mjs`, including inlining reads and the window exits.
  JavaScript owns storage, strings, case folding, regex dispatch, result
  construction and the remaining engine. V8 executes the benchmark, not an
  x86-64 Linux binary. Use only this trusted source with the build script.
- The AnTT checks in `laws/src` prove abstract properties: a deterministic
  rejected suffix can be reused, a failed window can be skipped, and batching
  a literal span commutes with per-unit folding and dropping the optional
  final atom. They do **not** verify the Rattle implementation, emitter, JS
  bindings or the complete engine. The reference compiler doesn't check
  contracts or borrows.

## Reproduce

From the repository root with Node 26, a shell with tar, Git, and
Cargo installed. Rattle's official native backend requires x86-64 Linux; this
experiment used its portable reference front end instead.

```sh
work=$(mktemp -d)
git clone --filter=blob:none --no-checkout https://github.com/anthropics/rattle "$work/rattle"
git -C "$work/rattle" sparse-checkout init --cone
git -C "$work/rattle" sparse-checkout set antt rattle
git -C "$work/rattle" checkout 3237c1496bb7566637d2bacf51c67d8c984d4e56
(cd "$work/rattle/antt" && cargo +stable build -p antt --locked)
node experiments/rattle/build.mjs "$work/rattle" . "$work/generated"
cp -R tests "$work/generated/"
(cd "$work/generated" && node tests/run.mjs)
node tests/fuzz/differential.mjs "$work/generated/re2.js" --original ./re2.js --seed 44 --cases 100000 --surrogates --no-shrink
git archive cbe3725d2c0f6606c5344c7d78cb227ad5f74355 bench/compare.mjs bench/workloads.mjs tests/fuzz/generate.mjs | tar -xf - -C "$work"
(cd "$work" && npm install --no-save --package-lock=false re2@1.27.0)
node "$work/bench/compare.mjs" "$work/generated/re2.js" --quick --out "$work/native.json"
node "$work/bench/compare.mjs" "$work/generated/re2.js" --quick --original ./re2.js --out "$work/direct.json"
node experiments/rattle/coverage.mjs "$work/generated" "$work/bench/workloads.mjs" "$work/coverage.json"
```

The optional `ANTT` environment variable selects a prebuilt AnTT executable.
The build script uses source anchors specific to this revision. If those change,
update and retest the specializations rather than assuming the output is valid.

The comparison uses geometric means of all 212 per-case median timing ratios.
Coverage uses a different, instrumented copy: setup, four warm-up rounds, and
16 further inputs per regular workload. The six cold-process and two load cases
aren't instrumented. Coverage measures calls, **not** the fraction of time
spent in the kernels. The final repeated-suffix input is a positive control
outside the suite.

## Observed result before rebasing onto dd8d5cf

Both builds used the optimization changes on top of `5befd60`. On an Apple M4
Pro with Node 26.15.1, the generated build measured **13.40×** geometric mean
vs. native re2 1.27.0, with an 11.98× median. The handwritten version measured
13.56× in a separate run. Direct comparisons against handwritten JS gave
0.99× and 1.01×. The first partly overlapped a toolchain build; the second was
after it finished. Neither shows a clear advantage for the generated code.

After warm-up, 56 of 204 sampled regular cases entered at least one generated
path. If those exact 56 cases became 40× faster end to end and every other
case stayed fixed, the overall geometric mean would be only
13.40 × 40^(56/212) ≈ 35.5×. This is a hypothetical scenario, not a bound on
other designs.
