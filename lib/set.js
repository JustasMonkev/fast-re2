'use strict';
// Many patterns at once: which of them match somewhere in a text? One DFA follows all of them.
const {
  NOMATCH,
  EMPTY,
  CAT,
  ALT,
  EOT,
  BYTE,
  NWB,
  MATCHED,
  NEVERCAP,
  Node,
  leaf,
  tree,
  contains,
  nullable,
} = require('./ast.js');
const { parse } = require('./parse.js');
const { coalesce, simplify } = require('./simplify.js');
const { Alphabet, E_BOL, E_BOT, C_BOT, AT_END, kindFwd, ctxFwd, holds } = require('./alphabet.js');
const { Prog, I_FAIL, I_ALT, I_EMPTY, I_MATCH } = require('./prog.js');
const { keyOf, listIn } = require('./dfa.js');
const { Matcher } = require('./matcher.js');
const { BufferMatcher } = require('./buffer-matcher.js');
const { alternation } = require('./factor.js');
const { flagBits, hugeAlphabet } = require('./pattern.js');
const { MAX_CARRIER, toBytePattern, textCarrier } = require('./bytes.js');
const { setTooLarge } = require('./size.js');
const scan = require('./scan.js');

// A table entry is 0 when not built yet, the next state when positive, else ~(next state * 4 + bits).
const HIT = 1; // some patterns have matched now; H says which
const START = 2; // no match is under way, so the scanner may skip ahead

const NONE = [];
const SOME = [-1]; // a result when only its existence is asked for
const DONE = -1; // instead of a state
const CHUNK = 1 << 20; // Buffers that are too long for a string are read in pieces of this size

// Insertion sort; results are nearly always tiny.
function sort(list) {
  if (list.length > 32) return list.sort((a, b) => a - b);
  for (let i = 1; i < list.length; i++) {
    const v = list[i];
    let j = i;
    for (; j > 0 && list[j - 1] > v; j--) list[j] = list[j - 1];
    list[j] = v;
  }
  return list;
}

const grow = (a) => {
  const bigger = new Int32Array(a.length * 2);
  bigger.set(a);
  return bigger;
};

/**
 * The DFA of a set. Only the existence of matches matters, so a state is an unordered set of instructions.
 * What a search from scratch adds at every position is the same for all states; it is kept apart, in the
 * "base", which keeps the states of large sets small.
 */
class SetDFA {
  /**
   * @param {Prog} prog  compiled from a list of trees
   * @param {number} patterns  how many
   * @param {boolean} anywhere  matches may start at any position, not only at 0
   * @param {number} limit  for the cache, in bytes
   * @param {{text: Function}|null} next  finds the next possible start of a match
   */
  constructor(prog, patterns, anywhere, limit, next) {
    prog.A.build();
    this.p = prog;
    this.A = prog.A;
    this.anywhere = anywhere;
    this.scan = next === null ? null : next.text;
    this.skips = 0; // calls of the scanner, and the units it passed over
    this.skipped = 0;
    this.W = prog.A.K + 1;
    this.limit = Math.max(limit, this.W * 8 * 4);
    this.changing = false; // as in dfa.js
    this.seen = new Uint32Array(prog.n);
    this.gen = 0;
    this.base = [null, null, null, null, null]; // by context
    this.baseSteps = new Map(); // context * W + class -> {roots, hits}
    this.hits = []; // of the last step
    this.result = NONE;
    this.merged = false; // result is an array of our own, not one of hitLists
    this.runs = 0;
    this.marks = new Float64Array(patterns); // the last run that found a pattern
    this.reset();
  }

  reset() {
    this.changing = true;
    this.T = new Int32Array(Math.max(this.W * 8, 256));
    this.H = null; // as large as T: index into hitLists
    this.hitLists = [];
    this.hitMap = new Map();
    this.next = this.W;
    this.units = 0;
    // Per state: its instructions, without those of the base, and what precedes it, as long as that can matter
    this.keys = [keyOf(0, [])];
    this.map = new Map();
    this.starts = new Int32Array(5).fill(-1); // by context
    this.startHits = [NONE, NONE, NONE, NONE, NONE];
    this.changing = false;
  }

  // The instructions reached from the roots without reading anything. Patterns that match go to hits.
  // nx = -1: what follows is not known yet, so assertions that look ahead stay in the list.
  closure(roots, ctx, nx, hits) {
    const { op, x, y } = this.p;
    const seen = this.seen;
    const stack = roots.slice();
    const out = [];
    if (++this.gen > 0xfffffff0) {
      seen.fill(0);
      this.gen = 1;
    }
    const gen = this.gen;
    while (stack.length > 0) {
      let id = stack.pop();
      while (seen[id] !== gen) {
        seen[id] = gen;
        const o = op[id];
        if (o === I_ALT) {
          stack.push(y[id]);
          id = x[id];
        } else if (o === I_EMPTY) {
          if (nx === -1 && y[id] !== E_BOL && y[id] !== E_BOT) {
            out.push(id);
            break;
          }
          if (!holds(y[id], ctx, nx)) break;
          id = x[id];
        } else {
          if (o === I_MATCH) hits.push(y[id]);
          else if (o !== I_FAIL) out.push(id);
          break;
        }
      }
    }
    return out;
  }

  // What a search that starts in context ctx begins with.
  baseFor(ctx) {
    if (this.base[ctx] !== null) return this.base[ctx];
    const hits = [];
    const list = this.closure([this.p.start], ctx, -1, hits);
    const inside = new Uint8Array(this.p.n);
    for (const id of list) inside[id] = 1;
    const plain = ctx === 0 ? null : this.baseFor(0);
    const special = // the context makes a difference
      list.some((id) => this.p.op[id] === I_EMPTY) ||
      (plain !== null &&
        (hits.length !== plain.hits.length ||
          list.length !== plain.list.length ||
          list.some((id) => plain.inside[id] === 0)));
    return (this.base[ctx] = { list, hits, inside, special });
  }

  // Where the instructions in list lead on class k.
  advance(list, ctx, k, hits) {
    const { op, x, y } = this.p;
    const { K, member, kflags } = this.A;
    if (list.some((id) => op[id] === I_EMPTY))
      list = this.closure(list, ctx, k === K ? AT_END : kflags[k], hits);
    const roots = [];
    if (k !== K)
      for (let i = 0; i < list.length; i++)
        if (member[y[list[i]] * K + k] === 1) roots.push(x[list[i]]);
    return roots;
  }

  baseStep(ctx, k) {
    const key = ctx * this.W + k;
    let r = this.baseSteps.get(key);
    if (r === undefined) {
      const hits = [];
      r = { roots: this.advance(this.baseFor(ctx).list, ctx, k, hits), hits };
      this.baseSteps.set(key, r);
    }
    return r;
  }

  // The state for a list without the instructions of the base.
  intern(list, ctx) {
    if (list.length === 0 && !this.anywhere) return 0;
    const op = this.p.op;
    let keep = this.anywhere && this.baseFor(ctx).special;
    for (let i = 0; i < list.length && !keep; i++) keep = op[list[i]] === I_EMPTY;
    if (!keep) ctx = 0;
    list.sort((a, b) => a - b);
    const key = keyOf(ctx, list);
    let s = this.map.get(key);
    if (s !== undefined) return s;
    this.changing = true;
    s = this.next;
    this.next += this.W;
    this.units += key.length;
    if (this.next > this.T.length) {
      this.T = grow(this.T);
      if (this.H !== null) this.H = grow(this.H);
    }
    this.map.set(key, s);
    this.keys.push(key);
    this.changing = false;
    return s;
  }

  /** The state a search is in at a position with context ctx when nothing is under way. */
  start(ctx) {
    const s = this.starts[ctx];
    return s >= 0 ? s : this.makeStart(ctx);
  }

  makeStart(ctx) {
    const hits = [];
    const list = this.anywhere ? [] : this.closure([this.p.start], ctx, -1, hits);
    this.startHits[ctx] = this.anywhere ? this.baseFor(ctx).hits : hits;
    return (this.starts[ctx] = this.intern(list, ctx));
  }

  // Builds T[s + k] and leaves the patterns that match in this.hits. May empty the cache; the returned value
  // is valid in either case.
  step(s, k) {
    const key = this.keys[s / this.W];
    const ctx = key.charCodeAt(0);
    const list = [];
    listIn(key, list);
    const hits = [];
    let roots = this.advance(list, ctx, k, hits);
    if (this.anywhere) {
      const b = this.baseStep(ctx, k);
      roots = roots.concat(b.roots);
      for (const h of b.hits) hits.push(h);
    }
    // Four bytes for an entry of T, two for a unit of the keys
    const full = (this.next + this.W) * 4 + this.units * 2 > this.limit;
    if (full) this.reset();
    let t = 0;
    let bits = 0;
    if (k !== this.A.K) {
      const after = this.A.kflags[k];
      let list = this.closure(roots, after, -1, hits);
      if (this.anywhere) {
        const b = this.baseFor(after);
        for (const h of b.hits) hits.push(h);
        list = list.filter((id) => b.inside[id] === 0);
        if (list.length === 0 && this.scan !== null) bits = START;
      }
      t = this.intern(list, after);
    }
    if (hits.length > 0) bits |= HIT;
    this.hits = hits;
    const v = bits === 0 && t !== 0 ? t : ~(t * 4 + bits);
    if (!full) {
      if (hits.length > 0) {
        if (this.H === null) this.H = new Int32Array(this.T.length);
        this.H[s + k] = this.hitList(hits);
      }
      this.T[s + k] = v;
    }
    return v;
  }

  hitList(hits) {
    const ids = [...new Set(hits)].sort((a, b) => a - b);
    const key = keyOf(0, ids);
    let id = this.hitMap.get(key);
    if (id === undefined) {
      this.changing = true;
      id = this.hitLists.length;
      this.hitLists.push({ ids, run: 0 });
      this.hitMap.set(key, id);
      this.units += key.length + 4 * ids.length;
      this.changing = false;
    }
    return id;
  }

  /**
   * Reads s, a string or a Buffer. With all = false: returns whether any pattern matches. Otherwise leaves the
   * numbers of the patterns that match in this.result, in ascending order; the array must not be changed.
   */
  run(s, all) {
    if (this.changing) this.reset();
    this.result = NONE;
    this.merged = false;
    this.runs++;
    if (this.scan !== null && this.skips >= 256) this.reviewScan();
    let st = this.start(C_BOT);
    const first = this.startHits[C_BOT];
    if (first.length > 0 && (!all || this.collect(first))) return true;
    if (st === 0) return this.finish();
    const n = s.length;
    if (typeof s === 'string') {
      let i = 0;
      if (this.scan !== null) {
        i = this.skip(s, 0);
        if (i < 0) i = n;
        if (i > 0) st = this.start(ctxFwd(s, i));
        if (i === n && !this.baseFor(0).special) return this.finish(); // nothing can happen at the end either
      }
      st = this.read(s, i, st, all, this.scan !== null);
    } else
      for (let i = 0; i < n && st !== DONE; i += CHUNK)
        st = this.read(s.latin1Slice(i, Math.min(i + CHUNK, n)), 0, st, all, false);
    if (st === DONE) return this.finish();
    const end = st + this.A.K;
    const v = this.T[end];
    if (~(v === 0 ? this.step(st, this.A.K) : v) & HIT) {
      if (!all) return true;
      if (v === 0) this.collect(this.hits);
      else this.collectList(this.H[end]);
    }
    return this.finish();
  }

  /** Goes on from index i in state st. Returns the last state, or DONE when nothing that follows can matter. */
  read(s, i, st, all, skipping) {
    const n = s.length;
    const A = this.A;
    const lat = A.lat;
    let T = this.T;
    while (i < n) {
      let c;
      for (;;) {
        c = s.charCodeAt(i);
        if (c > 255) break;
        const v = T[st + lat[c]];
        if (v <= 0) break;
        st = v;
        if (++i === n) break;
      }
      if (i === n) break;
      let k;
      if (c < 256) k = lat[c];
      else {
        k = kindFwd(A, s, i, n, c);
        if (k > 0xffff) {
          k &= 0xffff;
          i++;
        }
      }
      i++;
      const at = st + k;
      const v = T[at];
      if (v > 0) {
        st = v;
        continue;
      }
      let r = v;
      if (v === 0) {
        r = this.step(st, k);
        T = this.T;
        if (r > 0) {
          st = r;
          continue;
        }
      }
      r = ~r;
      if (r & HIT) {
        if (!all) this.result = SOME;
        if (!all || (v === 0 ? this.collect(this.hits) : this.collectList(this.H[at]))) return DONE;
      }
      st = r >> 2;
      if (r & START) {
        const p = skipping ? this.skip(s, i) : i;
        if (p > i) {
          i = p;
          st = this.start(ctxFwd(s, i));
        } else if (p < 0) return this.start(ctxFwd(s, n));
      } else if (st === 0) return DONE;
    }
    return st;
  }

  collectList(id) {
    const list = this.hitLists[id];
    if (list.run === this.runs) return false;
    list.run = this.runs;
    if (this.result === NONE) {
      this.result = list.ids;
      return list.ids.length === this.marks.length;
    }
    return this.collect(list.ids);
  }

  // Adds to the result. Returns true when all patterns have matched.
  collect(hits) {
    const { marks, runs } = this;
    if (!this.merged) {
      this.merged = true;
      this.result = this.result.slice();
      for (const id of this.result) marks[id] = runs;
    }
    for (let i = 0; i < hits.length; i++)
      if (marks[hits[i]] !== runs) {
        marks[hits[i]] = runs;
        this.result.push(hits[i]);
      }
    return this.result.length === marks.length && this.finish() === true;
  }

  finish() {
    if (this.merged) sort(this.result);
    return this.result.length > 0;
  }

  // The next candidate start >= from, never inside a surrogate pair, or -1.
  skip(s, from) {
    let i = this.scan(s, from);
    while (
      i > from &&
      (s.charCodeAt(i) & 0xfc00) === 0xdc00 &&
      (s.charCodeAt(i - 1) & 0xfc00) === 0xd800
    )
      i = this.scan(s, i + 1);
    this.skips++;
    this.skipped += (i < 0 ? s.length : i) - from;
    return i;
  }

  // Gives up the scanner when it does not get far enough to pay for the calls.
  reviewScan() {
    if (this.skipped < this.skips * 8) {
      this.changing = true;
      this.scan = null;
      this.reset();
    }
    this.skips = this.skipped = 0;
  }
}

// Up to this many patterns are faster one by one.
const FEW = 4;

// Phases of a SetMatcher.
const COLD = 0;
const SAMPLING = 1; // trying the filters
const SETTLED = 2;

function passes(texts, s) {
  for (let i = 0; i < texts.length; i++) if (s.includes(texts[i])) return true;
  return false;
}

/**
 * One tree for all patterns. Like RE2 this sorts them and shares the beginnings they have in common, without which the
 * states of x{1000}1, x{1000}2, ... would be large.
 */
function joined(sources, trees) {
  const order = sources.map((_, i) => i).sort((a, b) => (sources[a] < sources[b] ? -1 : 1));
  const list = order.map((i) => {
    const t = trees[i];
    return tree(CAT, 0, [
      ...(t.op === CAT ? t.subs : [t]),
      new Node(MATCHED, 0, -1, null, null, i, 0),
    ]);
  });
  return list.length === 1 ? list[0] : (alternation(list) ?? tree(ALT, 0, list));
}

/** All patterns of a set over one kind of text. */
class SetMatcher {
  /**
   * @param {string[]} sources
   * @param {Node[]} trees
   * @param {boolean} anywhere
   * @param {number} limit
   * @param {(re: Node) => Node} convert  makes byte patterns, or does nothing
   */
  constructor(sources, trees, anywhere, limit, convert) {
    this.anywhere = anywhere;
    this.limit = limit;
    this.always = []; // patterns that match every text
    this.ids = []; // numbers of the others
    this.sources = [];
    this.bare = []; // their trees before convert() and after
    this.trees = [];
    this.convert = convert;
    for (let i = 0; i < trees.length; i++) {
      // Only existence matters, so optional parts at the open ends of a pattern can go.
      const t = scan.trim(trees[i], anywhere, true);
      if (t.op === EMPTY) this.always.push(i);
      else if (t.op !== NOMATCH) {
        this.ids.push(i);
        this.sources.push(sources[i]);
        this.bare.push(t);
        this.trees.push(convert(t));
      }
    }
    this.one = null; // a Matcher per pattern, for small sets
    this.bytes = null; // and a BufferMatcher
    this.dfa = null;
    this.phase = COLD;
    this.calls = 0; // in this phase
    this.units = 0;
    this.filters = []; // {texts, passed}: some of the texts occurs in everything that matches
    if (this.trees.length <= FEW) this.one = this.trees.map((t) => new Matcher(t, 0));
  }

  makeDFA(next) {
    const re = simplify(coalesce(this.convert(joined(this.sources, this.bare))));
    const prog = new Prog(re, new Alphabet(), { set: true });
    this.dfa = new SetDFA(prog, this.trees.length, this.anywhere, this.limit, next);
  }

  // false: nothing in s can match except the patterns in `always`.
  possible(s) {
    if (typeof s !== 'string') {
      if (this.dfa === null) this.makeDFA(null);
      return true;
    }
    if (this.phase !== SETTLED) return this.prepare(s);
    return this.filters.length === 0 || passes(this.filters[0].texts, s);
  }

  // Scanning and filtering are only worth their price when a set is reused or meets long texts.
  prepare(s) {
    if (this.dfa === null) this.makeDFA(null);
    this.calls++;
    this.units += s.length;
    if (this.phase === COLD) {
      if (this.calls < 64 && this.units < 1 << 16) return true;
      if (this.anywhere) {
        const skip = scan.horspool(scan.unitSets(this.dfa.p, 4000 + 60 * this.trees.length));
        const next = scan.makeScan('', skip);
        if (next !== null) this.makeDFA(next);
      }
      this.filters = filtersFor(this.trees);
      this.phase = SAMPLING;
      this.calls = 1;
    }
    // Which filter stops the most depends on the texts, so all of them are tried on some.
    let possible = true;
    for (const f of this.filters)
      if (passes(f.texts, s)) f.passed++;
      else possible = false;
    if (this.calls >= 64) {
      this.phase = SETTLED;
      const cost = (f) => f.passed / this.calls + 0.1 * f.texts.length;
      this.filters = this.filters
        .filter((f) => cost(f) < 0.9)
        .sort((a, b) => cost(a) - cost(b))
        .slice(0, 1);
    }
    return possible;
  }

  /** The matchers of a small set, for strings or for ByteTexts. */
  matchersFor(s) {
    if (typeof s === 'string') return this.one;
    return (this.bytes ??= this.one.map((matcher) => new BufferMatcher(matcher)));
  }

  /** Does any pattern match? s is a string or a ByteText. */
  test(s) {
    if (this.always.length > 0) return true;
    if (this.one !== null)
      return this.matchersFor(s).some((m) => (this.anywhere ? m.test(s, 0) : m.testAt(s, 0)));
    s = textOf(s);
    return this.possible(s) && this.dfa.run(s, false);
  }

  /** The numbers of all patterns that match, in ascending order. */
  match(s) {
    const { always, ids } = this;
    const out = [];
    if (this.one !== null) {
      const matchers = this.matchersFor(s);
      for (let i = 0; i < ids.length; i++)
        if (this.anywhere ? matchers[i].test(s, 0) : matchers[i].testAt(s, 0)) out.push(ids[i]);
    } else {
      s = textOf(s);
      if (this.possible(s) && this.dfa.run(s, true))
        for (const i of this.dfa.result) out.push(ids[i]);
    }
    return always.length === 0 ? out : sort(out.concat(always));
  }
}

/** What possible() and SetDFA read: a string, or the Buffer itself when it is too long for one. */
function textOf(s) {
  if (typeof s === 'string') return s;
  return s.length <= MAX_CARRIER ? s.slice(0, s.length) : s.bytes;
}

// Lists of up to three texts, of which every match of every pattern contains at least one.
function filtersFor(trees) {
  const needs = trees
    .flatMap((t) => (t.op === ALT ? t.subs : [t]))
    .map((t) => new Set(scan.requiredTexts(t)));
  const used = new Set();
  const filters = [];
  const shared = sharedText(trees);
  if (shared !== '') {
    filters.push({ texts: [shared], passed: 0 });
    used.add(shared);
  }
  while (filters.length < 4) {
    // Greedy: always the text that most of the patterns left need.
    const texts = [];
    let left = needs;
    while (left.length > 0 && texts.length < 3) {
      const counts = new Map();
      let best = '';
      for (const need of left)
        for (const text of need) {
          if (used.has(text)) continue;
          const n = (counts.get(text) ?? 0) + 1;
          counts.set(text, n);
          const most = best === '' ? 0 : counts.get(best);
          if (n > most || (n === most && text.length > best.length)) best = text;
        }
      if (best === '') return filters;
      used.add(best);
      texts.push(best);
      left = left.filter((need) => !need.has(best));
    }
    if (left.length > 0) return filters;
    filters.push({ texts, passed: 0 });
  }
  return filters;
}

// The longest text found to be part of every pattern, or ''.
function sharedText(trees) {
  let shared = scan.required(trees[0]);
  for (let i = 1; i < trees.length && shared !== ''; i++) {
    const text = scan.required(trees[i]);
    if (text.includes(shared)) continue;
    let best = '';
    for (let a = 0; a + best.length < shared.length; a++)
      while (a + best.length < shared.length && text.includes(shared.slice(a, a + best.length + 1)))
        best = shared.slice(a, a + best.length + 1);
    shared = best;
  }
  return shared;
}

class PatternSet {
  /**
   * @param {string[]} sources  translated patterns
   * @param {'unanchored'|'start'|'both'} anchor
   * @param {number} maxMem  memory budget in bytes, RE2's max_mem
   */
  constructor(sources, options, anchor, maxMem) {
    const flags = flagBits(options) | NEVERCAP; // as in RE2, which changes what fits into maxMem
    this.sources = sources;
    this.trees = sources.map((s) => parse(s, flags).re);
    if (setTooLarge(sources, this.trees, anchor, maxMem))
      throw new Error('RE2.Set could not be compiled.');
    if (anchor === 'both') this.trees = this.trees.map((re) => tree(CAT, 0, [re, leaf(EOT, 0)]));
    this.anywhere = anchor === 'unanchored';
    this.limit = Math.min(Math.max(maxMem, 1 << 19), 1 << 25);
    this._text = null;
    this._binary = null;
  }

  /** Matcher for strings. */
  get text() {
    if (this._text === null) {
      const bytes =
        this.trees.some((re) => contains(re, BYTE) || (contains(re, NWB) && nullable(re))) ||
        hugeAlphabet(tree(ALT, 0, this.trees));
      this._text = bytes
        ? {
            test: (s) => this.binary.test(textCarrier(s)),
            match: (s) => this.binary.match(textCarrier(s)),
          }
        : new SetMatcher(this.sources, this.trees, this.anywhere, this.limit, (re) => re);
    }
    return this._text;
  }

  /** Matcher for byte carriers and ByteTexts. */
  get binary() {
    if (this._binary === null) {
      const pool = new Map();
      const convert = (re) => toBytePattern(coalesce(re), pool);
      this._binary = new SetMatcher(this.sources, this.trees, this.anywhere, this.limit, convert);
    }
    return this._binary;
  }
}

module.exports = { PatternSet };
