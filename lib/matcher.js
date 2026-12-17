'use strict';
// One pattern over one kind of text: picks between the DFA and generated code, and prepares each of them only
// when it is needed.
const { CAT, anchoredStart, anchoredEnd, startsLine } = require('./ast.js');
const { Alphabet } = require('./alphabet.js');
const { Prog } = require('./prog.js');
const { DFA, GIVE_UP } = require('./dfa.js');
const { Paths, Captures } = require('./captures.js');
const { Direct } = require('./direct.js');
const { Bits } = require('./bits.js');
const { coalesce, simplify } = require('./simplify.js');
const { MAX_CARRIER } = require('./bytes.js');
const scan = require('./scan.js');
const { tryGenerate } = require('./codegen.js');

// How much text is searched before it pays to make a skip table.
const SKIP_UNITS = 8000;

// Longest part of a Buffer that is made a string before it is known where in it the match starts
const WINDOW = 1 << 16;

/**
 * The programs and DFAs of one syntax tree. Every position p is where the search starts. s is a string, or a Buffer
 * for byte patterns.
 */
class Machine {
  constructor(src, ncap) {
    this.src = src;
    this.ncap = ncap;
    this.re = simplify(coalesce(src));
    this.A = new Alphabet();
    this.anchored = anchoredStart(src);
    this.ended = !this.anchored && anchoredEnd(src);
    this.whole = this.anchored && anchoredEnd(src);
    this.tries = 0; // calls of exec(), and how many of them found nothing
    this.failures = 0;
    this.prog = null; // program that finds a match anywhere
    this.direct = null;
    this.search = null; // DFA that finds where the leftmost match ends
    this.fixed = null; // the same for a match that starts at p
    this.back = null; // reads right to left, finds where a match starts
    this.full = null; // program with groups, for a match that starts at p
    this.paths = null;
    this.captures = null;
    this.patience = 1; // how many more searches do without the reverse DFA after it has given up
    this.waiting = 0;
    this.walked = 0; // characters read by the reverse DFA, and its counters, since the last check
    this.resets = 0;
    this.built = 0;
    this.skip = undefined;
    this.skipAfter = 0; // units until the search gets a skip table
    this.end = 0; // set by find
  }

  // The first DFA closes the alphabet, so this program has to be there by then. The others use the same sets.
  mainProg() {
    this.prog ??= new Prog(this.re, this.A, { loop: !this.anchored });
    return this.prog;
  }

  fullProg() {
    this.full ??= new Prog(this.re, this.A, { caps: true });
    return this.full;
  }

  /** The answer of exec() without any preparation, for the first few calls. undefined: the pattern is too large. */
  tryDirectly(s, p, sticky) {
    this.direct ??= new Direct(this.fullProg(), this.ncap);
    return this.direct.run(s, p, sticky || this.anchored);
  }

  horspool() {
    if (this.skip === undefined) this.skip = scan.horspool(scan.unitSets(this.mainProg()));
    return this.skip;
  }

  searchDFA(n) {
    if (this.search === null) {
      const lines = startsLine(this.src);
      const pre = this.anchored || lines ? '' : scan.prefix(this.src);
      const next = lines ? scan.LINES : pre === '' ? null : scan.makeScan(pre, null);
      this.search = new DFA(this.mainProg(), false, next);
      this.skipAfter = this.anchored || lines || pre.length > 1 ? Infinity : SKIP_UNITS;
    }
    if ((this.skipAfter -= n) < 0) {
      this.skipAfter = Infinity;
      const next = scan.makeScan(scan.prefix(this.src), this.horspool());
      if (next !== null) this.search = new DFA(this.mainProg(), false, next);
    }
    return this.search;
  }

  fixedDFA() {
    if (this.fixed === null) {
      const main = this.mainProg();
      const prog = this.anchored ? main : new Prog(this.re, this.A, {});
      this.fixed = new DFA(prog, false);
    }
    return this.fixed;
  }

  backDFA() {
    if (this.back === null) {
      this.mainProg();
      this.back = new DFA(new Prog(this.re, this.A, { reverse: true }), true);
    }
    return this.back;
  }

  test(s, p, sticky) {
    if (sticky) return this.fixedDFA().fwd(s, p, false) >= 0;
    if (this.ended) return this.backDFA().bwd(s, s.length, p, false) >= 0;
    return this.searchDFA(s.length - p).fwd(s, p, false) >= 0;
  }

  /** Where the match ends, or -1. */
  endOf(s, p, sticky) {
    if (sticky) return this.fixedDFA().fwd(s, p, true);
    if (this.ended) return s.length; // if there is one; the walk back will tell
    return this.searchDFA(s.length - p).fwd(s, p, true);
  }

  /** Where the match starts, or -1; its end goes to this.end. */
  find(s, p, sticky) {
    const e = this.endOf(s, p, sticky);
    if (e < 0) return -1;
    this.end = e;
    if (sticky || this.anchored) return p;
    // The threads of a forward search cost several times what the members of a DFA state do.
    const b = this.walkBack(s, e, p, this.search === null ? 0 : this.search.largest * 4);
    if (b !== GIVE_UP) return b;
    const r = this.withGroups().search(s, p, e);
    return r === null ? -1 : r[0];
  }

  /**
   * The start of the match that ends at e, -1 when there is none, or GIVE_UP: new states all the time, and some have
   * more than `limit` instructions.
   */
  walkBack(s, e, p, limit) {
    if (this.waiting > 0) {
      this.waiting--;
      return GIVE_UP;
    }
    const back = this.backDFA();
    const b = back.bwd(s, e, p, true, limit);
    this.walked += b < 0 ? 0 : e - b;
    let wasteful = b === GIVE_UP;
    if (back.resets > this.resets + 1) {
      // Many short walks can be as wasteful as a long one.
      wasteful ||= back.largest > limit && (back.built - this.built) * 10 > this.walked;
      this.walked = 0;
      this.resets = back.resets;
      this.built = back.built;
    }
    if (wasteful) this.waiting = this.patience = Math.min(this.patience * 2, 1024);
    return b;
  }

  withGroups() {
    this.captures ??= new Captures(this.fullProg(), this.ncap);
    return this.captures;
  }

  /** [start, end, ...groups] or null. */
  exec(s, p, sticky) {
    if (this.ncap === 0) {
      const b = this.find(s, p, sticky);
      return b < 0 ? null : [b, this.end];
    }
    // When a match can only be the whole text, the walk back tells whether it is one, unless it usually is not.
    this.tries++;
    const e = this.whole && this.failures * 2 < this.tries ? s.length : this.endOf(s, p, sticky);
    if (e < 0) {
      this.failures++;
      return null;
    }
    const r = typeof s === 'string' ? this.groups(s, p, e, sticky) : this.groupsIn(s, p, e, sticky);
    if (r === null) this.failures++;
    return r;
  }

  /** The groups of the match that ends at e, or null when there is none. */
  groups(s, p, e, sticky) {
    if (this.paths === null) {
      this.mainProg();
      this.paths = new Paths(this.fullProg(), this.ncap);
    }
    if (this.paths.usable) {
      const r = this.paths.run(s, e, p);
      if (r !== undefined) return r;
    }
    const b = sticky || this.anchored ? p : this.walkBack(s, e, p, 0);
    if (b === GIVE_UP) return this.withGroups().search(s, p, e); // which finds the groups too
    return b < 0 ? null : this.withGroups().run(s, b, e);
  }

  /** The same in a Buffer. Only the part with the match becomes a string, and one byte on each side of it. */
  groupsIn(buffer, p, e, sticky) {
    if (e - p > WINDOW && !sticky && !this.anchored) {
      const b = this.walkBack(buffer, e, p, 0);
      if (b === -1) return null;
      if (b !== GIVE_UP) return this.groupsIn(buffer, b, e, true);
    }
    if (e - p > MAX_CARRIER) return this.withGroups().pike(buffer, p, e, !sticky && !this.anchored);
    const from = p > 0 ? p - 1 : 0;
    const r = this.groups(
      buffer.latin1Slice(from, Math.min(e + 1, buffer.length)),
      p - from,
      e - from,
      sticky,
    );
    if (r !== null) for (let i = 0; i < r.length; i++) if (r[i] >= 0) r[i] += from;
    return r;
  }
}

// Equal trees as far as it is cheap to tell: the same node, or the same nodes in a row.
const same = (a, b) =>
  a === b ||
  (a.op === CAT &&
    b.op === CAT &&
    a.subs.length === b.subs.length &&
    a.subs.every((x, i) => x === b.subs[i]));

// The six questions a Matcher answers: test, find, exec, and the same for a match that must start at p.
const TEST = 0;
const FIND = 1;
const EXEC = 2;
const STICKY = 3; // added to one of the others
const MODES = ['test', 'find', 'exec'];
const NONE = [false, -1, null];
const SLOTS = ['testFn', 'findFn', 'execFn', 'testAtFn', 'findAtFn', 'execAtFn'];

// Code is written for a question once it has been asked this often, or about this much text. Writing it takes
// many times longer while V8 has not warmed up the writer itself, so a process that only ever uses a few
// patterns waits longer.
const HOT_CALLS = 64;
const HOT_UNITS = 1 << 16;
const FEW_PATTERNS = 16;
let hotCalls = 2048;
let hotUnits = 1 << 18;
let busy = 0; // questions asked HOT_CALLS times so far
function countBusy() {
  if (++busy !== FEW_PATTERNS) return;
  hotCalls = HOT_CALLS;
  hotUnits = HOT_UNITS;
}
// After giving up this often generated code is dropped again.
const MAX_BAILS = 32;
// How much text is searched without preparing anything, and the longest text this is done for. Building a DFA and
// filling it costs about as much as that.
const DIRECT_UNITS = 1000;
const DIRECT_TEXT = 400;
// Texts up to this size are tested with bit masks, see bits.js.
const QUICK_UNITS = 4096;
// Up to this size indexOf() is as good as scan.finder().
const SHORT_UNITS = 256;
const MAX_UNSURE = 16;
// Writing code pays much later when the bit masks or a plain indexOf() give the answers.
const LITERAL_PATIENCE = 16;
const BITS_CALLS = 1 << 14;
const BITS_UNITS = 1 << 21;

/**
 * Answers questions about one pattern. s is a string or a byte carrier, p the index where the search starts.
 * What precedes p still counts for \b, \B, ^ and \A.
 */
class Matcher {
  constructor(re, ncap) {
    this.re = re;
    this.ncap = ncap;
    this.end = 0; // where the match found by find() or findAt() ends
    this.literal = ncap === 0 ? scan.literal(re) : null; // the whole pattern, when it is plain text
    this.ended = !anchoredStart(re) && anchoredEnd(re); // only the end of the text has to be looked at
    this.testLiteral = null; // the same for test(), where the ends of the pattern matter less; '' when there is none
    this.findNeed = null; // a function that finds it in long texts
    this.need = null; // text that every match contains; '' when none is known
    this.oneOf = undefined; // a few texts of which every match contains one
    this.directUnits = DIRECT_UNITS;
    this.bits = undefined; // a quick way to answer test(); null when there is none
    this.needOffset = -1; // where this.need is in the text that all matches begin with, if it is in there
    this.unsure = 0; // how often its answer had to be checked, minus the times it was final
    this.machine = null;
    this.testMachine = null; // on a shorter pattern that matches in the same texts
    this.calls = new Float64Array(6);
    this.units = new Float64Array(6);
    this.misses = 0; // calls settled because `need` was missing
    this.searches = 0; // find and exec calls that were not ...
    this.nulls = 0; // ... and still found nothing
    this.bails = 0;
    this.testFn = testQuickly;
    this.tests = 0; // calls answered by testQuickly(), and how much text they were about
    this.testUnits = 0;
    this.findFn = COLD[1];
    this.execFn = COLD[2];
    this.testAtFn = COLD[3];
    this.findAtFn = COLD[4];
    this.execAtFn = COLD[5];
  }

  /** Is there a match that starts at or after p? */
  test(s, p) {
    return this.testFn(s, p);
  }
  /** The start of the leftmost match at or after p, or -1. Its end is left in this.end. */
  find(s, p) {
    return this.findFn(s, p);
  }
  /** [start, end, start of group 1, end of group 1, ...] with -1 for unset groups, or null. */
  exec(s, p) {
    return this.execFn(s, p);
  }
  /** The same three for a match that starts exactly at p. */
  testAt(s, p) {
    return this.testAtFn(s, p);
  }
  findAt(s, p) {
    return this.findAtFn(s, p);
  }
  execAt(s, p) {
    return this.execAtFn(s, p);
  }

  /** Writes code for a question now, without waiting for it to become hot. Returns whether there is any. */
  specialise(q) {
    const sticky = q >= STICKY;
    const mode = q % STICKY;
    this.prepare();
    const m = mode === TEST && !sticky ? this.machineForTest() : this.machineForAll();
    if (mode === TEST && !sticky && m.ended) {
      this[SLOTS[q]] = testFromEnd;
      return false;
    }
    const f = tryGenerate({
      re: m.src,
      mode: MODES[mode],
      question: q,
      sticky,
      ncap: this.ncap,
      skip: sticky || m.anchored ? null : m.horspool(),
      required: this.need,
      requiredFirst: this.misses * 4 > this.calls[q] + (q === TEST ? this.tests : 0),
      host: this,
    });
    this[SLOTS[q]] = f ?? DFA_ONLY[q];
    return f !== null;
  }

  prepare() {
    if (this.need !== null) return;
    this.need = this.literal ?? scan.required(this.re);
    this.testLiteral = this.literal;
  }

  /** None of the texts in oneOf occurs. */
  none(s) {
    if (this.oneOf === undefined) this.oneOf = this.need === '' ? scan.requiredAny(this.re) : null;
    const a = this.oneOf;
    if (a === null) return false;
    for (let i = 0; i < a.length; i++)
      if (s.includes(a[i])) {
        if (i > 0) [a[0], a[i]] = [a[i], a[0]]; // ask for it first next time
        return false;
      }
    return true;
  }

  /** For patterns that end with \z: where the match starts, or -1. */
  startFromEnd(s, p) {
    const m = this.machineForAll();
    return m.backDFA().bwd(s, s.length, p, true);
  }

  /** Looks for the quick way. It exists for patterns that do not stand for plain text and are not `ended`. */
  findBits() {
    this.prepare();
    this.bits = null;
    if (this.literal !== null || this.ended) return;
    this.bits = Bits.of(this.re);
    if (this.bits !== null && this.need !== '')
      this.needOffset = this.bits.prefix.indexOf(this.need);
  }

  machineForAll() {
    return (this.machine ??= new Machine(this.re, this.ncap));
  }

  machineForTest() {
    if (this.testMachine === null) {
      const t = scan.trim(this.re);
      this.testMachine = same(t, this.re) ? this.machineForAll() : new Machine(t, 0);
    }
    return this.testMachine;
  }

  /** Answers question q without generated code. */
  slow(q, s, p) {
    const sticky = q >= STICKY;
    const mode = q % STICKY;
    this.prepare();
    const n = s.length - p;
    if (!sticky) {
      if (this.need !== '' && !this.ended) {
        const at =
          n > SHORT_UNITS
            ? (this.findNeed ??= scan.finder(this.need))(s, p)
            : s.indexOf(this.need, p);
        if (at < 0) {
          this.misses++;
          return NONE[mode];
        }
        if (this.literal !== null) {
          this.end = at + this.literal.length;
          return mode === TEST || (mode === FIND ? at : [at, this.end]);
        }
      } else if (p === 0 && s.length > 256 && !this.ended && this.none(s)) return NONE[mode];
    }
    const m = this.machineForAll();
    if (this.directUnits > 0 && n <= DIRECT_TEXT && !(this.ended && !sticky)) {
      this.directUnits -= n;
      const r = m.tryDirectly(s, p, sticky);
      if (r !== undefined) {
        if (r === null) return NONE[mode];
        this.end = r[1];
        return mode === TEST || (mode === FIND ? r[0] : r);
      }
      this.directUnits = 0;
    }
    if (mode === TEST) return sticky ? m.test(s, p, true) : this.machineForTest().test(s, p, false);
    // When most texts do not match, it pays to ask the cheaper question first.
    if (!sticky && this.nulls > 32 && this.nulls * 2 > this.searches) {
      const t = this.machineForTest();
      if (t !== m && !t.test(s, p, false)) {
        this.searches++;
        this.nulls++;
        return NONE[mode];
      }
    }
    this.searches++;
    if (mode === EXEC) {
      const r = m.exec(s, p, sticky);
      if (r === null) this.nulls++;
      return r;
    }
    const b = m.find(s, p, sticky);
    if (b < 0) this.nulls++;
    this.end = m.end;
    return b;
  }

  /** Called by generated code that wasted too much time on a text. */
  bail(q, s, p) {
    if (++this.bails > MAX_BAILS) this[SLOTS[q]] = DFA_ONLY[q];
    return this.slow(q, s, p);
  }
}

const COLD = SLOTS.map(
  (slot, q) =>
    function (s, p) {
      this.units[q] += s.length - p;
      if (++this.calls[q] === HOT_CALLS) countBusy();
      if (this.calls[q] > hotCalls || this.units[q] > hotUnits) {
        this.specialise(q);
        return this[slot](s, p);
      }
      return this.slow(q, s, p);
    },
);
const DFA_ONLY = SLOTS.map(
  (_, q) =>
    function (s, p) {
      return this.slow(q, s, p);
    },
);

/** The first answers to TEST for short texts. The others go the way of all questions. */
function testQuickly(s, p) {
  const n = s.length - p;
  if (n > QUICK_UNITS) return COLD[TEST].call(this, s, p);
  if (this.bits === undefined) this.findBits();
  const { bits, need, literal } = this;
  if (bits === null && literal === null) {
    this.testFn = COLD[TEST];
    return this.testFn(s, p);
  }
  if (++this.tests === HOT_CALLS) countBusy();
  this.testUnits += n;
  const calls = literal === null ? BITS_CALLS : LITERAL_PATIENCE * hotCalls;
  if (this.tests > calls || this.testUnits > BITS_UNITS) {
    this.specialise(TEST);
    return this.testFn(s, p);
  }
  if (literal !== null) return s.indexOf(literal, p) >= 0;

  let from = p;
  let found = false;
  if (need !== '') {
    const at = s.indexOf(need, p);
    if (at < 0) {
      this.misses++;
      return false;
    }
    if (this.needOffset >= 0) {
      // No match starts before the place where the text that all of them begin with may be.
      from = Math.max(p, at - this.needOffset);
      found = this.needOffset === 0 && need.length === bits.prefix.length;
    }
  }
  if (!bits.test(s, from, found)) {
    if (this.unsure > 0) this.unsure--;
    return false;
  }
  if (bits.exact) return true;
  if (++this.unsure > MAX_UNSURE) this.testFn = COLD[TEST]; // it matches much more than the pattern
  const match = this.machineForAll().tryDirectly(s, bits.trimmed ? p : bits.began, false);
  return match === undefined ? this.slow(TEST, s, p) : match !== null;
}

/** TEST for patterns that end with \z. */
function testFromEnd(s, p) {
  return this.machineForTest().backDFA().bwd(s, s.length, p, false) >= 0;
}

module.exports = { Machine, Matcher };
