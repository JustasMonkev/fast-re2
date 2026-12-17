'use strict';
// The lazy DFA: states are built as the text asks for them and kept in a bounded cache.
const { I_FAIL, I_ALT, I_SET, I_EMPTY, I_CAP, I_MATCH } = require('./prog.js');
const { listsOf } = require('./lists.js');
const { LINES } = require('./scan.js');
const {
  E_BOL,
  E_BOT,
  C_BOT,
  C_NL,
  C_WORD,
  AT_END,
  kindFwd,
  kindBwd,
  ctxOf,
  ctxFwd,
  ctxBwd,
  holds,
} = require('./alphabet.js');

// T[state + class] is 0 when not built yet, the next state when positive, else -(state * 4 + kind).
// States are multiples of W, the width of a row. State 0 is the dead one.
const DEAD = 1;
const MATCH = 2; // a match ends before this character
const START = 3; // the search is back where it began, so the scanner may skip ahead
const GIVE_UP = -2; // returned by bwd()
const PENDING = 8; // in a state's context: assertions wait for the next character

// Cache limits of one DFA: table cells of four bytes, and units of keys, of two bytes each. When one is reached the
// cache is emptied and rebuilt, which keeps both memory and time linear. A pattern like x{1000,} has a thousand
// states of up to a thousand instructions, and it should fit.
const MAX_CELLS = 1 << 18;
const MAX_UNITS = 1 << 21;
// Units of keys a search may write before it has to ask itself whether that pays, see bwd().
const MAX_WASTE = 1 << 19;

// Where keys are written before they become strings
let units = new Uint16Array(1024);
let bytes = Buffer.from(units.buffer);
const LITTLE_ENDIAN = new Uint8Array(Uint16Array.of(1).buffer)[0] === 1;

/** A compact, unique string for the first n of a list of instruction numbers and what precedes them. */
function keyOf(ctx, list, n = list.length) {
  if (units.length < 3 * n + 1) {
    const bigger = new Uint16Array(4 * n);
    bytes = Buffer.from(bigger.buffer);
    units = bigger; // last, in case something stops this function half way, see `changing`
  }
  let at = 0;
  units[at++] = ctx;
  for (let i = 0; i < n; i++) {
    const v = list[i];
    if (v < 0xffff) units[at++] = v;
    else {
      units[at++] = 0xffff;
      units[at++] = v >>> 16;
      units[at++] = v & 0xffff;
    }
  }
  if (LITTLE_ENDIAN) return bytes.toString('utf16le', 0, 2 * at);
  let key = '';
  for (let i = 0; i < at; i++) key += String.fromCharCode(units[i]);
  return key;
}

/** Writes the list in a key to `list` and returns its length. */
function listIn(key, list) {
  let n = 0;
  for (let i = 1; i < key.length; i++) {
    let v = key.charCodeAt(i);
    if (v === 0xffff) v = key.charCodeAt(++i) * 0x10000 + key.charCodeAt(++i);
    list[n++] = v;
  }
  return n;
}

let sorting = false; // `marks` is in use, or was when something stopped the search, see `changing`
/** Sorts the first n of a list of different numbers. marks: scratch space with a bit for each of them, all 0. */
function sort(list, n, marks) {
  if (n > 24) {
    if (sorting) marks.fill(0);
    sorting = true;
    for (let i = 0; i < n; i++) marks[list[i] >>> 5] |= 1 << (list[i] & 31);
    for (let w = 0, i = 0; i < n; w++) {
      let bits = marks[w];
      marks[w] = 0;
      for (; bits !== 0; bits &= bits - 1) list[i++] = w * 32 + 31 - Math.clz32(bits & -bits);
    }
    sorting = false;
    return;
  }
  for (let i = 1; i < n; i++) {
    const v = list[i];
    let j = i - 1;
    for (; j >= 0 && list[j] > v; j--) list[j + 1] = list[j];
    list[j + 1] = v;
  }
}

/** Work space for programs of up to n instructions. No list is longer than the program. */
class Scratch {
  constructor(n) {
    this.size = n;
    this.seen = new Uint32Array(n); // the last walk that came by, see nextGen
    this.gen = 0;
    this.stack = new Int32Array(n + 1);
    this.marks = new Int32Array((n >>> 5) + 1);
    this.list = new Int32Array(n + 1);
    this.roots = new Int32Array(n + 1);
    this.out = new Int32Array(n + 1); // result of closure()
  }

  nextGen() {
    if (++this.gen > 0xfffffff0) {
      this.seen.fill(0);
      this.gen = 1;
    }
    return this.gen;
  }
}

// DFAs share it, because no search runs inside another. Only very large programs get their own.
let shared = new Scratch(1024);
function scratchFor(n) {
  if (n > 1 << 15) return new Scratch(n);
  if (n > shared.size) shared = new Scratch(2 * n);
  return shared;
}

class DFA {
  /**
   * @param {Prog} prog
   * @param {boolean} longest  false: RE2's leftmost-first match; true: the longest one
   * @param {{text: Function, bytes: Function}|null} scan  finds the next possible start of a match, see makeScan()
   */
  constructor(prog, longest, scan = null) {
    const A = prog.A;
    A.build();
    this.p = prog;
    this.lists = listsOf(prog); // null for most
    this.A = A;
    this.longest = longest;
    this.scan = scan === null ? null : scan.text;
    this.scanBytes = scan === null ? null : scan.bytes;
    // Set while the fields below do not fit together. A search can be stopped anywhere, by the timeout of node:vm or
    // at the end of the stack. The next one then finds this still set, and starts with an empty cache.
    this.changing = false;
    this.W = A.K + 1; // one column per class, one for the end of the text
    this.maxCells = Math.max(MAX_CELLS, this.W * 8);
    this.scratch = scratchFor(prog.n);
    this.resets = 0;
    this.built = 0; // transitions
    this.largest = 0; // size of the largest state
    this.written = 0; // units of all keys made so far
    this.count = 0; // length of the list that load() returned
    this.T = null;
    this.reset();
  }

  reset() {
    this.changing = true;
    this.T = new Int32Array(Math.max(this.W * 8, 64));
    this.next = this.W;
    this.units = 0; // of all keys
    // Per state: its instructions in order of priority, and what precedes it, as long as that can matter. See keyOf.
    this.keys = [''];
    this.begins = [0]; // per state: what canBegin() has found out
    this.map = new Map();
    this.starts = [0, 0, 0, 0, 0]; // start state by context
    this.startSet = [];
    this.resets++;
    this.changing = false;
    if (this.scan !== null) {
      this.start(0);
      this.start(C_NL);
      this.start(C_WORD);
    }
  }

  // Follows empty transitions in priority order from the first n of roots. Returns the length of the list it leaves
  // in scratch.out. nx = -1: what follows is not known yet, so assertions that look ahead stay in the list.
  closure(roots, n, ctx, nx) {
    const { op, x, y } = this.p;
    const { seen, stack, out } = this.scratch;
    const gen = this.scratch.nextGen();
    const whole = this.lists === null ? null : this.lists.whole;
    let count = 0;
    for (let r = 0; r < n; r++) {
      let depth = 0;
      stack[depth++] = roots[r];
      while (depth > 0) {
        let id = stack[--depth];
        while (seen[id] !== gen) {
          seen[id] = gen;
          const o = op[id];
          if (o === I_SET) {
            out[count++] = id;
            break;
          } else if (o === I_ALT) {
            if (whole !== null && whole[id] === 1) {
              out[count++] = id;
              break;
            }
            stack[depth++] = y[id];
            id = x[id];
          } else if (o === I_CAP) id = x[id];
          else if (o === I_EMPTY) {
            if (nx === -1 && y[id] !== E_BOL && y[id] !== E_BOT) {
              out[count++] = id;
              break;
            }
            if (!holds(y[id], ctx, nx)) break;
            id = x[id];
          } else {
            if (o !== I_FAIL) out[count++] = id;
            break;
          }
        }
      }
    }
    return count;
  }

  // A state is its closure, or, while assertions wait for the next character, the roots to close again once
  // it is known (closing the closure instead would lose priorities).
  intern(roots, n, ctx) {
    const { out: list, seen, marks } = this.scratch;
    let count = this.closure(roots, n, ctx, -1);
    if (count === 0) return 0;
    let pending = false;
    if (this.A.empties !== 0) {
      const op = this.p.op;
      for (let i = 0; i < count && !pending; i++) pending = op[list[i]] === I_EMPTY;
    }
    if (pending) {
      // the roots, each of them once
      const gen = this.scratch.nextGen();
      count = 0;
      for (let i = 0; i < n; i++)
        if (seen[roots[i]] !== gen) {
          seen[roots[i]] = gen;
          list[count++] = roots[i];
        }
      ctx |= PENDING;
    } else ctx = 0;
    if (this.longest) sort(list, count, marks);
    const key = keyOf(ctx, list, count);
    let s = this.map.get(key);
    if (s !== undefined) return s;
    this.changing = true;
    s = this.next;
    this.next += this.W;
    this.units += key.length;
    this.written += key.length;
    if (this.next > this.T.length) {
      const bigger = new Int32Array(this.T.length * 2);
      bigger.set(this.T);
      this.T = bigger;
    }
    this.map.set(key, s);
    this.keys.push(key);
    this.begins.push(0);
    this.changing = false;
    return s;
  }

  start(ctx) {
    let s = this.starts[ctx];
    if (s === 0) {
      s = this.intern([this.p.loopStart || this.p.start], 1, ctx);
      // For ^\s* the state at the beginning of a line and the one after a space are the same. Skipping from there to
      // the next line would pass over a match.
      const skips = ctx !== C_BOT && !(ctx === C_NL && this.scan === LINES.text);
      if (skips && s !== 0) this.startSet.push(s);
      this.starts[ctx] = s;
    }
    return s;
  }

  // The instructions of state s when nx follows; sets this.count.
  load(s, nx) {
    const key = this.keys[s / this.W];
    const ctx = s === 0 ? 0 : key.charCodeAt(0);
    const { list, out } = this.scratch;
    this.count = listIn(key, list);
    if ((ctx & PENDING) === 0) return list;
    this.count = this.closure(list, this.count, ctx, nx);
    return out;
  }

  // Builds T[s + k]. May empty the cache; the returned value is valid in either case.
  step(s, k) {
    const { op, x, y } = this.p;
    const { K, kflags, member } = this.A;
    const nx = k === K ? AT_END : kflags[k];
    const list = this.load(s, nx);
    const { roots, seen } = this.scratch;
    const gen = this.lists === null ? 0 : this.scratch.nextGen();
    this.built++;
    if (this.count > this.largest) this.largest = this.count;
    let count = 0;
    let matched = false;
    for (let i = 0; i < this.count; i++) {
      const id = list[i];
      if (op[id] === I_MATCH) {
        matched = true;
        if (!this.longest) break; // the rest has lower priority
      } else if (op[id] === I_ALT) {
        if (k === K) continue;
        for (const next of this.lists.after(id, k)) {
          if (seen[next] === gen) continue; // lists overlap, but roots has no room for more than the program
          seen[next] = gen;
          roots[count++] = next;
        }
      } else if (k !== K && member[y[id] * K + k] === 1) roots[count++] = x[id];
    }
    const full = this.next + this.W > this.maxCells || this.units > MAX_UNITS;
    if (full) this.reset();
    const t = count === 0 ? 0 : this.intern(roots, count, nx);
    let v = t;
    if (matched) v = -(t * 4 + MATCH);
    else if (t === 0) v = -DEAD;
    else if (this.scan !== null && this.startSet.includes(t)) v = -(t * 4 + START);
    if (!full) this.T[s + k] = v;
    return v;
  }

  /** For reverse programs: is there a match that starts here, in state s, when ctx precedes? */
  canBegin(s, ctx) {
    // Two bits for each of the contexts 0, C_NL and C_WORD, which are 0, 2 and 4: 1 for no, 2 for yes
    const i = s / this.W;
    let answer = (this.begins[i] >> ctx) & 3;
    if (answer === 0) {
      const list = this.load(s, ctx);
      answer = 1;
      for (let j = 0; j < this.count; j++) if (this.p.op[list[j]] === I_MATCH) answer = 2;
      this.begins[i] |= answer << ctx;
    }
    return answer === 2;
  }

  /**
   * Reads left to right from i. s is a string, or a Buffer for byte patterns. ends = false: 0 as soon as a match is known, else -1.
   * ends = true: the end of the match, or -1.
   */
  fwd(s, i, ends) {
    if (this.changing) this.reset();
    if (typeof s !== 'string') return this.fwdBytes(s, i, ends);
    const n = s.length;
    const A = this.A;
    const lat = A.lat;
    const scan = this.scan;
    let last = -1;
    if (scan !== null && (i = this.skip(s, i)) < 0) return -1;
    let st = this.start(ctxFwd(s, i));
    let T = this.T;
    while (i < n) {
      // Nearly all characters take this short loop. The rest is for everything out of the ordinary.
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
      const at = i++;
      let k;
      if (c < 256) k = lat[c];
      else {
        k = kindFwd(A, s, at, n, c);
        if (k > 0xffff) {
          k &= 0xffff;
          i++;
        }
      }
      let v = T[st + k];
      if (v > 0) {
        st = v;
        continue;
      }
      if (v === 0) {
        v = this.step(st, k);
        T = this.T;
        if (v > 0) {
          st = v;
          continue;
        }
      }
      v = -v;
      st = v >> 2;
      if ((v & 3) === START) {
        const p = this.skip(s, i);
        if (p < 0) return last;
        if (p > i) {
          i = p;
          st = this.start(ctxFwd(s, i));
          T = this.T;
        }
        continue;
      }
      if ((v & 3) === MATCH) {
        if (!ends) return 0;
        last = at;
      }
      if (st === 0) return last;
    }
    let v = T[st + A.K];
    if (v === 0) v = this.step(st, A.K);
    return (-v & 3) === MATCH && v < 0 ? n : last;
  }

  fwdBytes(b, i, ends) {
    const n = b.length;
    const { lat, K } = this.A;
    const scan = this.scanBytes;
    let last = -1;
    if (scan !== null && (i = scan(b, i)) < 0) return -1;
    let st = this.start(i === 0 ? C_BOT : ctxOf(b[i - 1]));
    let T = this.T;
    while (i < n) {
      let k;
      let v;
      do {
        k = lat[b[i]];
        v = T[st + k];
        if (v <= 0) break;
        st = v;
      } while (++i < n);
      if (i === n) break;
      const at = i++;
      if (v === 0) {
        v = this.step(st, k);
        T = this.T;
        if (v > 0) {
          st = v;
          continue;
        }
      }
      v = -v;
      st = v >> 2;
      if ((v & 3) === START) {
        const p = scan(b, i);
        if (p < 0) return last;
        if (p > i) {
          i = p;
          st = this.start(ctxOf(b[i - 1]));
          T = this.T;
        }
        continue;
      }
      if ((v & 3) === MATCH) {
        if (!ends) return 0;
        last = at;
      }
      if (st === 0) return last;
    }
    let v = T[st + K];
    if (v === 0) v = this.step(st, K);
    return (-v & 3) === MATCH && v < 0 ? n : last;
  }

  // The next candidate start >= from, never inside a surrogate pair, or -1.
  skip(s, from) {
    for (let i = from; ; i++) {
      i = this.scan(s, i);
      if (i <= from) return i;
      if ((s.charCodeAt(i) & 0xfc00) !== 0xdc00 || (s.charCodeAt(i - 1) & 0xfc00) !== 0xd800)
        return i;
    }
  }

  /**
   * Reads right to left from e, for reverse programs. ends = false: 0 as soon as a match is known, else -1.
   * ends = true: the smallest start >= lo, or -1.
   * GIVE_UP when nearly every character needs a new state, as RE2 does, and states have more than `limit`
   * instructions. Large states are then built for nothing, and another method is faster.
   */
  bwd(s, e, lo, ends, limit = Infinity) {
    if (this.changing) this.reset();
    if (typeof s !== 'string') return this.bwdBytes(s, e, lo, ends, limit);
    const A = this.A;
    const lat = A.lat;
    const n = s.length;
    let i = e;
    let last = -1;
    let st = this.start(ctxBwd(s, e, n));
    let T = this.T;
    if (st === 0) return -1;
    const { written, built } = this;
    while (i > lo) {
      let c;
      for (;;) {
        c = s.charCodeAt(i - 1);
        if (c > 255) break;
        const v = T[st + lat[c]];
        if (v <= 0) break;
        st = v;
        if (--i === lo) break;
      }
      if (i === lo) break;
      const at = i--;
      let k;
      if (c < 256) k = lat[c];
      else {
        k = kindBwd(A, s, i, c);
        if (k > 0xffff) {
          k &= 0xffff;
          i--;
        }
      }
      let v = T[st + k];
      if (v > 0) {
        st = v;
        continue;
      }
      if (v === 0) {
        v = this.step(st, k);
        T = this.T;
        if (this.largest > limit && this.wastes(written, built, e - i)) return GIVE_UP;
        if (v > 0) {
          st = v;
          continue;
        }
      }
      v = -v;
      if ((v & 3) === MATCH) {
        if (!ends) return 0;
        last = at;
      }
      st = v >> 2;
      if (st === 0) return last;
    }
    return this.lastStep(st, lo, lo === 0 ? C_BOT : ctxOf(s.charCodeAt(lo - 1)), last);
  }

  bwdBytes(b, e, lo, ends, limit) {
    const { lat } = this.A;
    let i = e;
    let last = -1;
    let st = this.start(e === b.length ? C_BOT : ctxOf(b[e]));
    let T = this.T;
    if (st === 0) return -1;
    const { written, built } = this;
    while (i > lo) {
      let k;
      let v;
      do {
        k = lat[b[i - 1]];
        v = T[st + k];
        if (v <= 0) break;
        st = v;
      } while (--i > lo);
      if (i === lo) break;
      const at = i--;
      if (v === 0) {
        v = this.step(st, k);
        T = this.T;
        if (this.largest > limit && this.wastes(written, built, e - i)) return GIVE_UP;
        if (v > 0) {
          st = v;
          continue;
        }
      }
      v = -v;
      if ((v & 3) === MATCH) {
        if (!ends) return 0;
        last = at;
      }
      st = v >> 2;
      if (st === 0) return last;
    }
    return this.lastStep(st, lo, lo === 0 ? C_BOT : ctxOf(b[lo - 1]), last);
  }

  // A walk back has reached lo. What precedes it is ctx, but only assertions may look at it.
  lastStep(st, lo, ctx, last) {
    if (ctx !== C_BOT) return this.canBegin(st, ctx) ? lo : last;
    let v = this.T[st + this.A.K];
    if (v === 0) v = this.step(st, this.A.K);
    return v < 0 && (-v & 3) === MATCH ? 0 : last;
  }

  /** Did the last `length` characters, read since the counters were at these values, need too many new states? */
  wastes(written, built, length) {
    return this.written > written + MAX_WASTE && (this.built - built) * 10 > length;
  }
}

module.exports = { DFA, GIVE_UP, keyOf, listIn };
