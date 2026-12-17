'use strict';
// Finds the groups of a match whose end is known, in linear time.
const { I_FAIL, I_ALT, I_SET, I_EMPTY, I_CAP, I_MATCH } = require('./prog.js');
const {
  E_BOT,
  E_EOT,
  C_BOT,
  AT_END,
  kindFwd,
  kindBwd,
  ctxOf,
  ctxFwd,
  holds,
} = require('./alphabet.js');
const { keyOf } = require('./dfa.js');
const { listsOf } = require('./lists.js');

const MAX_TRAIL = 1 << 20; // longest stretch of text Paths handles, in units
const MAX_CELLS = 1 << 18; // cache limits of one Paths, in table cells of four bytes
// Limits of the backtracker: its (instruction, position) bitmap, in bits, the part of it that is kept for the next
// search, and its stack. It usually visits far fewer pairs than there are, so a large bitmap still pays.
const MAX_BITS = 1 << 25;
const KEPT_BITS = 1 << 20;
const MAX_WORK = 1 << 21;

// Scratch memory, shared because no search runs inside another.
let trail = new Int32Array(1024);
let visited = new Uint32Array(64);
let work = new Int32Array(256);

/**
 * Walks back from the end of the match with a DFA whose states are "instructions from which the match can
 * still be completed", remembering the state at every position. Walking forward again, each choice takes the
 * first branch that is still alive, so the winning path is followed directly. Both walks are table lookups.
 */
class Paths {
  constructor(prog, ncap) {
    const A = prog.A;
    A.build();
    this.p = prog;
    this.A = A;
    this.slots = 2 * ncap + 2;
    this.shift = 32 - Math.clz32(A.K);
    this.asserts = A.empties !== 0;
    // Do assertions look at the characters around them, or only at the ends of the text?
    this.looksAround = (A.empties & ~(E_BOT | E_EOT)) !== 0;
    const { op, x, y, n } = prog;
    this.usable = n <= 2000 && 8 << this.shift < MAX_CELLS;
    if (!this.usable) return;
    this.match = op.indexOf(I_MATCH);
    this.pred = Array.from({ length: n }, () => []);
    for (let i = 1; i < n; i++) {
      const o = op[i];
      if (o === I_ALT) {
        this.pred[x[i]].push(i);
        this.pred[y[i]].push(i);
      } else if (o === I_CAP || o === I_EMPTY) this.pred[x[i]].push(i);
    }
    this.good = new Uint8Array(n);
    this.runs = 0;
    this.failures = 0;
    this.changing = false; // as in dfa.js
    this.reset();
  }

  // The cache is full. When that happens often, filling it is a waste of time.
  giveUp() {
    if (++this.failures > 2 && this.failures * 8 > this.runs) this.usable = false;
    this.reset();
    return undefined;
  }

  reset() {
    this.changing = true;
    this.T = new Int32Array(8 << this.shift); // next state * 2, plus 1 when a match can start here
    this.lists = [null, []]; // per state: the instructions alive; state 1 is the empty set
    this.nxs = [0, 0]; // per state: class flags of what follows
    this.walks = [null, null]; // per state: previous instruction (and context) -> link number
    this.map = new Map();
    this.ends = [0, 0, 0, 0, 0, 0]; // state behind the last character, by what follows
    this.nextOf = [0]; // per link: the instruction it leads to ...
    this.capsOf = [null]; // ... and the slots set on the way
    this.cells = 0; // size of walks and lists
    this.changing = false;
  }

  intern(list, nx) {
    if (list.length === 0) return 1;
    if (!this.asserts) nx = 0;
    const key = keyOf(nx, list);
    let s = this.map.get(key);
    if (s !== undefined) return s;
    this.changing = true;
    s = this.lists.length;
    this.lists.push(list);
    this.nxs.push(nx);
    this.walks.push(null);
    this.map.set(key, s);
    this.cells += 2 * list.length;
    if ((s + 1) << this.shift > this.T.length) {
      const bigger = new Int32Array(this.T.length * 2);
      bigger.set(this.T);
      this.T = bigger;
    }
    this.changing = false;
    return s;
  }

  // Builds T[st, k]; 0 when the cache is full.
  step(st, k) {
    if (this.T.length + this.cells > MAX_CELLS) return 0;
    const { op, x, y, start, n } = this.p;
    const { K, kflags, member } = this.A;
    const pred = this.pred;
    const good = this.good.fill(0);
    const before = k === K ? C_BOT : kflags[k];
    const nx = this.nxs[st];
    const todo = this.lists[st].slice();
    for (const id of todo) good[id] = 1;
    while (todo.length > 0)
      for (const q of pred[todo.pop()])
        if (good[q] === 0 && (op[q] !== I_EMPTY || holds(y[q], before, nx))) {
          good[q] = 1;
          todo.push(q);
        }
    const out = [];
    if (k !== K)
      for (let q = 1; q < n; q++)
        if (op[q] === I_SET && member[y[q] * K + k] === 1 && good[x[q]] === 1) out.push(q);
    const v = this.intern(out, before) * 2 + good[start];
    return (this.T[(st << this.shift) + k] = v);
  }

  // The first instruction alive in st that is reached from `from` (0: the start of the pattern), and the
  // slots set on the way.
  link(st, from, ctx) {
    const { op, x, y, start } = this.p;
    const alive = new Set(this.lists[st]);
    const nx = this.nxs[st];
    const seen = new Set();
    const stack = [from === 0 ? start : x[from], 0];
    const caps = [];
    let hit = 0;
    while (stack.length > 0 && hit === 0) {
      caps.length = stack.pop();
      let id = stack.pop();
      while (!seen.has(id)) {
        seen.add(id);
        if (alive.has(id)) {
          hit = id;
          break;
        }
        const o = op[id];
        if (o === I_ALT) {
          stack.push(y[id], caps.length);
          id = x[id];
        } else if (o === I_CAP) {
          caps.push(y[id]);
          id = x[id];
        } else if (o === I_EMPTY && holds(y[id], ctx, nx)) id = x[id];
        else break;
      }
    }
    this.changing = true;
    const a = this.nextOf.length;
    this.nextOf.push(hit);
    this.capsOf.push(caps.length > 0 ? caps : null);
    this.cells += 4 + caps.length;
    if (this.walks[st] === null) {
      const size = this.asserts ? this.p.n * 8 : this.p.n;
      this.walks[st] = new Int32Array(size);
      this.cells += size;
    }
    this.walks[st][this.asserts ? from * 8 + ctx : from] = a;
    this.changing = false;
    return a;
  }

  /**
   * The groups of the match that ends at e and starts as early as possible, but not before lo, as
   * [start, end, ...] with -1 for unset groups. null: there is none. undefined: ask another engine.
   */
  run(s, e, lo) {
    if (e - lo >= MAX_TRAIL) return undefined;
    if (this.changing) this.reset();
    this.runs++;
    if (trail.length <= e - lo) trail = new Int32Array(Math.min(MAX_TRAIL, (e - lo + 1) * 2));
    const states = trail;
    const A = this.A;
    const { lat, K } = A;
    const shift = this.shift;
    const n = s.length;
    const { asserts, looksAround } = this;
    let start = -1;
    let i = e;
    const after = e === n ? AT_END : ctxOf(s.charCodeAt(e));
    let st = this.ends[after === AT_END ? 5 : after];
    if (st === 0) st = this.ends[after === AT_END ? 5 : after] = this.intern([this.match], after);
    let T = this.T;
    for (;;) {
      // Nearly all characters take this short loop. The rest is for everything out of the ordinary.
      while (i > lo) {
        const c = s.charCodeAt(i - 1);
        if (c > 255) break;
        const v = T[(st << shift) + lat[c]];
        if (v < 4) break; // not built yet, or nothing is left alive
        states[i - lo] = st;
        if (v & 1) start = i;
        st = v >> 1;
        i--;
      }
      states[i - lo] = st;
      let width = 1;
      let k = K;
      if (i > 0) {
        const c = s.charCodeAt(i - 1);
        if (c < 256) k = lat[c];
        else {
          k = kindBwd(A, s, i - 1, c);
          if (k > 0xffff) {
            k &= 0xffff;
            width = 2;
          }
        }
      }
      let v = T[(st << shift) + k];
      if (v === 0) {
        v = this.step(st, k);
        T = this.T;
        if (v === 0) {
          return this.giveUp();
        }
      }
      if (v & 1) start = i;
      if (i <= lo) break;
      st = v >> 1;
      if (st === 1) break;
      i -= width;
    }
    if (start < 0) return null;

    const caps = new Array(this.slots).fill(-1);
    caps[0] = start;
    caps[1] = e;
    let q = 0; // the last instruction that read a character
    let ctx = asserts ? ctxFwd(s, start) : 0;
    for (i = start; ;) {
      st = states[i - lo];
      const walk = this.walks[st];
      let a = walk === null ? 0 : walk[asserts ? q * 8 + ctx : q];
      if (a === 0) {
        if (this.cells > MAX_CELLS) {
          return this.giveUp();
        }
        a = this.link(st, q, ctx);
      }
      const set = this.capsOf[a];
      if (set !== null) for (let j = 0; j < set.length; j++) caps[set[j]] = i;
      const before = q;
      q = this.nextOf[a];
      if (q === this.match) return caps;
      if (q === before && set === null && ctx === 0 && !looksAround) {
        // A loop over one character class: while the state stays the same, so does the next instruction.
        while (states[i - lo] === st && (s.charCodeAt(i) & 0xfc00) !== 0xd800) i++;
        if (states[i - lo] !== st) continue;
      }
      const c = s.charCodeAt(i++);
      if ((c & 0xfc00) === 0xd800 && i < n && (s.charCodeAt(i) & 0xfc00) === 0xdc00) i++;
      ctx = looksAround ? ctxOf(c) : 0;
    }
  }
}

const unitAt = (s, i) => (typeof s === 'string' ? s.charCodeAt(i) : s[i]);

/** The fallback: finds the groups of a known match [b, e] without any cache. */
class Captures {
  constructor(prog, ncap) {
    prog.A.build();
    this.p = prog;
    this.A = prog.A;
    this.slots = 2 * ncap + 2;
  }

  run(s, b, e) {
    const bits = this.p.n * (e - b + 1);
    return (bits <= MAX_BITS ? this.backtrack(s, b, e, bits) : null) ?? this.pike(s, b, e, false);
  }

  /** The same when only the end of the match is known, or where it ends if there is one. May return null. */
  search(s, p, e) {
    return this.pike(s, p, e, true);
  }

  test(id, s, i) {
    const before = i === 0 ? C_BOT : ctxOf(unitAt(s, i - 1));
    return holds(this.p.y[id], before, i === s.length ? AT_END : ctxOf(unitAt(s, i)));
  }

  // Backtracking that visits each (instruction, position) pair at most once. null: the stack got too large.
  backtrack(s, b, e, bits) {
    const { op, x, y, n: N, start } = this.p;
    const { lat, member, K } = this.A;
    const n = s.length;
    const caps = new Array(this.slots).fill(-1);
    const words = (bits + 31) >>> 5;
    let seen = visited;
    if (bits > KEPT_BITS) seen = new Uint32Array(words);
    else if (visited.length < words) seen = visited = new Uint32Array(words * 2);
    else visited.fill(0, 0, words);
    let sp = 0;
    work[sp++] = start;
    work[sp++] = b;
    while (sp > 0) {
      let i = work[--sp];
      let id = work[--sp];
      if (id < 0) {
        caps[~id] = i; // undo
        continue;
      }
      for (;;) {
        const bit = (i - b) * N + id;
        if (seen[bit >>> 5] & (1 << (bit & 31))) break;
        seen[bit >>> 5] |= 1 << (bit & 31);
        if (sp + 4 > work.length) {
          if (work.length >= MAX_WORK) {
            work = new Int32Array(256);
            return null;
          }
          const bigger = new Int32Array(work.length * 2);
          bigger.set(work);
          work = bigger;
        }
        const o = op[id];
        if (o === I_ALT) {
          work[sp++] = y[id];
          work[sp++] = i;
        } else if (o === I_SET) {
          if (i >= e) break;
          const c = s.charCodeAt(i);
          const k = c < 256 ? lat[c] : kindFwd(this.A, s, i, n, c);
          if (member[y[id] * K + (k & 0xffff)] === 0) break;
          i += k > 0xffff ? 2 : 1;
        } else if (o === I_CAP) {
          work[sp++] = ~y[id];
          work[sp++] = caps[y[id]];
          caps[y[id]] = i;
        } else if (o === I_EMPTY) {
          if (!this.test(id, s, i)) break;
        } else {
          if (o !== I_MATCH || i !== e) break;
          caps[0] = b;
          caps[1] = e;
          return caps;
        }
        id = x[id];
      }
    }
    return null;
  }

  // Runs all threads side by side, for matches too long for the bitmap. A thread's groups are a linked
  // list of the slots it set, newest first. anywhere: the match may also start after b. s may be a Buffer here.
  pike(s, b, e, anywhere) {
    const { op, x, y, n: N, start } = this.p;
    const { lat, member, K } = this.A;
    const n = s.length;
    const seen = new Int32Array(N).fill(-1);
    const stack = [];
    const lists = listsOf(this.p);
    let best = null;
    let cur = []; // instruction, groups, instruction, groups, ...
    let nxt = [];
    const add = (list, root, caps, i) => {
      stack.push(root, caps);
      while (stack.length > 0) {
        caps = stack.pop();
        let id = stack.pop();
        while (seen[id] !== i) {
          seen[id] = i;
          const o = op[id];
          if (o === I_ALT) {
            if (lists !== null && lists.whole[id] === 1) {
              list.push(id, caps);
              break;
            }
            stack.push(y[id], caps);
          } else if (o === I_CAP) {
            caps = setSlot(y[id], i, caps, this.slots);
          } else if (o === I_EMPTY) {
            if (!this.test(id, s, i)) break;
          } else {
            if (o !== I_FAIL) list.push(id, caps);
            break;
          }
          id = x[id];
        }
      }
    };
    const begin = (i) => ({ slot: 0, at: i, prev: null, len: 1 });
    add(cur, start, begin(b), b);
    for (let i = b; cur.length > 0 || (anywhere && best === null);) {
      let k = -1;
      if (i < e) {
        const c = unitAt(s, i);
        k = c < 256 ? lat[c] : kindFwd(this.A, s, i, n, c);
      }
      const at = i + (k > 0xffff ? 2 : 1);
      for (let j = 0; j < cur.length; j += 2) {
        const id = cur[j];
        if (op[id] === I_MATCH) {
          // The match ends at e. But the threads behind this one have lost even if it goes on.
          best = cur[j + 1];
          break;
        }
        if (k < 0) continue;
        if (op[id] === I_ALT) {
          for (const next of lists.after(id, k & 0xffff)) add(nxt, next, cur[j + 1], at);
        } else if (member[y[id] * K + (k & 0xffff)] === 1) add(nxt, x[id], cur[j + 1], at);
      }
      if (k < 0) break;
      i = at;
      if (anywhere && best === null) add(nxt, start, begin(i), i); // behind all earlier ones
      [cur, nxt] = [nxt, cur];
      nxt.length = 0;
    }
    const caps = new Array(this.slots).fill(-1);
    if (best === null) return null;
    for (let c = best; c !== null; c = c.prev) if (caps[c.slot] < 0) caps[c.slot] = c.at;
    caps[1] = e;
    return caps;
  }
}

// One more entry on a list of slots. A list that has grown far past the number of slots is first cut back to
// the newest entry of each, so memory does not grow with the length of the match.
function setSlot(slot, at, prev, slots) {
  let len = prev === null ? 1 : prev.len + 1;
  if (len > 4 * slots + 64) {
    const seen = new Uint8Array(slots);
    const keep = [];
    for (let c = prev; c !== null; c = c.prev)
      if (seen[c.slot] === 0) {
        seen[c.slot] = 1;
        keep.push(c);
      }
    prev = null;
    len = keep.length + 1;
    for (let i = keep.length - 1; i >= 0; i--)
      prev = { slot: keep[i].slot, at: keep[i].at, prev, len: keep.length - i };
  }
  return { slot, at, prev, len };
}

module.exports = { Paths, Captures };
