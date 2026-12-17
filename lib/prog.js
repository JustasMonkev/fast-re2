'use strict';
// NFA programs. Instruction 0 fails; the others are (op, x, y) triples in parallel arrays.
const {
  NOMATCH,
  EMPTY,
  LIT,
  CLASS,
  CAT,
  ALT,
  STAR,
  PLUS,
  QUEST,
  REPEAT,
  CAP,
  BOL,
  EOL,
  BOT,
  EOT,
  WB,
  NWB,
  MATCHED,
  NONGREEDY,
  leaf,
  tree,
  nullable,
  isLoop,
} = require('./ast.js');
const { MAXCP } = require('./ranges.js');
const { E_BOL, E_EOL, E_BOT, E_EOT, E_WB, E_NWB } = require('./alphabet.js');

const I_FAIL = 0;
const I_ALT = 1; // try x, then y
const I_SET = 2; // one character of set y, then x
const I_EMPTY = 3; // condition y, then x
const I_CAP = 4; // store the position in slot y, then x
const I_MATCH = 5; // y = number of the pattern, for sets of patterns
const I_NOP = 6; // go to x; only while a program is being flattened

const ANY = [0, MAXCP];

const litSets = new Map();
function litSet(c) {
  let r = litSets.get(c);
  if (r === undefined) {
    r = [c, c];
    if (litSets.size < 1024) litSets.set(c, r);
  }
  return r;
}
const setOf = (re) => re.cc ?? (re.cc = litSet(re.cp));

const FORWARD = [];
FORWARD[BOL] = E_BOL;
FORWARD[EOL] = E_EOL;
FORWARD[BOT] = E_BOT;
FORWARD[EOT] = E_EOT;
FORWARD[WB] = E_WB;
FORWARD[NWB] = E_NWB;
const REVERSE = [];
REVERSE[BOL] = E_EOL;
REVERSE[EOL] = E_BOL;
REVERSE[BOT] = E_EOT;
REVERSE[EOT] = E_BOT;
REVERSE[WB] = E_WB;
REVERSE[NWB] = E_NWB;

const nestedNullable = (re) =>
  re.subs !== null &&
  ((isLoop(re.op) && nullable(re.subs[0])) || re.subs.some((x) => nestedNullable(x)));

// re with the anchor (BOT at its beginning or EOT at its end) replaced by nothing; re itself when it has
// none.
function withoutAnchor(re, anchor, depth) {
  if (re.op === anchor) return leaf(EMPTY, 0);
  if (depth >= 3 || (re.op !== CAT && re.op !== CAP)) return re;
  const at = anchor === BOT ? 0 : re.subs.length - 1;
  const sub = withoutAnchor(re.subs[at], anchor, depth + 1);
  if (sub === re.subs[at]) return re;
  const subs = re.subs.slice();
  subs[at] = sub;
  return tree(re.op, re.fl, subs, re.min, re.max);
}

class Prog {
  /**
   * @param {Node} re  the simplified tree
   * @param {Alphabet} A
   * @param {{reverse?: boolean, caps?: boolean, loop?: boolean, set?: boolean}} options
   *   reverse: reads the text right to left; caps: keep the groups; loop: a match may start anywhere;
   *   set: the tree says with MATCHED nodes where a pattern ends, and the order of alternatives does not matter
   */
  constructor(re, A, { reverse = false, caps = false, loop = false, set = false }) {
    this.op = [I_FAIL];
    this.x = [0];
    this.y = [0];
    this.A = A;
    this.reverse = reverse;
    this.caps = caps;
    this.start = 0;
    this.loopStart = 0; // 0 without loop
    if (!set && nestedNullable(re)) this.compileLikeRE2(re, loop);
    else {
      this.start = this.comp(re, set ? 0 : this.emit(I_MATCH, 0, 0));
      if (loop) this.addLoop(this.start);
    }
    this.n = this.op.length;
    this.op = Uint8Array.from(this.op);
    this.x = Int32Array.from(this.x);
    this.y = Int32Array.from(this.y);
  }

  emit(op, x, y) {
    this.op.push(op);
    this.x.push(x);
    this.y.push(y);
    return this.op.length - 1;
  }

  addLoop(start) {
    const l = this.emit(I_ALT, start, 0);
    this.y[l] = this.emit(I_SET, l, this.A.add(ANY));
    this.loopStart = l;
  }

  assertion(op, next) {
    const e = (this.reverse ? REVERSE : FORWARD)[op];
    this.A.empties |= e;
    return this.emit(I_EMPTY, next, e);
  }

  // Compiles back to front: `next` is where to go after re.
  comp(re, next) {
    const q = re.subs;
    const lazy = (re.fl & NONGREEDY) !== 0;
    switch (re.op) {
      case NOMATCH:
        return 0;
      case EMPTY:
        return next;
      case LIT:
      case CLASS:
        return this.emit(I_SET, next, this.A.add(setOf(re)));
      case CAT:
        if (this.reverse) for (let i = 0; i < q.length; i++) next = this.comp(q[i], next);
        else for (let i = q.length - 1; i >= 0; i--) next = this.comp(q[i], next);
        return next;
      case ALT: {
        let r = this.comp(q[q.length - 1], next);
        for (let i = q.length - 2; i >= 0; i--) r = this.emit(I_ALT, this.comp(q[i], next), r);
        return r;
      }
      case QUEST: {
        const b = this.comp(q[0], next);
        return lazy ? this.emit(I_ALT, next, b) : this.emit(I_ALT, b, next);
      }
      case REPEAT: {
        // (x(x(x)?)?)?, see simplify()
        const choice = (inner, out) => this.emit(I_ALT, lazy ? out : inner, lazy ? inner : out);
        if (!this.reverse) {
          let r = this.comp(q[1], next);
          for (let i = 1; i < re.max; i++) r = choice(this.comp(q[0], r), next);
          return r;
        }
        const outs = [next];
        for (let i = 1; i < re.max; i++) outs.push(this.comp(q[0], outs[i - 1]));
        let r = this.comp(q[1], outs.pop());
        while (outs.length > 0) r = choice(r, outs.pop());
        return r;
      }
      case PLUS:
      case STAR: {
        const l = this.emit(I_ALT, next, next);
        const b = this.comp(q[0], l);
        if (lazy) this.y[l] = b;
        else this.x[l] = b;
        return re.op === PLUS ? b : l;
      }
      case CAP: {
        if (!this.caps) return this.comp(q[0], next);
        const close = this.emit(I_CAP, next, 2 * re.min + 1);
        return this.emit(I_CAP, this.comp(q[0], close), 2 * re.min);
      }
      case MATCHED:
        return this.emit(I_MATCH, 0, re.min);
    }
    return this.assertion(re.op, next);
  }

  // ---- Loops whose body can match the empty string ----
  // Which way such a loop goes first depends on how RE2 lays out its program (compile.cc) and on how it then
  // cuts the program into lists (Prog::Flatten in prog.cc). Both are repeated here, instruction for
  // instruction; a list becomes a chain of I_ALTs of its own, so the engines need not know about lists.

  compileLikeRE2(re, loop) {
    // RE2 takes \A off the front and \z off the end first and remembers them.
    const open = this.reverse ? re : withoutAnchor(re, BOT, 0);
    const bare = this.reverse ? open : withoutAnchor(open, EOT, 0);
    const f = this.frag(bare);
    const reverse = this.reverse;
    this.reverse = false; // what is added now reads left to right in both directions
    let all = this.cat(f, { begin: this.emit(I_MATCH, 0, 0), ends: [] });
    const start = all.begin;
    if (loop && open === re && start !== 0) {
      const any = this.emit(I_SET, 0, this.A.add(ANY));
      all = this.cat(this.star({ begin: any, ends: [any * 2] }, true, false), all);
    }
    this.reverse = reverse;
    this.skipNops();
    this.flatten(start, all.begin);
    if (bare !== open) {
      const match = this.op.indexOf(I_MATCH); // there is only one
      this.op[match] = I_EMPTY;
      this.x[match] = this.emit(I_MATCH, 0, 0);
      this.y[match] = FORWARD[EOT];
      this.A.empties |= FORWARD[EOT];
    }
    if (open !== re) this.start = this.assertion(BOT, this.start); // and no loop in front
  }

  // Prog::Optimize, which RE2 runs first: nothing leads to an I_NOP any more, except possibly the start.
  skipNops() {
    const { op, x, y } = this;
    const past = (id) => {
      while (op[id] === I_NOP) id = x[id];
      return id;
    };
    for (let id = 1; id < op.length; id++) {
      x[id] = past(x[id]);
      if (op[id] === I_ALT) y[id] = past(y[id]);
    }
  }

  // A fragment: its first instruction and the exits still to be connected, as id * 2 (x) or id * 2 + 1 (y).
  patch(ends, to) {
    for (const e of ends) (e & 1 ? this.y : this.x)[e >> 1] = to;
  }

  cat(a, b) {
    if (a.begin === 0 || b.begin === 0) return { begin: 0, ends: [] };
    if (this.op[a.begin] === I_NOP && this.x[a.begin] === 0) {
      this.x[a.begin] = b.begin;
      return b;
    }
    if (this.reverse) {
      this.patch(b.ends, a.begin);
      return { begin: b.begin, ends: a.ends };
    }
    this.patch(a.ends, b.begin);
    return { begin: a.begin, ends: b.ends };
  }

  plus(a, lazy) {
    const id = this.emit(I_ALT, lazy ? 0 : a.begin, lazy ? a.begin : 0);
    this.patch(a.ends, id);
    return { begin: a.begin, ends: [lazy ? id * 2 : id * 2 + 1] };
  }

  quest(a, lazy) {
    const id = this.emit(I_ALT, lazy ? 0 : a.begin, lazy ? a.begin : 0);
    return { begin: id, ends: [lazy ? id * 2 : id * 2 + 1, ...a.ends] };
  }

  star(a, lazy, bodyNullable) {
    if (bodyNullable) return this.quest(this.plus(a, lazy), lazy);
    const r = this.plus(a, lazy);
    return { begin: this.op.length - 1, ends: r.ends };
  }

  frag(re) {
    const lazy = (re.fl & NONGREEDY) !== 0;
    switch (re.op) {
      case NOMATCH:
        return { begin: 0, ends: [] };
      case EMPTY: {
        const id = this.emit(I_NOP, 0, 0);
        return { begin: id, ends: [id * 2] };
      }
      case LIT:
      case CLASS: {
        const id = this.emit(I_SET, 0, this.A.add(setOf(re)));
        return { begin: id, ends: [id * 2] };
      }
      case CAT:
        return re.subs.map((x) => this.frag(x)).reduce((a, b) => this.cat(a, b));
      case ALT:
        return re.subs
          .map((x) => this.frag(x))
          .reduce((a, b) => {
            if (a.begin === 0) return b;
            if (b.begin === 0) return a;
            return { begin: this.emit(I_ALT, a.begin, b.begin), ends: a.ends.concat(b.ends) };
          });
      case STAR:
      case PLUS:
      case QUEST: {
        const a = this.frag(re.subs[0]);
        if (re.op === PLUS) return a.begin === 0 ? a : this.plus(a, lazy);
        if (a.begin === 0) return this.frag({ op: EMPTY });
        return re.op === QUEST ? this.quest(a, lazy) : this.star(a, lazy, nullable(re.subs[0]));
      }
      case REPEAT: {
        const parts = Array.from({ length: re.max - 1 }, () => this.frag(re.subs[0]));
        let a = this.frag(re.subs[1]);
        while (parts.length > 0) {
          a = this.cat(parts.pop(), a);
          a = a.begin === 0 ? this.frag({ op: EMPTY }) : this.quest(a, lazy);
        }
        return a;
      }
      case CAP: {
        const a = this.frag(re.subs[0]);
        if (a.begin === 0) return a; // stays even without caps: it separates lists
        const id = this.emit(I_CAP, a.begin, 2 * re.min);
        const close = this.emit(I_CAP, 0, 2 * re.min + 1);
        this.patch(a.ends, close);
        return { begin: id, ends: [close * 2] };
      }
    }
    const id = this.assertion(re.op, 0);
    return { begin: id, ends: [id * 2] };
  }

  // Calls leaf(id) for every non-branching instruction reachable from root without consuming anything, in
  // order of priority, and edge(id) where the walk runs into another root. Returns the instructions seen.
  flood(root, roots, leaf, edge) {
    const { op, x, y } = this;
    const seen = new Set();
    const stack = [root];
    while (stack.length > 0) {
      let id = stack.pop();
      while (!seen.has(id)) {
        seen.add(id);
        if (id !== root && roots.has(id)) {
          edge(id);
          break;
        }
        if (op[id] === I_ALT) {
          stack.push(y[id]);
          id = x[id];
        } else if (op[id] === I_NOP) id = x[id];
        else {
          leaf(id);
          break;
        }
      }
    }
    return seen;
  }

  flatten(start, loopStart) {
    const { op, x, y } = this;
    const none = () => {};
    // Roots: whatever follows an instruction that is not a branch ...
    const roots = new Set([0, loopStart, start]);
    const preds = new Map(); // the branches that lead to an instruction
    const seen = new Set();
    const stack = [loopStart];
    while (stack.length > 0) {
      let id = stack.pop();
      while (!seen.has(id)) {
        seen.add(id);
        const o = op[id];
        if (o === I_FAIL || o === I_MATCH) break;
        if (o === I_ALT) {
          for (const out of [x[id], y[id]]) {
            if (!preds.has(out)) preds.set(out, []);
            preds.get(out).push(id);
          }
          stack.push(y[id]);
        } else if (o !== I_NOP) roots.add(x[id]);
        id = x[id];
      }
    }
    // ... and, from the last to the first, branches reachable both from one of those and from elsewhere.
    for (const root of [...roots].sort((a, b) => b - a)) {
      if (root === 0 || root === start || root === loopStart) continue;
      const reach = this.flood(root, roots, none, none);
      for (const id of reach) if (preds.get(id)?.some((p) => !reach.has(p))) roots.add(id);
    }
    // Every root becomes a chain: a branch per leaf, the leaves pointing at the chains of their roots.
    this.op = [I_FAIL];
    this.x = [0];
    this.y = [0];
    const match = this.emit(I_MATCH, 0, 0); // one is enough
    const head = new Map([[0, 0]]);
    const todo = []; // instructions whose x still names an old root
    for (const root of roots) {
      if (root === 0) continue;
      const items = [];
      this.flood.call(
        { op, x, y },
        root,
        roots,
        (id) => {
          if (op[id] === I_FAIL) return;
          if (op[id] === I_MATCH) items.push(match);
          else {
            items.push(this.emit(op[id], x[id], y[id]));
            todo.push(items[items.length - 1]);
          }
        },
        (id) => items.push(-id),
      );
      let next = 0;
      for (let i = items.length - 1; i >= 0; i--) {
        next = this.emit(I_ALT, Math.max(items[i], 0), next);
        if (items[i] < 0) {
          this.x[next] = -items[i];
          todo.push(next);
        }
      }
      head.set(root, next);
    }
    for (const id of todo) this.x[id] = head.get(this.x[id]);
    this.start = head.get(start);
    this.loopStart = loopStart === start ? 0 : head.get(loopStart);
  }
}

module.exports = { Prog, I_FAIL, I_ALT, I_SET, I_EMPTY, I_CAP, I_MATCH };
