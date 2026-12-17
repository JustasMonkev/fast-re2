'use strict';
// Lists of alternatives as one unit, for large programs.
//
// Read as bytes, a class like \p{L} is a branch with hundreds of leaves, and a pattern like \p{L}{500} has all of
// them many times. RE2 cuts its programs into lists and keeps only the head of a list in its DFA states. This does
// the same: a tree of branches that ends in nothing but characters is entered as a whole, and where a character
// leads from there is looked up.
const { I_FAIL, I_ALT, I_SET } = require('./prog.js');

const MIN_PROG = 4000; // instructions; below that looking at each of them is fast enough
const MAX_KEPT = 1 << 17; // answers of after()

class Lists {
  constructor(prog, whole) {
    this.p = prog;
    this.whole = whole; // per instruction: 1 for the branches that stand for everything below them
    this.kept = new Map();
  }

  /** The instructions after one character of class k, from the list that begins with branch id, in order. */
  after(id, k) {
    const { K, member } = this.p.A;
    const key = id * K + k;
    let found = this.kept.get(key);
    if (found !== undefined) return found;
    const { op, x, y } = this.p;
    found = [];
    const stack = [id];
    while (stack.length > 0) {
      id = stack.pop();
      for (; op[id] === I_ALT; id = x[id]) stack.push(y[id]);
      if (op[id] === I_SET && member[y[id] * K + k] === 1) found.push(x[id]);
    }
    if (this.kept.size >= MAX_KEPT) this.kept.clear();
    this.kept.set(key, found);
    return found;
  }
}

/** null for programs that have no use for it. */
function listsOf(prog) {
  if (prog.n < MIN_PROG) return null;
  if (prog.lists !== undefined) return prog.lists;
  const { op, x, y, n } = prog;
  // The number of leaves below a branch, 0 when something else than characters is among them. A branch that leads to
  // a later instruction may be part of a loop and does not count.
  const size = new Float64Array(n);
  for (let id = 1; id < n; id++) {
    if (op[id] === I_SET) size[id] = 1;
    else if (op[id] === I_ALT && x[id] < id && y[id] < id) {
      const left = size[x[id]];
      const right = size[y[id]];
      if ((left > 0 || op[x[id]] === I_FAIL) && (right > 0 || op[y[id]] === I_FAIL))
        size[id] = left + right;
    }
  }
  // Only branches that something else than such a list leads to are entered. Lists may overlap. When that adds up to
  // much more than the program, time would no longer be bound by its size.
  const whole = new Uint8Array(n);
  let total = 0;
  const enter = (id) => {
    if (op[id] !== I_ALT || size[id] < 2 || whole[id] === 1) return;
    whole[id] = 1;
    total += size[id];
  };
  enter(prog.start);
  enter(prog.loopStart);
  for (let id = 1; id < n; id++) {
    if (op[id] === I_ALT && size[id] > 0) continue;
    enter(x[id]);
    if (op[id] === I_ALT) enter(y[id]);
  }
  prog.lists = total === 0 || total > 4 * n ? null : new Lists(prog, whole);
  return prog.lists;
}

module.exports = { listsOf };
