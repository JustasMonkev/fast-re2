'use strict';
// Finds a match straight from the program, without an alphabet or a DFA. Those take longer to build than the first few
// short texts take this way. Like RE2's BitState: it backtracks, but visits each (instruction, position) pair at most
// once per text, so the time stays linear.
const { hasCp } = require('./ranges.js');
const { C_BOT, AT_END, ctxOf, holds } = require('./alphabet.js');
const { I_ALT, I_SET, I_EMPTY, I_CAP, I_MATCH } = require('./prog.js');

const MAX_BITS = 1 << 16; // pairs

// Scratch memory, shared because no search runs inside another
const visited = new Int32Array(MAX_BITS >>> 5);
let work = new Int32Array(256);

// The character at s[i]; units of byte carriers are below 256 and go the first way.
function codePoint(s, i) {
  const c = s.charCodeAt(i);
  if (c < 0xd800 || c > 0xdfff) return c;
  const wide = s.codePointAt(i);
  return wide > 0xffff ? wide : 0xfffd;
}

class Direct {
  constructor(prog, ncap) {
    this.p = prog;
    this.slots = 2 * ncap + 2;
    const { op, x, y, start } = prog;
    let id = start;
    while (op[id] === I_CAP) id = x[id];
    this.first = op[id] === I_SET ? prog.A.sets[y[id]] : null; // what a match starts with, when that is simple
  }

  /**
   * [start, end, ...groups] of the first match at or after p, or at p only when `fixed`. null: there is none.
   * undefined: too much to do.
   */
  run(s, p, fixed) {
    const { op, x, y, n: N, start } = this.p;
    const { sets } = this.p.A;
    const n = s.length;
    const bits = (n - p + 1) * N;
    if (bits > MAX_BITS) return undefined;
    visited.fill(0, 0, (bits + 31) >>> 5);
    const caps = new Array(this.slots).fill(-1);
    for (let b = p; b <= n; b++) {
      if (this.first !== null && !fixed) {
        while (b < n && !hasCp(this.first, codePoint(s, b))) b++;
        if (b === n) return null;
      }
      if (b > p && b < n && (s.charCodeAt(b) & 0xfc00) === 0xdc00 && s.codePointAt(b - 1) > 0xffff)
        continue; // inside a pair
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
          const bit = (i - p) * N + id;
          if (visited[bit >>> 5] & (1 << (bit & 31))) break;
          visited[bit >>> 5] |= 1 << (bit & 31);
          const o = op[id];
          if (o === I_SET) {
            if (i >= n) break;
            const c = codePoint(s, i);
            if (!hasCp(sets[y[id]], c)) break;
            i += c > 0xffff ? 2 : 1;
          } else if (o === I_ALT) {
            if (sp + 4 > work.length) work = grown(work);
            work[sp++] = y[id];
            work[sp++] = i;
          } else if (o === I_CAP) {
            if (sp + 4 > work.length) work = grown(work);
            work[sp++] = ~y[id];
            work[sp++] = caps[y[id]];
            caps[y[id]] = i;
          } else if (o === I_EMPTY) {
            const before = i === 0 ? C_BOT : ctxOf(s.charCodeAt(i - 1));
            if (!holds(y[id], before, i === n ? AT_END : ctxOf(s.charCodeAt(i)))) break;
          } else {
            if (o !== I_MATCH) break;
            caps[0] = b;
            caps[1] = i;
            return caps;
          }
          id = x[id];
        }
      }
      if (fixed) break;
    }
    return null;
  }
}

function grown(array) {
  const bigger = new Int32Array(array.length * 2);
  bigger.set(array);
  return bigger;
}

module.exports = { Direct };
