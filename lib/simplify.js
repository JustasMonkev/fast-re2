'use strict';
// RE2's simplifier (simplify.cc): counted repetitions become *, + and ?. What is left as REPEAT stands for nested ?s.
const {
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
  BYTE,
  NONGREEDY,
  leaf,
  tree,
  isLoop,
  isAssert,
  bounds,
} = require('./ast.js');
const { unary } = require('./parse.js');

// CoalesceWalker: x*x+ -> x{1,} and so on. It can change which match wins inside nullable loops, so it has
// to be copied too.
const atomic = (op) => op === LIT || op === CLASS || op === BYTE;
const same = (a, b) =>
  a === b ||
  (a.op === b.op &&
    (a.op === LIT
      ? a.cp === b.cp
      : a.op === BYTE ||
        a.cc === b.cc ||
        (a.cc.length === b.cc.length && a.cc.every((v, i) => v === b.cc[i]))));
function coalesce(re) {
  if (re.subs === null) return re;
  let list = re.subs;
  for (let i = 0; i < list.length; i++) {
    const s = coalesce(list[i]);
    if (s === list[i]) continue;
    if (list === re.subs) list = list.slice();
    list[i] = s;
  }
  if (re.op === CAT) list = merged(list);
  return list === re.subs ? re : tree(re.op, re.fl, list, re.min, re.max);
}
// The parts of a sequence, with neighbours merged; the same array when there is nothing to merge.
function merged(list) {
  const out = [];
  for (const b of list) {
    const a = out[out.length - 1];
    if (a && isLoop(a.op) && atomic(a.subs[0].op)) {
      const x = a.subs[0];
      const more = isLoop(b.op) && same(x, b.subs[0]) && (a.fl & NONGREEDY) === (b.fl & NONGREEDY);
      if (more || (atomic(b.op) && same(x, b))) {
        const [lo, hi] = bounds(a);
        const [l2, h2] = more ? bounds(b) : [1, 1];
        out[out.length - 1] = tree(REPEAT, a.fl, [x], lo + l2, hi < 0 || h2 < 0 ? -1 : hi + h2);
        continue;
      }
    }
    out.push(b);
  }
  return out.length < list.length ? out : list;
}
function simplify(re) {
  switch (re.op) {
    case CAT:
    case ALT: {
      let ch = null;
      for (let i = 0; i < re.subs.length; i++) {
        const s = simplify(re.subs[i]);
        if (s !== re.subs[i]) (ch ??= re.subs.slice())[i] = s;
      }
      return ch ? tree(re.op, re.fl, ch) : re;
    }
    case CAP: {
      const s = simplify(re.subs[0]);
      return s === re.subs[0] ? re : tree(CAP, re.fl, [s], re.min);
    }
    case STAR:
    case PLUS:
    case QUEST: {
      const s = simplify(re.subs[0]);
      if (s.op === EMPTY) return s;
      if (s === re.subs[0]) return re;
      return s.op === re.op && s.fl === re.fl ? s : tree(re.op, re.fl, [s]);
    }
    case REPEAT: {
      const s = simplify(re.subs[0]),
        fl = re.fl;
      let { min, max } = re;
      if (s.op === EMPTY) return s;
      if (
        isAssert(s.op) ||
        ((s.op === CAT || s.op === ALT) && s.subs.every((x) => isAssert(x.op)))
      ) {
        min = Math.min(min, 1);
        max = Math.min(max, 1);
      }
      if (max === -1) {
        if (min === 0) return unary(STAR, s, fl);
        if (min === 1) return unary(PLUS, s, fl);
        const a = new Array(min - 1).fill(s);
        a.push(unary(PLUS, s, fl));
        return tree(CAT, 0, a);
      }
      if (max === 0) return leaf(EMPTY, 0);
      if (min === 1 && max === 1) return s;
      const a = new Array(min).fill(s);
      if (max > min) {
        // x{0,3} is (x(x(x)?)?)?, or a REPEAT of x and the innermost x?, which does not nest a thousand levels deep
        const last = unary(QUEST, s, fl);
        a.push(max - min === 1 ? last : tree(REPEAT, fl, [s, last], 0, max - min));
      }
      return a.length === 1 ? a[0] : tree(CAT, 0, a);
    }
  }
  return re;
}
module.exports = { coalesce, simplify };
