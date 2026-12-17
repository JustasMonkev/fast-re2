'use strict';
// RE2's rewriting of alternations (parse.cc, FactorAlternation): abc|abd|x|y becomes ab(?:c|d)|[xy].
// It makes programs smaller, and around loops that can match nothing it also decides which match wins.
const {
  EMPTY,
  LIT,
  CLASS,
  CAT,
  ALT,
  REPEAT,
  BYTE,
  FOLD,
  leaf,
  tree,
  classNode,
  isAssert,
} = require('./ast.js');
const { foldRanges, norm } = require('./ranges.js');

const isChar = (op) => op === LIT || op === CLASS || op === BYTE;

/**
 * A number for pieces RE2 treats as literal text: characters, and ASCII letters of either case. -1 for others.
 */
function textKey(re) {
  if (re.op === LIT) return re.cp * 2 + (re.fl & FOLD ? 1 : 0);
  const cc = re.cc;
  return re.op === CLASS &&
    cc.length === 4 &&
    cc[0] === cc[1] &&
    cc[2] === cc[3] &&
    cc[2] === cc[0] + 32 &&
    cc[0] >= 65 &&
    cc[0] <= 90
    ? cc[2] * 2 + 1
    : -1;
}

function equal(a, b) {
  if (a === b) return true;
  if (a.op !== b.op) return false;
  if (a.op === LIT) return a.cp === b.cp;
  if (a.op === CLASS) return a.cc.length === b.cc.length && a.cc.every((v, i) => v === b.cc[i]);
  if (a.op === REPEAT) return a.min === b.min && a.max === b.max && equal(a.subs[0], b.subs[0]);
  return isAssert(a.op) || a.op === BYTE;
}

// Pieces that may be shared. Others, loops above all, would lose paths.
const shareable = (re) =>
  isAssert(re.op) ||
  re.op === CLASS ||
  re.op === BYTE ||
  (re.op === REPEAT && re.min === re.max && isChar(re.subs[0].op));

// While it is being factored an alternative is a list of pieces and the index of the first one left.
const open = (re) => ({ q: re.op === CAT ? re.subs : re.op === EMPTY ? [] : [re], at: 0 });
function close({ q, at }) {
  const n = q.length - at;
  if (n === 0) return leaf(EMPTY, 0);
  if (n === 1) return q[at];
  return tree(CAT, 0, at === 0 ? q : q.slice(at));
}

// How deep shared beginnings may nest, as in a|aa|aaa|... See MAXDEPTH in parse.js.
const MAX_LEVELS = 100;

/**
 * One node for the alternatives (Node[]), in order of preference. null when so many of them begin with one another
 * that the tree would be too deep.
 */
function alternation(alts) {
  const list = alts.flatMap((a) => (a.op === ALT ? a.subs : [a])).map(open);
  const factored = factor(list, 0);
  return factored === null ? null : join(factored);
}
const join = (list) => (list.length === 1 ? close(list[0]) : tree(ALT, 0, list.map(close)));

// level: in how many shared beginnings the list is. Returns null for too many.
function factor(list, level) {
  if (level > MAX_LEVELS) return null;
  if (list.length > 1) list = shareText(list, level);
  if (list !== null && list.length > 1) list = sharePiece(list, level);
  return list !== null && list.length > 1 ? mergeCharacters(list) : list;
}

// What replaces the neighbours first..last, which all begin with the same n pieces, or null.
function share(list, first, last, n, level) {
  const { q, at } = list[first];
  const rest = [];
  for (let i = first; i < last; i++) rest.push({ q: list[i].q, at: list[i].at + n });
  const factored = factor(rest, level + 1);
  if (factored === null) return null;
  const tail = join(factored);
  return { q: q.slice(at, at + n).concat(tail.op === CAT ? tail.subs : [tail]), at: 0 };
}

// Round 1: common leading text.
function shareText(list, level) {
  const out = [];
  for (let i = 0; i < list.length;) {
    const a = list[i];
    let n = 0; // length of the text all of i..j begin with
    while (a.at + n < a.q.length) {
      const k = textKey(a.q[a.at + n]);
      if (k < 0 || (k & 1) !== (textKey(a.q[a.at]) & 1)) break;
      n++;
    }
    let j = i + 1;
    for (; n > 0 && j < list.length; j++) {
      const b = list[j];
      let m = 0;
      while (m < n && b.at + m < b.q.length && textKey(a.q[a.at + m]) === textKey(b.q[b.at + m]))
        m++;
      if (m === 0) break;
      n = m;
    }
    const one = j === i + 1 ? a : share(list, i, j, n, level);
    if (one === null) return null;
    out.push(one);
    i = j;
  }
  return out;
}

// Round 2: a common leading piece.
function sharePiece(list, level) {
  const out = [];
  for (let i = 0; i < list.length;) {
    const a = list[i];
    let j = i + 1;
    if (a.at < a.q.length && shareable(a.q[a.at]))
      while (j < list.length) {
        const b = list[j];
        if (b.at === b.q.length || !equal(a.q[a.at], b.q[b.at])) break;
        j++;
      }
    const one = j === i + 1 ? a : share(list, i, j, 1, level);
    if (one === null) return null;
    out.push(one);
    i = j;
  }
  return out;
}

// RE2 turns [Kk] into a literal "k" of either case. On its own that stands for these two letters, but here RE2 adds
// all characters that differ only in case, which are more for two letters: a|[Kk] matches the Kelvin sign.
function rangesOf(re) {
  const key = textKey(re);
  return key === 107 * 2 + 1 || key === 115 * 2 + 1 ? foldRanges(re.cc) : re.cc;
}

// Round 3: neighbours of one character each become one class.
function mergeCharacters(list) {
  const single = ({ q, at }) => at === q.length - 1 && (q[at].op === LIT || q[at].op === CLASS);
  const out = [];
  for (let i = 0; i < list.length;) {
    let j = i + 1;
    if (single(list[i])) while (j < list.length && single(list[j])) j++;
    if (j === i + 1) out.push(list[i]);
    else {
      const r = [];
      for (let k = i; k < j; k++) {
        const re = list[k].q[list[k].at];
        if (re.op === LIT) r.push(re.cp, re.cp);
        else for (const v of rangesOf(re)) r.push(v);
      }
      out.push(open(classNode(norm(r))));
    }
    i = j;
  }
  return out;
}

module.exports = { alternation };
