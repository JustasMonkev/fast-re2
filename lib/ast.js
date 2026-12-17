'use strict';
// The syntax tree. Nodes are immutable, so patterns and passes may share them.

// Operators. The order matters in one place: BOL..NWB are the empty-width assertions.
const NOMATCH = 0;
const EMPTY = 1;
const LIT = 2; // one code point: cp
const CLASS = 3; // a set of code points: cc
const CAT = 4;
const ALT = 5;
const STAR = 6;
const PLUS = 7;
const QUEST = 8;
const REPEAT = 9; // {min,max}; max -1 = no limit
const CAP = 10; // capturing group number `min`
const BOL = 11; // (?m)^
const EOL = 12; // (?m)$
const BOT = 13; // \A
const EOT = 14; // \z
const WB = 15; // \b
const NWB = 16; // \B
const BYTE = 17; // \C
const MATCHED = 18; // in the tree of a set: pattern number `min` has matched

// Parse flags, with RE2's values.
const FOLD = 1;
const DOTNL = 8;
const ONELINE = 16;
const NONGREEDY = 64;
const NEVERCAP = 2048; // (...) is like (?:...), but a named group is still a group

class Node {
  constructor(op, fl, cp, cc, subs, min, max) {
    this.op = op;
    this.fl = fl;
    this.cp = cp;
    this.cc = cc;
    this.subs = subs;
    this.min = min;
    this.max = max;
  }
}

const leaf = (op, fl) => new Node(op, fl, -1, null, null, 0, 0);
const lit = (cp, fl) => new Node(LIT, fl, cp, null, null, 0, 0);
const cls = (cc, fl) => new Node(CLASS, fl, -1, cc, null, 0, 0);
const tree = (op, fl, subs, min = 0, max = 0) => new Node(op, fl, -1, null, subs, min, max);

/** The smallest node for a range list. */
function classNode(r) {
  if (r.length === 0) return leaf(NOMATCH, 0);
  return r.length === 2 && r[0] === r[1] ? lit(r[0], 0) : cls(r, 0);
}

const isUnary = (op) => op === STAR || op === PLUS || op === QUEST;
const isLoop = (op) => isUnary(op) || op === REPEAT;
const isAssert = (op) => op >= BOL && op <= NWB;

/** [min, max] of a repetition node; max -1 = no limit. */
function bounds(re) {
  if (re.op === STAR) return [0, -1];
  if (re.op === PLUS) return [1, -1];
  return re.op === QUEST ? [0, 1] : [re.min, re.max];
}

/** Can re match the empty string (assertions counting as empty)? */
function nullable(re) {
  switch (re.op) {
    case NOMATCH:
    case LIT:
    case CLASS:
    case BYTE:
      return false;
    case CAT:
      return re.subs.every(nullable);
    case ALT:
      return re.subs.some(nullable);
    case PLUS:
    case CAP:
      return nullable(re.subs[0]);
    case REPEAT:
      return re.min === 0 || nullable(re.subs[0]);
  }
  return true;
}

const contains = (re, op) =>
  re.op === op || (re.subs !== null && re.subs.some((x) => contains(x, op)));
/** Every match starts at the beginning of the text. */
const anchoredStart = (re) =>
  re.op === BOT || ((re.op === CAT || re.op === CAP) && anchoredStart(re.subs[0]));
/** Every match starts at the beginning of a line, and the pattern needs no other (?m)^ for that. */
const startsLine = (re) =>
  re.op === BOL || ((re.op === CAT || re.op === CAP) && startsLine(re.subs[0]));
/** Every match stops at the end of the text. */
const anchoredEnd = (re) =>
  re.op === EOT || ((re.op === CAT || re.op === CAP) && anchoredEnd(re.subs[re.subs.length - 1]));

module.exports = {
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
  BYTE,
  MATCHED,
  FOLD,
  DOTNL,
  ONELINE,
  NONGREEDY,
  NEVERCAP,
  Node,
  leaf,
  lit,
  cls,
  tree,
  classNode,
  isUnary,
  isLoop,
  isAssert,
  bounds,
  nullable,
  contains,
  anchoredStart,
  startsLine,
  anchoredEnd,
};
