'use strict';
// RE2 refuses patterns whose UTF-8 program passes a memory limit ("pattern too large"). This counts the
// instructions RE2 would emit (compile.cc), so the same patterns are refused.
const {
  NOMATCH,
  LIT,
  CLASS,
  CAT,
  ALT,
  STAR,
  PLUS,
  QUEST,
  REPEAT,
  CAP,
  EMPTY,
  EOT,
  leaf,
  tree,
  isUnary,
  nullable,
} = require('./ast.js');
const { hasCp } = require('./ranges.js');
const { alternation } = require('./factor.js');
const { Alphabet } = require('./alphabet.js');
const { toBytePattern } = require('./bytes.js');
const { coalesce } = require('./simplify.js');
// Instructions allowed for a memory budget. A single pattern gets two thirds of 8 MB.
const limit = (memory) => Math.floor((memory - 432) / 8);
const LIMIT = limit(((8 << 20) * 2) / 3);
const sizes = new Map(); // by the text of the range list
const known = new WeakMap(); // by the list itself, as most patterns share the lists of \d, \w and so on
function classSize(cc) {
  let r = known.get(cc);
  if (r !== undefined) return r;
  const key = cc.join();
  r = sizes.get(key) ?? measureClass(cc);
  if (sizes.size < 256) sizes.set(key, r);
  known.set(cc, r);
  return r;
}
function measureClass(cc) {
  // Compiler::AddRuneRangeUTF8 with its suffix cache and prefix trie
  const alt = [0],
    lo = [0],
    hi = [0],
    a = [0],
    b = [0],
    cache = new Map(),
    cached = new Set();
  let n = 0,
    root = 0;
  const mk = (l, h, next) => {
    n++;
    alt.push(0);
    lo.push(l);
    hi.push(h);
    a.push(next);
    b.push(0);
    return alt.length - 1;
  };
  const mkc = (l, h, next) => {
    const k = next * 65536 + l * 256 + h;
    let id = cache.get(k);
    if (id === undefined) {
      id = mk(l, h, next);
      cache.set(k, id);
      cached.add(id);
    }
    return id;
  };
  const eq = (i, j) => !alt[i] && lo[i] === lo[j] && hi[i] === hi[j];
  const join = (root, id) => {
    let br = 0,
      onAlt = false;
    if (!alt[root]) {
      if (eq(root, id)) br = root;
    } else if (eq(b[root], id)) {
      br = b[root];
      onAlt = true;
    }
    if (!br) {
      n++;
      alt.push(1);
      lo.push(0);
      hi.push(0);
      a.push(root);
      b.push(id);
      return alt.length - 1;
    }
    if (cached.has(br)) {
      br = mk(lo[br], hi[br], a[br]);
      if (onAlt) b[root] = br;
      else root = br;
    }
    const out = a[id];
    if (!cached.has(id)) n--;
    a[br] = join(a[br], out);
    return root;
  };
  const suffix = (id) => {
    root = root ? join(root, id) : id;
  };
  const range = (l, h) => {
    if (l > h) return;
    if (l === 0x80 && h === 0x10ffff) {
      const c1 = mk(0x80, 0xbf, 0);
      suffix(mk(0xc2, 0xdf, c1));
      const c2 = mk(0x80, 0xbf, c1);
      suffix(mk(0xe0, 0xef, c2));
      suffix(mk(0xf0, 0xf4, mk(0x80, 0xbf, c2)));
      return;
    }
    for (const m of [0x7f, 0x7ff, 0xffff])
      if (l <= m && m < h) {
        range(l, m);
        range(m + 1, h);
        return;
      }
    if (h < 0x80) {
      suffix(mk(l, h, 0));
      return;
    }
    const len = h < 0x800 ? 2 : h < 0x10000 ? 3 : 4;
    for (let i = 1; i < 4; i++) {
      const m = (1 << (6 * i)) - 1;
      if ((l & ~m) !== (h & ~m)) {
        if (l & m) {
          range(l, l | m);
          range((l | m) + 1, h);
          return;
        }
        if ((h & m) !== m) {
          range(l, (h & ~m) - 1);
          range(h & ~m, h);
          return;
        }
      }
    }
    const byte = (c, i) =>
      i === 0
        ? [0, 0, 0xc0, 0xe0, 0xf0][len] | (c >> (6 * (len - 1)))
        : 0x80 | ((c >> (6 * (len - 1 - i))) & 63);
    let id = 0;
    for (let i = len - 1; i >= 0; i--) {
      const x = byte(l, i),
        y = byte(h, i);
      id = i === len - 1 || (x < y && i !== 0) ? mkc(x, y, id) : mk(x, y, id);
    }
    suffix(id);
  };
  let folds = true;
  for (let c = 65; c <= 90; c++)
    if (hasCp(cc, c) !== hasCp(cc, c + 32)) {
      folds = false;
      break;
    }
  for (let i = 0; i < cc.length; i += 2)
    if (!(folds && cc[i] >= 65 && cc[i + 1] <= 90)) range(cc[i], cc[i + 1]);
  return { n, ...flatten(root, alt, a, b) };
}

/**
 * What Prog::Flatten makes of the instructions reached from `root`: lists without branches. An instruction that is
 * the target of a byte range, or that several lists share, gets a list of its own (a "root"), and the
 * others jump there with a no-op. Instruction 0 stands for whatever follows.
 */
function flatten(root, alt, a, b) {
  const roots = new Set([0, root]);
  const parents = new Map(); // branches that lead to an instruction
  const seen = new Set([0]);
  const todo = [root];
  while (todo.length > 0) {
    const id = todo.pop();
    if (seen.has(id)) continue;
    seen.add(id);
    if (alt[id] === 0) {
      roots.add(a[id]);
      todo.push(a[id]);
      continue;
    }
    for (const to of [a[id], b[id]]) {
      if (parents.has(to)) parents.get(to).push(id);
      else parents.set(to, [id]);
      todo.push(to);
    }
  }
  // All that a root reaches through branches alone, other roots included.
  const reach = (from) => {
    const found = new Set();
    const stack = [from];
    while (stack.length > 0) {
      const id = stack.pop();
      if (found.has(id)) continue;
      found.add(id);
      if ((id === from || !roots.has(id)) && alt[id] === 1) stack.push(a[id], b[id]);
    }
    return found;
  };
  for (const from of [...roots].sort((x, y) => y - x)) {
    const found = reach(from);
    for (const id of found)
      if (!roots.has(id) && parents.get(id)?.some((parent) => !found.has(parent))) roots.add(id);
  }
  let leaves = 0;
  let nops = 0;
  for (const from of roots) {
    if (from === 0) continue;
    for (const id of reach(from)) {
      if (id !== from && roots.has(id)) nops++;
      else if (alt[id] === 0) leaves++;
    }
  }
  return { leaves, nops, lists: roots.size - 1 };
}

function size(re) {
  switch (re.op) {
    case NOMATCH:
      return 0;
    case LIT:
      return re.cp < 0x80 ? 1 : re.cp < 0x800 ? 2 : re.cp < 0x10000 ? 3 : 4;
    case CLASS:
      return classSize(re.cc).n;
    case CAT:
    case ALT: {
      let n = re.op === ALT ? re.subs.length - 1 : 0;
      for (const s of re.subs) n += size(s);
      return n;
    }
    case STAR:
      return size(re.subs[0]) + (nullable(re.subs[0]) ? 2 : 1);
    case PLUS:
    case QUEST:
      return size(re.subs[0]) + 1;
    case CAP:
      return size(re.subs[0]) + 2;
    case REPEAT: {
      const n = size(re.subs[0]);
      return re.max < 0 ? n * Math.max(re.min, 1) + 1 : n * re.max + re.max - re.min;
    }
  }
  return 1; // EMPTY, assertions, \C
}
const bound = (re) => {
  // cheap upper bound, so ordinary patterns never pay for the exact count
  let n = re.op === CLASS ? 16 * re.cc.length : 4;
  if (re.subs !== null) for (const s of re.subs) n += bound(s);
  return re.op === REPEAT ? n * Math.max(re.min, re.max, 1) + 2 : n;
};
// RE2 merges x+x{0,9} into x+ before it compiles, so that is what has to be measured.
const tooLarge = (re) => bound(re) > LIMIT && size(coalesce(re)) + 4 > LIMIT;

/**
 * Does RE2::Set refuse these patterns for this memory budget? RE2 wants room for twenty DFA states, the
 * largest of which lists every instruction (DFA::DFA in dfa.cc).
 */
function setTooLarge(sources, trees, anchor, maxMem) {
  // Programs of up to 512 instructions also get the tables of another matcher, which take 2 bytes each.
  const memory = (n, nops, lists, classes) =>
    596 + (n > 512 ? 24 : 26) * n + 4 * nops + 20 * (28 + 8 * classes + 4 * lists);
  let most = 8;
  for (const re of trees) most += bound(re) + 2;
  if (memory(most, most, most, 256) <= maxMem) return false;
  // Patterns are sorted and their common beginnings shared before they are compiled.
  const order = sources.map((_, i) => i).sort((a, b) => (sources[a] < sources[b] ? -1 : 1));
  const alts = order.map((i) => {
    const re = trees[i];
    const end = [leaf(EMPTY, 0)]; // stands for the instruction that reports the match
    if (anchor === 'both') end.unshift(leaf(EOT, 0));
    return tree(CAT, 0, (re.op === CAT ? re.subs : [re]).concat(end));
  });
  const all =
    alts.length === 0 ? leaf(NOMATCH, 0) : coalesce(alternation(alts) ?? tree(ALT, 0, alts));
  if (size(all) + 4 > limit(maxMem)) return true;
  const open = anchor === 'unanchored' ? 1 : 0; // the loop in front
  const { n, nops, lists } = afterFlattening(all);
  const ends = Math.max(alts.length - 1, 0); // every pattern ends in a list of its own
  const need = (classes) => memory(n + (open ? 2 : 1), nops, lists + ends + 1, classes);
  if (need(1) > maxMem) return true;
  if (need(256) <= maxMem) return false;
  const A = new Alphabet();
  const walk = (re) => {
    if (re.op === LIT) A.add([re.cp, re.cp]);
    else if (re.op === CLASS) A.add(re.cc);
    if (re.subs !== null) re.subs.forEach(walk);
  };
  walk(toBytePattern(all));
  A.build();
  return need(A.K) > maxMem;
}

const isStar = (re) => re.op === STAR || (re.op === REPEAT && re.min === 0 && re.max < 0);

// Can it never match? RE2 drops such parts, and all they are in sequence with.
function impossible(re) {
  switch (re.op) {
    case NOMATCH:
      return true;
    case CLASS:
      return re.cc.length === 0;
    case CAT:
      return re.subs.some(impossible);
    case ALT:
      return re.subs.every(impossible);
    case PLUS:
    case CAP:
      return impossible(re.subs[0]);
    case REPEAT:
      return re.min > 0 && impossible(re.subs[0]);
  }
  return false;
}

// The same for a tree: how many instructions there are, how many of them no-ops, and in how many lists.
function afterFlattening(re) {
  if (impossible(re)) return { n: 0, nops: 0, lists: 0 };
  if (re.op === EMPTY || (re.op === REPEAT && re.max === 0)) return { n: 1, nops: 0, lists: 0 };
  if (re.op === CLASS) {
    const { leaves, nops, lists } = classSize(re.cc);
    return { n: leaves + nops, nops, lists };
  }
  if (re.subs === null) {
    const n = size(re);
    return { n, nops: 0, lists: n };
  }
  const sum = { n: isUnary(re.op) ? 1 : 0, nops: 0, lists: 0 };
  for (const x of re.subs) {
    const r = afterFlattening(x);
    sum.n += r.n;
    sum.nops += r.nops;
    sum.lists += r.lists;
  }
  if (re.op === ALT) {
    sum.lists -= re.subs.length - 1; // all of them go on at the same place
    // A loop begins a list of its own, and where the alternatives part there has to be a jump to it.
    const jumps = re.subs.filter(isStar).length;
    sum.n += jumps;
    sum.nops += jumps;
    sum.lists += jumps;
  }
  if (re.op !== REPEAT) return sum;
  const times = Math.max(re.min, re.max, 1);
  return { n: sum.n * times, nops: sum.nops * times, lists: sum.lists * times };
}

module.exports = { tooLarge, setTooLarge };
