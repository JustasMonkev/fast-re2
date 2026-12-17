'use strict';
// RE2's parser (parse.cc): the same syntax, the same errors, the same small rewrites.
const {
  EMPTY,
  CAT,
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
  FOLD,
  DOTNL,
  ONELINE,
  NONGREEDY,
  NEVERCAP,
  leaf,
  lit,
  cls,
  tree,
  classNode,
  isUnary,
} = require('./ast.js');
const { INVALID } = require('./bytes.js');
const { printable } = require('./translate.js');
const {
  MAXCP,
  WORD,
  isHex,
  norm,
  negate,
  hasCp,
  cycleFold,
  foldRanges,
  unicodeSet,
} = require('./ranges.js');
const { alternation } = require('./factor.js');

const MAXREP = 1000;
// RE2 has no depth limit. These keep the recursive passes off the end of the JavaScript stack: in a fresh process
// they get through more than twice as much.
const MAXDEPTH = 250; // of groups
const MAXHEIGHT = 1200; // of the tree, which shared beginnings make higher, see factor.js

const letters = []; // 'a'..'z' under (?i); leaves are immutable so every pattern can share them
for (let c = 97; c < 123; c++)
  letters.push(
    cls(
      c === 107
        ? [75, 75, 107, 107, 0x212a, 0x212a]
        : c === 115
          ? [83, 83, 115, 115, 0x17f, 0x17f]
          : [c - 32, c - 32, c, c],
      0,
    ),
  );

const DIGIT = [48, 57],
  SPACE = [9, 10, 12, 13, 32, 32];
const perl = {
  d: cls(DIGIT, 0),
  D: cls(negate(DIGIT), 0),
  s: cls(SPACE, 0),
  S: cls(negate(SPACE), 0),
  w: cls(WORD, 0),
  W: cls(negate(WORD), 0),
};
const posix = {
  alnum: [48, 57, 65, 90, 97, 122],
  alpha: [65, 90, 97, 122],
  ascii: [0, 127],
  blank: [9, 9, 32, 32],
  cntrl: [0, 31, 127, 127],
  digit: DIGIT,
  graph: [33, 126],
  lower: [97, 122],
  print: [32, 126],
  punct: [33, 47, 58, 64, 91, 96, 123, 126],
  space: [9, 13, 32, 32],
  upper: [65, 90],
  word: WORD,
  xdigit: [48, 57, 65, 70, 97, 102],
};
const ANYNL = cls([0, MAXCP], 0),
  ANYNONL = cls([0, 9, 11, MAXCP], 0);

// Messages end at the first NUL, as they pass through a C string in node-re2.
const fail = (msg, arg) => {
  if (arg !== undefined) msg += ': ' + printable(arg.replace(INVALID, ''));
  throw new SyntaxError(msg.split('\0', 1)[0]);
};
const badUtf8 = () => fail('invalid UTF-8');
// For parts of a pattern that are not read with cpAt()
const checked = (text) => (text.includes(INVALID) ? badUtf8() : text);

class Frame {
  constructor(cap, name, fl) {
    this.cap = cap;
    this.name = name;
    this.fl = fl;
    this.alts = null;
    this.seq = [];
  }
}
function unary(op, sub, fl) {
  // Regexp::StarPlusOrQuest
  if (isUnary(sub.op) && sub.fl === fl)
    return sub.op === op || sub.op === STAR ? sub : tree(STAR, fl, sub.subs);
  return tree(op, fl, [sub]);
}
function repDepth(re, arg) {
  // RepetitionWalker
  if (re.op === REPEAT) {
    const m = re.max < 0 ? re.min : re.max;
    if (m > 0) arg = Math.floor(arg / m);
  }
  let r = arg;
  if (re.subs)
    for (const s of re.subs) {
      const v = repDepth(s, arg);
      if (v < r) r = v;
    }
  return r;
}
function concat(f) {
  const q = f.seq;
  f.seq = [];
  if (!q.length) return leaf(EMPTY, 0);
  if (q.length === 1) return q[0];
  let flat = false;
  for (let i = 0; i < q.length; i++) if (q[i].op === CAT) flat = true;
  return tree(CAT, 0, flat ? q.flatMap((x) => (x.op === CAT ? x.subs : [x])) : q);
}
// Ends a group.
function finish(f) {
  const last = concat(f);
  if (f.alts === null) return last;
  f.alts.push(last);
  return alternation(f.alts) ?? fail('pattern nests too deeply');
}

const groupCache = new Map();
/** The set for \p{name}, folded and negated as asked; undefined when the name is unknown. */
function group(name, fold, neg) {
  const key = (neg ? '^' : '') + (fold ? 'i' : '') + ':' + name;
  let r = groupCache.get(key);
  if (r === undefined) {
    r = name === 'Any' ? [0, MAXCP] : unicodeSet('groups', name);
    if (r === undefined) return undefined;
    if (fold) r = foldRanges(r);
    if (neg) r = negate(r);
    groupCache.set(key, r);
  }
  return r;
}
const nameParts = ['Lu', 'Ll', 'Lt', 'Lm', 'Lo', 'Nl', 'Mn', 'Mc', 'Nd', 'Pc'];
function validName(s) {
  for (const ch of s) {
    const c = ch.codePointAt(0);
    if (!(c < 128 ? hasCp(WORD, c) : nameParts.some((g) => hasCp(unicodeSet('groups', g), c))))
      return false;
  }
  return s.length > 0;
}

/**
 * Parses an already translated pattern. Returns {re, ncap, names}: the tree, the number of groups
 * and [[name, number], ...] or null. Throws a SyntaxError with RE2's message.
 */
function parse(p, flags) {
  const n = p.length;
  let i = 0,
    fl = flags,
    ncap = 0,
    names = null,
    f = new Frame(0, null, fl),
    lastUnary = -1,
    deep = 0;
  const stack = [];
  const cpAt = () => {
    const c = p.codePointAt(i);
    if (c === 0xdbff && p.startsWith(INVALID, i)) badUtf8();
    i += c > 0xffff ? 2 : 1;
    return c;
  };
  const literal = (c) => {
    if (fl & FOLD) {
      if (c < 128) {
        const l = c | 32;
        if (l >= 97 && l <= 122 && c >= 65) {
          f.seq.push(letters[l - 97]);
          return;
        }
      } else {
        let r = cycleFold(c);
        if (r !== c) {
          const a = [c, c];
          for (; r !== c; r = cycleFold(r)) a.push(r, r);
          f.seq.push(cls(norm(a), 0));
          return;
        }
      }
    }
    f.seq.push(lit(c, fl));
  };
  const escape = () => {
    // ParseEscape; i is at the backslash
    const b = i;
    if (++i >= n) fail('trailing \\');
    let c = cpAt(),
      v;
    const bad = () => fail('invalid escape sequence', p.slice(b, i));
    if (c < 128 && !((c >= 48 && c <= 57) || ((c | 32) >= 97 && (c | 32) <= 122 && c >= 65)))
      return c;
    switch (c) {
      case 49:
      case 50:
      case 51:
      case 52:
      case 53:
      case 54:
      case 55:
        if (i >= n || p.charCodeAt(i) < 48 || p.charCodeAt(i) > 55) bad();
      // falls through
      case 48:
        v = c - 48;
        for (let k = 0; k < 2 && i < n; k++) {
          c = p.charCodeAt(i);
          if (c < 48 || c > 55) break;
          v = v * 8 + c - 48;
          i++;
        }
        return v;
      case 120: {
        if (i >= n) bad();
        c = cpAt();
        if (c === 123) {
          if (i >= n) badUtf8();
          let nhex = 0;
          v = 0;
          c = cpAt();
          while (isHex(c)) {
            nhex++;
            v = v * 16 + parseInt(String.fromCharCode(c), 16);
            if (v > MAXCP || i >= n) bad();
            c = cpAt();
          }
          if (c !== 125 || !nhex) bad();
          return v;
        }
        if (i >= n) bad();
        const c1 = cpAt();
        if (!isHex(c) || !isHex(c1)) bad();
        return parseInt(String.fromCharCode(c, c1), 16);
      }
      case 110:
        return 10;
      case 114:
        return 13;
      case 116:
        return 9;
      case 97:
        return 7;
      case 102:
        return 12;
      case 118:
        return 11;
    }
    bad();
  };
  const unicodeGroup = () => {
    // i at \p; returns ranges
    const b = i;
    let neg = p.charCodeAt(i + 1) === 80,
      name;
    i += 2;
    if (p.charCodeAt(i) === 123) {
      const e = p.indexOf('}', i);
      if (e < 0) fail('invalid character class range', checked(p.slice(b)));
      name = checked(p.slice(i + 1, e));
      i = e + 1;
    } else {
      const s = i;
      if (p.startsWith(INVALID, i)) fail('invalid character class range', p.slice(b, i));
      if (i < n) cpAt();
      name = p.slice(s, i);
    }
    if (name.charCodeAt(0) === 94) {
      neg = !neg;
      name = name.slice(1);
    }
    return (
      group(name, (fl & FOLD) !== 0, neg) ?? fail('invalid character class range', p.slice(b, i))
    );
  };
  const charClass = () => {
    // i at [
    const whole = i++;
    let neg = false,
      first = true,
      raw = [],
      done = []; // raw still needs folding, done does not
    const add = (r, sign) => {
      if (sign) {
        for (const v of r) raw.push(v);
      } else for (const v of negate(fl & FOLD ? foldRanges(r) : r)) done.push(v);
    };
    const chr = () => {
      if (i >= n) fail('missing ]', p.slice(whole));
      return p.charCodeAt(i) === 92 ? escape() : cpAt();
    };
    if (p.charCodeAt(i) === 94) {
      i++;
      neg = true;
    }
    while (i < n && (p.charCodeAt(i) !== 93 || first)) {
      first = false;
      const c = p.charCodeAt(i);
      if (n - i > 2) {
        if (c === 91 && p.charCodeAt(i + 1) === 58) {
          const e = p.indexOf(':]', i + 2);
          if (e >= 0) {
            let nm = p.slice(i + 2, e);
            const no = nm.charCodeAt(0) === 94;
            if (no) nm = nm.slice(1);
            if (!Object.hasOwn(posix, nm)) fail('invalid character class range', p.slice(i, e + 2));
            add(posix[nm], !no);
            i = e + 2;
            continue;
          }
        }
        if (c === 92 && (p.charCodeAt(i + 1) | 32) === 112) {
          for (const v of unicodeGroup()) done.push(v);
          continue;
        }
      }
      if (c === 92 && i + 1 < n) {
        const e = p[i + 1],
          g = perl[e.toLowerCase()];
        if (g && Object.hasOwn(perl, e)) {
          add(g.cc, e > 'Z');
          i += 2;
          continue;
        }
      }
      const b = i,
        lo = chr();
      let hi = lo;
      if (n - i >= 2 && p.charCodeAt(i) === 45 && p.charCodeAt(i + 1) !== 93) {
        i++;
        hi = chr();
        if (hi < lo) fail('invalid character class range', p.slice(b, i));
      }
      raw.push(lo, hi);
    }
    if (i >= n) fail('missing ]', p.slice(whole));
    i++;
    if (fl & FOLD && raw.length) raw = foldRanges(raw);
    const r = norm(done.length ? raw.concat(done) : raw);
    return classNode(neg ? negate(r) : r);
  };
  const perlFlags = () => {
    // i at "(?"
    const b = i,
      left = n - i,
      c2 = p.charCodeAt(i + 2),
      c3 = p.charCodeAt(i + 3);
    if (
      (left > 3 && (c2 === 61 || c2 === 33)) ||
      (left > 4 && c2 === 60 && (c3 === 61 || c3 === 33))
    )
      fail('invalid perl operator', p.slice(b, b + (c2 === 60 ? 4 : 3)));
    if ((left > 4 && c2 === 80 && c3 === 60) || (left > 3 && c2 === 60)) {
      const s = i + (c2 === 80 ? 4 : 3),
        e = p.indexOf('>', s);
      if (e < 0) fail('invalid named capture group', checked(p.slice(b)));
      const name = checked(p.slice(s, e));
      if (!validName(name)) fail('invalid named capture group', p.slice(b, e + 1));
      names ??= [];
      names.push([name, ++ncap]);
      stack.push(f);
      f = new Frame(ncap, name, fl);
      i = e + 1;
      return;
    }
    i += 2;
    let neg = false,
      saw = false,
      nf = fl;
    const bad = () => fail('invalid perl operator', p.slice(b, i));
    for (;;) {
      if (i >= n) bad();
      const c = cpAt();
      if (c === 58) {
        if (neg && !saw) bad();
        stack.push(f);
        f = new Frame(-1, null, fl);
        break;
      }
      if (c === 41) {
        if (neg && !saw) bad();
        break;
      }
      if (c === 45) {
        if (neg) bad();
        neg = true;
        saw = false;
        continue;
      }
      const bit =
        c === 105 ? FOLD : c === 109 ? ONELINE : c === 115 ? DOTNL : c === 85 ? NONGREEDY : bad();
      saw = true;
      if (neg !== (bit === ONELINE)) nf &= ~bit;
      else nf |= bit;
    }
    fl = nf;
  };
  const int = () => {
    let c = p.charCodeAt(i);
    if (!(c >= 48 && c <= 57)) return -1;
    if (c === 48 && p.charCodeAt(i + 1) >= 48 && p.charCodeAt(i + 1) <= 57) return -1;
    let v = 0;
    for (; (c = p.charCodeAt(i)) >= 48 && c <= 57; i++) {
      if (v >= 1e8) return -1;
      v = v * 10 + c - 48;
    }
    return v;
  };
  while (i < n) {
    let un = -1;
    const c = p.charCodeAt(i);
    switch (c) {
      default:
        literal(cpAt());
        break;
      case 40:
        if (p.charCodeAt(i + 1) === 63) perlFlags();
        else {
          stack.push(f);
          f = new Frame(flags & NEVERCAP ? 0 : ++ncap, null, fl);
          i++;
        }
        if (stack.length > deep) deep = stack.length;
        break;
      case 124:
        (f.alts ??= []).push(concat(f));
        i++;
        break;
      case 41: {
        if (!stack.length) fail('unexpected )', p);
        let re = finish(f);
        fl = f.fl;
        if (f.cap > 0) {
          re = tree(CAP, 0, [re], f.cap);
        }
        f = stack.pop();
        f.seq.push(re);
        i++;
        break;
      }
      case 94:
        f.seq.push(leaf(fl & ONELINE ? BOT : BOL, 0));
        i++;
        break;
      case 36:
        f.seq.push(leaf(fl & ONELINE ? EOT : EOL, 0));
        i++;
        break;
      case 46:
        f.seq.push(fl & DOTNL ? ANYNL : ANYNONL);
        i++;
        break;
      case 91:
        f.seq.push(charClass());
        break;
      case 42:
      case 43:
      case 63:
      case 123: {
        const b = i;
        let lo = 0,
          hi = 0;
        i++;
        if (c === 123) {
          lo = int();
          let ok = lo >= 0;
          hi = lo;
          if (ok && p.charCodeAt(i) === 44) {
            i++;
            if (p.charCodeAt(i) === 125) hi = -1;
            else if ((hi = int()) < 0) ok = false;
          }
          if (!ok || p.charCodeAt(i) !== 125) {
            i = b + 1;
            literal(123);
            break;
          }
          i++;
        }
        let nfl = fl;
        if (p.charCodeAt(i) === 63) {
          i++;
          nfl ^= NONGREEDY;
        }
        if (lastUnary >= 0) fail('bad repetition operator', p.slice(lastUnary, i));
        const q = f.seq,
          top = q.length - 1;
        if (c === 123 && ((hi !== -1 && hi < lo) || lo > MAXREP || hi > MAXREP))
          fail('invalid repetition size', p.slice(b, i));
        if (top < 0) fail('no argument for repetition operator', p.slice(b, i));
        if (c !== 123) q[top] = unary(c === 42 ? STAR : c === 43 ? PLUS : QUEST, q[top], nfl);
        else {
          q[top] = tree(REPEAT, nfl, [q[top]], lo, hi);
          if ((lo >= 2 || hi >= 2) && repDepth(q[top], MAXREP) === 0)
            fail('invalid repetition size', p.slice(b, i));
        }
        un = b;
        break;
      }
      case 92: {
        const e = i + 1 < n ? p.charCodeAt(i + 1) : -1;
        if (e === 98 || e === 66) {
          f.seq.push(leaf(e === 98 ? WB : NWB, 0));
          i += 2;
        } else if (e === 65 || e === 122 || e === 67) {
          f.seq.push(leaf(e === 65 ? BOT : e === 122 ? EOT : BYTE, 0));
          i += 2;
        } else if (e === 81) {
          i += 2;
          while (i < n) {
            if (p.charCodeAt(i) === 92 && p.charCodeAt(i + 1) === 69) {
              i += 2;
              break;
            }
            literal(cpAt());
          }
        } else if (e === 112 || e === 80) f.seq.push(classNode(unicodeGroup()));
        else if (e === 100 || e === 68 || e === 115 || e === 83 || e === 119 || e === 87) {
          const node = perl[p[i + 1]];
          f.seq.push(fl & FOLD && e !== 100 && e !== 68 ? foldPerl(p[i + 1]) : node);
          i += 2;
        } else literal(escape());
      }
    }
    lastUnary = un;
  }
  if (stack.length) fail('missing )', p);
  const re = deep > MAXDEPTH ? null : finish(f);
  if (re === null || (n > 2000 && isHigher(re, MAXHEIGHT))) fail('pattern nests too deeply');
  return { re, ncap, names };
}
/** Are there more than max levels below re? */
function isHigher(re, max) {
  let level = [re];
  for (let i = 0; i <= max && level.length > 0; i++) {
    const next = [];
    for (const { subs } of level) if (subs !== null) for (const sub of subs) next.push(sub);
    level = next;
  }
  return level.length > 0;
}
const foldedPerl = {}; // \w and \W pick up U+017F and U+212A under (?i)
function foldPerl(e) {
  return (foldedPerl[e] ??= (() => {
    const r = foldRanges(perl[e.toLowerCase()].cc);
    return cls(e > 'Z' ? r : negate(r), 0);
  })());
}

module.exports = { parse, unary };
