'use strict';
// Writes a JavaScript matcher for patterns whose every choice is settled by the next character (or whose
// alternatives exclude each other). Such a matcher never backtracks across a choice, so one attempt is
// linear;
// attempts are metered and hand over to the DFA when their total passes twice the length of the text.
//
// SECURITY: whatever comes from the pattern enters the source only as a number or through JSON.stringify.
// Group names never do. Tables and helper functions are passed in as arguments.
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
  BYTE,
  NONGREEDY,
  tree,
  isLoop,
  bounds,
  nullable,
  anchoredStart,
  anchoredEnd,
  startsLine,
} = require('./ast.js');
const { MAXCP, WORD, norm, negate, both, hasCp, intersects } = require('./ranges.js');
const { Alphabet } = require('./alphabet.js');
const { FREQ, prefix, strip, finder, literal } = require('./scan.js');

const END = MAXCP + 1,
  ANYNEXT = [0, END],
  NO = Symbol('not direct'),
  no = () => {
    throw NO;
  };
const MAX_REPEATED = 32; // characters of all alternatives of a choice in a loop
let fuel = 0;
// Bounds the analysis of huge or deeply nested patterns.
const burn = (n = 1) => {
  if ((fuel -= n) < 0) no();
};
const union = (a, b) => (a.length === 0 ? b : b.length === 0 ? a : norm(a.concat(b)));
const NONWORD = negate(WORD, END),
  LINE_END = [10, 10, END, END];

// 1 / 0: every match ends in a word / non-word character. -1: cannot tell.
function lastKind(re) {
  if (re.op === LIT) return hasCp(WORD, re.cp) ? 1 : 0;
  if (re.op === CLASS) return !intersects(re.cc, WORD) ? 0 : !intersects(re.cc, NONWORD) ? 1 : -1;
  if (re.op === CAP) return lastKind(re.subs[0]);
  if (re.op === CAT) return lastKind(re.subs[re.subs.length - 1]);
  if (re.op === PLUS || (re.op === REPEAT && re.min > 0))
    return nullable(re.subs[0]) ? -1 : lastKind(re.subs[0]);
  return -1;
}
// What the next character (or END) can be if re followed by something starting in F is to succeed. Over-
// approximates.
function first(re, F, prev) {
  burn();
  switch (re.op) {
    case EMPTY:
    case BOL:
    case BOT:
      return F;
    case NOMATCH:
      return [];
    case LIT:
      return [re.cp, re.cp];
    case CLASS:
      return re.cc;
    case CAT:
      for (let i = re.subs.length - 1; i >= 0; i--)
        F = first(re.subs[i], F, i ? lastKind(re.subs[i - 1]) : prev);
      return F;
    case ALT: {
      let r = [];
      for (const s of re.subs) r = union(r, first(s, F, prev));
      return r;
    }
    case CAP:
      return first(re.subs[0], F, prev);
    case EOL:
      return both(F, LINE_END);
    case EOT:
      return both(F, [END, END]);
    case WB:
      return prev < 0 ? F : both(F, prev ? NONWORD : WORD);
    case NWB:
      return prev < 0 ? F : both(F, prev ? WORD : NONWORD);
    case STAR:
    case PLUS:
    case QUEST:
    case REPEAT: {
      const [min, max] = bounds(re);
      if (max === 0) return F;
      const f = first(re.subs[0], F, -1);
      return min > 0 && !nullable(re.subs[0]) ? f : union(f, F);
    }
  }
  no();
}
function last(re, F) {
  // mirror image of first, without the assertions; END = the start of the text
  burn();
  switch (re.op) {
    case LIT:
      return [re.cp, re.cp];
    case CLASS:
      return re.cc;
    case CAT:
      for (const s of re.subs) F = last(s, F);
      return F;
    case CAP:
      return last(re.subs[0], F);
    case ALT: {
      let r = [];
      for (const s of re.subs) r = union(r, last(s, F));
      return r;
    }
    case NOMATCH:
      return [];
    case BYTE:
      return ANYNEXT;
    case STAR:
    case PLUS:
    case QUEST:
    case REPEAT: {
      const [min, max] = bounds(re);
      if (max === 0) return F;
      const f = last(re.subs[0], F);
      return min > 0 && !nullable(re.subs[0]) ? f : union(f, F);
    }
  }
  return F;
}
const len = (re, max) => {
  // in code points
  burn();
  switch (re.op) {
    case LIT:
    case CLASS:
      return 1;
    case CAT: {
      let n = 0;
      for (const s of re.subs) n += len(s, max);
      return n;
    }
    case CAP:
      return len(re.subs[0], max);
    case ALT:
      return re.subs.reduce(
        (m, s) => (max ? Math.max(m, len(s, max)) : Math.min(m, len(s, max))),
        max ? 0 : Infinity,
      );
    case STAR:
    case PLUS:
    case QUEST:
    case REPEAT: {
      const [lo, hi] = bounds(re),
        k = max ? (hi < 0 ? Infinity : hi) : lo;
      return k === 0 ? 0 : k * len(re.subs[0], max);
    }
  }
  return 0;
};
const neverFails = (re) =>
  re.op === EMPTY ||
  (isLoop(re.op) && bounds(re)[0] === 0) ||
  (re.op === CAT && re.subs.every(neverFails)) ||
  (re.op === CAP && neverFails(re.subs[0])) ||
  (re.op === ALT && neverFails(re.subs[re.subs.length - 1]));
function fixed(re, out) {
  // sets of the leading characters at fixed offsets; false once lengths may differ
  burn();
  if (out.length > 24) return false;
  switch (re.op) {
    case LIT:
      out.push([re.cp, re.cp]);
      return true;
    case CLASS:
      out.push(re.cc);
      return true;
    case CAT:
      return re.subs.every((s) => fixed(s, out));
    case CAP:
      return fixed(re.subs[0], out);
    case PLUS:
      fixed(re.subs[0], out);
      return false;
    case REPEAT:
      for (let i = 0; i < re.min; i++) if (!fixed(re.subs[0], out)) return false;
      return re.min === re.max;
    case STAR:
    case QUEST:
    case ALT:
    case NOMATCH:
    case BYTE:
      return false;
  }
  return true;
}
function allPairs(list, ok) {
  for (let i = 0; i < list.length; i++) {
    burn(i >> 3);
    for (let j = 0; j < i; j++) if (!ok(list[i], list[j])) return false;
  }
  return true;
}
// At some offset the two have no character in common.
const exclusive = (a, b) => {
  for (let j = 0; j < a.length && j < b.length; j++) if (!intersects(a[j], b[j])) return true;
  return false;
};
function dropCaps(re) {
  // without captures; nested sequences are flattened again
  if (re.op === CAP) return dropCaps(re.subs[0]);
  if (re.subs === null) return re;
  let subs = re.subs.map(dropCaps);
  if (re.op === CAT) subs = subs.flatMap((s) => (s.op === CAT ? s.subs : [s]));
  return tree(re.op, re.fl, subs, re.min, re.max);
}
const cp = (s, i) => {
  const c = s.charCodeAt(i);
  if (c < 0xd800 || c > 0xdfff) return c;
  if (c < 0xdc00 && i + 1 < s.length) {
    const d = s.charCodeAt(i + 1);
    if (d >= 0xdc00 && d < 0xe000) return (c - 0xd800) * 1024 + d - 0xdc00 + 0x10000;
  }
  return 0xfffd;
};
const WT = new Uint8Array(256);
for (let c = 0; c < 256; c++) WT[c] = hasCp(WORD, c) ? 1 : 0;
const boundary = (s, i, n) => {
  let a = 0,
    b = 0;
  if (i > 0) {
    const c = s.charCodeAt(i - 1);
    if (c < 256) a = WT[c];
  }
  if (i < n) {
    const c = s.charCodeAt(i);
    if (c < 256) b = WT[c];
  }
  return a !== b;
};

// A class is tested on single units when that gives the same answer: 'unit' has nothing above the BMP and
// no U+FFFD; 'all' has both, so each half of a pair and a lone surrogate (= U+FFFD) belong too.
const kinds = new WeakMap();
function kindOf(cc) {
  let k = kinds.get(cc);
  if (k) return k;
  const r = strip(cc),
    top = r.length ? r[r.length - 1] : 0;
  if (top <= 0xffff && !hasCp(r, 0xfffd)) k = { kind: 'unit', r };
  else {
    const i = r.length - 2;
    if (top === MAXCP && r[i] <= 0x10000 && hasCp(r, 0xfffd))
      k = { kind: 'all', r: norm([...r, 0xd800, 0xdfff]) };
    else k = { kind: 'mixed', r };
  }
  kinds.set(cc, k);
  return k;
}

// Steps over the character that starts with the unit c at s[i].
const STEP = 'i+=(c&64512)===55296&&i+1<n&&(s.charCodeAt(i+1)&64512)===56320?2:1;';

/**
 * When q[j] is [^]*?, possibly a group, then text, and nothing after that can fail, as in <!--[^]*?-->: {group, text,
 * next}. group is its number or 0, next the index of what follows the text. Otherwise null.
 */
function upToText(q, j, nfs) {
  const group = q[j].op === CAP ? q[j].min : 0;
  const loop = group > 0 ? q[j].subs[0] : q[j];
  if (loop.op !== STAR || (loop.fl & NONGREEDY) === 0) return null;
  const { op, cc } = loop.subs[0];
  if (op !== CLASS || cc[0] !== 0 || cc[1] !== MAXCP) return null;
  let text = '';
  for (let k = j + 1; k < q.length; k++) {
    const part = q[k].op === LIT ? literal(q[k]) : null; // in a group it would have to be recorded
    if (part === null) return null;
    text += part;
    if (nfs[k]) return { group, text, next: k + 1 };
  }
  return null;
}

/**
 * Writes the statements for one pattern. In the generated code s is the text, n its length, p the start of the
 * attempt, i the current position, c a scratch character, w the work done, and g2, g3, ... the group offsets.
 * `fail` is always the statement to run when something does not match.
 */
class Gen {
  constructor(exact) {
    this.exact = exact; // where the match ends matters, not only whether there is one
    this.id = 0; // for unique variable names
    this.names = []; // parameters of the generated function ...
    this.vals = []; // ... and what is passed in for them
    this.skip = 0; // units at the start of the pattern that the scan has compared already
    this.depth = 0; // loops around the current node
    this.lead = false; // nothing has been read yet in this attempt
    this.z = false; // the code keeps in z how far a leading loop got
  }

  /** The name under which the generated code can use the value v. */
  constant(v) {
    const i = this.vals.indexOf(v);
    if (i >= 0) return this.names[i];
    this.vals.push(v);
    this.names.push('K' + this.vals.length);
    return 'K' + this.vals.length;
  }

  /** s.indexOf(text,p) */
  search(text) {
    const simple = `s.indexOf(${JSON.stringify(text)},p)`;
    if (text.length === 1) return simple;
    const quick = `${this.constant(finder(text))}(s,p)`;
    return text.length > 6 ? quick : `(n-p>1024?${quick}:${simple})`;
  }

  /** Is v in the ranges r? As comparisons. */
  cmp(r, v) {
    if (
      r.length === 4 &&
      r[0] === r[1] &&
      r[2] === r[3] &&
      r[0] >= 65 &&
      r[0] <= 90 &&
      r[2] === r[0] + 32
    )
      return `(${v}|32)===${r[2]}`;
    const t = [];
    for (let i = 0; i < r.length; i += 2)
      t.push(
        r[i] === r[i + 1]
          ? `${v}===${r[i]}`
          : r[i] === 0
            ? `${v}<=${r[i + 1]}`
            : r[i + 1] >= MAXCP
              ? `${v}>=${r[i]}`
              : `${v}>=${r[i]}&&${v}<=${r[i + 1]}`,
      );
    return t.join('||') || 'false';
  }

  /** Is v in the class cc? v holds a unit, or a code point for mixed classes, and never -1. */
  test(cc, v) {
    const { kind, r } = kindOf(cc);
    if (r.length === 2 && r[0] === 0 && r[1] === MAXCP) return 'true';
    if (kind === 'all') {
      const c = negate(r);
      if (c.length <= 6) {
        const t = [];
        for (let i = 0; i < c.length; i += 2)
          t.push(
            c[i] === c[i + 1]
              ? `${v}!==${c[i]}`
              : c[i] === 0
                ? `${v}>${c[i + 1]}`
                : `(${v}<${c[i]}||${v}>${c[i + 1]})`,
          );
        return t.join('&&');
      }
    }
    if (r.length <= 6) return `(${this.cmp(r, v)})`;
    const t = new Uint8Array(256);
    for (let c = 0; c < 256; c++) t[c] = hasCp(r, c) ? 1 : 0;
    const hi = both(r, [256, MAXCP]);
    let h;
    if (hi.length <= 8) h = this.cmp(hi, v);
    else {
      const A = new Alphabet(),
        id = A.add(r);
      A.build();
      h = `${this.constant((c) => A.member[id * A.K + A.wide(c)] === 1)}(${v})`;
    }
    return `(${v}<256?${this.constant(t)}[${v}]===1:${h})`;
  }

  /** The same for a set that may include END; v is -1 at the end of the text. */
  testNext(F, v) {
    const end = hasCp(F, END),
      r = end ? both(F, [0, MAXCP]) : F;
    if (!r.length) return end ? `${v}<0` : 'false';
    const t = this.test(r, v);
    if (end) return `(${v}<0||${t})`;
    return t.startsWith('(') && /===|>=/.test(t) && !/<=|<|\[/.test(t) ? t : `(${v}>=0&&${t})`;
  }

  /** Assigns the next character to v without consuming it; -1 at the end. */
  peek(v, sets) {
    const mixed = sets.some((f) => kindOf(both(f, [0, MAXCP])).kind === 'mixed');
    return `${v}=i<n?${mixed ? `${this.constant(cp)}(s,i)` : 's.charCodeAt(i)'}:-1;`;
  }

  /** Consumes one character of the class. */
  one(cc, fail) {
    const { kind } = kindOf(cc);
    const t = this.test(cc, 'c');
    if (kind === 'mixed')
      return `if(i>=n){${fail}}c=${this.constant(cp)}(s,i);if(!${t}){${fail}}i+=c>65535?2:1;`;
    const check = t === 'true' ? '' : `if(!(${t})){${fail}}`;
    return `if(i>=n){${fail}}c=s.charCodeAt(i);${check}${kind === 'unit' ? 'i++;' : STEP}`;
  }

  /** Consumes as many characters of the class as there are, up to max (-1: no limit). */
  run(cc, max) {
    const { kind, r } = kindOf(cc);
    const t = this.test(cc, 'c');
    if (max < 0 && kind !== 'mixed') {
      if (t === 'true') return 'i=n;';
      const gap = kind === 'all' ? negate(r) : [];
      if (gap.length === 2 && gap[0] === gap[1])
        // [^x]*: indexOf beats a loop from about four characters on
        return `i=s.indexOf(${JSON.stringify(String.fromCharCode(gap[0]))},i);if(i<0)i=n;`;
      return `for(;i<n;i++){c=s.charCodeAt(i);if(!(${t}))break;}`;
    }
    const one =
      kind === 'mixed'
        ? `c=${this.constant(cp)}(s,i);if(!${t})break;i+=c>65535?2:1;`
        : `c=s.charCodeAt(i);if(!(${t}))break;${STEP}`;
    if (max < 0) return `while(i<n){${one}}`;
    const k = 'k' + ++this.id;
    return `for(let ${k}=0;${k}<${max}&&i<n;${k}++){${one}}`;
  }

  /** Collects the units of re when they can be compared without moving i. Returns whether they can. */
  units(re, out) {
    if (re.op === EMPTY) return true;
    if (re.op === LIT) {
      if (re.cp === 0xfffd || (re.cp >= 0xd800 && re.cp < 0xe000)) return false;
      const ch = String.fromCodePoint(re.cp);
      for (let j = 0; j < ch.length; j++) out.push(ch.charCodeAt(j));
      return true;
    }
    if (re.op === CLASS) {
      if (kindOf(re.cc).kind !== 'unit') return false;
      out.push(re.cc);
      return true;
    }
    if (re.op === REPEAT && re.min === re.max && re.max <= 16) {
      for (let i = 0; i < re.min; i++) if (!this.units(re.subs[0], out)) return false;
      return out.length < 64;
    }
    return false;
  }

  /** Compares collected units and consumes them. */
  flush(batch, fail) {
    const size = batch.length;
    if (size === 0) return '';
    const known = Math.min(this.skip, size);
    this.skip -= known;
    const wrong = [];
    for (let j = known; j < size; j++) {
      const u = batch[j];
      const at = `s.charCodeAt(i${j > 0 ? '+' + j : ''})`;
      if (typeof u === 'number') wrong.push(`${at}!==${u}`);
      else {
        const t = this.test(u, 'c');
        wrong.push(`(c=${at},!${t.startsWith('(') ? t : `(${t})`})`);
      }
    }
    const check =
      wrong.length > 0 ? `if(i+${size}>n){${fail}}if(${wrong.join('||')}){${fail}}` : '';
    return `${check}i+=${size};`;
  }

  // For the methods below: F is what can follow the node, and nf says that nothing after it can fail.

  seq(q, F, nf, fail) {
    const Fs = new Array(q.length),
      nfs = new Array(q.length);
    for (let j = q.length - 1; j >= 0; j--) {
      Fs[j] = F;
      nfs[j] = nf;
      F = first(q[j], F, j ? lastKind(q[j - 1]) : -1);
      nf = nf && neverFails(q[j]);
    }
    let o = '',
      batch = [];
    for (let j = 0; j < q.length; j++) {
      const n0 = batch.length;
      if (this.units(q[j], batch)) {
        this.lead = false;
        continue;
      }
      batch.length = n0;
      o += this.flush(batch, fail);
      batch = [];
      const jump = this.depth === 0 ? upToText(q, j, nfs) : null;
      if (jump !== null) {
        const { group, text, next } = jump;
        if (group > 0 && this.exact) o += `g${2 * group}=i;`;
        o += `i=s.indexOf(${JSON.stringify(text)},i);if(i<0){i=n;${fail}}`;
        if (group > 0 && this.exact) o += `g${2 * group + 1}=i;`;
        o += `i+=${text.length};`;
        j = next - 1;
      } else o += this.node(q[j], Fs[j], nfs[j], fail);
      this.lead = false;
    }
    return o + this.flush(batch, fail);
  }

  /** The group slots set inside re. */
  saved(re) {
    const g = [];
    const go = (r) => {
      if (r.op === CAP) g.push(2 * r.min, 2 * r.min + 1);
      if (r.subs) r.subs.forEach(go);
    };
    if (this.exact) go(re);
    return g;
  }

  /**
   * Tries re. body(fail) writes its code; ok is the statement after success. On failure the code falls through
   * with everything restored, and what was read in vain is added to w. Only checked at the end of a whole attempt, that
   * cannot bound what happens in a loop, see mayRepeat().
   */
  attempt(re, body, ok) {
    const k = ++this.id;
    const groups = this.saved(re);
    const save = groups.map((x) => `,s${k}_${x}=g${x}`).join('');
    const restore = groups.map((x) => `g${x}=s${k}_${x};`).join('');
    const tried = `B${k}:{${body(`break B${k};`)}${ok}}`;
    return `{const i${k}=i${save};${tried}w+=i-i${k};i=i${k};${restore}}`;
  }

  /** Inside a loop, every character read may be followed by failed attempts at these. They have to be short. */
  mayRepeat(list) {
    if (this.depth === 0) return true;
    return list.reduce((sum, re) => sum + len(re, true), 0) <= MAX_REPEATED;
  }

  node(re, F, nf, fail) {
    switch (re.op) {
      case EMPTY:
        return '';
      case NOMATCH:
        return `{${fail}}`;
      case CAT:
        return this.seq(re.subs, F, nf, fail);
      case LIT: {
        const b = [];
        return this.units(re, b) ? this.flush(b, fail) : this.one([re.cp, re.cp], fail);
      }
      case CLASS:
        return kindOf(re.cc).kind === 'unit' ? this.flush([re.cc], fail) : this.one(re.cc, fail);
      case CAP: {
        if (!this.exact) return this.node(re.subs[0], F, nf, fail);
        const k = ++this.id;
        const body = this.node(re.subs[0], F, nf, fail);
        return `{const i${k}=i;${body}g${2 * re.min}=i${k};g${2 * re.min + 1}=i;}`;
      }
      case BOT:
        return `if(i!==0){${fail}}`;
      case EOT:
        return `if(i!==n){${fail}}`;
      case BOL:
        return `if(i!==0&&s.charCodeAt(i-1)!==10){${fail}}`;
      case EOL:
        return `if(i!==n&&s.charCodeAt(i)!==10){${fail}}`;
      case WB:
      case NWB:
        return `if(${re.op === WB ? '!' : ''}${this.constant(boundary)}(s,i,n)){${fail}}`;
      case ALT:
        return this.alt(re, F, nf, fail);
      case STAR:
      case PLUS:
      case QUEST:
      case REPEAT:
        return this.loop(re, F, nf, fail);
    }
    no();
  }

  alt(re, F, nf, fail) {
    this.lead = false;
    if (this.skip > 0) no();
    const q = re.subs;
    const last = q.length - 1;
    const inner = (x, orElse) => {
      this.skip = 0;
      return this.node(x, F, nf, orElse);
    };
    const firsts = q.map((x) => first(x, F, -1));
    const settled = allPairs(firsts, (a, b) => !intersects(a, b));
    let o = '';
    if (settled) {
      // The next character says which alternative it is.
      const v = 'd' + ++this.id;
      for (let j = 0; j < last; j++)
        o += `if(${this.testNext(firsts[j], v)}){${inner(q[j], fail)}}else `;
      return `{let ${this.peek(v, firsts)}${o}{${inner(q[last], fail)}}}`;
    }
    if (!nf) {
      // If what follows fails, no other alternative may be possible.
      const leading = q.map((x) => {
        const sets = [];
        fixed(x, sets);
        return sets;
      });
      if (!allPairs(leading, exclusive)) no();
    }
    if (!this.mayRepeat(q.slice(0, last))) no();
    const done = 'A' + ++this.id;
    for (let j = 0; j < last; j++)
      o += this.attempt(q[j], (orElse) => inner(q[j], orElse), `break ${done};`);
    return `${done}:{${o}${inner(q[last], fail)}}`;
  }

  loop(re, F, nf, fail) {
    const [min, max] = bounds(re);
    if (max === 0) return '';
    const x = !this.exact && re.subs[0].op === CAP ? re.subs[0].subs[0] : re.subs[0];
    const lead = this.lead;
    this.lead = false;
    const more = max < 0 ? -1 : max - min; // optional rounds
    const onlyMin = more === 0 || (nf && ((re.fl & NONGREEDY) !== 0 || !this.exact));
    const single = x.op === LIT || x.op === CLASS;
    const FX = single ? (x.cc ?? [x.cp, x.cp]) : first(x, [], -1);
    // The next character tells whether another round follows or what comes after the loop.
    const settled = onlyMin || !intersects(FX, F);
    if (!settled && !nf) no();
    const inF = more === 0 && min < 2 ? F : union(FX, F);

    let o = '';
    if (single) {
      if (min <= 8) for (let j = 0; j < min; j++) o += this.node(x, inF, false, fail);
      else o += this.many(FX, min, fail);
      if (onlyMin) return o;
      o += this.run(FX, more);
      if (lead && min <= 1 && max < 0) {
        this.z = true;
        o += 'z=i;';
      }
      return `{${o}}`;
    }

    if (nullable(x)) no();
    if (min * len(x, false) > 200) no();
    for (let j = 0; j < min; j++)
      o += `{${this.node(x, inF, nf && j === min - 1 && more === 0, fail)}}`;
    if (onlyMin) return o;
    const k = ++this.id;
    const rounds = more < 0 ? 'for(;;)' : `for(let k${k}=0;k${k}<${more};k${k}++)`;
    if (settled) {
      this.depth++;
      const body = this.node(x, inF, false, fail);
      this.depth--;
      const next = `let d${k}=0;${this.peek('d' + k, [FX])}if(!${this.testNext(FX, 'd' + k)})break;`;
      return `{${o}${rounds}{${next}${body}}}`;
    }
    if (!this.mayRepeat([x])) no();
    const body = this.attempt(
      x,
      (orElse) => {
        this.depth++;
        const r = this.node(x, inF, nf, orElse);
        this.depth--;
        return r;
      },
      `continue L${k};`,
    );
    return `{${o}L${k}:${rounds}{${body}break;}}`;
  }

  /** Exactly `count` characters of the class. */
  many(cc, count, fail) {
    const k = 'k' + ++this.id;
    if (kindOf(cc).kind !== 'unit')
      return `for(let ${k}=0;${k}<${count};${k}++){${this.one(cc, fail)}}`;
    const check = `c=s.charCodeAt(i);if(!(${this.test(cc, 'c')})){${fail}}`;
    return `if(i+${count}>n){${fail}}for(const ${k}=i+${count};i<${k};i++){${check}}`;
  }
}

/**
 * For patterns like x+LITERAL... where x does not take the literal's first character: indexOf finds the literal, and
 * the match can only start where the characters before it stop being x. The same goes for x+$ and the end of a line.
 * Returns {cc, min, max, text, lineEnd} or null.
 */
function beforeLiteral(re) {
  const parts = [];
  const add = (x) => {
    if (x.op === CAT) x.subs.forEach(add);
    else if (x.op === CAP && parts.length > 0) add(x.subs[0]);
    else parts.push(x);
  };
  add(re);
  let loop = parts[0];
  while (loop.op === CAP) loop = loop.subs[0];
  if (loop.op !== STAR && loop.op !== PLUS && loop.op !== QUEST) return null;
  const [x] = loop.subs;
  if (x.op !== LIT && x.op !== CLASS) return null;
  const cc = x.cc ?? [x.cp, x.cp];
  const lineEnd = parts.length > 1 && parts[1].op === EOL;
  const text = lineEnd ? '\n' : prefix(tree(CAT, 0, parts.slice(1)));
  if (text === '' || hasCp(cc, text.codePointAt(0)) || kindOf(cc).kind === 'mixed') return null;
  if (text.length === 1 && FREQ[Math.min(text.charCodeAt(0), 511)] > 60) return null;
  const [min, max] = bounds(loop);
  if (max === 1 && kindOf(cc).kind === 'all') return null; // one character may be two units
  return { cc, min, max, text, lineEnd };
}

/**
 * Offset of a character that matches have from a short list, and the list, when looking for these characters one by one
 * with indexOf promises to be much faster than the skip table. Each is searched at most once to the end of the text in
 * a call, which is too slow for callers that ask for one match after the other.
 */
function rareUnits(re, skip) {
  const sets = [];
  fixed(re, sets);
  let best = null;
  let least = 40 / Math.max(1, skip);
  for (let at = 0; at < sets.length && sets[at][sets[at].length - 1] < 0xd800; at++) {
    const units = [];
    for (let i = 0; i < sets[at].length && units.length < 4; i += 2)
      for (let c = sets[at][i]; c <= sets[at][i + 1] && units.length < 4; c++) units.push(c);
    const sum = units.reduce((a, c) => a + FREQ[c < 256 ? c : 256], 0);
    if (units.length < 4 && sum < least) {
      least = sum;
      best = { at, units };
    }
  }
  return best;
}

/**
 * Writes the matcher, or returns null when the pattern needs the DFA.
 *
 * @param {object} o
 * @param {Node} o.re  the pattern, not simplified
 * @param {'test'|'find'|'exec'} o.mode  what the matcher returns: a boolean; the start (or -1) with the end
 *   left in host.end; or [start, end, ...groups] (or null)
 * @param {boolean} o.sticky  the match has to start at p
 * @param {number} o.ncap  number of groups, for 'exec'
 * @param {object|null} o.skip  the result of horspool()
 * @param {string} o.required  text every match contains, or ''
 * @param {boolean} o.requiredFirst  look for it even in short texts
 * @param {object} o.host  the Matcher; has end, none(s), startFromEnd(s, p) and bail(question, s, p)
 * @param {number} o.question  passed on to bail
 * @returns {((s: string, p: number) => any)|null}
 */
function generate({ re: src, mode, sticky, ncap, skip, required, requiredFirst, host, question }) {
  fuel = 50000;
  const g = new Gen(mode !== 'test');
  let code;
  try {
    const re = mode === 'exec' ? src : dropCaps(src);
    code = matcher(g, re, { mode, sticky, ncap, skip, required, requiredFirst, question });
  } catch (e) {
    if (e !== NO) throw e;
    return null;
  }
  if (code === null) return null;
  return new Function('R', ...g.names, `"use strict";return function(s,p){${code}}`)(
    host,
    ...g.vals,
  );
}

function matcher(g, re, { mode, sticky, ncap, skip, required, requiredFirst, question }) {
  const none = { test: 'return false;', find: 'return -1;', exec: 'return null;' }[mode];
  const min = len(re, false);
  if (min === Infinity) return null;
  const firsts = first(re, ANYNEXT, -1);
  const once = sticky || anchoredStart(re); // only one place to try
  // A pattern that ends with \z: the reverse DFA finds the only possible start, or sees after a few characters that
  // there is none.
  const ended = !once && anchoredEnd(re);
  let head = '';
  let scan = '';
  let rareVars = '';
  if (!sticky && once) head += `if(p!==0)${none}`;
  if (min > 0) head += `if(n-p<${min})${none}`;
  if (anchoredEnd(re)) {
    const l = last(re, [END, END]);
    if (!hasCp(l, END) && l.length > 0 && kindOf(l).kind !== 'mixed')
      head += `c=s.charCodeAt(n-1);if(!(${g.test(l, 'c')}))${none}`;
  }
  if (ended) head += `p=R.startFromEnd(s,p);if(p<0)${none}i=p;`;
  else if (!once) {
    // Leaves p at the next place worth trying.
    const pre = prefix(re);
    const halfPair = // p is in the middle of a surrogate pair
      kindOf(both(firsts, [0, MAXCP])).kind === 'unit'
        ? ''
        : 'if(p>0&&p<n&&(s.charCodeAt(p)&64512)===56320&&(s.charCodeAt(p-1)&64512)===55296)continue;';
    const literal = pre.length > 1 || (pre !== '' && !(skip !== null && skip.skip > 3));
    const behind = beforeLiteral(re);
    const rare = mode === 'test' && !literal ? rareUnits(re, skip?.skip ?? 1) : null;
    if (startsLine(re))
      scan = `if(p>0&&s.charCodeAt(p-1)!==10)p=s.indexOf("\\n",p)+1||n+1;if(p>n)${none}`;
    else if (behind !== null) {
      const { cc, min: least, max, text, lineEnd } = behind;
      const before = `(c=s.charCodeAt(p-1),${g.test(cc, 'c')})`;
      scan =
        (lineEnd
          ? `if(p>n)${none}{let a=${g.search(text)};if(a<0)a=n;`
          : `{const a=${g.search(text)};if(a<0)${none}`) +
        `const p1=p;p=a;` +
        `${max === 1 ? 'if' : 'while'}(p>p1&&${before})p--;${least > 0 ? 'if(p===a)continue;' : ''}}${halfPair}`;
    } else if (literal) {
      scan = `p=${g.search(pre)};if(p<0)${none}`;
      g.skip = pre.length;
    } else if (skip !== null && skip.skip >= 1.2 && min > 0) {
      const slot = skip.wide ? 'c<256?c:c&255|256' : 'c<256?c:511';
      const shift = `${g.constant(skip.shift)}[${slot}]`;
      const step = `if(q>=n)${none}c=s.charCodeAt(q);t=${shift};if(t===0)break;q+=t;`;
      scan = `{let q=p+${skip.off},t=0;for(;;){${step}}p=q-${skip.off};}${halfPair}`;
    } else if (!hasCp(firsts, END)) {
      const { kind, r } = kindOf(firsts);
      const t =
        kind === 'mixed'
          ? `c>=55296&&c<=57343||${g.test(both(r, [0, 0xfffc]), 'c')}||c>=65533`
          : g.test(firsts, 'c');
      scan = `for(;;p++){if(p>=n)${none}c=s.charCodeAt(p);if(${t})break;}${halfPair}`;
    } else scan = `if(p>n)${none}${halfPair}`;
    if (rare !== null && scan !== '') {
      const next = rare.units.map((_, i) => `r${i}`);
      const find = rare.units.map(
        (c, i) =>
          `if(r${i}<q&&(r${i}=s.indexOf(${JSON.stringify(String.fromCharCode(c))},q))<0)r${i}=n;`,
      );
      rareVars = `;const far=n-p>1024;let ${next.map((r) => `${r}=-1`).join()}`;
      scan =
        `if(far){const q=p+${rare.at};${find.join('')}p=Math.min(${next.join()})-${rare.at};` +
        `if(p>=n-${rare.at})${none}}else{${scan}}`;
    }
    if (required === '') head += `if(p===0&&n>256&&R.none(s))${none}`;
    else if (
      !(literal && pre.includes(required)) &&
      !(behind !== null && !behind.lineEnd && behind.text.includes(required))
    )
      head += `if(${requiredFirst ? '' : 'n-p>256&&'}${g.search(required)}<0)${none}`;
  }
  g.lead = true;
  const body = g.node(re, ANYNEXT, true, 'break m;');
  if (body.length > 40000) return null;
  const groups = [];
  if (mode === 'exec') for (let i = 2; i < 2 * ncap + 2; i++) groups.push('g' + i);
  const found = {
    test: 'return true;',
    find: 'R.end=i;return p;',
    exec: `return [p,i${groups.map((x) => ',' + x).join('')}];`,
  }[mode];
  const z = g.z ? ',z=p' : '';
  const vars = `const n=s.length;let i=p,c=0,w=0${z}${groups.map((x) => `,${x}=-1`).join('')};`;
  if (once || ended) return `${vars}${head}m:{${body}${found}}${none}`;
  const reset = groups.length > 0 ? groups.join('=') + '=-1;' : '';
  // A search from the beginning happens once per text and may waste twice its length. One that goes on behind a match
  // is one of many, so what it wastes has to be in proportion to how far it gets.
  return (
    `${vars}const p0=p,max=p===0?2*n+64:512${rareVars};${head}for(;;p++){${scan}` +
    `m:{i=p;${g.z ? 'z=p;' : ''}${reset}${body}${found}}` +
    `${g.z ? 'if(z>p+1)p=z-1;' : ''}if((w+=i-p)>max+2*(p-p0))return R.bail(${question},s,p0);}`
  );
}

module.exports = { generate };
