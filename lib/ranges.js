'use strict';
// Sets of code points as flat sorted range lists [lo, hi, lo, hi, ...], plus RE2's Unicode groups and case
// folding.

const tables = require('./tables.js'); // text, decoded when it is needed

const MAXCP = 0x10ffff;

// ---- tables ----
const D = new Int8Array(128);
for (let i = 0; i < 64; i++)
  D['ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_'.charCodeAt(i)] = i;
function vlqs(s) {
  const out = [];
  for (let i = 0; i < s.length;) {
    let n = 0,
      m = 1,
      d;
    do {
      d = D[s.charCodeAt(i++)];
      n += (d & 31) * m;
      m *= 32;
    } while (d & 32);
    out.push(n);
  }
  return out;
}
// 'name number name number ...' -> Map
const index = (o) => {
  const a = o.split(' '),
    m = new Map();
  for (let i = 0; i < a.length; i += 2) m.set(a[i], +a[i + 1]);
  return m;
};
const lazy = (f) => {
  let v;
  return () => (v ??= f());
};
const names = {
  groups: lazy(() => index(tables.groups)),
  binary: lazy(() => index(tables.binary)),
  scx: lazy(() => index(tables.scx)),
};
const data = lazy(() => tables.data.split(' '));
const cached = new Map();
function table(i) {
  let r = cached.get(i);
  if (!r) {
    r = vlqs(data()[i]);
    for (let k = 0, p = 0; k < r.length; k++) p = r[k] += p;
    cached.set(i, r);
  }
  return r;
}
// [lo, hi, delta] triples; delta 1 = even/odd pairs, -1 = odd/even pairs, as in RE2's CaseFold.
const folds = lazy(() => {
  const v = vlqs(tables.fold);
  let p = 0;
  for (let i = 0; i < v.length; i += 3) {
    v[i] += p;
    p = v[i + 1] += v[i];
    v[i + 2] = v[i + 2] & 1 ? -(v[i + 2] + 1) / 2 : v[i + 2] / 2;
  }
  return v;
});
function foldIndex(r) {
  const f = folds();
  let lo = 0,
    hi = f.length / 3;
  while (lo < hi) {
    const m = (lo + hi) >> 1;
    if (f[m * 3 + 1] < r) lo = m + 1;
    else hi = m;
  }
  return lo * 3;
} // first entry with entry.hi >= r
// The next character that differs from r only in case; r itself when there is none.
function cycleFold(r) {
  if (r < 128) {
    if (r === 107) return 0x212a; // k -> Kelvin sign -> K
    if (r === 115) return 0x17f; // s -> long s -> S
    return (r >= 65 && r <= 90) || (r >= 97 && r <= 122) ? r ^ 32 : r;
  }
  const f = folds(),
    i = foldIndex(r);
  if (i >= f.length || r < f[i]) return r;
  const d = f[i + 2];
  return d === 1 ? r ^ 1 : d === -1 ? ((r + 1) ^ 1) - 1 : r + d;
}

// ---- range lists: flat sorted [lo, hi, lo, hi, ...] ----
function norm(r) {
  const n = r.length;
  let ok = true;
  for (let i = 2; i < n; i += 2)
    if (r[i] <= r[i - 1] + 1) {
      ok = false;
      break;
    }
  if (ok) return r;
  if (n === 4) {
    const [a, b, c, d] = r;
    if (c > b + 1) return r;
    if (a > d + 1) return [c, d, a, b];
    return [Math.min(a, c), Math.max(b, d)];
  }
  const p = [];
  for (let i = 0; i < n; i += 2) p.push(r[i] * 0x200000 + r[i + 1]);
  p.sort((x, y) => x - y);
  const o = [];
  for (const v of p) {
    const hi = v % 0x200000,
      lo = (v - hi) / 0x200000,
      l = o.length;
    if (l && lo <= o[l - 1] + 1) {
      if (hi > o[l - 1]) o[l - 1] = hi;
    } else o.push(lo, hi);
  }
  return o;
}
function negate(r, max = MAXCP) {
  const o = [];
  let next = 0;
  for (let i = 0; i < r.length; i += 2) {
    if (next < r[i]) o.push(next, r[i] - 1);
    next = r[i + 1] + 1;
  }
  if (next <= max) o.push(next, max);
  return o;
}
function hasCp(r, c) {
  let lo = 0,
    hi = r.length >> 1;
  while (lo < hi) {
    const m = (lo + hi) >> 1;
    if (r[2 * m + 1] < c) lo = m + 1;
    else hi = m;
  }
  return lo < r.length >> 1 && r[2 * lo] <= c;
}
function intersects(a, b) {
  let i = 0,
    j = 0;
  while (i < a.length && j < b.length) {
    if (a[i + 1] < b[j]) i += 2;
    else if (b[j + 1] < a[i]) j += 2;
    else return true;
  }
  return false;
}
/** Intersection of two range lists. */
function both(a, b) {
  const o = [];
  for (let i = 0, j = 0; i < a.length && j < b.length;) {
    const lo = Math.max(a[i], b[j]);
    const hi = Math.min(a[i + 1], b[j + 1]);
    if (lo <= hi) o.push(lo, hi);
    if (a[i + 1] < b[j + 1]) i += 2;
    else j += 2;
  }
  return o;
}
// Closes a range list under simple case folding (every orbit has at most four members).
function foldRanges(r) {
  const f = folds();
  r = norm(r);
  for (let todo = r, round = 0; round < 4; round++) {
    const add = [];
    for (let i = 0; i < todo.length; i += 2)
      for (let k = foldIndex(todo[i]); k < f.length && f[k] <= todo[i + 1]; k += 3) {
        let lo = Math.max(todo[i], f[k]),
          hi = Math.min(todo[i + 1], f[k + 1]);
        const d = f[k + 2];
        if (d === 1) {
          lo &= ~1;
          hi |= 1;
        } else if (d === -1) {
          lo = ((lo + 1) & ~1) - 1;
          hi = ((hi + 1) | 1) - 1;
        } else {
          lo += d;
          hi += d;
        }
        add.push(lo, hi);
      }
    const next = norm(r.concat(add));
    if (next.length === r.length && next.every((v, i) => v === r[i])) break;
    r = next;
    todo = norm(add);
  }
  return r;
}
/** Is the character code c a hexadecimal digit? */
const isHex = (c) => (c >= 48 && c <= 57) || (c >= 65 && c <= 70) || (c >= 97 && c <= 102);
const WORD = [48, 57, 65, 90, 95, 95, 97, 122];

/** Looks a name up in 'groups', 'binary' or 'scx'; undefined when unknown. The result must not be changed. */
function unicodeSet(kind, name) {
  const id = names[kind]().get(name);
  return id === undefined ? undefined : table(id);
}

module.exports = {
  MAXCP,
  isHex,
  WORD,
  norm,
  negate,
  both,
  hasCp,
  intersects,
  cycleFold,
  foldRanges,
  unicodeSet,
};
