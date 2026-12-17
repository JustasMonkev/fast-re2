'use strict';
// node-re2's rewriting of JavaScript syntax into RE2 syntax (lib/pattern.cc, translateRegExp).
const { negate, unicodeSet, isHex } = require('./ranges.js');

const longNames = {
  Uppercase_Letter: 'Lu',
  Lowercase_Letter: 'Ll',
  Titlecase_Letter: 'Lt',
  Cased_Letter: 'LC',
  Modifier_Letter: 'Lm',
  Other_Letter: 'Lo',
  Letter: 'L',
  Nonspacing_Mark: 'Mn',
  Spacing_Mark: 'Mc',
  Enclosing_Mark: 'Me',
  Mark: 'M',
  Decimal_Number: 'Nd',
  Letter_Number: 'Nl',
  Other_Number: 'No',
  Number: 'N',
  Connector_Punctuation: 'Pc',
  Dash_Punctuation: 'Pd',
  Open_Punctuation: 'Ps',
  Close_Punctuation: 'Pe',
  Initial_Punctuation: 'Pi',
  Final_Punctuation: 'Pf',
  Other_Punctuation: 'Po',
  Punctuation: 'P',
  Math_Symbol: 'Sm',
  Currency_Symbol: 'Sc',
  Modifier_Symbol: 'Sk',
  Other_Symbol: 'So',
  Symbol: 'S',
  Space_Separator: 'Zs',
  Line_Separator: 'Zl',
  Paragraph_Separator: 'Zp',
  Separator: 'Z',
  Control: 'Cc',
  Format: 'Cf',
  Surrogate: 'Cs',
  Private_Use: 'Co',
  Unassigned: 'Cn',
  Other: 'C',
};
const strip = (s, a, b) =>
  s.length > a.length && s.startsWith(a)
    ? s.slice(a.length)
    : s.length > b.length && s.startsWith(b)
      ? s.slice(b.length)
      : null;
const hex = (c) => `\\x{${c.toString(16).toUpperCase()}}`;
function hexRanges(r) {
  let s = '';
  for (let i = 0; i < r.length; i += 2)
    s += hex(r[i]) + (r[i] === r[i + 1] ? '' : '-' + hex(r[i + 1]));
  return s;
}
function emit(r, neg, inClass) {
  return inClass ? hexRanges(neg ? negate(r) : r) : (neg ? '[^' : '[') + hexRanges(r) + ']';
}
// \p{name} or \P{name}: properties RE2 does not know become classes, long names become short ones.
function property(name, neg, inClass) {
  const ext = strip(name, 'Script_Extensions=', 'scx=');
  let r = ext === null ? undefined : unicodeSet('scx', ext);
  if (r !== undefined) return emit(r, neg, inClass);
  name = strip(name, 'General_Category=', 'gc=') ?? name;
  r = unicodeSet('binary', name);
  if (r !== undefined) return emit(r, neg, inClass);
  name = Object.hasOwn(longNames, name) ? longNames[name] : (strip(name, 'Script=', 'sc=') ?? name);
  const short = name.length === 1 && name < '\x80';
  return (neg ? '\\P' : '\\p') + (short ? name : '{' + name + '}');
}

/**
 * Rewrites a JavaScript pattern for RE2, exactly as node-re2 does, so the result is also what
 * node-re2 reports as `internalSource`.
 */
function translate(p, multiline = false) {
  const n = p.length;
  if (n === 0) return '(?:)';
  let out = multiline ? '(?m)' : '';
  if (!p.includes('\\') && !p.includes('/') && !p.includes('(?<')) return out + p;
  let from = 0; // everything before this index has been copied to out
  let inClass = false;
  for (let i = 0; i < n;) {
    const ch = p.charCodeAt(i);
    let rep = null;
    let end = i + 1;
    if (ch === 92 && i + 1 < n) {
      const e = p.charCodeAt(i + 1);
      const c = p.charCodeAt(i + 2);
      end = i + 2;
      if (e === 99 && c >= 65 && c <= 90) {
        rep = '\\x' + (c - 64).toString(16).toUpperCase().padStart(2, '0'); // \cA
        end = i + 3;
      } else if (e === 117 && c === 123) {
        rep = '\\x'; // \u{...}
      } else if (e === 117 && isHex(c)) {
        end = i + 3; // \u and one to four digits
        while (end < i + 6 && isHex(p.charCodeAt(end))) end++;
        rep = '\\x{' + p.slice(i + 2, end) + '}';
      } else if ((e === 112 || e === 80) && c === 123) {
        const j = p.indexOf('}', i + 3);
        if (j >= 0) {
          rep = property(p.slice(i + 3, j), e === 80, inClass);
          end = j + 1;
        }
      }
    } else if (ch === 47) {
      rep = '\\/';
    } else if (ch === 40 && p.startsWith('?<', i + 1)) {
      const c = p.charCodeAt(i + 3);
      if (c !== 61 && c !== 33) {
        rep = '(?P<';
        end = i + 3;
      }
    } else if (ch === 91) inClass = true;
    else if (ch === 93) inClass = false;
    if (rep !== null) {
      out += p.slice(from, i) + rep;
      from = end;
    }
    i = end;
  }
  return out + p.slice(from);
}

/** Surrogates can only be in a pattern that was given as bytes. Each of their three bytes is invalid as UTF-8. */
const printable = (p) =>
  p.isWellFormed()
    ? p
    : Array.from(p, (c) => (c.isWellFormed() ? c : '\ufffd\ufffd\ufffd')).join('');

/**
 * node-re2's `source` for a pattern: slashes escaped, empty shown as (?:).
 * (pattern.cc, escapeRegExp)
 */
function escapeSource(p) {
  if (p.length === 0) return '(?:)';
  p = printable(p);
  let out = '';
  let from = 0;
  for (let i = p.indexOf('/'); i >= 0; i = p.indexOf('/', i + 1)) {
    let j = i;
    while (j > 0 && p.charCodeAt(j - 1) === 92) j--;
    if ((i - j) & 1) continue; // already escaped
    out += p.slice(from, i) + '\\';
    from = i;
  }
  return out + p.slice(from);
}

module.exports = { translate, escapeSource, printable };
