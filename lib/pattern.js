'use strict';
// A compiled pattern: the tree and a Matcher per kind of text.
const { FOLD, DOTNL, ONELINE, LIT, CLASS, BYTE, NWB, contains, nullable } = require('./ast.js');
const { parse } = require('./parse.js');
const { Matcher } = require('./matcher.js');
const { BufferMatcher } = require('./buffer-matcher.js');
const { toBytePattern } = require('./bytes.js');
const { coalesce } = require('./simplify.js');
const { tooLarge } = require('./size.js');

// Multiline mode comes from (?m) in the pattern.
const flagBits = ({ ignoreCase, dotAll }) =>
  ONELINE | (ignoreCase ? FOLD : 0) | (dotAll ? DOTNL : 0);

class Pattern {
  constructor(source, options) {
    const { re, ncap, names } = parse(source, flagBits(options));
    // Short patterns without counted repetitions cannot be too large.
    if (source.length > 4000 || source.includes('{')) {
      if (tooLarge(re)) throw new SyntaxError('pattern too large - compile failed');
    }
    if (names !== null && new Set(names.map(([name]) => name)).size < names.length)
      throw new SyntaxError('duplicate capture group name'); // sets do not mind
    this.source = source;
    this.re = re;
    this.groupCount = ncap;
    this.groupNames = names ?? [];
    this._needsBytes = null;
    this._text = null;
    this._binary = null;
    this._bytes = null;
  }

  /** Whether strings have to be searched as UTF-8, with the binary matcher. */
  get needsBytes() {
    // Only \C, and an empty match at \B, can begin or end inside a character.
    return (this._needsBytes ??=
      contains(this.re, BYTE) ||
      (contains(this.re, NWB) && nullable(this.re)) ||
      (this.re.subs !== null && hugeAlphabet(this.re)));
  }

  /** Matcher for strings, when needsBytes is false. */
  get text() {
    return (this._text ??= new Matcher(this.re, this.groupCount));
  }

  /** Matcher for byte carriers. */
  get binary() {
    // coalesce() goes first, because it looks at whole characters
    return (this._binary ??= new Matcher(toBytePattern(coalesce(this.re)), this.groupCount));
  }

  /** The same for a ByteText. */
  get bytes() {
    return (this._bytes ??= new BufferMatcher(this.binary));
  }
}

/** Too many different characters for tables by code point. Bytes have at most 256 classes. */
function hugeAlphabet(re) {
  const sets = new Set();
  let boundaries = 0;
  const walk = (re) => {
    if (re.subs !== null) re.subs.forEach(walk);
    const key = re.op === LIT ? re.cp : re.op === CLASS ? re.cc : undefined;
    if (key === undefined || sets.has(key)) return;
    sets.add(key);
    boundaries += re.op === LIT ? 2 : re.cc.length;
  };
  walk(re);
  return sets.size > 2000 || sets.size * boundaries > 4e6;
}

module.exports = { Pattern, flagBits, hugeAlphabet };
