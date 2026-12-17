'use strict';
// The questions of a Matcher about a Buffer, answered without making a string of all of it. An operation that wants
// only one match may find it long before the end, and exec() in a loop comes back for every match.
const { anchoredStart } = require('./ast.js');
const { byteFinder, rarePart } = require('./scan.js');

const SHORT = 256;
const FEW_CALLS = 4; // so many short texts are searched as strings before this pattern gets a DFA
const SHORT_GROUPS = 1024; // groups are found by machines for strings, so these texts become strings at once

/** Binary data that can be used like its carrier, as far as re2.js and lib/subject.js do. */
class ByteText {
  constructor(buffer) {
    this.bytes = buffer;
    this.length = buffer.length;
  }
  charCodeAt(i) {
    return this.bytes[i];
  }
  slice(a, b) {
    return this.bytes.latin1Slice(a, b);
  }
}

/** The methods are those of Matcher. s is a ByteText, p where the search starts. */
class BufferMatcher {
  constructor(matcher) {
    this.matcher = matcher;
    this.end = 0;
    this.calls = 0;
    matcher.prepare();
    this.literal = matcher.literal ? byteFinder(matcher.literal) : null; // when the pattern is plain text
    // Part of every match, or ''. Not worth searching for when there is only one place a match can start at or end.
    this.key = matcher.ended || anchoredStart(matcher.re) ? '' : rarePart(matcher.need, 3).key;
  }

  test(s, p) {
    const b = s.bytes;
    if (this.literal !== null) return this.literal(b, p) >= 0;
    if (this.lacks(b, p)) return false;
    if (this.prefersString(b)) return this.matcher.test(s.slice(0, b.length), p);
    return this.matcher.machineForTest().test(b, p, false);
  }

  testAt(s, p) {
    return this.matcher.machineForAll().test(s.bytes, p, true);
  }

  find(s, p) {
    const b = s.bytes;
    if (this.literal !== null) {
      const at = this.literal(b, p);
      this.end = at + this.matcher.literal.length;
      return at;
    }
    if (this.lacks(b, p)) return -1;
    if (this.prefersString(b))
      return this.endOf(this.matcher, this.matcher.find(s.slice(0, b.length), p));
    const machine = this.matcher.machineForAll();
    return this.endOf(machine, machine.find(b, p, false));
  }

  findAt(s, p) {
    const machine = this.matcher.machineForAll();
    return this.endOf(machine, machine.find(s.bytes, p, true));
  }

  endOf(finder, start) {
    this.end = finder.end;
    return start;
  }

  exec(s, p) {
    const b = s.bytes;
    if (this.matcher.ncap === 0) {
      const start = this.find(s, p);
      return start < 0 ? null : [start, this.end];
    }
    if (b.length <= SHORT_GROUPS) return this.matcher.exec(s.slice(0, b.length), p);
    return this.lacks(b, p) ? null : this.matcher.machineForAll().exec(b, p, false);
  }

  execAt(s, p) {
    const b = s.bytes;
    if (b.length <= SHORT_GROUPS && this.matcher.ncap > 0)
      return this.matcher.execAt(s.slice(0, b.length), p);
    return this.matcher.machineForAll().exec(b, p, true);
  }

  /** Is it certain that there is no match? This looks no further than the end of the next one. */
  lacks(b, p) {
    return this.key !== '' && b.length - p > SHORT && b.indexOf(this.key, p, 'latin1') < 0;
  }

  prefersString(b) {
    return this.calls < FEW_CALLS && b.length <= SHORT && ++this.calls > 0;
  }
}

module.exports = { ByteText, BufferMatcher };
