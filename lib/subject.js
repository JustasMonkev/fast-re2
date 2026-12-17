'use strict';
/*
 * A subject is a text that is being searched. There are three kinds, all with the same shape:
 *
 *   s                what the matcher runs on: a string, a byte carrier or a ByteText (see index.js)
 *   size             its length as callers see it, which bounds lastIndex
 *   matcher          the matcher for it
 *   string           the string that s stands for; undefined for binary data
 *   locate(index)    sets `at` to the position in s of a lastIndex; to 0 when it is beyond the end
 *   at               the position that was last located
 *   piece(a, b)      the part [a, b) of s as callers get it: a string or a Buffer
 *   length(a, b)     the length of that part in the units of lastIndex
 *   offset(i)        length(0, i), for an i that only grows
 *   after(i)         position behind the character at i; beyond the end of s when there is none
 *   finish(text)     a result put together from parts of s
 *   inBytes          whether s is a carrier. Text that is put together from parts of s is then a carrier too.
 */
const { align, utf16Length, utf16Width, byteIndex } = require('./bytes.js');

const FEW = 40; // copying so many bytes in a loop is faster than a native call

/** The bytes of a carrier. Like all results they have memory of their own, not a part of Node's shared pool. */
function bytesOf(carrier) {
  const n = carrier.length;
  const bytes = Buffer.allocUnsafeSlow(n);
  if (n > FEW) bytes.latin1Write(carrier, 0, n);
  else for (let i = 0; i < n; i++) bytes[i] = carrier.charCodeAt(i);
  return bytes;
}

/** A copy of the bytes [a, b) of a Buffer. */
function copyOf(buffer, a, b) {
  const bytes = Buffer.allocUnsafeSlow(b - a);
  if (b - a > FEW) buffer.copy(bytes, 0, a, b);
  else for (let i = a; i < b; i++) bytes[i - a] = buffer[i];
  return bytes;
}

/** Width of the UTF-8 character that starts with byte c, as node-re2 counts it. */
const utf8Width = (c) => (c < 0xc0 ? 1 : c < 0xe0 ? 2 : c < 0xf0 ? 3 : 4);

/** A string, searched as it is. */
class Text {
  constructor(s, matcher) {
    this.s = s;
    this.string = s;
    this.size = s.length;
    this.matcher = matcher;
    this.inBytes = false;
    this.index = 0; // see EncodedText
    this.at = 0;
  }
  locate(index) {
    if (index === this.index) return;
    if (index < this.index || index > this.size) this.index = this.at = 0;
    if (index <= this.size) {
      const at = index === this.size ? index : Math.min(this.at + index - this.index, this.size);
      this.at = align(this.s, at);
    }
    this.index = index;
  }
  piece(a, b) {
    return this.s.slice(a, b);
  }
  finish(text) {
    return text;
  }
  length(a, b) {
    return b - a;
  }
  offset(i) {
    return i;
  }
  after(i) {
    return i + (this.s.codePointAt(i) > 0xffff ? 2 : 1);
  }
}

/** Binary input. Positions are byte offsets, results are Buffers. */
class Bytes {
  constructor(carrier, matcher) {
    this.s = carrier;
    this.string = undefined;
    this.size = carrier.length;
    this.matcher = matcher;
    this.inBytes = true;
    this.at = 0;
  }
  locate(index) {
    this.at = index > this.size ? 0 : index;
  }
  piece(a, b) {
    return typeof this.s === 'string' ? bytesOf(this.s.slice(a, b)) : copyOf(this.s.bytes, a, b);
  }
  finish(carrier) {
    return bytesOf(carrier);
  }
  length(a, b) {
    return b - a;
  }
  offset(i) {
    return i;
  }
  after(i) {
    return i + utf8Width(this.s.charCodeAt(i));
  }
}

/** A string that has to be searched in its UTF-8 form. A match may then begin or end inside a character. */
class EncodedText {
  constructor(string, carrier, matcher) {
    this.s = carrier;
    this.string = string;
    this.size = string.length;
    this.matcher = matcher;
    this.inBytes = true;
    // The position that was last located, in both units. Counting goes on from there, or loops would take quadratic
    // time. When index was inside a surrogate pair, `at` is behind the pair, and from then on the two are out of
    // step. node-re2 does the same.
    this.index = 0;
    this.at = 0;
    this.offsetAt = 0; // the same for offset()
    this.offsetIndex = 0;
  }
  locate(index) {
    if (index === this.index) return;
    if (index < this.index || index > this.size) this.index = this.at = 0;
    if (index === this.size) this.at = this.s.length;
    else if (index < this.size) this.at = byteIndex(this.s, index - this.index, this.at);
    this.index = index;
  }
  piece(a, b) {
    return bytesOf(this.s.slice(a, b)).toString();
  }
  finish(carrier) {
    return bytesOf(carrier).toString();
  }
  length(a, b) {
    return utf16Length(this.s, a, b);
  }
  offset(i) {
    // i may be inside a character, or in the middle of bytes that are not UTF-8 at all. Then the last step goes
    // beyond i, and has to be taken again next time.
    for (;;) {
      const width = this.offsetAt < i ? utf16Width(this.s.charCodeAt(this.offsetAt)) : 0;
      const units = width === 4 ? 2 : width > 0 ? 1 : 0;
      if (width === 0 || this.offsetAt + width > i) return this.offsetIndex + units;
      this.offsetAt += width;
      this.offsetIndex += units;
    }
  }
  after(i) {
    return i + utf8Width(this.s.charCodeAt(i));
  }
}

module.exports = { Text, Bytes, EncodedText, bytesOf, utf8Width };
