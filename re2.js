// @ts-self-types="./re2.d.ts"
'use strict';
/*
 * The public API of node-re2, method by method. The engine is in lib/; lib/index.js explains its interface.
 *
 * Good to know when reading this:
 *   - Methods look at the flags an object was created with. Assigning to `global` and the like changes what readers
 *     of that property see and nothing else, as in node-re2.
 *   - A text is a string or binary data. lib/subject.js hides the difference; exec(), test() and search() have a
 *     shortcut for strings because they are called most.
 *   - "text = undefined" in a method's signature keeps its length at 0, like that of a native method.
 */
const { isRegExp } = require('node:util').types;
const engine = require('./lib/index.js');
const args = require('./lib/arguments.js');
const replacement = require('./lib/replacement.js');
const unicode = require('./lib/unicode-warning.js');
const { Text, Bytes, EncodedText, bytesOf } = require('./lib/subject.js');
const { defineSet } = require('./lib/re2-set.js');

const { align, ByteText, bufferOver, MAX_CARRIER, textCarrier } = engine;

const MAX_INDEX = 0x7fffffff; // lastIndex is a 32-bit integer in node-re2
const MAX_PIECE = 1 << 24; // longer results for binary data are put together from several pieces

/** @type {(value: unknown) => boolean} set inside the class, where private fields can be seen */
let isRE2;
let flagsOf;
let sourceOf;

// What a native method says when its receiver is of another type.
function illegal() {
  throw new TypeError('Illegal invocation');
}

/** The subject for a string that has to be searched in its UTF-8 form. ASCII text is its own UTF-8 form. */
function encodedText(string, matcher) {
  const carrier = textCarrier(string);
  return carrier === string ? new Text(string, matcher) : new EncodedText(string, carrier, matcher);
}

/** An object without a prototype that has values[number] under every name. */
function namedGroups(names, values) {
  const groups = { __proto__: null };
  for (let i = 0; i < names.length; i++) groups[names[i][0]] = values[names[i][1]];
  return groups;
}

// RE2 has to be a plain function, because it may be called without `new`. So this class makes the objects.
class RE2Object {
  #pattern; // the compiled pattern, shared with copies of this object
  #matcher = null; // the pattern's matcher for strings, once used; stays null when it needs bytes
  #source;
  #flags;
  #names; // [[name, number], ...]
  #sticky;
  #resumes; // global or sticky: exec() and test() go on from lastIndex
  #hasIndices;
  #lastIndex = 0;
  #template = null; // the last replacement template, ready for use: {source, inBytes, constant, expand}
  #kept = null; // the subject of the last string, when there is something to remember about it

  // Own enumerable properties, in the order node-re2 lists them. They are declared here because that defines them. An
  // assignment would call a setter of a subclass, or fail when the prototype is frozen.
  internalSource;
  hasIndices = RE2Object.#defineLastIndex(this); // which comes before this one
  sticky;
  unicode = true;
  dotAll;
  multiline;
  ignoreCase;
  global;
  flags;
  source;

  static {
    isRE2 = (value) => args.isObject(value) && #pattern in value;
    flagsOf = (re2) => re2.#flags;
    sourceOf = (re2) => re2.#source;
  }

  static #lastIndexProperty = {
    get() {
      // Also for objects that inherit from an RE2 object
      let re2 = this;
      while (re2 !== null && !isRE2(re2)) re2 = Object.getPrototypeOf(re2);
      return re2 === null ? undefined : re2.#lastIndex;
    },
    // Values that are not numbers are ignored.
    set(value) {
      if (!isRE2(this)) throw new TypeError('Cannot set lastIndex of an invalid RE2 object.');
      if (typeof value === 'number')
        this.#lastIndex = value > 0 ? Math.min(value, MAX_INDEX) | 0 : 0;
    },
    enumerable: true,
    configurable: true,
  };

  static #defineLastIndex(re2) {
    Object.defineProperty(re2, 'lastIndex', RE2Object.#lastIndexProperty);
  }

  constructor(params) {
    const from = params[0];
    const original = isRE2(from) ? from : null;

    // A second argument replaces all flags of the first one, even when it is undefined.
    const given = params.length > 1 ? args.parseFlags(params[1]) : null;
    let flags = given ?? args.NO_FLAGS;
    if (params.length < 2) {
      if (original !== null) flags = original.#flags;
      else if (isRegExp(from)) flags = args.flagsOfRegExp(from);
    }

    const valid = original !== null || args.isPattern(from);
    // With flags, node-re2 takes anything else for an empty pattern.
    if (!valid && given === null)
      throw new TypeError(
        'Expected string, Buffer, TypedArray, DataView, ArrayBuffer, SharedArrayBuffer, RegExp, or RE2 ' +
          'as the 1st argument.',
      );
    if (!flags.unicode) unicode.missingFlag(unicode.FOR_RE2);

    if (original !== null) {
      this.#source = original.#source;
      this.#pattern = original.#patternWith(flags);
    } else {
      const text = valid ? args.patternText(from) : '';
      this.#source = valid ? engine.escapeSource(text) : '';
      this.#pattern = engine.compile(engine.translate(text, flags.multiline), flags);
    }
    this.#flags = flags;
    this.#names = this.#pattern.groupNames;
    this.#sticky = flags.sticky;
    this.#resumes = flags.global || flags.sticky;
    this.#hasIndices = flags.hasIndices;

    this.internalSource = engine.printable(this.#pattern.source);
    this.hasIndices = flags.hasIndices;
    this.sticky = flags.sticky;
    this.dotAll = flags.dotAll;
    this.multiline = flags.multiline;
    this.ignoreCase = flags.ignoreCase;
    this.global = flags.global;
    this.flags = args.flagsToString(flags);
    this.source = this.#source;
  }

  // The new flags may say multiline, but that has no effect: RE2 only looks for the (?m) that translate() has
  // written into a pattern.
  #patternWith({ ignoreCase, dotAll }) {
    const same = ignoreCase === this.#flags.ignoreCase && dotAll === this.#flags.dotAll;
    return same ? this.#pattern : engine.compile(this.#pattern.source, { ignoreCase, dotAll });
  }

  /** The matcher for strings, or null when their UTF-8 form has to be searched. */
  #stringMatcher() {
    if (this.#matcher === null && !this.#pattern.needsBytes) this.#matcher = this.#pattern.text;
    return this.#matcher;
  }

  /**
   * The subject for an argument that is a string, binary data, or anything else that becomes a string. Its `at` is
   * the position of lastIndex. whole: the text is going to be read to its end, so binary data may be copied.
   */
  #subject(input, whole) {
    const subject = this.#subjectFor(input, whole);
    subject.locate(this.#lastIndex);
    return subject;
  }

  #subjectFor(input, whole) {
    if (typeof input !== 'string') {
      const buffer = bufferOver(input);
      if (buffer !== null) {
        this.#kept = null;
        return whole && buffer.length <= MAX_CARRIER
          ? new Bytes(buffer.latin1Slice(0, buffer.length), this.#pattern.binary)
          : new Bytes(new ByteText(buffer), this.#pattern.bytes);
      }
      input = `${input}`;
    }
    if (this.#kept !== null && this.#kept.string === input) return this.#kept;
    const matcher = this.#stringMatcher();
    const last = this.#lastIndex;
    let subject;
    if (matcher !== null) {
      subject = new Text(input, matcher);
      // A lastIndex inside a surrogate pair puts both units of EncodedText out of step from then on.
      this.#kept = align(input, last) === last ? null : subject;
    } else {
      subject = encodedText(input, this.#pattern.binary);
      // Do not encode it again for every match of a loop.
      this.#kept = this.#resumes || last > 0 ? subject : null;
    }
    return subject;
  }

  /** A search that was to go on from lastIndex has failed, or a global replacement is done. */
  #restart() {
    this.#lastIndex = 0;
    if (this.#matcher === null) this.#kept = null; // do not hold on to the text
  }

  test(text = undefined) {
    if (!isRE2(this)) illegal();
    let matcher = this.#matcher;
    const last = this.#lastIndex;
    if (typeof text === 'string' && matcher !== null) {
      if (!this.#resumes && last === 0) return matcher.test(text, 0);
      if (
        this.#resumes &&
        this.#kept === null &&
        last <= text.length &&
        align(text, last) === last
      ) {
        if ((this.#sticky ? matcher.findAt(text, last) : matcher.find(text, last)) < 0) {
          this.#lastIndex = 0;
          return false;
        }
        this.#lastIndex = matcher.end;
        return true;
      }
    }

    const subject = this.#subject(text, false);
    ({ matcher } = subject);
    if (!this.#resumes) return matcher.test(subject.s, 0);
    if (this.#lastIndex <= subject.size) {
      const { at } = subject;
      if ((this.#sticky ? matcher.findAt(subject.s, at) : matcher.find(subject.s, at)) >= 0) {
        this.#lastIndex += subject.length(at, matcher.end);
        return true;
      }
    }
    this.#restart();
    return false;
  }

  exec(text = undefined) {
    if (!isRE2(this)) illegal();
    const matcher = this.#matcher;
    const last = this.#lastIndex;
    const simple =
      typeof text === 'string' &&
      matcher !== null &&
      !this.#hasIndices &&
      this.#kept === null &&
      last <= text.length &&
      align(text, last) === last;
    if (!simple) return this.#execOn(this.#subject(text, false), text);

    let start;
    let end;
    let result;
    if (this.#pattern.groupCount === 0) {
      start = this.#sticky ? matcher.findAt(text, last) : matcher.find(text, last);
      if (start < 0) return this.#noMatch();
      ({ end } = matcher);
      result = [text.slice(start, end)];
    } else {
      const m = this.#sticky ? matcher.execAt(text, last) : matcher.exec(text, last);
      if (m === null) return this.#noMatch();
      start = m[0];
      end = m[1];
      result = [text.slice(start, end)];
      for (let i = 2; i < m.length; i += 2)
        result.push(m[i] < 0 ? undefined : text.slice(m[i], m[i + 1]));
    }
    // A lastIndex set by hand counts for other patterns too, but then the index is relative to it.
    result.index = this.#resumes ? start : start - last;
    result.input = text;
    result.groups = this.#names.length === 0 ? undefined : namedGroups(this.#names, result);
    if (this.#resumes) this.#lastIndex = end;
    return result;
  }

  #noMatch() {
    if (this.#resumes) this.#restart();
    return null;
  }

  /** exec() for every kind of subject. */
  #execOn(subject, input) {
    const resumes = this.#resumes;
    const last = this.#lastIndex;
    const { s, matcher, at } = subject;
    let m = null;
    if (last <= subject.size || !resumes)
      m = this.#sticky ? matcher.execAt(s, at) : matcher.exec(s, at);
    if (m === null) return this.#noMatch();
    const base = resumes ? last : 0;
    const result = this.#pieces(subject, m);
    result.index = base + subject.length(at, m[0]);
    result.input = input;
    this.#addGroups(result, subject, m, at, base);
    if (resumes) this.#lastIndex = last + subject.length(at, m[1]);
    return result;
  }

  #pieces(subject, m) {
    const result = [];
    for (let i = 0; i < m.length; i += 2)
      result.push(m[i] < 0 ? undefined : subject.piece(m[i], m[i + 1]));
    return result;
  }

  /** The properties `groups` and `indices` of a match. Indices count from position `at`, which is called `base`. */
  #addGroups(result, subject, m, at, base) {
    const names = this.#names;
    result.groups = names.length === 0 ? undefined : namedGroups(names, result);
    if (!this.#hasIndices) return;
    const indices = [];
    for (let i = 0; i < m.length; i += 2) {
      if (m[i] < 0) indices.push(undefined);
      else {
        const start = base + subject.length(at, m[i]);
        indices.push([start, start + subject.length(m[i], m[i + 1])]);
      }
    }
    indices.groups = names.length === 0 ? undefined : namedGroups(names, indices);
    result.indices = indices;
  }

  search(text = undefined) {
    if (!isRE2(this)) illegal();
    const subject = this.#subject(text, false);
    const { s, matcher } = subject;
    const start = this.#sticky ? matcher.findAt(s, 0) : matcher.find(s, 0);
    return start < 0 ? -1 : subject.length(0, start);
  }

  match(text = undefined) {
    if (!isRE2(this)) illegal();
    const { global } = this.#flags;
    const subject = this.#subject(text, global);
    const last = this.#lastIndex;
    if (last > subject.size) {
      this.#restart();
      return null;
    }
    if (global) return this.#matchEvery(subject);

    const { s, matcher } = subject;
    const sticky = this.#sticky;
    const at = sticky ? subject.at : 0;
    const m = sticky ? matcher.execAt(s, at) : matcher.exec(s, at);
    if (m === null) {
      if (sticky) this.#restart();
      return null;
    }
    const result = this.#pieces(subject, m);
    result.index = subject.length(0, m[0]);
    result.input = text;
    this.#addGroups(result, subject, m, at, 0);
    if (sticky) this.#lastIndex = last + subject.length(at, m[1]);
    return result;
  }

  #matchEvery(subject) {
    const { s, matcher } = subject;
    const sticky = this.#sticky;
    const result = [];
    let at = 0;
    while (at <= s.length) {
      const start = sticky ? matcher.findAt(s, at) : matcher.find(s, at);
      if (start < 0) break;
      const { end } = matcher;
      result.push(subject.piece(start, end));
      at = end > start ? end : subject.after(start);
    }
    if (result.length === 0) return null; // lastIndex stays, as in node-re2
    this.#restart();
    return result;
  }

  split(text = undefined, limit = undefined) {
    if (!isRE2(this)) illegal();
    const subject = this.#subject(text, true);
    // Any other limit, also 0, means no limit.
    const most = typeof limit === 'number' && limit >= 1 ? Math.floor(limit) : Infinity;
    const { s, matcher } = subject;
    const size = s.length;
    const hasGroups = this.#pattern.groupCount > 0;
    const pieces = [];
    let at = 0;
    let endsWithMatch = false;
    while (at < size && pieces.length < most) {
      const m = hasGroups ? matcher.exec(s, at) : null;
      const start = hasGroups ? (m === null ? -1 : m[0]) : matcher.find(s, at);
      if (start < 0) break;
      const end = hasGroups ? m[1] : matcher.end;
      endsWithMatch = end > start;
      if (endsWithMatch) {
        pieces.push(subject.piece(at, start));
        at = end;
        if (hasGroups)
          for (let i = 2; i < m.length; i += 2)
            pieces.push(m[i] < 0 ? undefined : subject.piece(m[i], m[i + 1]));
      } else {
        // An empty match splits off the next character, wherever the match is. Searching again from any position
        // up to `start` would find the same match.
        do {
          const next = Math.min(subject.after(at), size);
          pieces.push(subject.piece(at, next));
          at = next;
        } while (at <= start && at < size && pieces.length < most);
      }
    }
    if (pieces.length < most && (at < size || endsWithMatch)) pieces.push(subject.piece(at, size));
    if (pieces.length === 0) return [text]; // empty text
    if (pieces.length > most) pieces.length = most;
    return pieces;
  }

  replace(text = undefined, replacer = undefined) {
    if (!isRE2(this)) illegal();
    const subject = this.#subject(text, true);
    if (this.#lastIndex > subject.size) return text;
    return typeof replacer === 'function'
      ? this.#replaceWithFunction(subject, replacer, text)
      : this.#replaceWithTemplate(subject, replacer);
  }

  #replaceWithTemplate(subject, replacer) {
    const binary = typeof replacer === 'string' ? null : replacement.fromBinary(replacer);
    let template = binary === null ? `${replacer}`.toWellFormed() : binary.text;
    // Bytes that are not valid UTF-8 can only be put together with other bytes.
    if (template === null && !subject.inBytes) subject = this.#inBytes(subject);
    if (subject.inBytes) template = binary === null ? textCarrier(template) : binary.carrier;
    const { inBytes } = subject;
    if (this.#template?.source !== template || this.#template.inBytes !== inBytes) {
      const parsed = replacement.parseTemplate(template, inBytes, this.#pattern);
      this.#template = { source: template, inBytes, ...parsed };
    }
    return this.#replaceIn(subject, this.#template.constant, this.#template.expand);
  }

  /** The same string, searched in its UTF-8 form. */
  #inBytes(text) {
    const subject = new EncodedText(text.s, textCarrier(text.s), this.#pattern.binary);
    subject.locate(text.at);
    subject.index = text.index;
    if (this.#kept !== null) this.#kept = subject;
    return subject;
  }

  #replaceWithFunction(subject, replacer, input) {
    const useBuffers = replacement.wantsBuffers(replacer);
    if (useBuffers && !subject.inBytes) subject = this.#inBytes(subject);
    const { inBytes } = subject;
    // What the function gets to see: strings, also for binary input, unless it asks for Buffers.
    let view = subject;
    if (useBuffers) view = new Bytes(subject.s, null);
    else if (inBytes) view = new EncodedText('', subject.s, null);
    if (view === subject && subject.s === subject.string && this.#pattern.groupCount === 0)
      return this.#replaceIn(subject, null, (s, m) =>
        replacement.fromResult(
          Reflect.apply(replacer, globalThis, [s.slice(m[0], m[1]), m[0], input]),
          false,
        ),
      );
    const names = replacement.sortedNames(this.#names);
    return this.#replaceIn(subject, null, (s, m) => {
      const params = this.#pieces(view, m);
      params.push(view.offset(m[0]), input);
      if (names.length > 0) params.push(namedGroups(names, params));
      return replacement.fromResult(Reflect.apply(replacer, globalThis, params), inBytes);
    });
  }

  /**
   * Replaces matches with a constant, or with what expand(s, offsets) returns. Both are in the form of subject.s.
   * expand() may also return {carrier}, for bytes that cannot be written as text.
   */
  #replaceIn(subject, constant, expand) {
    const { s, matcher } = subject;
    const sticky = this.#sticky;
    const { global } = this.#flags;
    let at = sticky && !global ? subject.at : 0;
    let out = '';
    let copied = 0; // out covers the text up to here
    let found = false;
    let asBytes = false; // out is a carrier although s is not
    const parts = []; // Buffers that go before out, when a binary result is too long for one string
    while (at <= s.length) {
      let start;
      let end;
      let offsets = null;
      if (constant !== null) {
        start = sticky ? matcher.findAt(s, at) : matcher.find(s, at);
        if (start < 0) break;
        ({ end } = matcher);
      } else {
        offsets = sticky ? matcher.execAt(s, at) : matcher.exec(s, at);
        if (offsets === null) break;
        start = offsets[0];
        end = offsets[1];
      }
      found = true;
      if (sticky && !global) this.#lastIndex += subject.length(at, end);

      let part = constant !== null ? constant : expand(s, offsets);
      if (out.length + start - copied > MAX_PIECE && subject.string === undefined) {
        parts.push(bytesOf(out), subject.piece(copied, start));
        out = '';
        copied = start;
      }
      let gap = s.slice(copied, start);
      if (typeof part !== 'string') {
        if (!asBytes) out = textCarrier(out);
        asBytes = true;
        part = part.carrier;
        gap = textCarrier(gap);
      } else if (asBytes) {
        part = textCarrier(part);
        gap = textCarrier(gap);
      }
      out += gap + part;
      copied = end;
      if (!global || (start === end && end === s.length)) break;
      at = end > start ? end : Math.min(subject.after(start), s.length);
    }
    if (global || (sticky && !found)) this.#restart();
    if (subject.string === undefined && (parts.length > 0 || s.length - copied > MAX_PIECE))
      return Buffer.concat([...parts, bytesOf(out), subject.piece(copied, s.length)]);
    const rest = s.slice(copied);
    return asBytes ? bytesOf(out + textCarrier(rest)).toString() : subject.finish(out + rest);
  }

  toString() {
    if (!isRE2(this)) illegal();
    return `/${this.#source}/${args.flagsToString(this.#flags)}`;
  }
}

/** @type {import('./re2.d.ts')} */
function RE2(...params) {
  return new.target === undefined || new.target === RE2
    ? new RE2Object(params)
    : Reflect.construct(RE2Object, [params], new.target);
}

RE2.prototype = RE2Object.prototype;

// Everything on the prototype but the constructor can be enumerated, as with native methods.
for (const name of ['toString', 'exec', 'test', 'match', 'replace', 'search', 'split'])
  Object.defineProperty(RE2.prototype, name, { enumerable: true });
Object.defineProperty(RE2.prototype, 'constructor', { value: RE2 });
Object.assign(RE2.prototype, {
  source: '(?:)',
  flags: '',
  [Symbol.match]: RE2.prototype.match,
  [Symbol.search]: RE2.prototype.search,
  [Symbol.replace]: RE2.prototype.replace,
  [Symbol.split]: RE2.prototype.split,
});

RE2.prototype[Symbol.matchAll] = function* (str) {
  if (!this.global)
    throw TypeError('String.prototype.matchAll() is called with a non-global RE2 argument');

  str = String(str);
  const re = new RE2(this);
  re.lastIndex = this.lastIndex;
  for (;;) {
    const result = re.exec(str);
    if (!result) break;
    if (!result[0]) re.lastIndex += str.codePointAt(re.lastIndex) > 0xffff ? 2 : 1;
    yield result;
  }
};

RE2.Set = defineSet({ isRE2, flagsOf, sourceOf });

RE2.getUtf8Length = (value) => Buffer.byteLength(`${value}`);

/** -1 for values that are not binary. */
RE2.getUtf16Length = (value) => {
  const buffer = bufferOver(value);
  return buffer === null ? -1 : engine.utf16Length(new ByteText(buffer), 0, buffer.length);
};

Object.defineProperty(RE2, 'unicodeWarningLevel', {
  get: unicode.getLevel,
  set: unicode.setLevel,
  enumerable: true,
  configurable: true,
});

// What a native function shows. Upstream's tests look at it.
Object.defineProperty(RE2, 'toString', {
  value: () => 'function RE2() { [native code] }',
  writable: true,
  configurable: true,
});

module.exports = RE2;
module.exports.RE2 = RE2;
