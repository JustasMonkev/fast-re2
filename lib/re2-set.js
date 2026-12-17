'use strict';
// RE2.Set: many patterns, matched in one go.
const { isRegExp } = require('node:util').types;
const engine = require('./index.js');
const args = require('./arguments.js');
const unicode = require('./unicode-warning.js');

const NOT_ITERABLE = 'Expected an iterable of patterns as the 1st argument.';
const ANCHORS = ['unanchored', 'start', 'both'];
const DEFAULT_MEMORY = 8 << 20;
// The flags that change what a pattern matches. All patterns of a set have to agree on them.
const EFFECTIVE = ['ignoreCase', 'multiline', 'dotAll', 'unicode'];

const isMissing = (value) => value === undefined || value === null;

/** Runs f, and throws a TypeError with the message whatever goes wrong in it, as node-re2 does. */
function orTypeError(message, f) {
  try {
    return f();
  } catch {
    throw new TypeError(message);
  }
}

// Arrays are read by index, everything else through its iterator.
const listOf = (iterable) =>
  orTypeError(NOT_ITERABLE, () =>
    Array.isArray(iterable) ? Array.from(iterable.keys(), (i) => iterable[i]) : [...iterable],
  );

/** The anchor in an options object, or given as a string. */
function anchorOf(options) {
  const message = 'Invalid anchor option for RE2.Set.';
  if (isMissing(options)) return 'unanchored';
  const anchor = args.isObject(options) ? orTypeError(message, () => options.anchor) : options;
  if (isMissing(anchor)) return 'unanchored';
  if (!ANCHORS.includes(anchor)) throw new TypeError(message);
  return anchor;
}

function maxMemOf(options) {
  const message = 'Invalid maxMem option for RE2.Set: must be a positive integer.';
  if (!args.isObject(options)) return DEFAULT_MEMORY;
  const maxMem = orTypeError(message, () => options.maxMem);
  if (isMissing(maxMem)) return DEFAULT_MEMORY;
  if (!Number.isSafeInteger(maxMem) || maxMem < 1) throw new TypeError(message);
  return maxMem;
}

/** (patterns, flags?, options?) or (patterns, options?). Flags are null when they come from the patterns. */
function parseParams(params) {
  let flagsAt = 1;
  if (params.length < 2 || (args.isObject(params[1]) && !args.isBinary(params[1]))) flagsAt = -1;
  let flags = null;
  if (flagsAt > 0) {
    const invalid = () => {
      throw new TypeError('Invalid flags for RE2.Set.');
    };
    flags = args.parseFlags(params[flagsAt], invalid) ?? invalid();
  }
  const options = params[flagsAt > 0 ? 2 : 1];
  return { flags, anchor: anchorOf(options), maxMem: maxMemOf(options) };
}

/** Makes RE2.Set. It has to know RE2 objects, which are defined elsewhere. */
function defineSet({ isRE2, flagsOf, sourceOf }) {
  /** The flags that all RegExp and RE2 objects in the list share. */
  function commonFlags(patterns) {
    let flags = null;
    for (const pattern of patterns) {
      let own;
      if (isRegExp(pattern)) own = args.flagsOfRegExp(pattern);
      else if (isRE2(pattern)) own = { ...flagsOf(pattern), unicode: true };
      else continue;
      flags ??= own;
      if (EFFECTIVE.some((name) => flags[name] !== own[name]))
        throw new TypeError('All patterns in RE2.Set must use the same flags.');
    }
    return flags ?? args.NO_FLAGS;
  }

  function textOf(pattern) {
    if (isRE2(pattern)) return sourceOf(pattern);
    if (args.isPattern(pattern)) return args.patternText(pattern);
    throw new TypeError(
      'Expected a string, Buffer, TypedArray, DataView, ArrayBuffer, SharedArrayBuffer, RegExp, or RE2 ' +
        'instance in the pattern list.',
    );
  }

  let isSet;

  class SetObject {
    #patterns;
    #source;
    #flags;

    // Own enumerable properties, in the order node-re2 lists them. See RE2Object in re2.js.
    maxMem;
    anchor;
    size;
    source;
    sources;
    flags;

    static {
      isSet = (value) => args.isObject(value) && #patterns in value;
    }

    constructor(params) {
      if (params.length === 0) throw new TypeError(NOT_ITERABLE);
      const { flags: given, anchor, maxMem } = parseParams(params);
      const patterns = listOf(params[0]);
      const flags = given ?? commonFlags(patterns);
      if (!flags.unicode) unicode.missingFlag(unicode.FOR_SET);

      const compile = (sources) =>
        engine.compileSet(
          sources.map((source) => engine.translate(source, flags.multiline)),
          flags,
          anchor,
          maxMem,
        );
      const texts = [];
      try {
        for (const pattern of patterns) texts.push(textOf(pattern));
      } catch (error) {
        // A syntax error in an earlier pattern comes first, but not the one about the size of the whole set
        try {
          compile(texts);
        } catch (earlier) {
          if (earlier instanceof SyntaxError) throw earlier;
        }
        throw error;
      }
      this.#patterns = compile(texts);
      this.sources = texts.map((text, i) =>
        isRE2(patterns[i]) ? text : engine.escapeSource(text),
      );
      this.#source = texts.length === 0 ? '(?:)' : this.sources.join('|');
      this.#flags = args.flagsToString(flags);

      this.maxMem = maxMem;
      this.anchor = anchor;
      this.size = texts.length;
      this.source = this.#source;
      this.flags = this.#flags;
    }

    test(text = undefined) {
      if (!isSet(this)) throw new TypeError('Illegal invocation');
      if (typeof text === 'string') return this.#patterns.text.test(text);
      const buffer = engine.bufferOver(text);
      return buffer === null
        ? this.#patterns.text.test(`${text}`)
        : this.#patterns.binary.test(new engine.ByteText(buffer));
    }

    match(text = undefined) {
      if (!isSet(this)) throw new TypeError('Illegal invocation');
      if (typeof text === 'string') return this.#patterns.text.match(text);
      const buffer = engine.bufferOver(text);
      return buffer === null
        ? this.#patterns.text.match(`${text}`)
        : this.#patterns.binary.match(new engine.ByteText(buffer));
    }

    toString() {
      if (!isSet(this)) throw new TypeError('Illegal invocation');
      return `/${this.#source}/${this.#flags}`;
    }
  }

  function RE2Set(...params) {
    return new.target === undefined || new.target === RE2Set
      ? new SetObject(params)
      : Reflect.construct(SetObject, [params], new.target);
  }
  RE2Set.prototype = SetObject.prototype;
  for (const name of ['test', 'match', 'toString'])
    Object.defineProperty(RE2Set.prototype, name, { enumerable: true });
  Object.defineProperty(RE2Set.prototype, 'constructor', { value: RE2Set });
  return RE2Set;
}

module.exports = { defineSet };
