'use strict';
// What RE2 and RE2.Set accept as patterns, flags and texts.
const { isRegExp, isAnyArrayBuffer } = require('node:util').types;
const { binaryCarrier, decodePattern } = require('./bytes.js');

const FLAGS = [
  ['d', 'hasIndices'],
  ['g', 'global'],
  ['i', 'ignoreCase'],
  ['m', 'multiline'],
  ['s', 'dotAll'],
  ['u', 'unicode'],
  ['y', 'sticky'],
];

const NO_FLAGS = Object.freeze(Object.fromEntries(FLAGS.map(([, name]) => [name, false])));
const nameOf = Object.fromEntries(FLAGS);

const isObject = (value) =>
  (typeof value === 'object' && value !== null) || typeof value === 'function';

// The flags and the source of a RegExp are read with the original getters, so properties that someone has put on
// the object itself do not matter.
const getter = (name) => Object.getOwnPropertyDescriptor(RegExp.prototype, name).get;
const regExpSource = getter('source');
const regExpFlags = FLAGS.map(([, name]) => [name, getter(name)]);

function flagsOfRegExp(regExp) {
  const flags = {};
  for (const [name, get] of regExpFlags) flags[name] = get.call(regExp);
  return flags;
}

const isBinary = (value) => ArrayBuffer.isView(value) || isAnyArrayBuffer(value);

/**
 * Flags given as a string or as bytes, or null for any other value.
 * onUnknown is called for letters that are not flags.
 */
function parseFlags(value, onUnknown) {
  const letters = typeof value === 'string' ? value : binaryCarrier(value);
  if (letters === null) return null;
  const flags = { ...NO_FLAGS };
  for (const letter of letters) {
    const name = nameOf[letter];
    if (name !== undefined) flags[name] = true;
    else onUnknown?.();
  }
  return flags;
}

/** Always contains "u", as node-re2 always works in Unicode mode. */
function flagsToString(flags) {
  let letters = '';
  for (const [letter, name] of FLAGS) if (letter === 'u' || flags[name]) letters += letter;
  return letters;
}

const isPattern = (value) => typeof value === 'string' || isRegExp(value) || isBinary(value);

/** The pattern in a string, a RegExp or bytes. */
function patternText(value) {
  if (typeof value === 'string') return value.toWellFormed();
  if (isRegExp(value)) return regExpSource.call(value).toWellFormed();
  return decodePattern(binaryCarrier(value));
}

module.exports = {
  NO_FLAGS,
  isObject,
  flagsOfRegExp,
  parseFlags,
  flagsToString,
  isPattern,
  isBinary,
  patternText,
};
