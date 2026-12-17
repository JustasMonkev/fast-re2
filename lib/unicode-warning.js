'use strict';
// RE2.unicodeWarningLevel: what happens when a pattern is given without the "u" flag.
const LEVELS = ['nothing', 'warnOnce', 'warn', 'throw'];
let level = 'nothing';
let warned = false;

const message = (subject, caller) =>
  `BMP patterns aren't supported by node-re2. An implicit "u" flag is assumed by ${subject}. ` +
  `In a future major version, calling ${caller} without the "u" flag may become forbidden, or cause ` +
  'a different behavior. Please see https://github.com/uhop/node-re2/issues/21 for more information.';
const FOR_RE2 = message('the RE2 constructor', 'the RE2 constructor');
const FOR_SET = message('RE2.Set', 'RE2.Set');

/** Called for every pattern without the "u" flag. */
function missingFlag(text) {
  if (level === 'nothing') return;
  if (level === 'throw') throw new SyntaxError(text);
  if (level === 'warnOnce' && warned) return;
  console.error('DeprecationWarning: ' + text);
  if (level === 'warnOnce') warned = true;
}

const getLevel = () => level;

/** Anything but one of the four levels is ignored. */
function setLevel(value) {
  if (!LEVELS.includes(value)) return;
  level = value;
  if (value === 'warnOnce') warned = false;
}

module.exports = { FOR_RE2, FOR_SET, missingFlag, getLevel, setLevel };
