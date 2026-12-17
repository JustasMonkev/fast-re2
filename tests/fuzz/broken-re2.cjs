'use strict';

// The original re2 with one deliberate bug, chosen by the environment variable BROKEN_RE2.
// differential.mjs --self-test uses it to prove that the fuzzer notices such bugs.

const RE2 = require('re2');

const bug = process.env.BROKEN_RE2 || 'none';

/** Replaces a method of one instance; `change` receives the original method bound to it. */
const override = (object, name, change) => {
  if (!object) return; // the constructor threw
  const original = object[name].bind(object);
  object[name] = (...args) => change(original, ...args);
  if (Symbol[name]) object[Symbol[name]] = object[name];
};

const isText = (value) => typeof value === 'string';

// (re, args, error): re is undefined when the constructor threw `error`
const BUGS = {
  none: () => {},
  'index counts code points': (re) =>
    override(re, 'exec', (exec, text) => {
      const match = exec(text);
      if (match && isText(text)) match.index = [...text.slice(0, match.index)].length;
      return match;
    }),
  'lastIndex survives a failed exec': (re) =>
    override(re, 'exec', (exec, text) => {
      const before = re.lastIndex;
      const match = exec(text);
      if (!match && before) re.lastIndex = before;
      return match;
    }),
  'unmatched group is an empty string': (re) =>
    override(re, 'exec', (exec, text) => {
      const match = exec(text);
      if (match && isText(text)) for (let i = 1; i < match.length; ++i) match[i] ??= '';
      return match;
    }),
  'groups has a prototype': (re) =>
    override(re, 'exec', (exec, text) => {
      const match = exec(text);
      if (match?.groups) match.groups = { ...match.groups };
      return match;
    }),
  'indices missing with y': (re) =>
    override(re, 'exec', (exec, text) => {
      const match = exec(text);
      if (match && re.sticky) delete match.indices;
      return match;
    }),
  'result is a Uint8Array': (re) =>
    override(re, 'match', (match, text) => {
      const found = match(text);
      if (found && Buffer.isBuffer(found[0])) found[0] = new Uint8Array(found[0]);
      return found;
    }),
  'template $10 reads group 10 only': (re) =>
    override(re, 'replace', (replace, text, by) =>
      replace(text, isText(by) ? by.replace(/\$10/g, '') : by),
    ),
  'useBuffers ignored': (re) =>
    override(re, 'replace', (replace, text, by) =>
      replace(text, typeof by === 'function' ? (...args) => by(...args) : by),
    ),
  'split limit off by one': (re) =>
    override(re, 'split', (split, text, limit) =>
      split(text, typeof limit === 'number' && limit > 2 ? limit + 1 : limit),
    ),
  'wrong only after 64 calls': (re) => {
    let calls = 0;
    override(re, 'test', (test, text) => {
      const answer = test(text);
      return ++calls > 64 && !answer ? true : answer;
    });
  },
  'search ignores sticky': (re) =>
    override(re, 'search', (search, text) =>
      re.sticky ? new RE2(re, re.flags.replace('y', '')).search(text) : search(text),
    ),
  'error text differs': (re, args, error) => {
    if (error) error.message = error.message.replace('no argument for', 'missing argument to');
  },
  'one bad pattern accepted': (re, args, error) => {
    if (error && args[0] && String(args[0]).includes('{1001}')) return new RE2('a');
  },
  'hangs on one pattern': (re, args) => {
    while (isText(args[0]) && args[0].includes('**'));
  },
  'crashes on one pattern': (re, args) => {
    if (isText(args[0]) && args[0].includes('(?=')) process.abort();
  },
  'Set.match misses the last pattern': () => {},
  'getUtf16Length counts bytes': () => {},
};

function Broken(...args) {
  let re;
  let error;
  try {
    re = new RE2(...args);
  } catch (e) {
    error = e;
  }
  const other = BUGS[bug](re, args, error);
  if (other) return other;
  if (error) throw error;
  return re;
}
Broken.prototype = RE2.prototype;
Broken.getUtf8Length = RE2.getUtf8Length;
Broken.getUtf16Length =
  bug === 'getUtf16Length counts bytes'
    ? (value) => (Buffer.isBuffer(value) ? value.length : RE2.getUtf16Length(value))
    : RE2.getUtf16Length;
Broken.Set =
  bug === 'Set.match misses the last pattern'
    ? function (...args) {
        const set = new RE2.Set(...args);
        override(set, 'match', (match, text) => match(text).filter((i) => !i || i + 1 < set.size));
        return set;
      }
    : RE2.Set;
Broken.RE2 = Broken;
Broken.BUGS = BUGS;

module.exports = Broken;
