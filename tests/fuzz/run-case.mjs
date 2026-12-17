// Runs one case (see generate.mjs) against one engine and records everything a caller could see.

import { isUtf8 } from 'node:buffer';

import { COSMETIC, SURFACE } from './surface.mjs';

const hex = (view) =>
  Buffer.from(view.buffer ?? view, view.byteOffset ?? 0, view.byteLength).toString('hex');

/** Text form of any value. It keeps identity with the input, holes, key order and prototypes. */
export function show(value, input, depth = 0) {
  if (typeof value === 'string') return JSON.stringify(value);
  if (value === undefined) return 'undefined';
  if (value === null) return 'null';
  if (Object.is(value, -0)) return '-0';
  if (typeof value !== 'object' && typeof value !== 'function') return String(value);
  if (value === input) return '<input>';
  if (typeof value === 'function') return `function ${value.name}`;
  if (depth > 6) return '<deep>';
  if (Buffer.isBuffer(value)) return `Buffer(${hex(value)})`;
  if (ArrayBuffer.isView(value) || value instanceof ArrayBuffer) {
    return `${value.constructor.name}(${hex(value)})`;
  }
  if (value instanceof SharedArrayBuffer) return 'SharedArrayBuffer';
  if (value instanceof Error) return `${value.name}: ${value.message}`;
  const parts = [];
  if (Array.isArray(value)) {
    let elements = 0;
    for (let i = 0; i < value.length; ++i) {
      if (i in value) ++elements;
      parts.push(i in value ? show(value[i], input, depth + 1) : '<hole>');
    }
    // own keys list the elements first, then index, input, groups, ... in creation order
    for (const key of Object.keys(value).slice(elements)) {
      parts.push(`${key}: ${show(value[key], input, depth + 1)}`);
    }
    return `[${parts.join(', ')}]`;
  }
  for (const key of Object.keys(value)) parts.push(`${key}: ${show(value[key], input, depth + 1)}`);
  const prefix = Object.getPrototypeOf(value) === null ? 'null-proto ' : '';
  return `${prefix}{${parts.join(', ')}}`;
}

const describeError = (error) =>
  error instanceof Error ? `${error.name}: ${error.message}` : `non-error ${show(error)}`;

const NOT_BINARY = ['string', 'RegExp', 'RE2', 'String', 'toString'];

/**
 * Two documented differences in patterns given as bytes that are not UTF-8: the wording of the SyntaxError, which
 * shows what node-re2 makes of the broken bytes, and surrogate pairs encoded as two characters ("CESU-8"), which
 * fast-re2 takes for the character they stand for.
 */
function brokenPattern(spec) {
  if (typeof spec.v !== 'string' || NOT_BINARY.includes(spec.k)) return false;
  return !isUtf8(Buffer.from(spec.v, 'hex'));
}
const hasEncodedPair = (spec) => brokenPattern(spec) && /eda[0-9a-f]..edb/.test(spec.v);

function toBinary(kind, v) {
  const bytes = Buffer.from(v, 'hex');
  switch (kind) {
    case 'Buffer':
      return bytes;
    case 'Uint8Array':
      return new Uint8Array(bytes);
    case 'OffsetView':
      return new Uint8Array([0x61, 0x62, ...bytes, 0x61]).subarray(2, 2 + bytes.length);
    case 'Uint16Array': {
      const even = new Uint8Array(bytes.length + (bytes.length & 1));
      even.set(bytes);
      return new Uint16Array(even.buffer);
    }
    case 'DataView':
      return new DataView(new Uint8Array(bytes).buffer);
    case 'ArrayBuffer':
      return new Uint8Array(bytes).buffer;
    case 'SharedArrayBuffer': {
      const shared = new SharedArrayBuffer(bytes.length);
      new Uint8Array(shared).set(bytes);
      return shared;
    }
  }
}

const MISSING = Symbol('missing argument');

/** Turns a value spec into a value. `log` receives the arguments of replacer functions. */
export function materialize(spec, RE2, log) {
  switch (spec.k) {
    case 'missing':
      return MISSING;
    case 'string':
    case 'number':
    case 'boolean':
      return spec.v;
    case 'undefined':
      return undefined;
    case 'null':
      return null;
    case 'NaN':
      return NaN;
    case 'symbol':
      return Symbol('s');
    case 'plain':
      return { a: 1 };
    case 'String':
      return new String(spec.v);
    case 'toString':
      return { toString: () => spec.v };
    case 'throwing':
      return {
        toString() {
          throw new RangeError('from toString');
        },
      };
    case 'RegExp':
      // V8 only parses here, nothing is matched with it. A pattern it refuses is passed as text.
      try {
        return new RegExp(spec.v, spec.f);
      } catch {
        return spec.v;
      }
    case 'RE2':
      return new RE2(spec.v, spec.f);
    case 'options': {
      const options = {};
      if (spec.anchor !== undefined) options.anchor = spec.anchor;
      if (spec.maxMem !== undefined) options.maxMem = spec.maxMem;
      return options;
    }
    case 'function': {
      const replacer = function (...args) {
        if (log.length < 200) {
          const self = this === globalThis ? '' : `this=${show(this)} `;
          log.push(self + show(args, log.input));
        }
        if (spec.returns.k === 'echo') return `<${String(args[0])}>`;
        const value = materialize(spec.returns, RE2, log);
        return value === MISSING ? undefined : value;
      };
      const flag = materialize(spec.useBuffers, RE2, log);
      if (flag !== MISSING) replacer.useBuffers = flag;
      return replacer;
    }
    default:
      return toBinary(spec.k, spec.v);
  }
}

const trimArguments = (args) => {
  while (args.length && args[args.length - 1] === MISSING) args.pop();
  return args.map((x) => (x === MISSING ? undefined : x));
};

const MAX_MATCHES = 300;

function collect(iterator) {
  const all = [];
  for (const match of iterator) {
    all.push(match);
    if (all.length >= MAX_MATCHES) break;
  }
  return all;
}

const S = String.prototype;
const CALLS = {
  exec: (re, args) => re.exec(...args),
  test: (re, args) => re.test(...args),
  match: (re, args) => re.match(...args),
  search: (re, args) => re.search(...args),
  replace: (re, args) => re.replace(...args),
  split: (re, args) => re.split(...args),
  matchAll: (re, args) => collect(re[Symbol.matchAll](...args)),
  // The String methods hand their receiver to the Symbol.* method unchanged, so Buffers get through
  'String.match': (re, [text]) => S.match.call(text, re),
  'String.search': (re, [text]) => S.search.call(text, re),
  'String.replace': (re, [text, ...rest]) => S.replace.call(text, re, ...rest),
  'String.replaceAll': (re, [text, ...rest]) => S.replaceAll.call(text, re, ...rest),
  'String.split': (re, [text, ...rest]) => S.split.call(text, re, ...rest),
  'String.matchAll': (re, [text]) => collect(S.matchAll.call(text, re)),
};

const PROPERTIES = [
  'source',
  'flags',
  'internalSource',
  'global',
  'ignoreCase',
  'multiline',
  'dotAll',
  'unicode',
  'sticky',
  'hasIndices',
  'lastIndex',
];

const isHigh = (c) => c >= 0xd800 && c < 0xdc00;
const isLow = (c) => c >= 0xdc00 && c < 0xe000;

function insidePair(text, index) {
  return (
    typeof text === 'string' &&
    index > 0 &&
    index < text.length &&
    isLow(text.charCodeAt(index)) &&
    isHigh(text.charCodeAt(index - 1))
  );
}

function runRegex(RE2, spec, out) {
  if (hasEncodedPair(spec.pattern)) return;
  let re;
  try {
    const args = trimArguments([
      materialize(spec.pattern, RE2),
      spec.flags ? materialize(spec.flags, RE2) : MISSING,
    ]);
    re = spec.withNew === false ? RE2(...args) : new RE2(...args);
  } catch (error) {
    const threw = brokenPattern(spec.pattern) ? error.name : describeError(error);
    out.push({ op: 'construct', threw });
    return;
  }
  out.push({ op: 'construct', value: PROPERTIES.map((p) => `${p}=${show(re[p])}`).join(' ') });
  out.push({ op: 'toString', value: show(String(re)) });

  // One spec object is one value: calling twice with it passes the identical string or Buffer,
  // which is what the original's last-string cache keys on.
  const values = new Map();
  const textOf = (textSpec) => {
    if (!values.has(textSpec)) values.set(textSpec, materialize(textSpec, RE2));
    return values.get(textSpec);
  };
  // Set once lastIndex pointed between the halves of a surrogate pair
  let midPair = false;
  for (const step of spec.ops) {
    if (step.op === 'lastIndex=') {
      let threw;
      try {
        re.lastIndex = materialize(step.value, RE2);
      } catch (error) {
        threw = describeError(error);
      }
      out.push({ op: step.op, threw, value: '', lastIndex: show(re.lastIndex) });
      continue;
    }
    const text = textOf(step.text);
    const kind = typeof text === 'string' ? 'string' : 'v' in step.text ? step.text.k : 'odd value';
    for (let i = step.times ?? 1; i > 0; --i) {
      const record = { op: step.op, input: kind };
      if (step.times > 20) record.hot = true;
      if (insidePair(text, re.lastIndex)) midPair = true;
      if (midPair) record.midPair = true;
      const log = [];
      log.input = text;
      try {
        const args = [text];
        if (step.replacer) args.push(materialize(step.replacer, RE2, log));
        if (step.limit) args.push(materialize(step.limit, RE2));
        const given = step.op.startsWith('String.') && text === MISSING ? [undefined] : null;
        record.value = show(CALLS[step.op](re, given ?? trimArguments(args)), text);
      } catch (error) {
        record.threw = describeError(error);
      }
      if (log.length) record.calls = log.join('\n');
      record.lastIndex = show(re.lastIndex);
      out.push(record);
    }
  }
}

function makeList(spec, items) {
  switch (spec.list) {
    case 'generator':
      return (function* () {
        yield* items;
      })();
    case 'Set':
      return new Set(items);
    case 'iterable-string':
      return 'ab';
    case 'not-iterable':
      return 42;
    default:
      return items;
  }
}

function runSet(RE2, spec, out) {
  if (spec.patterns.some(hasEncodedPair)) return;
  let set;
  try {
    const items = spec.patterns.map((x) => materialize(x, RE2));
    const args = trimArguments([
      makeList(spec, items),
      materialize(spec.flags, RE2),
      materialize(spec.options, RE2),
    ]);
    set = spec.withNew === false ? RE2.Set(...args) : new RE2.Set(...args);
  } catch (error) {
    const threw = spec.patterns.some(brokenPattern) ? error.name : describeError(error);
    out.push({ op: 'Set', threw });
    return;
  }
  const properties = ['size', 'source', 'sources', 'flags', 'anchor', 'maxMem'];
  out.push({ op: 'Set', value: properties.map((p) => `${p}=${show(set[p])}`).join(' ') });
  out.push({ op: 'Set.toString', value: show(String(set)) });
  for (const textSpec of spec.texts) {
    for (const method of ['test', 'match', 'test']) {
      const record = { op: `Set.${method}`, input: textSpec.k };
      try {
        record.value = show(set[method](...trimArguments([materialize(textSpec, RE2)])));
      } catch (error) {
        record.threw = describeError(error);
      }
      out.push(record);
    }
  }
}

function runLength(RE2, spec, out) {
  for (const method of ['getUtf8Length', 'getUtf16Length']) {
    const record = { op: method, input: spec.value.k };
    try {
      record.value = show(RE2[method](...trimArguments([materialize(spec.value, RE2)])));
    } catch (error) {
      record.threw = describeError(error);
    }
    out.push(record);
  }
}

function runSurface(RE2, spec, out) {
  const check = SURFACE.find(([name]) => name === spec.name)[1];
  const record = { op: `surface: ${spec.name}` };
  try {
    record.value = show(check(RE2));
  } catch (error) {
    record.threw = describeError(error);
  }
  out.push(record);
}

const RUNNERS = { regex: runRegex, set: runSet, length: runLength, surface: runSurface };

/** Returns the list of observations: [{op, value | threw, lastIndex, calls, ...}]. */
export function runCase(RE2, spec) {
  const out = [];
  RUNNERS[spec.type](RE2, spec, out);
  return out;
}

const FIELDS = ['threw', 'value', 'calls', 'lastIndex'];

/** First difference between two runs as {class, expected, actual}, or null. */
export function compare(expected, actual) {
  for (let i = 0; i < Math.max(expected.length, actual.length); ++i) {
    const a = expected[i];
    const b = actual[i];
    if (!a || !b || a.op !== b.op) {
      return { class: 'different number of steps', step: i, expected: a, actual: b };
    }
    const field = FIELDS.find((name) => a[name] !== b[name]);
    if (!field) continue;
    let what = field;
    if (field === 'threw') {
      if (!b.threw) what = 'does not throw';
      else if (!a.threw) what = 'throws';
      else what = 'other error';
    }
    const tags = [];
    if (a.input && a.input !== 'string') tags.push(a.input);
    if (a.hot) tags.push('after many calls');
    if (a.midPair) tags.push('lastIndex inside a surrogate pair');
    const cosmetic = a.op.startsWith('surface: ') && COSMETIC.has(a.op.slice(9));
    return {
      cosmetic,
      class: `${a.op}: ${what}${tags.length ? ` [${tags.join(', ')}]` : ''}`,
      key: `${a.op}: ${what}`, // what a shrunk case has to keep
      midPair: Boolean(a.midPair),
      step: i,
      expected: a,
      actual: b,
    };
  }
  return null;
}
