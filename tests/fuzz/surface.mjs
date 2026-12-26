// Fixed checks of everything around matching: names, descriptors, prototypes, wrong receivers,
// static properties. Each check runs against both engines and the results are compared.

const descriptor = (object, name) => {
  const d = Object.getOwnPropertyDescriptor(object, name);
  if (!d) return 'none';
  const bits = ['enumerable', 'configurable', 'writable'].filter((x) => d[x]).join(' ');
  if ('value' in d) {
    const f = d.value;
    return typeof f === 'function'
      ? `function name=${f.name} length=${f.length} ${bits}`
      : `value ${String(f)} ${bits}`;
  }
  return `accessor get=${typeof d.get} set=${typeof d.set} ${bits}`;
};

const attempt = (f) => {
  try {
    return { value: f() };
  } catch (error) {
    return { threw: `${error.name}: ${error.message}` };
  }
};

const strictAssign = (object, name, value) => {
  object[name] = value;
  return object[name];
};

/** Runs f with console.error replaced and returns what was printed. */
const captureErrors = (f) => {
  const original = console.error;
  const lines = [];
  console.error = (...args) => lines.push(args.join(' '));
  try {
    f();
  } finally {
    console.error = original;
  }
  return lines;
};

const withLevel = (R, level, f) => {
  R.unicodeWarningLevel = level;
  try {
    return f();
  } finally {
    R.unicodeWarningLevel = 'nothing';
  }
};

export const INSTANCE = [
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
export const SET_INSTANCE = ['size', 'source', 'sources', 'flags', 'anchor', 'maxMem'];
const METHODS = ['exec', 'test', 'match', 'replace', 'search', 'split', 'toString'];
const SYMBOLS = ['match', 'search', 'replace', 'split', 'matchAll'];

// Native accessors look like own writable data properties although writes are still checked. Plain
// JavaScript cannot build such a property, so differences here are printed but do not fail the run
// unless --strict is given.
export const COSMETIC = new Set([
  'RE2.unicodeWarningLevel',
  'prototype keys',
  'prototype enumerable keys',
  'instance own keys',
  'instance enumerable keys',
  'instance for-in',
  'instance property kinds',
  'instance properties can be overwritten',
  'Set sources is a copy',
]);

export const SURFACE = [
  ['text form', (R) => String(R)],
  ['export', (R) => [typeof R, R.RE2 === R, R.name, R.length]],
  [
    'static keys', // fast-re2 has its own toString, because upstream's tests want to see [native code]
    (R) =>
      Object.getOwnPropertyNames(R)
        .filter((name) => name !== 'toString')
        .sort(),
  ],
  ['static enumerable keys', (R) => Object.keys(R).sort()],
  ['Set constructor', (R) => [typeof R.Set, R.Set.name, R.Set.length]],
  ['prototype keys', (R) => Object.getOwnPropertyNames(R.prototype).sort()],
  ['prototype symbols', (R) => Object.getOwnPropertySymbols(R.prototype).map(String).sort()],
  ['Set prototype keys', (R) => Object.getOwnPropertyNames(R.Set.prototype).sort()],
  ['prototype enumerable keys', (R) => Object.keys(R.prototype).sort()],
  ...METHODS.map((name) => [`RE2.prototype.${name}`, (R) => descriptor(R.prototype, name)]),
  ...SYMBOLS.map((name) => [
    `RE2.prototype[Symbol.${name}]`,
    (R) => descriptor(R.prototype, Symbol[name]),
  ]),
  ...['test', 'match', 'toString'].map((name) => [
    `RE2.Set.prototype.${name}`,
    (R) => descriptor(R.Set.prototype, name),
  ]),
  ...['getUtf8Length', 'getUtf16Length', 'unicodeWarningLevel', 'Set', 'prototype'].map((name) => [
    `RE2.${name}`,
    (R) => {
      const d = Object.getOwnPropertyDescriptor(R, name);
      return [d.enumerable, d.writable, typeof R[name]];
    },
  ]),
  [
    'aliases are the same functions',
    (R) => SYMBOLS.slice(0, 4).map((name) => R.prototype[Symbol[name]] === R.prototype[name]),
  ],
  ['prototype getters', (R) => INSTANCE.map((name) => attempt(() => R.prototype[name]))],
  ['instance own keys', (R) => Object.getOwnPropertyNames(new R('a')).sort()],
  ['instance enumerable keys', (R) => Object.keys(new R('a')).sort()],
  [
    'instance for-in',
    (R) => {
      const names = [];
      for (const name in new R('a')) names.push(name);
      return names.sort();
    },
  ],
  [
    'instance property kinds',
    (R) => {
      const re = new R('a/b', 'g');
      return INSTANCE.map((name) => `${name}: ${descriptor(re, name)}`);
    },
  ],
  [
    'instance properties can be overwritten',
    (R) => {
      const re = new R('a/b', 'g');
      return INSTANCE.filter((name) => name !== 'lastIndex').map((name) =>
        attempt(() => strictAssign(re, name, 7)),
      );
    },
  ],
  [
    'instance.lastIndex',
    (R) => {
      const re = new R('a', 'g');
      return [7, -3, 2.9, '5', null, undefined, NaN, true].map((value) =>
        attempt(() => strictAssign(re, 'lastIndex', value)),
      );
    },
  ],
  [
    'instance accepts new properties',
    (R) => {
      const re = new R('a');
      re.extra = 5;
      return [re.extra, Object.isExtensible(re)];
    },
  ],
  [
    'instance type',
    (R) => {
      const re = new R('a');
      return [
        re instanceof R,
        re instanceof RegExp,
        re.constructor === R,
        Object.getPrototypeOf(re) === R.prototype,
        Object.prototype.toString.call(re),
        typeof re,
      ];
    },
  ],
  ['prototype chain', (R) => Object.getPrototypeOf(R.prototype) === Object.prototype],
  ['called without new', (R) => [R('a') instanceof R, R.Set(['a']) instanceof R.Set]],
  [
    'subclass',
    (R) => {
      class Sub extends R {
        twice(text) {
          return this.test(text) && this.test(text);
        }
      }
      const re = new Sub('a', 'g');
      return [re instanceof Sub, re instanceof R, re.twice('aa'), re.lastIndex, re.flags];
    },
  ],
  [
    'instance as pattern with other flags',
    (R) => {
      const first = new R('a/b', 'gimsyd');
      first.lastIndex = 3;
      const copy = new R(first);
      const other = new R(first, 'i');
      return [copy.flags, copy.lastIndex, copy.source, other.flags, other.internalSource];
    },
  ],
  ['no arguments', (R) => new R()],
  ['no arguments, no new', (R) => R()],
  ['Set without arguments', (R) => new R.Set()],
  ['Set without arguments, no new', (R) => R.Set()],
  ['empty pattern', (R) => [new R('').source, new R('').internalSource, String(new R(''))]],
  ['empty Set', (R) => [String(new R.Set([])), new R.Set([]).match('a'), new R.Set([]).test('')]],
  ...METHODS.flatMap((name) => [
    [`${name}() called on the prototype`, (R) => R.prototype[name]('a', 'b')],
    [`${name}() called on {}`, (R) => R.prototype[name].call({}, 'a', 'b')],
    [`${name}() called on a RegExp`, (R) => R.prototype[name].call(/a/, 'a', 'b')],
    [`${name}() called on undefined`, (R) => R.prototype[name].call(undefined, 'a', 'b')],
    [`${name}() called without arguments`, (R) => new R('undefined', 'g')[name]()],
  ]),
  ['test() called on a Set', (R) => R.prototype.test.call(new R.Set(['a']), 'a')],
  ['Set test() called on a RE2', (R) => R.Set.prototype.test.call(new R('a'), 'a')],
  ['Set test() called on {}', (R) => R.Set.prototype.test.call({}, 'a')],
  ['Set match() called on the prototype', (R) => R.Set.prototype.match('a')],
  [
    'matchAll is lazy and checks the g flag',
    (R) => {
      const iterator = new R('a')[Symbol.matchAll]('a');
      return [typeof iterator.next, attempt(() => iterator.next())];
    },
  ],
  [
    'matchAll keeps lastIndex of the source',
    (R) => {
      const re = new R('a', 'g');
      re.lastIndex = 1;
      const found = [...'aaa'.matchAll(re)].map((m) => m.index);
      return [found, re.lastIndex];
    },
  ],
  ['getUtf8Length()', (R) => [R.getUtf8Length(), R.getUtf8Length('é😀'), R.getUtf8Length(12)]],
  ['getUtf8Length(symbol)', (R) => R.getUtf8Length(Symbol('x'))],
  [
    'getUtf16Length of non-binary values',
    (R) => [
      R.getUtf16Length(),
      R.getUtf16Length('abc'),
      R.getUtf16Length({}),
      R.getUtf16Length(null),
    ],
  ],
  ['unicodeWarningLevel default', (R) => R.unicodeWarningLevel],
  [
    'unicodeWarningLevel values',
    (R) =>
      ['throw', 'warn', 'warnOnce', 'nothing', 'bogus', 5].map((level) =>
        withLevel(R, level, () => R.unicodeWarningLevel),
      ),
  ],
  ['level throw', (R) => withLevel(R, 'throw', () => new R('a', 'g'))],
  ['level throw, u flag', (R) => withLevel(R, 'throw', () => new R('a', 'u').flags)],
  ['level throw, RE2 argument', (R) => withLevel(R, 'throw', () => new R(new R('a', 'u')).flags)],
  ['level throw, Set', (R) => withLevel(R, 'throw', () => new R.Set(['a']))],
  ['level throw before a bad pattern', (R) => withLevel(R, 'throw', () => new R('('))],
  [
    'level warn',
    (R) =>
      captureErrors(() => withLevel(R, 'warn', () => [new R('a'), new R('b'), new R('c', 'u')])),
  ],
  ['level warn, Set', (R) => captureErrors(() => withLevel(R, 'warn', () => new R.Set(['a'])))],
  [
    'level warnOnce',
    (R) => captureErrors(() => withLevel(R, 'warnOnce', () => [new R('a'), new R('b')])),
  ],
  [
    'results are independent copies',
    (R) => {
      const input = Buffer.from('xay');
      const match = new R('a').exec(input);
      match[0][0] = 0x62;
      return [input.toString(), match.input === input];
    },
  ],
  [
    'input changed between calls',
    (R) => {
      const re = new R('b', 'g');
      const input = Buffer.from('aaa');
      const before = re.test(input);
      input[1] = 0x62;
      return [before, re.test(input), re.lastIndex];
    },
  ],
  [
    'replacer throws',
    (R) => {
      const re = new R('a', 'g');
      const result = attempt(() =>
        'aba'.replace(re, () => {
          throw new RangeError('stop');
        }),
      );
      return [result, re.lastIndex, 'aba'.replace(re, 'x')];
    },
  ],
  [
    'another object used inside a replacer',
    (R) => {
      const inner = new R('b', 'g');
      return 'abab'.replace(new R('a', 'g'), (x) => x + String(inner.test('ab')));
    },
  ],
  [
    'Set iterator errors',
    (R) => [
      attempt(() => new R.Set({})),
      attempt(() => new R.Set(null)),
      attempt(() => new R.Set('ab').sources),
      attempt(
        () =>
          new R.Set({
            [Symbol.iterator]() {
              throw new RangeError('iterator');
            },
          }),
      ),
    ],
  ],
  [
    'Set sources is a copy',
    (R) => {
      const set = new R.Set(['a', 'b/c']);
      set.sources.push('x');
      return [set.sources, set.sources === set.sources, set.size];
    },
  ],
  ...SET_INSTANCE.map((name) => [
    `Set instance.${name}`,
    (R) => {
      const set = new R.Set(['a']);
      return [set[name], name in set];
    },
  ]),
  [
    'Set prototype getters',
    (R) => ['size', 'source', 'flags'].map((n) => attempt(() => R.Set.prototype[n])),
  ],
  [
    'large repetition is refused',
    (R) =>
      ['a{1001}', 'a{1000}', '(a{1000}){2}', '((a{100}){100}){100}'].map((p) =>
        attempt(() => new R(p).source),
      ),
  ],
  [
    'pattern too large',
    (R) =>
      ['\\pL{1000}', '(\\pL{500}){2}', '((a{30}){30}){30}', '[^a]{1000}'].map((p) =>
        attempt(() => new R(p).source),
      ),
  ],
  [
    'deep nesting',
    (R) =>
      // fast-re2 refuses more than 250 levels, which is documented
      [100, 249, 250].map((n) =>
        attempt(() => new R('('.repeat(n) + 'a' + ')'.repeat(n)).test('a')),
      ),
  ],
];
