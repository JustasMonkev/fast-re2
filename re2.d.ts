/// <reference types="node" />

// A module of its own, and not `declare module 'fast-re2'`, so that it also works under another name: as "re2" through
// an alias or an override in package.json, and as fast-re2/re2.js.

type RE2BinaryInput =
  Buffer | ArrayBufferView | ArrayBuffer | SharedArrayBuffer;
type RE2Pattern = RE2BinaryInput | RegExp | RE2 | string;

interface RE2BufferIndices extends Array<[number, number] | undefined> {
  0: [number, number];
  groups?: Record<string, [number, number] | undefined>;
}

interface RE2BufferMatchArray<T extends RE2BinaryInput = Buffer>
  extends Array<Buffer | undefined> {
  index?: number;
  input?: T;
  0: Buffer;
  groups?: Record<string, Buffer | undefined>;
  indices?: RE2BufferIndices;
}

interface RE2BufferExecArray<T extends RE2BinaryInput = Buffer>
  extends RE2BufferMatchArray<T> {
  index: number;
  input: T;
}

type RE2Replacer<T> = (substring: T, ...args: any[]) => string | RE2BinaryInput;
type RE2StringReplacer = RE2Replacer<string> & { useBuffers?: false };
type RE2BufferReplacer = RE2Replacer<Buffer> & { useBuffers: true };

interface RE2 {
  readonly source: string;
  readonly internalSource: string;
  readonly flags: string;
  readonly global: boolean;
  readonly ignoreCase: boolean;
  readonly multiline: boolean;
  readonly dotAll: boolean;
  readonly unicode: boolean;
  readonly sticky: boolean;
  readonly hasIndices: boolean;
  lastIndex: number;
  toString(): string;

  exec(str: string): RegExpExecArray | null;
  exec<T extends RE2BinaryInput>(str: T): RE2BufferExecArray<T> | null;

  match(str: string): RegExpMatchArray | null;
  match<T extends RE2BinaryInput>(str: T): RE2BufferMatchArray<T> | null;

  test(str: string | RE2BinaryInput): boolean;

  replace(str: string, replaceValue: string | RE2BinaryInput): string;
  replace(str: RE2BinaryInput, replaceValue: string | RE2BinaryInput): Buffer;
  replace(str: string, replacer: RE2StringReplacer): string;
  replace(str: RE2BinaryInput, replacer: RE2StringReplacer): Buffer;
  replace(str: string, replacer: RE2BufferReplacer): string;
  replace(str: RE2BinaryInput, replacer: RE2BufferReplacer): Buffer;

  search(str: string | RE2BinaryInput): number;

  split(str: string, limit?: number): (string | undefined)[];
  split(str: RE2BinaryInput, limit?: number): (Buffer | undefined)[];

  [Symbol.match]: RE2['match'];
  [Symbol.matchAll](str: string): RegExpStringIterator<RegExpExecArray>;
  [Symbol.replace]: RE2['replace'];
  [Symbol.search]: RE2['search'];
  [Symbol.split]: this['split'];
}

// The standard library requires a native RegExp for matchAll/replaceAll
// and assumes a splitter never returns unmatched captures.
declare global {
  interface String {
    matchAll(regexp: RE2): RegExpStringIterator<RegExpExecArray>;
    replaceAll(searchValue: RE2, replaceValue: string | RE2BinaryInput): string;
    replaceAll(searchValue: RE2, replacer: RE2StringReplacer): string;
    replaceAll(searchValue: RE2, replacer: RE2BufferReplacer): string;
    split(separator: RE2, limit?: number): (string | undefined)[];
  }
}

interface RE2SetOptions {
  anchor?: 'unanchored' | 'start' | 'both';
  maxMem?: number;
}

interface RE2Set {
  readonly size: number;
  readonly source: string;
  readonly sources: string[];
  readonly flags: string;
  readonly anchor: 'unanchored' | 'start' | 'both';
  readonly maxMem: number;

  match(str: string | RE2BinaryInput): number[];
  test(str: string | RE2BinaryInput): boolean;
  toString(): string;
}

interface RE2SetConstructor {
  new (
    patterns: Iterable<RE2Pattern>,
    flagsOrOptions?: string | RE2BinaryInput | RE2SetOptions,
    options?: RE2SetOptions
  ): RE2Set;
  (
    patterns: Iterable<RE2Pattern>,
    flagsOrOptions?: string | RE2BinaryInput | RE2SetOptions,
    options?: RE2SetOptions
  ): RE2Set;
  readonly prototype: RE2Set;
}

interface RE2WithoutCaptures extends RE2 {
  split(str: string, limit?: number): string[];
  split(str: RE2BinaryInput, limit?: number): Buffer[];
}

// Only a known string literal with no opening parenthesis rules out
// captures. An open-ended template string, like string, has no required keys.
type RE2For<Pattern> = Pattern extends string
  ? Pattern extends `${string}(${string}`
    ? RE2
    : {} extends Record<Pattern, unknown>
      ? RE2
      : RE2WithoutCaptures
  : RE2;

interface RE2Constructor {
  new <Pattern extends RE2Pattern = RE2Pattern>(
    pattern: Pattern,
    flags?: string | RE2BinaryInput
  ): RE2For<Pattern>;
  <Pattern extends RE2Pattern>(pattern: Pattern, flags?: string | RE2BinaryInput): RE2For<Pattern>;
  readonly prototype: RE2;

  unicodeWarningLevel: 'nothing' | 'warnOnce' | 'warn' | 'throw';
  getUtf8Length(value: string): number;
  getUtf16Length(value: RE2BinaryInput): number;

  Set: RE2SetConstructor;
  RE2: RE2Constructor;
}

declare const RE2: RE2Constructor;
export = RE2;
