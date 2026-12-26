// Copyright (c) 2026, the fast-re2 authors. All rights reserved.
// SPDX-License-Identifier: BSD-3-Clause
/// <reference lib="es2025.regexp" />
import RE2 from 'fast-re2';

function expectType<T>(_value: T) {}

const re = RE2('(?<a>a)?b', 'dg');
class Derived extends RE2 {}
expectType<RE2>(new Derived('a'));
declare const dynamic: string;
declare const partial: `prefix${string}`;
// @ts-expect-error Dynamic strings may contain a capturing group.
expectType<string[]>(RE2(dynamic).split('b'));
// @ts-expect-error An open-ended template can contain one too.
expectType<Buffer[]>(new RE2(partial).split(Buffer.from('b')));
expectType<RE2>(new RE2(re, 'i'));
expectType<RE2>(RE2(/a/, 'g'));
// @ts-expect-error RE2 isn't a native RegExp.
expectType<RegExp>(re);
// @ts-expect-error No legacy mutating compile method.
re.compile('x');
// @ts-expect-error No ES2025 RegExp.escape static.
RE2.escape('x');

expectType<RegExpMatchArray | null>('b'.match(re));
expectType<RegExpExecArray[]>([...'b'.matchAll(re)]);
expectType<number>('b'.search(re));
expectType<string>('b'.replace(re, 'x'));
expectType<string>('b'.replace(re, (match) => match.toUpperCase()));
expectType<string>('b'.replaceAll(re, (match) => match.toUpperCase()));
expectType<(string | undefined)[]>('b'.split(re));
// @ts-expect-error String.split delegates to RE2's splitter.
expectType<string[]>('b'.split(re));
// @ts-expect-error An unmatched group inserts undefined.
re.split('b').map((part) => part.toString());
// @ts-expect-error The same applies to binary splits.
re.split(Buffer.from('b')).map((part) => part.toString());

const input = new DataView(new ArrayBuffer(1));
const exec = re.exec(input)!;
expectType<DataView>(exec.input);
expectType<number>(exec.index);
const match = re.match(input)!;
expectType<DataView | undefined>(match.input);
// @ts-expect-error Global matches have no index.
expectType<number>(match.index);
for (const result of [exec, match]) {
  expectType<Buffer>(result[0]);
  expectType<number>(result.length);
  for (const piece of result) expectType<Buffer | undefined>(piece);
  expectType<[number, number] | undefined>(result.indices?.[0]);
  // @ts-expect-error A capture may not participate.
  expectType<Buffer[]>(result);
  // @ts-expect-error Named captures can also be absent.
  expectType<Record<string, Buffer>>(result.groups!);
}

const bytes = Object.assign((piece: Buffer) => piece.subarray(0), { useBuffers: true as const });
expectType<string>(re.replace('b', bytes));
expectType<Buffer>(re.replace(input, bytes));
expectType<Buffer>(re.replace(input.buffer, (piece) => piece.toUpperCase()));
expectType<Buffer>(re.replace(new ArrayBuffer(1), bytes));
expectType<Buffer>(re.replace(new SharedArrayBuffer(1), 'x'));
expectType<Buffer>(re.replace(new Uint8Array(1), 'x'));
const wrong = Object.assign((piece: string) => piece.toUpperCase(), { useBuffers: true as const });
// @ts-expect-error Buffer mode is independent of the subject's type.
re.replace('b', wrong);
// @ts-expect-error Binary subjects also pass Buffers only in Buffer mode.
re.replace(input, wrong);
// @ts-expect-error Ordinary callbacks receive strings, even for binary input.
re.replace(input, (piece: Buffer) => piece);
