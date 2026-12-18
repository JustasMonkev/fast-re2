// lib/parse.js reads Unicode sets and case folding from V8 and corrects them with lib/tables.js, which
// make-tables.js wrote on Unicode 17. These are cases where V8 (Unicode 17) and re2 (Unicode 15 for its
// groups and folding) differ.
import assert from 'node:assert/strict';
import test from 'node:test';

import RE2 from '../re2.js';

test('V8 has the Unicode version that lib/tables.js was made for', () => {
  assert.equal(process.versions.unicode, '17.0');
});

test("RE2's groups are Unicode 15", () => {
  const garay = '\u{10D50}'; // Unicode 16
  assert.equal(new RE2('\\p{L}').test(garay), false);
  assert.equal(new RE2('\\p{Ll}').test('\u0295'), true); // Lo since Unicode 16
  assert.equal(new RE2('\\p{Lo}').test('\u0295'), false);
  assert.equal(new RE2('\\p{Mn}').test('\u{1171E}'), true); // Mc since Unicode 16
  assert.equal(new RE2('\\p{C}').test('\u0378'), false); // unassigned
  assert.equal(new RE2('\\p{Common}').test('\u{1CC00}'), false); // Unicode 16
  assert.throws(() => new RE2('\\p{Garay}'), SyntaxError);
  assert.throws(() => new RE2('\\p{Latn}'), SyntaxError);
  assert.equal(new RE2('\\p{Thai}').test('\u0e01'), true);
});

test("node-re2's properties are Unicode 17", () => {
  assert.equal(new RE2(/\p{scx=Garay}/u).test('\u{10D50}'), true);
  assert.equal(new RE2(/\p{Alphabetic}/u).test('\u{10D50}'), true);
  assert.equal(new RE2(/\p{Any}/u).test('\u{10FFFF}'), true);
  assert.throws(() => new RE2(/\p{scx=Qaai}/u), SyntaxError);
  assert.throws(() => new RE2(/\p{WSpace}/u), SyntaxError);
});

test("RE2's case folding is Unicode 15", () => {
  assert.equal(new RE2('\u0390', 'i').test('\u1FD3'), true);
  assert.equal(new RE2('[\u0390]', 'i').test('\u1FD3'), true);
  assert.equal(new RE2('\u0131', 'i').test('I'), false);
  assert.equal(new RE2('k', 'i').test('\u212A'), true);
  assert.equal(new RE2('\u019B', 'i').test('\uA7DC'), false); // a pair since Unicode 16
  assert.equal(new RE2('[\u0100-\u017F]', 'i').test('\u017F'), true);
});
