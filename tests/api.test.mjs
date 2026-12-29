// The shortcuts of re2.js: answers must not change when a pattern is called again.
import assert from 'node:assert/strict';
import test from 'node:test';

import RE2 from '../re2.js';

test('a group under a quantifier keeps what it matched on every call', () => {
  // JavaScript drops an empty or earlier iteration of such a group, RE2 does not
  const cases = [
    ['()?', '', ['', '']],
    ['(a?)?', '', ['', '']],
    ['(?:(a|))?', '', ['', '']],
    ['(a|)?x', 'x', ['x', '']],
    ['x(a?)?', 'x', ['x', '']],
    ['(?:(a)|b)+c', 'abc', ['abc', 'a']],
  ];
  for (const [pattern, text, expected] of cases) {
    const re = new RE2(pattern);
    for (let i = 0; i < 20; ++i) assert.deepEqual([...re.exec(text)], expected, `${pattern}, call ${i}`);
  }
});

test('literal shortcuts give the same answers as the engine', () => {
  const texts = ['', '/x/12', '/X/12a', '/x/', 'a/x/1', '[id=12]', '[id=]', '[id=1x] [id=7]', 'ſK', 'sk'];
  const patterns = [
    ['^/x/\\d+', ''],
    ['^/x/\\d+', 'i'],
    ['\\[id=\\d*\\]', ''],
    ['\\[id=\\d+\\]', ''],
    ['\\[ident=\\d*\\]', ''],
    ['sk', 'i'],
    ['a.b', 'i'],
  ];
  for (const [pattern, flags] of patterns) {
    const re = new RE2(pattern, flags);
    // the RegExp of the same pattern, with the flag u for RE2's case folding
    const js = new RegExp(pattern.replace('\\d', '[0-9]'), `${flags}u`);
    for (let i = 0; i < 20; ++i) {
      for (const text of texts) {
        assert.equal(re.test(text), js.test(text), `test ${pattern} ${text}`);
        assert.deepEqual(re.exec(text)?.[0], js.exec(text)?.[0], `exec ${pattern} ${text}`);
      }
    }
  }
});

test('a negated class up to a character is not confused with an anchor or an alternation', () => {
  const cases = [
    ['a[^$]*$', 'a$', false],
    ['ab[^$]*$', 'xab$q', false],
    ['a[^^]*^', 'a^', false],
    ['a[^|]*|', 'zzz', true],
    ['heading "[^"]*"', 'heading "a', false],
    ['heading "[^"]*"', '- heading "a" x', true],
    ['button "[^"]*save[^"]*"', 'button "a" save"', false],
    ['button "[^"]*save[^"]*"', 'button "x" button "do save it"', true],
    ['x:[^-]*a-b[^-]*-', 'x:a-b-', true],
  ];
  for (const [pattern, text, expected] of cases) {
    const re = new RE2(pattern);
    for (let i = 0; i < 3; ++i) assert.equal(re.test(text), expected, `${pattern} on ${text}`);
  }
});

test('disjoint classes match on either side of an odd index, but not past the end', () => {
  const re = new RE2('[a-z]+\\d+', 'i');
  for (const prefix of ['.'.repeat(300), '.'.repeat(301)]) {
    for (const tail of ['K3', 'ſ0', 'K9', 'a', '2', '33', 'xx', '7a']) {
      assert.equal(re.test(prefix + tail), /[a-z]+\d+/iu.test(tail), tail);
    }
  }
});

test('a missing final literal can reject a cold call without changing later matches', () => {
  const input = 'a '.repeat(51);
  const re = new RE2('(\\w+\\s?){50,900}!');
  assert.equal(re.exec(input.repeat(2)), null);
  assert.equal(re.exec(input + '!')[0], input + '!');
  assert.equal(new RE2('(?:ab|cd){35}x', 'i').exec('ab'.repeat(70) + 'X')[0], 'ab'.repeat(35) + 'X');
  assert.equal(new RE2('(?:ab|cd){35}x|y').exec('ab'.repeat(70) + 'y')[0], 'y');
});
