'use strict';
/*
 * The engine behind RE2 and RE2.Set. It knows patterns, texts and offsets; flags, lastIndex, groups objects
 * and argument checks belong to re2.js. This comment is all a caller needs to know.
 *
 * PATTERNS
 *   translate(pattern, multiline)   RE2 syntax for a JavaScript pattern string; what RE2 exposes as
 *                                   `internalSource`. Starts with (?m) when multiline; compile() has no
 *                                   other way to know. An empty pattern
 *                                   becomes (?:).
 *   escapeSource(pattern)           what RE2 exposes as `source`.
 *   printable(translated)           the same without lone surrogates, for `internalSource`
 *   decodePattern(carrier)          the pattern string in a pattern given as bytes (see TEXTS). The first byte that
 *                                   is not UTF-8 is marked, and compile() will fail there.
 *   compile(translated, {ignoreCase, dotAll}) -> Pattern
 *
 *   translate() never fails. compile() throws a SyntaxError with the message RE2 gives.
 *   Groups may be nested 250 deep; beyond that compile() throws 'pattern nests too deeply'. RE2 has no such
 *   limit.
 *
 *   Pattern.source       what was compiled
 *   Pattern.groupCount   number of capturing groups, without group 0
 *   Pattern.groupNames   [[name, group number], ...] in ascending order of the numbers
 *   Pattern.needsBytes   see below
 *   Pattern.text         Matcher for strings, unless needsBytes is set
 *   Pattern.binary       Matcher for carriers
 *   Pattern.bytes        the same for ByteTexts
 *   The matchers are built when first used, so a pattern that is never run costs little.
 *
 * TEXTS
 *   A string is searched as it is, and all offsets are UTF-16 indices. A lone surrogate counts as U+FFFD.
 *   (node-re2 drops characters from the end of such strings instead; that is deliberately not copied.)
 *
 *   Bytes are searched as a "carrier": a string with one unit (0-255) per byte. All offsets are byte offsets.
 *   Bytes that are not valid UTF-8 match nothing but \C, as in RE2.
 *   binaryCarrier(value)        carrier of a Buffer, TypedArray, DataView, ArrayBuffer or SharedArrayBuffer;
 *                               null for any other value. This copies the bytes, so an operation that searches
 *                               one buffer many times should make the carrier once.
 *   new ByteText(buffer)        does as a carrier that is not copied. Only Pattern.bytes can search it. Meant for
 *                               operations that may stop before the end, and for more than MAX_CARRIER bytes, which
 *                               do not fit in a string.
 *   bufferOver(value)           a Buffer over the memory of such a value, or null
 *   textCarrier(string)         carrier of the string's UTF-8 form; the same string when it is all ASCII
 *   utf16Length(carrier, a, b)  how many UTF-16 units the bytes [a, b) stand for
 *   byteIndex(carrier, i, at)   byte offset i UTF-16 units behind byte offset at
 *   To get the text of a slice: Buffer.from(carrier.slice(a, b), 'latin1'), and .toString() for a string.
 *
 * MATCHER   s is a string or a carrier; p is where the search starts, 0 <= p <= s.length. The caller checks it.
 *   test(s, p)     is there a match that starts at or after p?
 *   find(s, p)     start of the leftmost match, or -1. Its end is left in matcher.end until the next call.
 *   exec(s, p)     [start, end, start1, end1, start2, end2, ...], -1 for groups that did not take part;
 *                  null without a match. The array is the caller's to keep.
 *   testAt, findAt, execAt    the same for a match that starts exactly at p (the sticky flag)
 *   Ask for the least that will do: test is cheaper than find, and find than exec.
 *
 *   As with RE2::Match(text, startpos), what precedes p still counts: \b and (?m)^ look at the character before
 *   p, and ^ without multiline only matches at 0, whatever p is.
 *
 *   align(s, p)    For strings, p must not be inside a surrogate pair. align() moves such a p behind the pair.
 *                  node-re2 does that too, but measures from the original lastIndex: it reports index =
 *                  lastIndex + (start - align(s, lastIndex)), and its new lastIndex is off in the same way.
 *
 *   needsBytes     A pattern with \C, or with \B where it can match the empty string, may match inside a
 *   character, and a few patterns have too many different characters for tables by character. They are
 *   matched on bytes: c = textCarrier(s), then pattern.binary on c. Offsets go back through utf16Length.
 *
 * SETS
 *   compileSet(translated[], {ignoreCase, dotAll}, anchor, maxMem) -> PatternSet
 *     anchor   'unanchored' (default), 'start' or 'both'
 *     maxMem   RE2's memory budget in bytes, 8 MiB by default. It bounds the state cache, and sets that RE2
 *              would refuse are refused; that check is an estimate, within a few percent for sets of words.
 *   PatternSet.text and PatternSet.binary, for strings and carriers, have
 *     match(s)   the numbers of all patterns that match somewhere in s, ascending, in a new array
 *     test(s)    does any pattern match?
 *   Throws a SyntaxError for a bad pattern and an Error('RE2.Set could not be compiled.') for a set too large.
 *
 * TIME AND MEMORY
 *   Every question takes time linear in the length of the text. State caches are bounded per pattern and start
 *   over when full. Nothing is remembered about texts.
 *
 * GENERATED CODE
 *   Patterns in heavy use are turned into JavaScript functions with `new Function`. Everything that comes from
 *   the pattern enters that code as a number or through JSON.stringify. It is used nowhere else, and all of
 *   it can be turned off; matching then goes through tables, with the same results:
 *     FAST_RE2_CODEGEN=0 in the environment when the module is loaded (also: off, false, no),
 *     setCodegen(false), for functions not written yet; returns the previous setting,
 *     by itself where `new Function` is forbidden (node --disallow-code-generation-from-strings).
 */
const { translate, escapeSource, printable } = require('./translate.js');
const { Pattern } = require('./pattern.js');
const { ByteText } = require('./buffer-matcher.js');
const {
  MAX_CARRIER,
  binaryCarrier,
  bufferOver,
  textCarrier,
  utf16Length,
  byteIndex,
  align,
  decodePattern,
} = require('./bytes.js');
const { PatternSet } = require('./set.js');
const { setCodegen } = require('./codegen.js');

const compile = (source, options = {}) => new Pattern(source, options);

function compileSet(sources, options = {}, anchor = 'unanchored', maxMem = 8 << 20) {
  return new PatternSet(sources, options, anchor, maxMem);
}

module.exports = {
  compile,
  compileSet,
  translate,
  escapeSource,
  printable,
  align,
  ByteText,
  MAX_CARRIER,
  binaryCarrier,
  bufferOver,
  textCarrier,
  utf16Length,
  byteIndex,
  decodePattern,
  setCodegen,
};
