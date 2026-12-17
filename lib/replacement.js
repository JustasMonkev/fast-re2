'use strict';
// The second argument of replace(): replacement templates and replacer functions.
const { isUtf8 } = require('node:buffer');
const { binaryCarrier, textCarrier } = require('./bytes.js');
const { bytesOf, utf8Width } = require('./subject.js');

// Parts of a template besides literal text and group numbers.
const BEFORE = -1; // $`
const AFTER = -2; // $'

const DOLLAR = 36;
const digit = (c) => (c >= 48 && c <= 57 ? c - 48 : -1);

/**
 * The largest group number in a template, as getMaxSubmatch in node-re2 sees it: it passes over $<...> also when the
 * pattern has no names, although replacing then takes "$<" for text.
 */
function largestGroup(template, inBytes) {
  let largest = 0;
  for (let i = 0; i < template.length;) {
    const c = template.charCodeAt(i);
    if (c !== DOLLAR) {
      i += inBytes ? utf8Width(c) : 1;
      continue;
    }
    const next = template[i + 1];
    const tens = digit(template.charCodeAt(i + 1));
    const ones = digit(template.charCodeAt(i + 2));
    if (tens >= 0) largest = Math.max(largest, ones < 0 ? tens : tens * 10 + ones);
    const end = next === '<' ? template.indexOf('>', i) : -1;
    if (end >= 0) i = end + 1;
    else if (tens >= 0 && ones >= 0) i += 3;
    else i += tens >= 0 || (next !== undefined && "$&`'<".includes(next)) ? 2 : 1;
  }
  return largest;
}

/** Splits a template that has a "$" into literal strings, group numbers, BEFORE and AFTER. */
function templateParts(template, inBytes, pattern) {
  const names = new Map(pattern.groupNames);
  // Numbers above this stay as they are.
  const groups =
    names.size > 0
      ? pattern.groupCount
      : Math.min(pattern.groupCount, largestGroup(template, inBytes));
  const parts = [];
  let literal = '';
  const add = (part) => {
    if (literal !== '') parts.push(literal);
    literal = '';
    parts.push(part);
  };
  const n = template.length;
  for (let i = 0; i < n;) {
    const c = template.charCodeAt(i);
    if (c !== DOLLAR) {
      // In bytes that are not valid UTF-8, the first byte of a character may swallow a "$", as in node-re2.
      const width = inBytes ? utf8Width(c) : 1;
      literal += template.slice(i, i + width);
      i += width;
      continue;
    }
    const next = template[i + 1];
    const tens = digit(template.charCodeAt(i + 1));
    const ones = digit(template.charCodeAt(i + 2));
    i += 2;
    if (next === '$') literal += '$';
    else if (next === '&') add(0);
    else if (next === '`') add(BEFORE);
    else if (next === "'") add(AFTER);
    else if (next === '<') {
      const end = names.size > 0 ? template.indexOf('>', i) : -1;
      if (end < 0) literal += '$<';
      else {
        const name = template.slice(i, end);
        const group = names.get(inBytes ? bytesOf(name).toString() : name);
        if (group !== undefined) add(group);
        i = end + 1;
      }
    } else if (tens >= 0 && ones >= 0) {
      const both = tens * 10 + ones;
      i++;
      if (both > 0 && both <= groups) add(both);
      else if (tens > 0 && tens <= groups) {
        add(tens);
        literal += ones;
      } else literal += `$${tens}${ones}`;
    } else if (tens > 0 && tens <= groups) add(tens);
    else if (tens >= 0) literal += '$' + tens;
    else {
      literal += '$';
      i--;
    }
  }
  if (literal !== '') parts.push(literal);
  return parts;
}

/**
 * Prepares a template for use on a subject. Returns {constant, expand(s, m)}: constant is the replacement when
 * it is always the same, otherwise it is null and expand() makes one from the text and the offsets of a match.
 */
function parseTemplate(template, inBytes, pattern) {
  if (!template.includes('$')) return { constant: template, expand: null };
  const parts = templateParts(template, inBytes, pattern);
  if (parts.every((part) => typeof part === 'string'))
    return { constant: parts.join(''), expand: null };
  const expand = (s, m) => {
    let out = '';
    for (let i = 0; i < parts.length; i++) {
      const part = parts[i];
      if (typeof part === 'string') out += part;
      else if (part === BEFORE) out += s.slice(0, m[0]);
      else if (part === AFTER) out += s.slice(m[1]);
      else if (m[2 * part] >= 0) out += s.slice(m[2 * part], m[2 * part + 1]);
    }
    return out;
  };
  return { constant: null, expand };
}

/** A replacement given as bytes: {carrier, text}, where text is null if they are not valid UTF-8. Else null. */
function fromBinary(value) {
  const carrier = binaryCarrier(value);
  if (carrier === null) return null;
  const bytes = bytesOf(carrier);
  return { carrier, text: isUtf8(bytes) ? bytes.toString() : null };
}

/** What a replacer function returned, as text, as a carrier, or as {carrier} when it cannot be written as text. */
function fromResult(value, inBytes) {
  if (typeof value !== 'string') {
    const binary = fromBinary(value);
    if (binary !== null) return inBytes ? binary.carrier : (binary.text ?? binary);
    value = `${value}`;
  }
  // node-re2 cuts strings at the first NUL.
  const nul = value.indexOf('\0');
  if (nul >= 0) value = value.slice(0, nul);
  const text = value.isWellFormed() ? value : value.toWellFormed();
  return inBytes ? textCarrier(text) : text;
}

/** Whether a replacer function asks for Buffers and byte offsets, by its property useBuffers. */
function wantsBuffers(replacer) {
  const flag = replacer.useBuffers;
  if (flag === undefined || flag === null || flag === false) return false;
  return flag !== 0 && flag !== '';
}

/** Names of groups in the order in which replacer functions get them: by their UTF-8 bytes. */
const sortedNames = (names) =>
  names.length < 2
    ? names
    : names.toSorted(([a], [b]) => Buffer.compare(Buffer.from(a), Buffer.from(b)));

module.exports = { parseTemplate, fromBinary, fromResult, wantsBuffers, sortedNames };
