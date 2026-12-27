'use strict';

const { Buffer } = require('node:buffer');

// test() remembers its last answer for a long text, as the same text is often tested again. The
// texts themselves are kept here, a few for the whole process: if each pattern kept its own, many
// patterns would keep many texts, and a short slice keeps all of the text it was cut from.
const MAX_REMEMBERED_TEXTS = 8,
  // Longer texts are not remembered.
  MAX_REMEMBERED_TEXT = 1 << 18;

// An entry is { text, users }: `users` patterns have their last answer for `text`. If the entry has
// to make room, its text becomes null, and so none of them finds its text in there again.
const NO_ENTRY = { text: null, users: 0 },
  entries = new Array(MAX_REMEMBERED_TEXTS).fill(NO_ENTRY);
let recent = NO_ENTRY,
  nextPlace = 0;

/** Takes one user from an entry; without users it has no text. */
const leave = (entry) => {
  if (entry.users > 1) entry.users--;
  else drop(entry);
};
const drop = (entry) => {
  if (entry.copied && copies.delete(entry)) copied -= entry.text.length;
  entry.text = null;
  entry.users = 0;
};

// More patterns than slots, each testing its own text in turn, can evict one another forever.
// Keep detached copies for those that prove they repeat, up to 4 MiB of UTF-16 plus one sample.
const MAX_COPIES = 128,
  COPY_BUDGET = 1 << 21,
  SAMPLE_AFTER = 16,
  RETRY_AFTER = 2048,
  copies = new Set();
let copied = 0,
  countdown = SAMPLE_AFTER,
  pending = null,
  candidate = null;

// A fresh slice with the same contents needs a full comparison against the copy. Avoid that
// for early hits and for literals that V8 can rule out by length or one-byte representation.
// This probe only decides whether to copy, never what answer to return.
const cheapSearch = (text, probe) => {
  if (probe === null) return false;
  const prefix = text.slice(0, Math.max(256, text.length >> 1));
  if (typeof probe === 'function') return probe(prefix);
  if (probe.length > text.length) return true;
  for (let i = 0; i < probe.length; i++) if (probe.charCodeAt(i) > 255) return true;
  return prefix.includes(probe);
};

// Sample only after eviction. One sample at a time; if it is never seen again, wait another
// RETRY_AFTER evictions before copying. Keep the sample here, not on the pattern's entry.
const sample = (text, probe) => {
  if (cheapSearch(text, probe)) {
    countdown = SAMPLE_AFTER;
    // Skip a slot too, so we don't always sample the same cheap search in a rotation.
    return NO_ENTRY;
  }
  // A byte round trip detaches even a slice of a much larger string and preserves lone surrogates.
  const copy = Buffer.from(text, 'utf16le').toString('utf16le');
  // An exact key lookup lets the runtime share equal strings for subsequent === comparisons.
  candidate = { __proto__: null, [copy]: copy };
  countdown = RETRY_AFTER;
  return (pending = { text: null, users: 0 });
};

const promote = (copy) => {
  while (copies.size === MAX_COPIES || copied + copy.length > COPY_BUDGET)
    drop(copies.values().next().value);
  const entry = { text: copy, users: 1, copied: true };
  copied += copy.length;
  copies.add(entry);
  return entry;
};

const findOrAdd = (text) => {
  let place = -1;
  for (let i = 0; i < MAX_REMEMBERED_TEXTS; i++) {
    const entry = entries[i];
    if (entry.text === text) {
      entry.users++;
      return entry;
    }
    if (entry.users === 0) place = i;
  }
  if (place < 0) {
    place = nextPlace;
    nextPlace = (nextPlace + 1) % MAX_REMEMBERED_TEXTS;
    drop(entries[place]);
  }
  return (entries[place] = { text, users: 1 });
};

/**
 * Remembers a text for a pattern whose last entry, with another text, is `last` (null at first).
 * `probe` is an optional literal or successful scanner, for estimating the cost of a repeat.
 * With `canCopy` false, only the original eight slots are used.
 * Returns the entry it has from now on. As long as that has the text, the answer for it is known.
 */
function rememberText(text, last, probe = null, canCopy = true) {
  // Patterns are often used only once, and nothing tells when one is gone.
  if (last === null) return NO_ENTRY;
  if (text.length > MAX_REMEMBERED_TEXT) {
    leave(last);
    return NO_ENTRY;
  }
  // `last` has another text, so there is no need to compare it once more.
  if (recent !== last && recent.text === text) recent.users++;
  else if (last.users === 1 && !last.copied) {
    last.text = text;
    return (recent = last);
  } else {
    if (last === pending) {
      const copy = candidate[text];
      candidate = pending = null;
      countdown = copy === undefined ? RETRY_AFTER : SAMPLE_AFTER;
      if (copy !== undefined) return promote(copy);
    } else if (canCopy && last !== NO_ENTRY && last.users === 0) {
      if (last.copied) {
        // A copy we displaced is still in use. Copying at the usual rate would keep replacing
        // hot texts with one another, so cancel any sample and probe much less often.
        candidate = pending = null;
        countdown = RETRY_AFTER;
      } else if (--countdown === 0) return sample(text, probe);
    }
    recent = findOrAdd(text);
  }
  leave(last);
  return recent;
}

module.exports = { rememberText };
