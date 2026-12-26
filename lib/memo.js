'use strict';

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
  entry.text = null;
  entry.users = 0;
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
 * Returns the entry it has from now on. As long as that has the text, the answer for it is known.
 */
function rememberText(text, last) {
  // Patterns are often used only once, and nothing tells when one is gone.
  if (last === null) return NO_ENTRY;
  if (text.length > MAX_REMEMBERED_TEXT) {
    leave(last);
    return NO_ENTRY;
  }
  // `last` has another text, so there is no need to compare it once more.
  if (recent !== last && recent.text === text) recent.users++;
  else if (last.users === 1) {
    last.text = text;
    return (recent = last);
  } else recent = findOrAdd(text);
  leave(last);
  return recent;
}

module.exports = { rememberText };
