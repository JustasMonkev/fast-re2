'use strict';
// Answers test() for short texts right after a pattern was compiled. All it prepares is a table of bit masks, so the
// first text costs little more than reading it.
//
// This is the position automaton (Glushkov) of a pattern: one state for each character or class in it, and one bit
// for each state. After a character the active states are
//     (those that may follow the active ones, or begin a match) & (those that accept the character).
// Most states are followed by the next one or by themselves. One shift moves all of these at once; the others
// ("jumps") are looked up one by one. test() does not care which match wins, so a set of states is all it needs.
//
// A pattern that does not fit is made simpler, so that it matches more but never less: assertions are left out, and
// what there are no states for is cut off. `exact` is false then, and a positive answer has to be checked.
const {
  NOMATCH,
  EMPTY,
  LIT,
  CLASS,
  CAT,
  ALT,
  STAR,
  PLUS,
  QUEST,
  REPEAT,
  CAP,
  BOT,
  EOT,
  BYTE,
  isAssert,
  nullable,
} = require('./ast.js');
const { hasCp } = require('./ranges.js');
const { FREQ } = require('./scan.js');

const MAX_STATES = 32;
const MAX_WINDOW = 12;
const MAX_WIDTH = 16; // ASCII characters at one offset of the window; with more of them skips get too short
const STOP_COST = 4; // what it takes to find out that a place is none, compared with moving the window
const MIN_GAIN = 1.3; // how much faster than reading everything skipping has to be
const COMMON = 15; // characters more frequent than that (see FREQ) are not worth looking for one by one
const ASCII = 128;
const FFFD = 0xfffd; // what a lone surrogate counts as

// The tables of several patterns share one array, because an array costs more to allocate than to fill.
const PER_SLAB = 16;
let masks = null;
let skips = null;
let used = PER_SLAB;

const WIDE_SLOTS = 64; // a small cache for the masks of characters that are not ASCII

const lowest = (bits) => 31 - Math.clz32(bits & -bits);
const TOTAL = FREQ.slice(0, ASCII).reduce((a, b) => a + b);
const isSurrogate = (c) => c >= 0xd800 && c < 0xe000;

// How to find the next place where a match may start
const NOWHERE = 0; // only at index 0
const TEXT = 1; // search for the text every match starts with
const WINDOW = 2; // see fillSkips()
const CHARACTER = 3; // read on until there is a character a match can start with

const NO_ROOM = null; // a part of the pattern needs too many states
const NOTHING = { first: 0, last: 0, empty: true };

class Bits {
  constructor() {
    this.exact = true;
    this.began = 0; // set when test() returns true: no match starts before this index, unless `trimmed`
    this.trimmed = false; // something a match may begin with was left out
    this.anchored = false; // a match starts at index 0 or nowhere
    this.ended = false; // a match ends where the text does
    this.sets = []; // the range list each state accepts
    this.follow = []; // the states that may come after each state
    this.first = 0; // the states a match begins with
    this.last = 0; // and ends with
    this.shift = 0; // states that may come after their neighbour
    this.loops = 0; // states that may come after themselves
    this.jumps = 0; // states with other followers than these two
    this.masks = null; // masks[base + c]: the states that accept the ASCII character c
    this.skips = null; // skips[base + c]: how far the window moves when c is below its last place
    this.base = 0;
    this.wideKeys = null;
    this.wideMasks = null;
    this.prefix = ''; // text that every match starts with
    this.window = null; // the states possible at each offset from the start of a match, as far as that helps
    this.wideWindow = false; // do some of them accept other characters than ASCII?
    this.skipTo = NOWHERE;
    // Only while states are being added:
    this.room = MAX_STATES;
    this.sharing = false; // divide the room among alternatives, and cut them off where it ends
    this.cuts = 0; // the last states before a cut; what follows could be anything
  }

  /** The automaton for re, or null when it would not help. */
  static of(re) {
    const bits = new Bits();
    const ends = bits.addAll(re);
    if (ends === NO_ROOM || ends.empty || ends.first === 0) return null;
    bits.first = ends.first;
    bits.last = ends.last | bits.cuts;
    bits.link();
    bits.fillMasks();
    if (!bits.anchored) bits.planSkips();
    return bits;
  }

  // The whole pattern. Leaves out what makes no difference to whether there is a match, and what does not fit.
  addAll(re) {
    while (re.op === CAP) re = re.subs[0];
    const list = re.op === CAT ? re.subs : [re];
    let from = 0;
    let to = list.length;
    if (list[0].op === BOT) {
      this.anchored = true;
      from = 1;
    }
    if (to > from && list[to - 1].op === EOT) {
      this.ended = true;
      to--;
    }
    // Parts at an open end that may be empty
    const start = from;
    const end = to;
    if (!this.ended) while (to > from && nullable(list[to - 1])) to--;
    if (!this.anchored)
      for (; from < to && nullable(list[from]); from++)
        if (!isAssert(list[from].op)) this.trimmed = true;
    for (let i = start; i < end && this.exact; i++)
      if ((i < from || i >= to) && hasAssertion(list[i])) this.exact = false;

    let all = NOTHING;
    for (let i = from; i < to; i++) {
      const part = this.tryToAdd(list[i]);
      if (part === NO_ROOM) {
        this.exact = false;
        this.ended = false;
        this.sharing = true;
        const beginnings = this.tryToAdd(list[i]);
        return beginnings === NO_ROOM ? all : this.append(all, beginnings);
      }
      all = this.append(all, part);
    }
    return all;
  }

  /** add() that leaves nothing behind when there is no room. */
  tryToAdd(re) {
    const size = this.sets.length;
    const part = this.add(re);
    if (part === NO_ROOM) {
      this.sets.length = size;
      this.follow.length = size;
    }
    return part;
  }

  /** Adds the states of re. Returns those it begins and ends with, and whether it can be empty; or NO_ROOM. */
  add(re) {
    switch (re.op) {
      case LIT:
      case CLASS: {
        const state = this.sets.length;
        if (state >= this.room) return NO_ROOM;
        this.sets.push(re.op === LIT ? [re.cp, re.cp] : re.cc);
        this.follow.push(0);
        return { first: 1 << state, last: 1 << state, empty: false };
      }
      case CAP:
        return this.add(re.subs[0]);
      case CAT:
        return this.sequence(re.subs);
      case ALT:
        return this.alternatives(re.subs);
      case STAR:
      case PLUS:
      case QUEST:
        return this.repeat(re.subs[0], re.op === PLUS ? 1 : 0, re.op === QUEST ? 1 : -1);
      case REPEAT:
        return this.repeat(re.subs[0], re.min, re.max);
      case NOMATCH:
        return { first: 0, last: 0, empty: false };
      case BYTE:
        return NO_ROOM;
    }
    if (isAssert(re.op)) this.exact = false;
    return NOTHING;
  }

  sequence(list) {
    let all = NOTHING;
    for (const re of list) {
      const part = this.tryToAdd(re);
      if (part === NO_ROOM) {
        if (!this.sharing || all.empty) return NO_ROOM;
        this.cuts |= all.last;
        return { first: all.first, last: 0, empty: false };
      }
      all = this.append(all, part);
    }
    return all;
  }

  alternatives(list) {
    const { room } = this;
    const all = { first: 0, last: 0, empty: false };
    for (let i = 0; i < list.length; i++) {
      if (this.sharing) {
        const size = this.sets.length;
        this.room = size + Math.floor((room - size) / (list.length - i));
      }
      const part = this.add(list[i]);
      this.room = room;
      if (part === NO_ROOM) return NO_ROOM;
      all.first |= part.first;
      all.last |= part.last;
      all.empty ||= part.empty;
    }
    return all;
  }

  // re{min,max}; max -1 = no limit
  repeat(re, min, max) {
    if (max === 0) return NOTHING;
    const copies = max < 0 ? Math.max(min, 1) : max;
    if (copies > MAX_STATES) return NO_ROOM;
    let all = NOTHING;
    for (let i = 0; i < copies; i++) {
      const part = this.add(re);
      if (part === NO_ROOM) return NO_ROOM;
      if (max < 0 && i === copies - 1) this.connect(part.last, part.first);
      all = this.append(all, i < min ? part : { ...part, empty: true });
    }
    return all;
  }

  connect(from, to) {
    for (; from !== 0; from &= from - 1) this.follow[lowest(from)] |= to;
  }

  append(a, b) {
    if (a === NOTHING) return b;
    this.connect(a.last, b.first);
    return {
      first: a.empty ? a.first | b.first : a.first,
      last: b.empty ? a.last | b.last : b.last,
      empty: a.empty && b.empty,
    };
  }

  // Sorts the connections into the three kinds.
  link() {
    const { follow } = this;
    for (let state = 0; state < follow.length; state++) {
      const self = 1 << state;
      const next = state < 31 ? self << 1 : 0;
      const to = follow[state];
      if (to & self) this.loops |= self;
      if (to & next) this.shift |= next;
      if (to & ~(self | next)) this.jumps |= self;
    }
  }

  /** The states that may come after any of these. */
  after(states) {
    let next = ((states << 1) & this.shift) | (states & this.loops);
    for (let some = states & this.jumps; some !== 0; some &= some - 1)
      next |= this.follow[lowest(some)];
    return next;
  }

  fillMasks() {
    if (used === PER_SLAB) {
      masks = new Int32Array(PER_SLAB * ASCII);
      skips = new Uint8Array(PER_SLAB * ASCII);
      used = 0; // last, in case the timeout of node:vm strikes in between
    }
    const table = (this.masks = masks);
    const base = (this.base = used++ * ASCII);
    this.skips = skips;
    // First mark where a state begins and stops to accept characters, then add it up.
    for (let state = 0; state < this.sets.length; state++) {
      const set = this.sets[state];
      for (let i = 0; i < set.length && set[i] < ASCII; i += 2) {
        table[base + set[i]] ^= 1 << state;
        if (set[i + 1] < ASCII - 1) table[base + set[i + 1] + 1] ^= 1 << state;
      }
    }
    let mask = 0;
    for (let c = base; c < base + ASCII; c++) table[c] = mask ^= table[c];
  }

  /** The states that accept the character c >= 128. */
  wide(c) {
    if (this.wideKeys === null) {
      this.wideMasks = new Int32Array(WIDE_SLOTS);
      this.wideKeys = new Int32Array(WIDE_SLOTS);
    }
    const slot = c % WIDE_SLOTS;
    if (this.wideKeys[slot] === c) return this.wideMasks[slot];
    let mask = 0;
    const { sets } = this;
    for (let state = 0; state < sets.length; state++) if (hasCp(sets[state], c)) mask |= 1 << state;
    this.wideKeys[slot] = c;
    this.wideMasks[slot] = mask;
    return mask;
  }

  // Decides how to find the next place where a match may start: by searching for the text it starts with, or with a
  // window over the first few characters of a match that moves on by as much as its last character allows.
  planSkips() {
    const window = [];
    const weights = []; // per state: how frequent its characters are
    let literal = true;
    let states = this.first;
    while (states !== 0 && window.length < MAX_WINDOW) {
      let width = 0;
      let simple = true; // one unit per character, and no lone surrogates
      for (let some = states; some !== 0 && width <= MAX_WIDTH; some &= some - 1) {
        const state = lowest(some);
        const set = this.sets[state];
        let weight = 0;
        for (let i = 0; i < set.length && set[i] < ASCII && width <= MAX_WIDTH; i += 2)
          for (let c = set[i]; c <= set[i + 1] && c < ASCII; c++, width++) weight += FREQ[c];
        weights[state] = weight / TOTAL;
        const top = set.length === 0 ? 0 : set[set.length - 1];
        if (top >= ASCII) this.wideWindow = true;
        if (top > 0xffff || hasCp(set, FFFD)) simple = false;
      }
      if (!simple || width > MAX_WIDTH) break;
      const set = this.sets[lowest(states)];
      literal &&=
        (states & (states - 1)) === 0 &&
        set.length === 2 &&
        set[0] === set[1] &&
        !isSurrogate(set[0]);
      if (literal) this.prefix += String.fromCharCode(set[0]);
      window.push(states);
      if (states & this.last) break;
      states = this.after(states);
    }
    const c = this.prefix.charCodeAt(0); // NaN without a prefix
    if (this.prefix.length > 1 || c >= ASCII || FREQ[c] <= COMMON) this.skipTo = TEXT;
    else {
      window.length = bestSize(window, weights);
      this.skipTo = window.length < 2 ? CHARACTER : WINDOW;
      this.window = window;
      if (this.skipTo === WINDOW) this.fillSkips();
    }
  }

  fillSkips() {
    const { skips, base, window } = this;
    const size = window.length;
    skips.fill(size, base, base + ASCII);
    for (let at = 0; at < size; at++)
      for (let some = window[at]; some !== 0; some &= some - 1) {
        const set = this.sets[lowest(some)];
        for (let i = 0; i < set.length && set[i] < ASCII; i += 2)
          for (let c = Math.min(set[i + 1], ASCII - 1); c >= set[i]; c--)
            skips[base + c] = size - 1 - at;
      }
  }

  /** skips for other characters than ASCII. */
  wideSkip(c) {
    const { window } = this;
    if (this.wideWindow && !isSurrogate(c)) {
      const mask = this.wide(c);
      for (let at = window.length - 1; at >= 0; at--)
        if (window[at] & mask) return window.length - 1 - at;
    }
    return window.length;
  }

  /** The next character from i on that a match can start with, or -1. Others than ASCII are not looked at. */
  nextFirst(s, i) {
    const { masks, base, first } = this;
    for (; i < s.length; i++) {
      const c = s.charCodeAt(i);
      if (c >= ASCII || (masks[base + c] & first) !== 0) return i;
    }
    return -1;
  }

  /** The next place from i on where the window finds nothing against a match, or -1. */
  slide(s, i) {
    const { skips, masks, base } = this;
    const n = s.length;
    const reach = this.window.length - 1;
    const before = this.window[reach - 1];
    for (let q = i + reach; q < n;) {
      const c = s.charCodeAt(q);
      const move = c < ASCII ? skips[base + c] : this.wideSkip(c);
      if (move === 0) {
        // One more look tells nearly always, and the caller need not begin with a match in vain.
        const d = s.charCodeAt(q - 1);
        if (((d < ASCII ? masks[base + d] : -1) & before) !== 0) return q - reach;
        q++;
      } else q += move;
    }
    return -1;
  }

  /** Is there a match that starts at or after i? found: whether the text in this.prefix is known to be at i. */
  test(s, i, found = false) {
    const n = s.length;
    if (this.anchored && i > 0) return false;
    const { masks, base, shift, loops, jumps, last, skipTo, anchored, ended } = this;
    let { first } = this; // these can become active at any time, unless the pattern is anchored
    let states = 0;
    let began = i;
    while (i < n) {
      if (states === 0) {
        if (!found) {
          if (skipTo === TEXT) i = s.indexOf(this.prefix, i);
          else if (skipTo === WINDOW) i = this.slide(s, i);
          else if (skipTo === CHARACTER) i = this.nextFirst(s, i);
          if (i < 0) return false;
        }
        found = false;
        began = i;
      }
      let c = s.charCodeAt(i++);
      let mask;
      if (c < ASCII) mask = masks[base + c];
      else {
        if (isSurrogate(c)) {
          c = s.codePointAt(i - 1);
          if (c > 0xffff) i++;
          else c = FFFD;
        }
        mask = this.wide(c);
      }
      let next = ((states << 1) & shift) | (states & loops) | first;
      for (let some = states & jumps; some !== 0; some &= some - 1)
        next |= this.follow[lowest(some)];
      states = next & mask;
      if ((states & last) !== 0 && (!ended || i === n)) {
        this.began = began;
        return true;
      }
      if (anchored) {
        if (states === 0) return false;
        first = 0;
      }
    }
    return false;
  }
}

/**
 * How many offsets of a window to use. Each place it looks at lets it move on by the distance to where the character
 * may be in a match, so a window is bad when its last offsets take frequent characters. 0: do not use it at all.
 */
function bestSize(window, weights) {
  let best = MIN_GAIN;
  let found = 0;
  for (let size = window.length; size > 1 && best < size; size--) {
    let seen = 0; // states at the offsets from `at` on, and how likely a character is one of theirs
    let chance = 0;
    let move = 0; // the expected one
    let stop = 0;
    for (let at = size - 1; at >= 0; at--) {
      for (let some = window[at] & ~seen; some !== 0; some &= some - 1)
        chance += weights[lowest(some)];
      seen |= window[at];
      if (at === size - 1) stop = chance;
      if (chance < 1) move += 1 - chance;
    }
    const gain = move / (1 + STOP_COST * stop);
    if (gain > best) {
      best = gain;
      found = size;
    }
    if (gain > size / 2) break; // smaller ones are hardly better
  }
  return found;
}

const hasAssertion = (re) =>
  isAssert(re.op) || (re.subs !== null && re.subs.some((x) => hasAssertion(x)));

module.exports = { Bits };
