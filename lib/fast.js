'use strict';

const { isUtf8 } = require('node:buffer');
const {
  MAX_CODE_POINT,
  WORD_RANGES,
  isWordChar,
  normalizeRanges,
  negateRanges,
  intersectRanges,
  hasCodePoint,
  rangesIntersect,
  OP_NO_MATCH,
  OP_EMPTY,
  OP_LITERAL,
  OP_CLASS,
  OP_CONCAT,
  OP_ALTERNATE,
  OP_STAR,
  OP_PLUS,
  OP_QUEST,
  OP_REPEAT,
  OP_CAPTURE,
  OP_BEGIN_LINE,
  OP_END_LINE,
  OP_BEGIN_TEXT,
  OP_END_TEXT,
  OP_WORD_BOUNDARY,
  OP_NO_WORD_BOUNDARY,
  OP_ANY_BYTE,
  FOLD_CASE,
  DOT_NL,
  ONE_LINE,
  NON_GREEDY,
  leaf,
  tree,
  repeatBounds,
  canBeEmpty,
  containsOp,
  anchoredAtStart,
  anchoredAtEnd,
  startsWithBeginLine,
  coalesce,
  parse,
  quickExec,
  progSize,
  progSizeBound,
  tooLarge,
  MAX_CARRIER,
  toBytePattern,
  textCarrier,
  binaryCarrier,
  bufferOver,
  bytesOf,
  copyOf,
  utf8Width,
  utf16Width,
  utf16Length,
  byteIndex,
} = require('./parse.js');

// engine.js is loaded on first need. An interrupted load can leave a half-built module in the
// cache, one whose exports lack Machine: drop that one and load again.
let engineModule;
function loadEngine() {
  if (engineModule && Object.hasOwn(engineModule, 'Machine')) return engineModule;
  const path = require.resolve('./engine.js');
  if (require.cache[path] && !require.cache[path].loaded) delete require.cache[path];
  let loaded = require('./engine.js');
  if (!Object.hasOwn(loaded, 'Machine')) {
    delete require.cache[path];
    loaded = require('./engine.js');
  }
  return (engineModule = loaded);
}

const END = MAX_CODE_POINT + 1,
  ANY_CHAR = [0, END],
  NOT_WORD = negateRanges(WORD_RANGES, END),
  NEWLINE_OR_END = [10, 10, END, END],
  fromCharCode = String.fromCharCode,
  charCodeAt = (s, i) => s.charCodeAt(i);
// Positions count UTF-16 units, and no match may start or end inside a surrogate pair.
const splitsPair = (text, pos) =>
    pos > 0 &&
    (charCodeAt(text, pos) & 0xfc00) === 0xdc00 &&
    (charCodeAt(text, pos - 1) & 0xfc00) === 0xd800,
  // Units of the code point at pos: the step past an empty match.
  codePointUnits = (text, pos) => (text.codePointAt(pos) > 0xffff ? 2 : 1),
  uncapture = (node) => {
    while (node.op === OP_CAPTURE) node = node.subs[0];
    return node;
  };
const unionClasses = (first, second) =>
    !first.length ? second : !second.length ? first : normalizeRanges(first.concat(second)),
  isSubclass = (inner, outer) => !rangesIntersect(inner, negateRanges(outer));

const sameClass = (a, b) => a.length === b.length && a.every((value, index) => value === b[index]),
  classOfNode = (node) => (node.op === OP_LITERAL ? [node.codePoint, node.codePoint] : node.ranges);

// Shapes of classes that the fast paths look for. Each test is exact: a class that only
// resembles the shape must not take a shortcut written for it.
const SPACE_RANGES = [9, 10, 12, 13, 32, 32], // \s
  isAllBut = (cc, code) =>
    cc.length === 4 &&
    !cc[0] &&
    cc[1] === code - 1 &&
    cc[2] === code + 1 &&
    cc[3] === MAX_CODE_POINT,
  isNotNewlineClass = (node) => node.op === OP_CLASS && isAllBut(node.ranges, 10),
  // The lower-case letter of a class that is one ASCII letter in both cases, else -1.
  bothCasesOf = (cc) =>
    cc.length === 4 &&
    cc[0] === cc[1] &&
    cc[2] === cc[3] &&
    cc[0] >= 65 &&
    cc[0] <= 90 &&
    cc[2] === cc[0] + 32
      ? cc[2]
      : -1,
  // k and s also fold to U+212A (Kelvin sign) and U+017F (long s): 107 or 115 for such a
  // class of three, else -1.
  threeWayFoldOf = (cc) =>
    cc.length !== 6 || cc[0] !== cc[1] || cc[2] !== cc[3] || cc[4] !== cc[5]
      ? -1
      : cc[0] === 75 && cc[2] === 107 && cc[4] === 0x212a
        ? 107
        : cc[0] === 83 && cc[2] === 115 && cc[4] === 0x17f
          ? 115
          : -1;

const codegenEnabled = () => process.env.FAST_RE2_CODEGEN !== '0';

const compileFunction = (params, body, names = [], values = []) => {
  if (!codegenEnabled()) return null;
  try {
    return new Function(...names, `return function(${params}){${body}};`)(...values);
  } catch {
    return null;
  }
};

const withoutSurrogates = (cls) => {
  let touchesSurrogates = 0;
  for (let i = 0; i < cls.length; i += 2)
    if (cls[i + 1] >= 0xd800 && cls[i] <= 0xdfff) {
      touchesSurrogates = 1;
      break;
    }
  if (!touchesSurrogates) return cls;
  const out = [];
  for (let i = 0; i < cls.length; i += 2) {
    const lo = cls[i],
      hi = cls[i + 1];
    if (hi < 0xd800 || lo > 0xdfff) out.push(lo, hi);
    else {
      if (lo < 0xd800) out.push(lo, 0xd7ff);
      if (hi > 0xdfff) out.push(0xe000, hi);
    }
  }
  return out;
};

const CHAR_FREQUENCY = new Uint8Array(128).fill(10);
for (let c = 48; c <= 57; c++) CHAR_FREQUENCY[c] = 35;
for (const entry of ' 99,e90,t75,a70,o65,i62,n60,s58,r55,h50,l42,d38,c34,u32,m30,f28,p26,g25,w20,y19,b18,v14,k12,x8,j6,q5,z4,/30,-28,.26,:22,_20,"14,<18,=15,[12,]12,>9,@5'.split(
  ',',
)) {
  const code = charCodeAt(entry, 0),
    freq = +entry.slice(1);
  CHAR_FREQUENCY[code] = freq;
  if (code >= 97 && code <= 122) CHAR_FREQUENCY[code - 32] = Math.max(4, freq >> 1);
}
const charFrequency = (c) => (c < 128 ? CHAR_FREQUENCY[c] : 1),
  rarestFrequency = (s) => {
    let rarest = 255;
    for (let i = 0; i < s.length; i++) {
      const freq = charFrequency(charCodeAt(s, i));
      if (freq < rarest) rarest = freq;
    }
    return rarest;
  };

function rarestCharAt(text, last = text.length - 1) {
  let at = 0,
    rarest = 255;
  for (let i = 0; i <= last; i++) {
    const freq = charFrequency(charCodeAt(text, i));
    if (freq < rarest) {
      rarest = freq;
      at = i;
    }
  }
  return at;
}

const betterNeedle = (a, b) =>
  !b ||
  (a.length >= 3 !== b.length >= 3
    ? a.length >= 3
    : rarestFrequency(a) !== rarestFrequency(b)
      ? rarestFrequency(a) < rarestFrequency(b)
      : a.length > b.length);

const betterPivot = (a, b) => {
  if (!b) return 1;
  const rarityA = rarestFrequency(a),
    rarityB = rarestFrequency(b);
  if (a.length === 1 && b.length > 1) return rarityA < rarityB && rarityA <= 10;
  if (b.length === 1 && a.length > 1) return !(rarityB < rarityA && rarityB <= 10);
  return rarityA !== rarityB ? rarityA < rarityB : a.length > b.length;
};

function rarestPart(text) {
  const len = text.length,
    at = rarestCharAt(text, Math.max(0, len - 3));
  return { at, key: text.slice(at, Math.min(len, at + 8)) };
}

function makeFinder(lit) {
  const len = lit.length;
  if (len <= 1) return (s, p) => s.indexOf(lit, p);
  const rarestAt = rarestCharAt(lit),
    rarest = charFrequency(charCodeAt(lit, rarestAt)),
    rareInside = rarestAt > 0 && rarest <= 28 && charFrequency(charCodeAt(lit, 0)) > rarest + 6;
  if (len <= 4 && !rareInside) return (s, p) => s.indexOf(lit, p);
  const part = len > 4 ? rarestPart(lit) : null,
    usePart = part && (part.at > 0 || part.key !== lit),
    useRareChar = rareInside && rarest <= 10;
  if (!useRareChar && !usePart) return (s, p) => s.indexOf(lit, p);
  const keyAt = useRareChar ? rarestAt : part.at,
    key = useRareChar ? lit[rarestAt] : part.key;
  return (s, from) => {
    let hit = from + keyAt;

    for (let k = 0; k < 1000; k++) {
      hit = s.indexOf(key, hit);
      if (hit < 0) return -1;
      if (s.startsWith(lit, hit - keyAt)) return hit - keyAt;
      hit++;
    }
    return s.indexOf(lit, hit - keyAt);
  };
}

function makeByteFinder(lit) {
  const len = lit.length;
  if (len === 1) {
    const byte = charCodeAt(lit, 0);
    return (b, p) => b.indexOf(byte, p);
  }
  const rarestAt = rarestCharAt(lit),
    litBytes = Buffer.from(lit, 'latin1');
  // A trailing delimiter can occur very often on its own. Prefer a multi-byte
  // key when there is enough surrounding literal text.
  if (
    charFrequency(charCodeAt(lit, rarestAt)) <= 10 &&
    len <= 16 &&
    (len < 5 || rarestAt < len - 2)
  ) {
    const rareByte = litBytes[rarestAt];
    return (buf, from) => {
      const bufLen = buf.length;
      if (bufLen - from <= 64 * len) return buf.indexOf(litBytes, from);
      let hit = from + rarestAt;
      for (let tries = 0; tries < 1000; tries++) {
        hit = buf.indexOf(rareByte, hit);
        if (hit < 0) return -1;
        const start = hit - rarestAt;
        if (start + len <= bufLen) {
          let i = 0;
          while (i < len && buf[start + i] === litBytes[i]) i++;
          if (i === len) return start;
        }
        hit++;
      }
      return buf.indexOf(litBytes, hit - rarestAt);
    };
  }
  const { at: keyAt, key } = rarestPart(lit);
  if (key === lit) return (b, p) => b.indexOf(litBytes, p);
  const keyBytes = litBytes.subarray(keyAt, keyAt + key.length);
  return (buf, from) => {
    let hit = from + keyAt;
    for (let k = 0; k < 1000; k++) {
      hit = buf.indexOf(keyBytes, hit);
      if (hit < 0) return -1;
      const start = hit - keyAt;
      let i = 0;
      while (i < len && buf[start + i] === litBytes[i]) i++;
      if (i === len) return start;
      hit++;
    }
    return buf.indexOf(litBytes, hit - keyAt);
  };
}

const classTable = (cls, size = 256) => {
  const table = new Uint8Array(size);
  for (let i = 0; i < cls.length; i += 2)
    for (let c = cls[i], e = Math.min(cls[i + 1], size - 1); c <= e; c++) table[c] = 1;
  return table;
};

const isPlainCp = (cp) => cp !== 0xfffd && (cp < 0xd800 || cp >= 0xe000);

function literalOf(re) {
  let out = '';
  const walk = (node) =>
    node.op === OP_CONCAT || node.op === OP_CAPTURE
      ? node.subs.every(walk)
      : node.op === OP_LITERAL &&
        isPlainCp(node.codePoint) &&
        ((out += String.fromCodePoint(node.codePoint)), 1);
  return walk(re) ? out : null;
}

function foldedAsciiChar(node, specialFolds) {
  if (node.op === OP_LITERAL)
    return node.codePoint < 128 && ((node.codePoint | 32) - 97) >>> 0 > 25 ? node.codePoint : -1;
  if (node.op !== OP_CLASS) return -1;
  const letter = bothCasesOf(node.ranges);
  return letter >= 0 || !specialFolds ? letter : threeWayFoldOf(node.ranges);
}

function caseInsensitiveLiteral(re, specialFolds = 0) {
  const codes = [];
  let hasLetter = 0;
  const walk = (node) => {
    if (node.op === OP_CONCAT || node.op === OP_CAPTURE) return node.subs.every(walk);
    const code = foldedAsciiChar(node, specialFolds);
    if (code < 0) return 0;
    if (code >= 97 && code <= 122) hasLetter = 1;
    codes.push(code);
    return 1;
  };
  return walk(re) && hasLetter && codes.length ? codes : null;
}

function makeCaseInsensitiveScanner(codes) {
  const len = codes.length,
    lastAt = len - 1;
  let anchorAt = 0,
    rarest = 255;
  for (let i = 0; i < len; i++) {
    const freq = charFrequency(codes[i]);
    if (freq < rarest) {
      rarest = freq;
      anchorAt = i;
    }
  }
  const anchor = codes[anchorAt],
    anchorIsLetter = anchor >= 97 && anchor <= 122,
    anchorLower = fromCharCode(anchor),
    anchorUpper = anchorIsLetter ? fromCharCode(anchor - 32) : '',
    anchorUpperCode = anchorIsLetter ? anchor - 32 : anchor,
    skip = new Uint8Array(256).fill(len);
  for (let i = 0; i < lastAt; i++) {
    const code = codes[i];
    skip[code] = lastAt - i;
    if (code >= 97 && code <= 122) skip[code - 32] = lastAt - i;
  }
  let lps = null;
  const scanKmp = (text, startPos, isString) => {
    const textLen = text.length;
    if (textLen - startPos < len) return -1;
    if (!lps) {
      lps = new Int32Array(len);
      for (let i = 1, k = 0; i < len; i++) {
        const want = codes[i];
        while (k > 0 && codes[k] !== want) k = lps[k - 1];
        if (codes[k] === want) k++;
        lps[i] = k;
      }
    }
    for (let i = startPos, j = 0; i < textLen; i++) {
      let code = isString ? text.charCodeAt(i) : text[i];
      if (code >= 65 && code <= 90) code |= 32;
      while (j > 0 && codes[j] !== code) j = lps[j - 1];
      if (codes[j] === code && ++j === len) return i - len + 1;
    }
    return -1;
  };
  const scan = (text, from, isString) => {
    const textLen = text.length;
    if (textLen - from < len) return -1;
    let at = from + anchorAt,
      nextLower = text.indexOf(isString ? anchorLower : anchor, at),
      nextUpper = anchorIsLetter ? text.indexOf(isString ? anchorUpper : anchorUpperCode, at) : -1,
      tries = 0,
      steps = 0;
    while (nextLower >= 0 || nextUpper >= 0) {
      let hit;
      if (nextLower >= 0 && (nextUpper < 0 || nextLower < nextUpper)) {
        hit = nextLower;
        nextLower = -2;
      } else {
        hit = nextUpper;
        nextUpper = -2;
      }
      const start = hit - anchorAt;
      if (start + len > textLen) return -1;
      let j = 0;
      for (; j < len; j++) {
        const code = isString ? text.charCodeAt(start + j) : text[start + j],
          want = codes[j];
        if (code !== want && (want < 97 || want > 122 || (code | 32) !== want)) break;
      }
      if (j === len) return start;
      steps += j + 1;
      if (++tries >= 1000 || steps >= 16384) return scanKmp(text, start + 1, isString);
      at = hit + 1;
      if (nextLower === -2) nextLower = text.indexOf(isString ? anchorLower : anchor, at);
      if (nextUpper === -2) nextUpper = text.indexOf(isString ? anchorUpper : anchorUpperCode, at);
    }
    return -1;
  };
  let scanBytes = null;
  if (len <= 16) {
    const checks = [];
    for (let k = lastAt - 1; k >= 0; k--) {
      const want = codes[k];
      checks.push(
        want >= 97 && want <= 122
          ? `(b[i-${lastAt - k}]|32)===${want}`
          : `b[i-${lastAt - k}]===${want}`,
      );
    }
    const lastCode = codes[lastAt],
      lastTest = lastCode >= 97 && lastCode <= 122 ? `(c|32)===${lastCode}` : `c===${lastCode}`,
      others = [...new Set(codes.slice(0, lastAt))].filter((c) => c !== lastCode);
    const skipCode =
      others.length <= 4
        ? others
            .map(
              (code) =>
                `else if(${code >= 97 && code <= 122 ? `(c|32)===${code}` : `c===${code}`})i+=${skip[code]};`,
            )
            .join('') + `else i+=${len};`
        : 'else i+=sh[c];';
    scanBytes = compileFunction(
      'b,p',
      `const n=b.length;for(let i=p+${lastAt};i<n;){const c=b[i];if(${lastTest}){if(${checks.length ? checks.join('&&') : '1'})return i-${lastAt};i+=${skip[lastCode]};}${skipCode}}return -1;`,
      others.length <= 4 ? [] : ['sh'],
      others.length <= 4 ? [] : [skip],
    );
  }
  return {
    find: (s, p) => scan(s, p, 1),
    findBytes: (b, p) => (b.length - p <= 512 && scanBytes ? scanBytes(b, p) : scan(b, p, 0)),
  };
}

const minLength = (node) =>
  node.op === OP_LITERAL || node.op === OP_CLASS || node.op === OP_ANY_BYTE
    ? 1
    : node.op === OP_CONCAT
      ? node.subs.reduce((s, x) => s + minLength(x), 0)
      : node.op === OP_ALTERNATE
        ? Math.min(...node.subs.map(minLength))
        : node.op === OP_PLUS || node.op === OP_CAPTURE
          ? minLength(node.subs[0])
          : node.op === OP_REPEAT
            ? node.min * minLength(node.subs[0])
            : 0;

function requiredLiterals(re) {
  const out = [];
  let run = '',
    runAt = 0,
    offset = 0;
  const flush = () => {
    if (run) out.push({ text: run, at: runAt });
    run = '';
  };
  const walk = (node) => {
    const op = node.op;
    if (op === OP_LITERAL) {
      if (!isPlainCp(node.codePoint)) {
        flush();
        offset++;
      } else {
        if (!run) runAt = offset;
        run += String.fromCodePoint(node.codePoint);
        offset += node.codePoint > 0xffff ? 2 : 1;
      }
    } else if (op === OP_CONCAT) for (const sub of node.subs) walk(sub);
    else if (op === OP_CAPTURE) walk(node.subs[0]);
    else if (op === OP_PLUS) {
      flush();
      walk(node.subs[0]);
      flush();
    } else if (op === OP_REPEAT) {
      flush();
      if (node.min > 0) {
        walk(node.subs[0]);
        flush();
        if (node.min > 1) offset += (node.min - 1) * minLength(node.subs[0]);
      }
    } else if (op === OP_CLASS || op === OP_ANY_BYTE) {
      flush();
      offset++;
    } else if (op === OP_ALTERNATE) {
      flush();
      offset += minLength(node);
    } else if (op === OP_NO_MATCH || op === OP_STAR || op === OP_QUEST) flush();
  };
  walk(re);
  flush();
  return out;
}

function literalPrefix(re) {
  let out = '';
  const walk = (node) =>
    node.op === OP_LITERAL && isPlainCp(node.codePoint)
      ? ((out += String.fromCodePoint(node.codePoint)), 1)
      : node.op === OP_CONCAT
        ? node.subs.every(walk)
        : node.op === OP_CAPTURE
          ? walk(node.subs[0])
          : node.op === OP_EMPTY;
  walk(re);
  return out;
}

const trailingWordKind = (node) =>
  node.op === OP_LITERAL
    ? hasCodePoint(WORD_RANGES, node.codePoint)
      ? 1
      : 0
    : node.op === OP_CLASS
      ? !rangesIntersect(node.ranges, WORD_RANGES)
        ? 0
        : isSubclass(node.ranges, WORD_RANGES)
          ? 1
          : -1
      : node.op === OP_CAPTURE || node.op === OP_PLUS || (node.op === OP_REPEAT && node.min > 0)
        ? trailingWordKind(node.subs[0])
        : node.op === OP_CONCAT
          ? trailingWordKind(node.subs[node.subs.length - 1])
          : -1;

function first(re, follow, prevWord, budget) {
  if (--budget.n < 0) return ANY_CHAR;
  const op = re.op;
  if (op === OP_NO_MATCH) return [];
  if (op === OP_EMPTY || op === OP_BEGIN_LINE || op === OP_BEGIN_TEXT) return follow;
  if (op === OP_LITERAL) return [re.codePoint, re.codePoint];
  if (op === OP_CLASS) return re.ranges;
  if (op === OP_END_TEXT) return intersectRanges(follow, [END, END]);
  if (op === OP_END_LINE) return intersectRanges(follow, NEWLINE_OR_END);
  if (op === OP_WORD_BOUNDARY)
    return prevWord === 1
      ? intersectRanges(follow, NOT_WORD)
      : prevWord === 0
        ? intersectRanges(follow, WORD_RANGES)
        : follow;
  if (op === OP_NO_WORD_BOUNDARY)
    return prevWord === 1
      ? intersectRanges(follow, WORD_RANGES)
      : prevWord === 0
        ? intersectRanges(follow, NOT_WORD)
        : follow;
  if (op === OP_CAPTURE || op === OP_PLUS) return first(re.subs[0], follow, prevWord, budget);
  if (op === OP_CONCAT) {
    let acc = follow;
    for (let i = re.subs.length - 1; i >= 0; i--)
      acc = first(re.subs[i], acc, i ? trailingWordKind(re.subs[i - 1]) : prevWord, budget);
    return acc;
  }
  if (op === OP_ALTERNATE) {
    let set = [];
    for (const sub of re.subs) set = unionClasses(set, first(sub, follow, prevWord, budget));
    return set;
  }
  if (op === OP_STAR || op === OP_QUEST)
    return unionClasses(first(re.subs[0], follow, prevWord, budget), follow);
  if (op === OP_REPEAT)
    return !re.max
      ? follow
      : re.min > 0
        ? first(re.subs[0], follow, prevWord, budget)
        : unionClasses(first(re.subs[0], follow, prevWord, budget), follow);
  return ANY_CHAR;
}

function last(re, follow, budget) {
  if (--budget.n < 0) return ANY_CHAR;
  const op = re.op;
  if (op === OP_NO_MATCH) return [];
  if (op === OP_EMPTY || (op >= OP_BEGIN_LINE && op <= OP_NO_WORD_BOUNDARY)) return follow;
  if (op === OP_LITERAL) return [re.codePoint, re.codePoint];
  if (op === OP_CLASS) return re.ranges;
  if (op === OP_CAPTURE || op === OP_PLUS) return last(re.subs[0], follow, budget);
  if (op === OP_STAR || op === OP_QUEST)
    return unionClasses(last(re.subs[0], follow, budget), follow);
  if (op === OP_REPEAT)
    return !re.max
      ? follow
      : re.min > 0
        ? last(re.subs[0], follow, budget)
        : unionClasses(last(re.subs[0], follow, budget), follow);
  if (op === OP_CONCAT) {
    let acc = follow;
    for (const sub of re.subs) acc = last(sub, acc, budget);
    return acc;
  }
  if (op === OP_ALTERNATE) {
    let set = [];
    for (const sub of re.subs) set = unionClasses(set, last(sub, follow, budget));
    return set;
  }
  return ANY_CHAR;
}

function trim(re, left = 1, right = 1) {
  const op = re.op;
  if (op === OP_STAR || op === OP_QUEST) return leaf(OP_EMPTY, 0);
  if (op === OP_PLUS || op === OP_CAPTURE) return trim(re.subs[0], left, right);
  if (op === OP_REPEAT)
    return !re.min
      ? leaf(OP_EMPTY, 0)
      : re.min === 1
        ? trim(re.subs[0], left, right)
        : re.min === re.max
          ? re
          : tree(OP_REPEAT, re.flags, [re.subs[0]], re.min, re.min);
  if (op === OP_ALTERNATE)
    return tree(
      OP_ALTERNATE,
      0,
      re.subs.map((sub) => trim(sub, left, right)),
    );
  if (op === OP_CONCAT) {
    let parts = re.subs;
    if (left) {
      let i = 0;
      for (; i < parts.length; i++) {
        const trimmed = trim(parts[i], 1, right && i === parts.length - 1);
        if (trimmed.op !== OP_EMPTY) {
          if (i > 0 || trimmed !== parts[0]) parts = [trimmed, ...parts.slice(i + 1)];
          break;
        }
      }
      if (i === parts.length && parts === re.subs) return leaf(OP_EMPTY, 0);
    }
    if (right) {
      if (
        parts.length >= 3 &&
        parts[parts.length - 1].op === OP_WORD_BOUNDARY &&
        parts[parts.length - 2].op === OP_QUEST
      ) {
        const optional = parts[parts.length - 2].subs[0];
        if (
          trailingWordKind(parts[parts.length - 3]) === 1 &&
          !canBeEmpty(optional) &&
          !rangesIntersect(first(optional, [], -1, { n: 200 }), WORD_RANGES)
        )
          parts = [...parts.slice(0, -2), parts[parts.length - 1]];
      }
      let i = parts.length - 1;
      for (; i >= 0; i--) {
        const trimmed = trim(parts[i], left && i === 0, 1);
        if (trimmed.op !== OP_EMPTY) {
          if (i < parts.length - 1 || trimmed !== parts[i]) parts = [...parts.slice(0, i), trimmed];
          break;
        }
      }
      if (i < 0) return leaf(OP_EMPTY, 0);
    }
    if (parts === re.subs) return re;
    parts = parts.flatMap((sub) => (sub.op === OP_CONCAT ? sub.subs : [sub]));
    return parts.length === 1 ? parts[0] : tree(OP_CONCAT, 0, parts);
  }
  return re;
}

function maxLength(re, ignore = null) {
  if (ignore && ignore.has(re)) return 0;
  const op = re.op;
  if (op === OP_LITERAL || op === OP_CLASS || op === OP_ANY_BYTE) return 1;
  if (op === OP_CONCAT) {
    let sum = 0;
    for (const sub of re.subs) {
      sum += maxLength(sub, ignore);
      if (sum > 1e6) return Infinity;
    }
    return sum;
  }
  if (op === OP_ALTERNATE) return Math.max(0, ...re.subs.map((sub) => maxLength(sub, ignore)));
  if (op === OP_CAPTURE || op === OP_QUEST) return maxLength(re.subs[0], ignore);
  if (op === OP_STAR || op === OP_PLUS) return maxLength(re.subs[0], ignore) === 0 ? 0 : Infinity;
  if (op === OP_REPEAT)
    return re.max < 0
      ? maxLength(re.subs[0], ignore) === 0
        ? 0
        : Infinity
      : re.max * maxLength(re.subs[0], ignore);
  return 0;
}

function alphabetOf(re) {
  const cls = [];
  const walk = (node) => {
    if (node.op === OP_LITERAL) cls.push(node.codePoint, node.codePoint);
    else if (node.op === OP_CLASS) cls.push(...node.ranges);
    else if (node.subs) for (const sub of node.subs) walk(sub);
  };
  walk(re);
  return normalizeRanges(cls);
}

const alwaysMatches = (node) =>
  node.op === OP_EMPTY ||
  node.op === OP_STAR ||
  node.op === OP_QUEST ||
  (node.op === OP_REPEAT && !node.min) ||
  (node.op === OP_CONCAT && node.subs.every(alwaysMatches)) ||
  (node.op === OP_ALTERNATE && node.subs.some(alwaysMatches)) ||
  (node.op === OP_CAPTURE && alwaysMatches(node.subs[0]));

const isPlainBmpClass = (cls) =>
  !cls.length ||
  (cls[cls.length - 1] <= 0xffff &&
    !hasCodePoint(cls, 0xfffd) &&
    !rangesIntersect(cls, [0xd800, 0xdfff]));

const classKind = (cc) =>
  isPlainBmpClass(cc) ? 'u' : isPlainBmpClass(negateRanges(cc)) ? 'a' : 'm';

const isAsciiFoldClass = (cls) => {
  for (let i = 0; i < cls.length; i += 2)
    if (cls[i + 1] >= 128 && (cls[i] !== cls[i + 1] || (cls[i] !== 0x17f && cls[i] !== 0x212a)))
      return 0;
  return 1;
};

function needsUnicodeFlag(node, repeatedClass = 0) {
  if (node.op === OP_NO_WORD_BOUNDARY) return 1;
  if (node.op === OP_LITERAL)
    return (
      node.codePoint >= 0xd800 &&
      (node.codePoint <= 0xdfff || node.codePoint === 0xfffd || node.codePoint > 0xffff)
    );
  if (node.op === OP_CLASS) {
    const kind = classKind(node.ranges);
    return kind === 'm' || (kind === 'a' && !repeatedClass);
  }
  if ((node.op === OP_STAR || node.op === OP_PLUS) && !(node.flags & NON_GREEDY))
    return needsUnicodeFlag(node.subs[0], node.subs[0].op === OP_CLASS);
  return node.subs !== null && node.subs.some((sub) => needsUnicodeFlag(sub, 0));
}

function canUseIgnoreCase(re) {
  let foldFound = 0;
  const check = (node) =>
    node.op === OP_LITERAL
      ? node.codePoint < 128 && ((node.codePoint | 32) - 97) >>> 0 > 25
      : node.op === OP_CLASS
        ? foldedAsciiChar(node, 1) >= 97
          ? ((foldFound = 1), 1)
          : (() => {
              const cls = withoutSurrogates(node.ranges);
              for (let code = 65; code <= 90; code++)
                if (hasCodePoint(cls, code) !== hasCodePoint(cls, code + 32)) return 0;
              return isAsciiFoldClass(cls) || isAsciiFoldClass(negateRanges(cls, 0xffff));
            })()
        : !node.subs || node.subs.every(check);
  return check(re) && foldFound;
}
const JS_IDENTIFIER = /^[$_\p{ID_Start}][$\u200c\u200d\p{ID_Continue}]*$/u,
  classSourceCache = [new WeakMap(), new WeakMap(), new WeakMap()];

function escapeChar(cp, inClass) {
  if (cp === 10) return '\\n';
  if (cp === 13) return '\\r';
  if (cp === 9) return '\\t';
  if (cp === 12) return '\\f';
  if (cp < 32 || cp === 127) return '\\x' + cp.toString(16).padStart(2, '0');
  if (cp > 0xffff) return `\\u{${cp.toString(16)}}`;
  if ((cp >= 0xd800 && cp <= 0xdfff) || cp === 0x2028 || cp === 0x2029)
    return '\\u' + cp.toString(16).padStart(4, '0');
  const char = fromCharCode(cp);
  return (inClass ? '\\]-^' : '\\^$.*+?()[]{}|/').includes(char) ? '\\' + char : char;
}

function classSource(cc, unicode, ignoreCase) {
  if (!cc.length) return '(?!)';
  if (cc.length === 2 && !cc[0] && cc[1] === MAX_CODE_POINT) return '[\\s\\S]';
  if (isAllBut(cc, 10)) return '[^\\n]';
  if (cc.length === 2 && cc[0] === 48 && cc[1] === 57) return '\\d';
  if (sameClass(cc, WORD_RANGES)) return '\\w';
  if (ignoreCase) {
    const letter = bothCasesOf(cc);
    if (letter >= 0) return fromCharCode(letter);
    const folded = threeWayFoldOf(cc);
    if (folded >= 0) return folded === 107 ? '[k\\u212a]' : '[s\\u017f]';
  }
  const cache = classSourceCache[unicode ? 1 : ignoreCase ? 2 : 0];
  let source = cache.get(cc);
  if (source) return source;
  let cls = withoutSurrogates(cc);
  if (hasCodePoint(cls, 0xfffd)) cls = normalizeRanges([...cls, 0xd800, 0xdfff]);
  const negated = negateRanges(cls, unicode ? MAX_CODE_POINT : 0xffff),
    useNegated =
      (!unicode && cls.at(-1) > 0xffff) ||
      (negated.length > 0 && negated.length < cls.length && negated.at(-1) !== MAX_CODE_POINT - 1);
  let ranges = useNegated ? negated : cls;
  if (ignoreCase) {
    const kept = [];
    for (let i = 0; i < ranges.length; i += 2)
      if (!(ranges[i] >= 65 && ranges[i + 1] <= 90)) kept.push(ranges[i], ranges[i + 1]);
    if (kept.length) ranges = kept;
  }
  let body = '';
  for (let i = 0; i < ranges.length; i += 2) {
    body += escapeChar(ranges[i], 1);
    if (ranges[i + 1] > ranges[i])
      body += (ranges[i + 1] === ranges[i] + 1 ? '' : '-') + escapeChar(ranges[i + 1], 1);
  }
  cache.set(cc, (source = (useNegated ? '[^' : '[') + body + ']'));
  return source;
}

function nodeSource(node, unicode, ignoreCase, keepCaps, groupNames, precedence, overrides) {
  if (overrides?.has(node)) {
    const override = overrides.get(node);
    if (override.kind === 'p')
      return nodeSource(
        node.subs[0],
        unicode,
        ignoreCase,
        keepCaps,
        groupNames,
        precedence,
        overrides,
      );
    if (override.kind === 's')
      return `(?:${nodeSource(node.subs[0], unicode, ignoreCase, keepCaps, groupNames, 0, overrides)})?`;
  }
  const op = node.op;
  if (op === OP_NO_MATCH) return '(?!)';
  if (op === OP_EMPTY) return '(?:)';
  if (op === OP_LITERAL)
    return unicode && node.codePoint === 0xfffd
      ? '[\\uFFFD\\uD800-\\uDFFF]'
      : escapeChar(node.codePoint, 0);
  if (op === OP_CLASS) return classSource(node.ranges, unicode, ignoreCase);
  if (op === OP_BEGIN_TEXT) return '^';
  if (op === OP_END_TEXT) return unicode ? '(?=$)' : '$';
  if (op === OP_BEGIN_LINE) return '(?:^|(?<=\\n))';
  if (op === OP_END_LINE) return '(?:$|(?=\\n))';
  if (op === OP_WORD_BOUNDARY) return '\\b';
  if (op === OP_NO_WORD_BOUNDARY) return '\\B';
  if (op === OP_CAPTURE) {
    if (!keepCaps)
      return nodeSource(node.subs[0], unicode, ignoreCase, 0, groupNames, precedence, overrides);
    const inner = nodeSource(node.subs[0], unicode, ignoreCase, 1, groupNames, 0, overrides),
      name = groupNames?.get(node.min);
    return name ? `(?<${name}>${inner})` : `(${inner})`;
  }
  if (op === OP_CONCAT) {
    let src = '';
    for (const sub of node.subs)
      src += nodeSource(sub, unicode, ignoreCase, keepCaps, groupNames, 1, overrides);
    return precedence >= 2 ? `(?:${src})` : src;
  }
  if (op === OP_ALTERNATE) {
    const src = node.subs
      .map((sub) => nodeSource(sub, unicode, ignoreCase, keepCaps, groupNames, 0, overrides))
      .join('|');
    return precedence >= 1 ? `(?:${src})` : src;
  }
  if (op >= OP_STAR && op <= OP_REPEAT) {
    const [min, max] = repeatBounds(node),
      sub = node.subs[0];
    if (!max && !(keepCaps && containsOp(sub, OP_CAPTURE))) return '(?:)';
    const quantifier =
        op === OP_STAR
          ? '*'
          : op === OP_PLUS
            ? '+'
            : op === OP_QUEST
              ? '?'
              : max < 0
                ? `{${min},}`
                : min === max
                  ? `{${min}}`
                  : `{${min},${max}}`,
      atom = nodeSource(sub, unicode, ignoreCase, keepCaps, groupNames, 2, overrides);
    // Let V8 check short fixed-width fields without a repetition counter.
    if (min === max && min <= 8 && sub.op === OP_CLASS && atom.length <= 8) return atom.repeat(min);
    return (
      (sub.op >= OP_STAR && sub.op <= OP_NO_WORD_BOUNDARY && sub.op !== OP_CAPTURE
        ? `(?:${atom})`
        : atom) +
      quantifier +
      (node.flags & NON_GREEDY ? '?' : '')
    );
  }
  return null;
}

function flattenCat(node, out) {
  if (node.op === OP_CONCAT) for (const sub of node.subs) flattenCat(sub, out);
  else if (node.op === OP_CAPTURE) flattenCat(node.subs[0], out);
  else out.push(node);
}

function loopsAreSeparated(re, loops, guardHead = null, guardClass = null) {
  const parts = [];
  flattenCat(re, parts);
  const loopSet = new Set(loops),
    hasLoop = (node) => loopSet.has(node) || (node.subs !== null && node.subs.some(hasLoop)),
    classesBefore = [],
    classesAfter = [];
  let prefixLength = 0,
    pastLoop = 0,
    loopIsSimple = 0;
  const addClasses = (node, into) => {
    if (node.op === OP_LITERAL || node.op === OP_CLASS) into.push(classOfNode(node));
    else if (node.op === OP_CAPTURE) addClasses(node.subs[0], into);
    else if (node.op === OP_CONCAT) for (const sub of node.subs) addClasses(sub, into);
    else if (node.op === OP_REPEAT && node.min > 0 && node.min === node.max)
      addClasses(node.subs[0], into);
    else if (
      node.op === OP_ALTERNATE &&
      node.subs.every((sub) => !canBeEmpty(sub) && maxLength(sub) <= 32)
    ) {
      const firsts = first(node, [], -1, { n: 500 });
      if (firsts.length && !hasCodePoint(firsts, END)) into.push(firsts);
    }
  };
  for (const part of parts) {
    if (!hasLoop(part)) {
      if (!pastLoop && (prefixLength += maxLength(part)) > 64) return 0;
      addClasses(part, pastLoop ? classesAfter : classesBefore);
      continue;
    }
    if (part === guardHead && !pastLoop) {
      pastLoop = loopIsSimple = 1;
      continue;
    }
    if (!loopSet.has(part)) {
      if (
        pastLoop ||
        !loops.every(
          (loop) =>
            !hasLoop(part) ||
            classesBefore.some((cls) => !rangesIntersect(cls, alphabetOf(loop.subs[0]))),
        )
      )
        return 0;
      pastLoop = loopIsSimple = 1;
      continue;
    }
    const alphabet = alphabetOf(part.subs[0]);
    if (!pastLoop) {
      if (prefixLength > 64 || !classesBefore.some((cls) => !rangesIntersect(cls, alphabet)))
        return 0;
      pastLoop = 1;
      loopIsSimple = part.subs[0].op === OP_LITERAL || part.subs[0].op === OP_CLASS;
    } else if (!(
      (guardClass &&
        (isSubclass(alphabet, guardClass) || !rangesIntersect(alphabet, guardClass))) ||
      classesBefore.some((cls) => !rangesIntersect(cls, alphabet)) ||
      (loopIsSimple && classesAfter.some((cls) => !rangesIntersect(cls, alphabet)))
    ))
      return 0;
    if ((part.op === OP_PLUS || (part.op === OP_REPEAT && part.min >= 1)) && loopIsSimple)
      classesAfter.push(alphabet);
  }
  return pastLoop;
}

function analyzeLinear(re, keepCaps, groupNames) {
  if (containsOp(re, OP_ANY_BYTE)) return null;
  const budget = { n: 20000, b: 1 },
    loops = [],
    safeLoops = new Set();
  let overrides = null,
    nestedLoop = 0,
    needsNoNewline = 0;
  const setOverride = (node, value) => (overrides ??= new Map()).set(node, value);

  const isCharThenRestOfLine = (node) => {
    const parts = [];
    flattenCat(node, parts);
    return (
      parts.length === 2 &&
      (parts[0].op === OP_LITERAL || parts[0].op === OP_CLASS) &&
      (parts[1].op === OP_STAR || parts[1].op === OP_PLUS) &&
      !(parts[1].flags & NON_GREEDY) &&
      isNotNewlineClass(parts[1].subs[0])
    );
  };

  const check = (node, follow, restAlwaysMatches, inRepeat, inBranch, depth) => {
    if (--budget.n < 0) return 0;
    const op = node.op;
    if (op <= OP_CLASS || (op >= OP_BEGIN_LINE && op <= OP_NO_WORD_BOUNDARY)) return 1;
    if (op === OP_CAPTURE)
      return keepCaps && inRepeat && inBranch
        ? 0
        : check(node.subs[0], follow, restAlwaysMatches, inRepeat, inBranch, depth);
    if (op === OP_CONCAT)
      return checkCat(node, follow, restAlwaysMatches, inRepeat, inBranch, depth);
    if (op === OP_ALTERNATE) return checkAlt(node, follow, restAlwaysMatches, inRepeat, depth);
    if (op >= OP_STAR && op <= OP_REPEAT)
      return checkRepeat(node, follow, restAlwaysMatches, inRepeat, inBranch, depth);
    return 0;
  };

  const checkCat = (node, follow, restAlwaysMatches, inRepeat, inBranch, depth) => {
    const parts = node.subs,
      count = parts.length,
      follows = new Array(count),
      restAlways = new Array(count),
      eolNext = new Array(count);
    let curFollow = follow,
      curRestAlways = restAlwaysMatches,
      curEolNext = 0;
    for (let j = count - 1; j >= 0; j--) {
      follows[j] = curFollow;
      restAlways[j] = curRestAlways;
      eolNext[j] = curEolNext;
      curEolNext = parts[j].op === OP_END_LINE && curRestAlways;
      curFollow = first(parts[j], curFollow, j ? trailingWordKind(parts[j - 1]) : -1, budget);
      curRestAlways = curRestAlways && alwaysMatches(parts[j]);
    }
    for (let j = 0; j < count; j++) {
      let partRestAlways = restAlways[j],
        part = parts[j],
        loop = part.op === OP_CAPTURE ? part.subs[0] : part;
      if (
        !partRestAlways &&
        eolNext[j] &&
        (part.op === OP_STAR || part.op === OP_PLUS) &&
        !(part.flags & NON_GREEDY) &&
        isNotNewlineClass(part.subs[0])
      )
        partRestAlways = 1;

      if (
        !inRepeat &&
        anchoredAtStart(re) &&
        parts[count - 1].op === OP_END_TEXT &&
        (loop.op === OP_PLUS || loop.op === OP_STAR) &&
        !(loop.flags & NON_GREEDY)
      ) {
        let inner = loop.subs[0];
        if (inner.op === OP_CAPTURE) inner = inner.subs[0];
        if (
          (inner.op === OP_CLASS || inner.op === OP_LITERAL) &&
          rangesIntersect(classOfNode(inner), follows[j]) &&
          j + 1 < count - 1
        ) {
          const loopClass = classOfNode(inner);
          let fits = 1,
            endsWithRestOfLine = 0;
          for (let k = j + 1; k < count - 1 && fits; k++) {
            if (parts[k].op !== OP_QUEST) fits = 0;
            else if (!rangesIntersect(loopClass, first(parts[k].subs[0], [], -1, budget))) {
              if (!check(parts[k].subs[0], follows[k], 0, 0, 1, depth)) fits = 0;
            } else if (k === count - 2 && isCharThenRestOfLine(parts[k].subs[0]))
              endsWithRestOfLine = 1;
            else fits = 0;
          }
          if (fits && endsWithRestOfLine) {
            needsNoNewline = 1;
            return 1;
          }
        }
      }
      if (!check(part, follows[j], partRestAlways, inRepeat, inBranch, depth)) return 0;
    }
    return 1;
  };

  const checkAlt = (node, follow, restAlwaysMatches, inRepeat, depth) => {
    const branches = node.subs;
    const firsts = branches.map((branch) => first(branch, follow, -1, budget));
    let disjoint = 1;
    for (let i = 0; i < branches.length && disjoint; i++)
      for (let j = 0; j < i; j++)
        if (rangesIntersect(firsts[i], firsts[j])) {
          disjoint = 0;
          break;
        }
    if (
      !disjoint &&
      (inRepeat ||
        branches.some((branch) => maxLength(branch) > 32) ||
        (budget.b *= branches.length) > 16)
    )
      return 0;
    return branches.every((branch) => check(branch, follow, restAlwaysMatches, inRepeat, 1, depth));
  };

  const checkRepeat = (node, follow, restAlwaysMatches, inRepeat, inBranch, depth) => {
    const op = node.op;
    const sub = node.subs[0];
    if (canBeEmpty(sub)) return 0;
    const [min, max] = repeatBounds(node);
    if (!max) return 1;
    if ((op === OP_PLUS || op === OP_STAR) && !(node.flags & NON_GREEDY)) {
      let inner = sub.op === OP_CAPTURE ? sub.subs[0] : sub;

      if (
        inner.op === OP_PLUS &&
        !(inner.flags & NON_GREEDY) &&
        (inner.subs[0].op === OP_LITERAL || inner.subs[0].op === OP_CLASS) &&
        ((!inRepeat && restAlwaysMatches) || !rangesIntersect(classOfNode(inner.subs[0]), follow))
      ) {
        setOverride(node, { kind: op === OP_PLUS ? 'p' : 's' });
        if (!inRepeat && restAlwaysMatches) safeLoops.add(inner);
        else loops.push(inner);
        return 1;
      }
    }
    const subFirst = first(sub, [], -1, budget);
    if (min === max)
      return (
        min <= 200 &&
        check(
          sub,
          min > 1 ? unionClasses(subFirst, follow) : follow,
          min > 1 ? 0 : restAlwaysMatches,
          inRepeat || min > 1,
          inBranch,
          depth,
        )
      );
    const noBacktrack = !inRepeat && restAlwaysMatches;
    if (
      !(noBacktrack || !rangesIntersect(subFirst, follow)) &&
      (inRepeat ||
        max < 0 ||
        max - min > 4 ||
        maxLength(sub) > 16 ||
        (budget.b *= max - min + 1) > 16)
    )
      return 0;
    if (max === 1) return check(sub, follow, restAlwaysMatches, inRepeat, 1, depth);
    const unbounded = max < 0;
    if (unbounded) {
      if (depth > 0) nestedLoop = 1;
      if (noBacktrack) safeLoops.add(node);
      else loops.push(node);
    }
    return check(
      sub,
      unionClasses(subFirst, follow),
      0,
      1,
      inBranch || !min,
      depth + (unbounded ? 1 : 0),
    );
  };
  if (!check(re, ANY_CHAR, 1, 0, 0, 0)) return null;
  const unicode = !!needsUnicodeFlag(re),
    ignoreCase = !unicode && !!canUseIgnoreCase(re);
  let nameMap = null,
    namesOk = 1;
  if (keepCaps && groupNames?.length) {
    nameMap = new Map();
    for (const [name, index] of groupNames) {
      if (!JS_IDENTIFIER.test(name)) {
        namesOk = 0;
        nameMap = null;
        break;
      }
      nameMap.set(index, name);
    }
  }

  let unanchoredOk = 0,
    guardClass = null;
  if (
    anchoredAtStart(re) ||
    (!loops.length && maxLength(re, safeLoops) <= 64) ||
    (startsWithBeginLine(re) &&
      loops.every((loop) => !hasCodePoint(alphabetOf(loop.subs[0]), 10))) ||
    (loops.length && loopsAreSeparated(re, loops))
  )
    unanchoredOk = 1;
  else if (!nestedLoop) {
    const parts = re.op === OP_CONCAT ? re.subs : [re];
    let headAt = 0,
      startsAtWordBoundary = 0,
      optionalWordChar = 0;
    if (parts[0].op === OP_WORD_BOUNDARY) {
      startsAtWordBoundary = 1;
      headAt = 1;
    }
    if (startsAtWordBoundary && parts[headAt]?.op === OP_QUEST) {
      const optSub = parts[headAt].subs[0],
        optClass = optSub.op === OP_LITERAL || optSub.op === OP_CLASS ? classOfNode(optSub) : null;
      if (optClass && isSubclass(optClass, WORD_RANGES)) {
        optionalWordChar = 1;
        headAt++;
      }
    }
    let head = parts[headAt] && uncapture(parts[headAt]);
    if (head && overrides?.get(head)?.kind === 'p') head = uncapture(head.subs[0]);
    if (head && (head.op === OP_PLUS || (head.op === OP_REPEAT && head.min >= 1 && head.max < 0))) {
      const sub = uncapture(head.subs[0]);
      if (sub.op === OP_LITERAL || (sub.op === OP_CLASS && classKind(sub.ranges) === 'u')) {
        const headClass = classOfNode(sub),
          othersOk =
            loops.every((loop) => {
              if (loop === head) return 1;
              const sub = uncapture(loop.subs[0]);
              if (sub.op === OP_LITERAL || sub.op === OP_CLASS) {
                const cls = classOfNode(sub);
                if (isSubclass(cls, headClass) || !rangesIntersect(cls, headClass)) return 1;
              }
              return !rangesIntersect(alphabetOf(sub), headClass);
            }) || loopsAreSeparated(re, loops, head, headClass);
        if (othersOk) {
          if (startsAtWordBoundary && isSubclass(headClass, WORD_RANGES)) unanchoredOk = 1;
          else if (!startsAtWordBoundary && !optionalWordChar) {
            unanchoredOk = 1;
            guardClass = headClass;
          }
        }
      }
    }
  }
  const source = nodeSource(re, unicode, ignoreCase, keepCaps, nameMap, 0, overrides);
  return !source || source.length > 32000
    ? null
    : {
        source,
        unicode,
        ignoreCase,
        unanchored: unanchoredOk,
        guard: guardClass,
        namesOk,
        singleLine: needsNoNewline,
      };
}

function makeNative(info, flags) {
  try {
    return new RegExp(
      info.guard && !flags.includes('y')
        ? `(?<!${classSource(info.guard, info.unicode, info.ignoreCase)})${info.source}`
        : info.source,
      flags + (info.ignoreCase ? 'i' : '') + (info.unicode ? 'u' : ''),
    );
  } catch {
    return null;
  }
}

function makeLineTester(node) {
  const branches = node.op === OP_ALTERNATE ? node.subs : [node],
    linearBranches = [],
    lineTests = [];
  for (const branch of branches) {
    const info = analyzeLinear(branch, 0, null);
    if (info && info.unanchored && !info.singleLine) {
      linearBranches.push(branch);
      continue;
    }
    if (branch.op !== OP_CONCAT) return null;
    const parts = branch.subs;
    let starAt = -1;
    for (let j = 1; j < parts.length - 1; j++)
      if (
        (parts[j].op === OP_STAR || parts[j].op === OP_PLUS) &&
        isNotNewlineClass(parts[j].subs[0])
      ) {
        if (starAt >= 0) return null;
        starAt = j;
      }
    if (starAt < 0) return null;
    const requireGap = parts[starAt].op === OP_PLUS,
      prefix = starAt === 1 ? parts[0] : tree(OP_CONCAT, 0, parts.slice(0, starAt)),
      right =
        starAt === parts.length - 2
          ? parts[parts.length - 1]
          : tree(OP_CONCAT, 0, parts.slice(starAt + 1));
    if (hasCodePoint(alphabetOf(prefix), 10) || hasCodePoint(alphabetOf(right), 10)) return null;
    // The gap can absorb optional trailing characters of a newline-free prefix.
    // A fixed-width remainder guarantees that the first match ends earliest.
    const left = trim(prefix, 0, 1);
    if (minLength(left) !== maxLength(left)) return null;
    const leftInfo = analyzeLinear(left, 0, null),
      rightInfo = analyzeLinear(right, 0, null);
    if (
      !leftInfo ||
      !rightInfo ||
      !leftInfo.unanchored ||
      !rightInfo.unanchored ||
      leftInfo.guard ||
      rightInfo.guard ||
      leftInfo.singleLine ||
      rightInfo.singleLine
    )
      return null;
    const leftRx = makeNative(leftInfo, 'g'),
      rightRx = makeNative(rightInfo, 'g');
    if (!leftRx || !rightRx) return null;
    lineTests.push((text) => {
      for (let from = 0, len = text.length; from <= len;) {
        leftRx.lastIndex = from;
        if (!leftRx.test(text)) return false;
        let rightFrom = leftRx.lastIndex;
        if (requireGap) {
          if (text.charCodeAt(rightFrom) === 10) {
            from = rightFrom + 1;
            continue;
          }
          rightFrom += codePointUnits(text, rightFrom);
        }
        rightRx.lastIndex = rightFrom;
        const rightMatch = rightRx.exec(text);
        if (!rightMatch) return false;
        // The right side cannot consume LF. Skip every intervening line without a
        // right match instead of searching the same suffix from each left match.
        if (rightMatch.index === rightFrom) return true;
        from = text.lastIndexOf('\n', rightMatch.index - 1) + 1;
        if (from <= rightFrom) return true;
      }
      return false;
    });
  }
  if (!lineTests.length) return null;
  let wholeRx = null;
  if (linearBranches.length) {
    const info = analyzeLinear(
      linearBranches.length === 1 ? linearBranches[0] : tree(OP_ALTERNATE, 0, linearBranches),
      0,
      null,
    );
    if (!info || !info.unanchored || info.singleLine) return null;
    wholeRx = makeNative(info, '');
    if (!wholeRx) return null;
  }
  return lineTests.length === 1
    ? wholeRx
      ? (text) => wholeRx.test(text) || lineTests[0](text)
      : lineTests[0]
    : (text) => (wholeRx !== null && wholeRx.test(text)) || lineTests.some((test) => test(text));
}

const MAX_SCRATCH = 1 << 20;
let scratchBuffer = Buffer.allocUnsafe(65536);
const getScratch = (size) =>
  scratchBuffer.length < size
    ? (scratchBuffer = Buffer.allocUnsafe(Math.min(size * 2, MAX_SCRATCH)))
    : scratchBuffer;
const ALNUM = [48, 57, 65, 90, 97, 122],
  ALNUM_FOLDED = [48, 57, 65, 90, 97, 122, 0x17f, 0x17f, 0x212a, 0x212a],
  DECLARE_N = 'const n=s.length;',
  RETURN_FALSE = 'return false;',
  RETURN_NULL = 'return null;';

const alnumTest = (code) => `((((${code}|32)-97)>>>0)<=25||((${code}-48)>>>0)<=9)`,
  wordTest = (code) => `(${alnumTest(code)}||${code}===95)`,
  spaceTest = (code) => `(${code}===32||(((${code}-9)>>>0)<=4&&${code}!==11))`;

const wordTestOf = (expr) => `(((_w=${expr})|32)-97>>>0)<=25||((_w-48)>>>0)<=9||_w===95`;

const testableByUnit = (cc, isBytes) =>
  cc.length > 0 &&
  (isBytes
    ? cc[cc.length - 1] < 128
    : isAsciiFoldClass(cc) ||
      (() => {
        const negated = negateRanges(cc);
        return isAsciiFoldClass(negated) && !hasCodePoint(negated, 0xfffd);
      })());

function classTest(code, cc, isBytes, env) {
  if (!cc.length) return '0';
  const limit = isBytes ? 256 : 0xd800;
  const rangeTest = (cls) =>
    cls.length === 2 && cls[1] < limit
      ? cls[0] === cls[1]
        ? `${code}===${cls[0]}`
        : !cls[0]
          ? `${code}<=${cls[1]}`
          : `((${code}-${cls[0]})>>>0)<=${cls[1] - cls[0]}`
      : null;
  const single = rangeTest(cc);
  if (single) return single;
  if (!isBytes && sameClass(cc, [65, 90, 97, 122, 383, 383, 8490, 8490]))
    return `((((${code}|32)-97)>>>0)<=25||${code}===383||${code}===8490)`;
  if (bothCasesOf(cc) >= 0) return `(${code}|32)===${cc[2]}`;
  if (cc.length === 4 && cc[3] < limit)
    return `((((${code}-${cc[0]})>>>0)<=${cc[1] - cc[0]})||(((${code}-${cc[2]})>>>0)<=${cc[3] - cc[2]}))`;
  if (
    cc.length === 6 &&
    cc[0] === 48 &&
    cc[1] === 57 &&
    cc[2] === 65 &&
    cc[3] === 70 &&
    cc[4] === 97 &&
    cc[5] === 102
  )
    return `(((${code}-48)>>>0)<=9||(((${code}|32)-97)>>>0)<=5)`;
  if (sameClass(cc, WORD_RANGES)) return wordTest(code);
  if (sameClass(cc, SPACE_RANGES)) return spaceTest(code);
  const tableTest = (cls, negated) => {
    const hasLongS = !isBytes && hasCodePoint(cls, 0x17f),
      hasKelvin = !isBytes && hasCodePoint(cls, 0x212a),
      slot = env.values.length;
    env.names.push(`t${slot}`);
    env.values.push(classTable(cls, 128));
    if (isBytes) return `(${code}<128&&t${slot}[${code}]===1)`;
    const cmp = negated ? '!==' : '===',
      join = negated ? '&&' : '||';
    return `(${code}<128?t${slot}[${code}]===${negated ? 0 : 1}:${hasLongS && hasKelvin ? `(${code}${cmp}383${join}${code}${cmp}8490)` : hasLongS ? `${code}${cmp}383` : hasKelvin ? `${code}${cmp}8490` : `${negated}`})`;
  };
  if (isAsciiFoldClass(cc)) return tableTest(cc, 0);
  if (!isBytes) {
    const negated = negateRanges(cc);
    if (isAsciiFoldClass(negated) && !hasCodePoint(negated, 0xfffd)) {
      const range = rangeTest(negated);
      if (range) return `!(${range})`;
      if (sameClass(negated, ALNUM) || sameClass(negated, ALNUM_FOLDED))
        return `(!${alnumTest(code)}${sameClass(negated, ALNUM_FOLDED) ? `&&${code}!==383&&${code}!==8490` : ''})`;
      if (sameClass(negated, WORD_RANGES)) return `!${wordTest(code)}`;
      if (sameClass(negated, SPACE_RANGES)) return `!${spaceTest(code)}`;
      return tableTest(negated, 1);
    }
  }
  return null;
}

// What compileStringOps returns, by kind.
const OPS_TRIM_ENDS = 1, // { trimEnds }: ^class+|class+$
  OPS_OPTIONAL_CHAR = 2, // { optional, lit }: an optional character before a required one
  OPS_SPLIT = 3, // { split }: a character with optional runs around it
  OPS_BYTES = 4, // { matchAll, replaceConst, split } over a Buffer: a class or its runs
  OPS_REPLACE = 5; // { replaceConst, replaceFn } over a string: a class or its runs

function compileStringOps(node, isBytes) {
  if (!codegenEnabled()) return null;
  if (!isBytes && node.op === OP_ALTERNATE && node.subs.length === 2) {
    const [left, right] = node.subs;
    if (
      left.op === OP_CONCAT &&
      right.op === OP_CONCAT &&
      left.subs.length === 2 &&
      right.subs.length === 2 &&
      left.subs[0].op === OP_BEGIN_TEXT &&
      right.subs[1].op === OP_END_TEXT &&
      left.subs[1].op === OP_PLUS &&
      !(left.subs[1].flags & NON_GREEDY) &&
      right.subs[0].op === OP_PLUS &&
      left.subs[1].subs[0].op === OP_CLASS &&
      right.subs[0].subs[0].op === OP_CLASS &&
      sameClass(left.subs[1].subs[0].ranges, right.subs[0].subs[0].ranges)
    ) {
      const env = { names: [], values: [] },
        test = classTest('c', left.subs[1].subs[0].ranges, 0, env),
        trimEnds =
          test &&
          compileFunction(
            's',
            `${DECLARE_N}let a=0,b=n,c;while(a<b){c=s.charCodeAt(a);if(!(${test}))break;a++;}while(b>a){c=s.charCodeAt(b-1);if(!(${test}))break;b--;}return a===0&&b===n?s:s.slice(a,b);`,
            env.names,
            env.values,
          );
      if (trimEnds) return { kind: OPS_TRIM_ENDS, trimEnds };
    }
  }
  if (
    !isBytes &&
    node.op === OP_CONCAT &&
    node.subs.length === 2 &&
    node.subs[0].op === OP_QUEST &&
    node.subs[0].subs[0].op === OP_LITERAL &&
    node.subs[1].op === OP_LITERAL &&
    node.subs[0].subs[0].codePoint < 128 &&
    node.subs[1].codePoint < 128
  )
    return {
      kind: OPS_OPTIONAL_CHAR,
      optional: fromCharCode(node.subs[0].subs[0].codePoint),
      lit: fromCharCode(node.subs[1].codePoint),
    };
  if (
    !isBytes &&
    node.op === OP_CONCAT &&
    node.subs.length === 3 &&
    node.subs[0].op === OP_STAR &&
    node.subs[2].op === OP_STAR &&
    !(node.subs[2].flags & NON_GREEDY) &&
    node.subs[1].op === OP_LITERAL &&
    node.subs[1].codePoint < 128 &&
    node.subs[0].subs[0].op === OP_CLASS &&
    node.subs[2].subs[0].op === OP_CLASS &&
    !hasCodePoint(node.subs[0].subs[0].ranges, node.subs[1].codePoint) &&
    !hasCodePoint(node.subs[2].subs[0].ranges, node.subs[1].codePoint)
  ) {
    const env = { names: [], values: [] },
      leftTest = classTest('c', node.subs[0].subs[0].ranges, 0, env),
      rightTest = classTest('c', node.subs[2].subs[0].ranges, 0, env);
    const split =
      leftTest &&
      rightTest &&
      compileFunction(
        's,m',
        `${DECLARE_N}const o=[];let a=0,c;while(a<n&&o.length<m){const k=s.indexOf(${JSON.stringify(fromCharCode(node.subs[1].codePoint))},a);if(k<0)break;let x=k;while(x>a){c=s.charCodeAt(x-1);if(!(${leftTest}))break;x--;}o.push(s.slice(a,x));let y=k+1;while(y<n){c=s.charCodeAt(y);if(!(${rightTest}))break;y++;}a=y;}if(o.length<m)o.push(s.slice(a));return o;`,
        env.names,
        env.values,
      );
    if (split) return { kind: OPS_SPLIT, split };
  }
  const isPlus = node.op === OP_PLUS && !(node.flags & NON_GREEDY),
    atom = isPlus ? node.subs[0] : node;
  if (atom.op === OP_CLASS) {
    if (testableByUnit(atom.ranges, isBytes) && (isPlus || isAsciiFoldClass(atom.ranges))) {
      const env = { names: [], values: [] },
        test = classTest('c', atom.ranges, isBytes, env);
      if (!test) return null;
      const replaceLoop = (test, inString) => {
        const read = inString ? 's.charCodeAt(i)' : 'b[i]',
          bailOnWide = inString ? 'if(c>255){ok=0;break;}' : '';
        return `const u=gB(rl<=1?n:n*rl);let w=0,h=0;const r0=rl>0?${inString ? 'rp.charCodeAt(0)' : 'rb[0]'}:0;for(let i=0;i<n;){c=${read};${bailOnWide}if(${test}){h=1;if(rl===1)u[w++]=r0;else for(let k=0;k<rl;k++)u[w++]=${inString ? 'rp.charCodeAt(k)' : 'rb[k]'};${isPlus ? `while(++i<n){c=${read};${bailOnWide}if(!(${test}))break;}${inString ? 'if(!ok)break;' : ''}` : 'i++;'}}else{u[w++]=c;i++;}}`;
      };
      const skipRun = isPlus
        ? `while(++i<n){c=${isBytes ? 'b[i]' : 's.charCodeAt(i)'};if(!(${test}))break;}`
        : 'i++;';
      if (isBytes) {
        env.names.push('co', 'gB');
        env.values.push(copyOf, getScratch);
        const matchAll = compileFunction(
          'b',
          `const n=b.length;let r=null,c;for(let i=0;i<n;){c=b[i];if(${test}){const a=i;${skipRun}if(!r)r=[co(b,a,i)];else r.push(co(b,a,i));}else i++;}return r;`,
          env.names,
          env.values,
        );
        const replaceConst = compileFunction(
          'b,rb',
          `const n=b.length,rl=rb.length;let c;${replaceLoop(test, 0)}const o=Buffer.allocUnsafeSlow(h?w:n);if(h)u.copy(o,0,0,w);else b.copy(o);return o;`,
          env.names,
          env.values,
        );
        const split = compileFunction(
          'b,m',
          `const n=b.length,o=[];let a=0,c,e=0;for(let i=0;i<n&&o.length<m;){c=b[i];if(${test}){o.push(co(b,a,i));e=1;${skipRun}a=i;}else i++;}if(o.length<m&&(a<n||e))o.push(co(b,a,n));return o.length?o:[b];`,
          env.names,
          env.values,
        );
        if (matchAll && replaceConst && split)
          return { kind: OPS_BYTES, matchAll, replaceConst, split };
      } else {
        let replaceConst = null;
        if (isAsciiFoldClass(atom.ranges)) {
          const latinEnv = { names: [...env.names, 'gB'], values: [...env.values, getScratch] },
            latinTest = classTest('c', atom.ranges, 1, latinEnv) ?? test;
          replaceConst = compileFunction(
            's,rp',
            `${DECLARE_N}const rl=rp.length;let c;if(n>=24&&rl<=4&&n*(rl||1)<=${MAX_SCRATCH}){let ok=1;for(let k=0;k<rl;k++)if(rp.charCodeAt(k)>255){ok=0;break;}if(ok){${replaceLoop(latinTest, 1)}if(ok)return h?u.latin1Slice(0,w):s;}}let o='',l=0;for(let i=0;i<n;){c=s.charCodeAt(i);if(${test}){o+=s.slice(l,i)+rp;${skipRun}l=i;}else i++;}return l===0?s:o+s.slice(l);`,
            latinEnv.names,
            latinEnv.values,
          );
        }
        const replaceFn = compileFunction(
          's,fn,fR',
          `${DECLARE_N}let o='',l=0,c,h=0,y=0;for(let i=0;i<n;){c=s.charCodeAt(i);if(${test}){h=1;const a=i;${skipRun}let r=fn.call(globalThis,s.slice(a,i),a,s),g=s.slice(l,a);${REPLACER_RESULT_CODE}o+=g+r;l=i;}else i++;}return h?${REPLACER_END_CODE}:s;`,
          env.names,
          env.values,
        );
        if (replaceConst || replaceFn) return { kind: OPS_REPLACE, replaceConst, replaceFn };
      }
    } else if (
      !isBytes &&
      isPlus &&
      !hasCodePoint(atom.ranges, 0xfffd) &&
      !rangesIntersect(atom.ranges, [0xd800, 0xdfff])
    ) {
      const cls = atom.ranges,
        pages = new Array(256).fill(null),
        makePage = (page) => {
          const table = new Uint8Array(256),
            base = page << 8;
          for (let j = 0; j < 256; j++) if (hasCodePoint(cls, base + j)) table[j] = 1;
          return (pages[page] = table);
        };
      makePage(0);
      const unitsAt = (text, at, len) => {
        const code = text.charCodeAt(at);
        if (code < 256) return pages[0][code];
        if (code < 0xd800 || code >= 0xe000)
          return (pages[code >> 8] ?? makePage(code >> 8))[code & 255];
        if (code < 0xdc00 && at + 1 < len) {
          const low = text.charCodeAt(at + 1);
          if (low >= 0xdc00 && low < 0xe000)
            return hasCodePoint(cls, ((code - 0xd800) << 10) + low - 0xdc00 + 0x10000) ? 2 : 0;
        }
        return 0;
      };
      return {
        kind: OPS_REPLACE,
        replaceFn: null,
        replaceConst: (text, replacement) => {
          const len = text.length;
          let out = '',
            copied = 0;
          for (let i = 0; i < len;) {
            let units = unitsAt(text, i, len);
            if (units) {
              out += text.slice(copied, i) + replacement;
              i += units;
              while (i < len && (units = unitsAt(text, i, len))) i += units;
              copied = i;
            } else {
              const code = text.charCodeAt(i);
              i +=
                code >= 0xd800 &&
                code < 0xdc00 &&
                i + 1 < len &&
                (text.charCodeAt(i + 1) & 0xfc00) === 0xdc00
                  ? 2
                  : 1;
            }
          }
          return copied === 0 ? text : out + text.slice(copied);
        },
      };
    }
  }
  return null;
}

function repeatRun(node) {
  const parts = node.op === OP_CONCAT ? node.subs : [node];
  let from = 0,
    to = parts.length - 1,
    wordLeft = 0,
    wordRight = 0,
    captured = 0;
  if (parts[from]?.op === OP_WORD_BOUNDARY) {
    wordLeft = 1;
    from++;
  }
  if (to >= from && parts[to]?.op === OP_WORD_BOUNDARY) {
    wordRight = 1;
    to--;
  }
  if (from !== to) return null;
  let repeat = parts[from];
  if (repeat.op === OP_CAPTURE) {
    captured = 1;
    repeat = repeat.subs[0];
  }
  if (repeat.op !== OP_REPEAT || repeat.min < 2) return null;
  const sub = repeat.subs[0];
  if (sub.op !== OP_CLASS && sub.op !== OP_LITERAL) return null;
  const cls = classOfNode(sub);
  if (
    repeat.min < 4 &&
    (wordLeft ||
      wordRight ||
      isAsciiFoldClass(cls) ||
      !testableByUnit(cls, 0) ||
      repeat.max >= 0 ||
      repeat.flags & NON_GREEDY)
  )
    return null;
  if ((wordLeft || wordRight) && !isSubclass(cls, WORD_RANGES)) return null;
  return {
    cls,
    min: repeat.min,
    max: repeat.max,
    wordLeft,
    wordRight,
    lazy: (repeat.flags & NON_GREEDY) !== 0,
    captured,
  };
}
const countCodePoints = (text, from, to) => {
  let count = 0;
  for (let k = from; k < to; k++) {
    count++;
    if (
      (text.charCodeAt(k) & 0xfc00) === 0xd800 &&
      k + 1 < to &&
      (text.charCodeAt(k + 1) & 0xfc00) === 0xdc00
    )
      k++;
  }
  return count;
};

function makeRunScanner(cls, min, max, wordLeft, wordRight, lazy) {
  if (isAllBut(cls, 10) && !wordLeft && !wordRight) {
    const test = (text) => {
      const len = text.length;
      let lineStart = 0,
        lineEnd;
      while ((lineEnd = text.indexOf('\n', lineStart)) >= 0) {
        if (
          lineEnd - lineStart >= min &&
          (lineEnd - lineStart >= min * 2 || countCodePoints(text, lineStart, lineEnd) >= min)
        )
          return true;
        lineStart = lineEnd + 1;
      }
      return (
        len - lineStart >= min &&
        (len - lineStart >= min * 2 || countCodePoints(text, lineStart, len) >= min)
      );
    };
    return { test, testOnly: 1 };
  }
  const notAscii = !isAsciiFoldClass(cls) && testableByUnit(cls, 0);
  // A unit limit could split a surrogate pair. Use the code-point matcher instead.
  if (notAscii && (lazy || max >= 0)) return null;
  if (!notAscii && (classKind(cls) !== 'u' || cls[cls.length - 1] >= 256)) return null;
  const asciiOnly = !notAscii && cls[cls.length - 1] < 128;
  const generate = (isBytes, mode) => {
    const env = { names: [], values: [] },
      read = (at) => (isBytes ? `s[${at}]` : `s.charCodeAt(${at})`);
    const test = classTest('c', cls, isBytes, env);
    if (!test) return null;
    const unroll = min >= 8 ? 8 : 4;
    let unrolled = `const nu=n-${min * (unroll - 1)};for(;q<nu;){c=${read('q')};`;
    for (let k = 1; k < unroll; k++) unrolled += `if(!(${test})){c=${read(`q+${min * k}`)};`;
    unrolled += `if(!(${test})){q+=${min * unroll};continue;}q+=${min * (unroll - 1)};`;
    for (let k = unroll - 2; k >= 1; k--) unrolled += `}else q+=${min * k};`;
    unrolled += '}';
    const countCheck = notAscii
      ? `let _l=b-a;if(_h&&_l>=${min}&&_l<${min * 2}){let _cp=0;for(let _k=a;_k<b;_k++){_cp++;if((s.charCodeAt(_k)&0xfc00)===0xd800&&_k+1<b&&(s.charCodeAt(_k+1)&0xfc00)===0xdc00)_k++;}_l=_cp;}if(_l<${min}){q=b+${min};continue;}`
      : '';
    // Global searches resume at the end of the previous match. Do not scan
    // the rest of a long run again for every fixed-width or lazy match.
    // For a boolean test a full single-unit window suffices unless the
    // right boundary still has to be checked.
    const isTest = mode === 't',
      testWindow = isTest && !notAscii && !wordRight,
      limit = wordRight ? -1 : lazy || testWindow ? min : max;
    const rejectLeft =
      wordLeft && limit >= 0
        ? `if(a>0&&(${wordTestOf(read('a-1'))})){while(b<n){c=${read('b')};if(!(${test}))break;b++;}q=b+${min};continue;}`
        : '';
    const rightBoundary = wordRight
      ? `||(b<n&&(${wordTestOf(read('b'))}))${wordLeft && max >= 0 ? `||b-a>${max}` : ''}`
      : '';
    const leftBoundary = wordLeft && limit < 0 ? `||(a>0&&(${wordTestOf(read('a-1'))}))` : '';
    // q is the earliest possible last character of a minimum-length run.
    // A miss at a-1 rules out every end before a+min-1. Only extend to the
    // right after the window passes. Wide classes still need to count code points.
    const backwards = notAscii
      ? `let _h=c>=0xd800?1:0;while(a>p){c=${read('a-1')};if(!(${test}))break;if(c>=0xd800)_h=1;a--;}`
      : `while(a>q-${min - 1}){c=${read('a-1')};if(!(${test}))break;a--;}if(a>q-${min - 1}){q=a+${min - 1};continue;}`;
    const onCandidate = (onHit) => {
      const window = `let a=q,b=q+1;${backwards}${rejectLeft}`;
      if (testWindow) return window + onHit;
      return `${window}while(b<n${limit >= 0 ? `&&b-a<${limit}` : ''}){c=${read('b')};if(!(${test}))break;${notAscii ? 'if(c>=0xd800)_h=1;' : ''}b++;}${countCheck}if(b-a<${min}${leftBoundary}${rightBoundary}){q=b+${min};continue;}${onHit}`;
    };
    const startExpr = wordRight && !wordLeft && max >= 0 ? `Math.max(a,b-${max})` : 'a',
      decl = `${DECLARE_N}let c${wordLeft || wordRight ? ',_w' : ''}`;
    const onHit = isTest ? 'return true;' : `return[${startExpr},b];`;
    return compileFunction(
      isTest ? 's' : 's,p=0',
      `${decl}${isTest ? ',p=0' : ''},q=p+${min - 1};${unrolled}${onCandidate(onHit)}}for(;q<n;){c=${read('q')};if(!(${test})){q+=${min};continue;}${onCandidate(onHit)}}return ${isTest ? 'false' : 'null'};`,
      env.names,
      env.values,
    );
  };
  const find = generate(0, 'f');
  return find
    ? { find, test: generate(0, 't'), findBytes: asciiOnly ? generate(1, 'f') : null, testOnly: 0 }
    : null;
}

function makeShiftAndScanner(node) {
  const parts = node.op === OP_CONCAT ? node.subs : [node];
  let masks = null,
    width = 0,
    hasClass = 0;
  for (const part of parts) {
    const repeated = part.op === OP_REPEAT && part.min === part.max,
      atom = repeated ? part.subs[0] : part;
    if (
      (atom.op !== OP_LITERAL && atom.op !== OP_CLASS) ||
      (atom.op === OP_LITERAL && charFrequency(atom.codePoint) <= 30)
    )
      return null;
    const cls = classOfNode(atom);
    if (cls[cls.length - 1] >= 128) return null;
    if (cls.length > 2 || cls[0] !== cls[1]) hasClass = 1;
    masks ??= new Int32Array(128);
    for (let k = repeated ? part.min : 1; k > 0; k--, width++) {
      if (width > 30) return null;
      for (let i = 0; i < cls.length; i += 2)
        for (let code = cls[i]; code <= cls[i + 1]; code++) masks[code] |= 1 << width;
    }
  }
  if (width < 2 || !hasClass || caseInsensitiveLiteral(node)) return null;
  const lastBit = 1 << (width - 1);
  const find = (text, from) => {
    let state = 0;
    for (let i = from, len = text.length; i < len; i++) {
      const code = text.charCodeAt(i);
      state = ((state << 1) | 1) & (code < 128 ? masks[code] : 0);
      if (state & lastBit) return [i - width + 1, i + 1];
    }
    return null;
  };
  return { find, test: (text) => find(text, 0) !== null, findBytes: null, testOnly: 0 };
}

function makeRunFinder(node, testOnly) {
  let inner = node;
  if (inner.op === OP_CAPTURE && testOnly) inner = inner.subs[0];
  if (testOnly && inner.op === OP_ALTERNATE && inner.subs.length >= 2) {
    let cls = null,
      min = Infinity;
    for (const branch of inner.subs) {
      const run = repeatRun(branch);
      if (!run || run.wordLeft || run.wordRight || run.min < 4) {
        cls = null;
        break;
      }
      if (!cls) cls = run.cls;
      else if (!sameClass(cls, run.cls)) {
        cls = null;
        break;
      }
      if (run.min < min) min = run.min;
    }
    if (cls) return makeRunScanner(cls, min, -1, 0, 0, 0);
  }
  const run = repeatRun(inner);
  return !run
    ? testOnly
      ? null
      : makeShiftAndScanner(inner)
    : run.captured && !testOnly
      ? null
      : makeRunScanner(run.cls, run.min, run.max, run.wordLeft, run.wordRight, run.lazy);
}

const OPEN_MARK = 90,
  CLOSE_MARK = 91;
const withoutMarks = (list) =>
  list.filter((token) => token.op !== OPEN_MARK && token.op !== CLOSE_MARK);
function tokenize(node, out, keepCaps) {
  if (node.op === OP_CONCAT) for (const sub of node.subs) tokenize(sub, out, keepCaps);
  else if (node.op === OP_CAPTURE) {
    if (keepCaps) out.push({ op: OPEN_MARK, min: node.min });
    tokenize(node.subs[0], out, keepCaps);
    if (keepCaps) out.push({ op: CLOSE_MARK, min: node.min });
  } else if (
    node.op === OP_REPEAT &&
    node.min === node.max &&
    node.min >= 2 &&
    node.min <= 4 &&
    node.subs[0].op === OP_CONCAT &&
    !containsOp(node.subs[0], OP_CAPTURE)
  ) {
    for (let k = 0; k < node.min; k++) tokenize(node.subs[0], out, keepCaps);
  } else out.push(node);
}

const returnMatchCode = (groupCount, groupNames, startVar, endVar, isBytes) => {
  const sliceCode = (from, to) => (isBytes ? `co(s,${from},${to})` : `s.slice(${from},${to})`),
    items = [sliceCode(startVar, endVar)];
  for (let k = 1; k <= groupCount; k++) items.push(sliceCode(`a${k}`, `b${k}`));
  const groups = !groupNames?.length
    ? 'undefined'
    : `{__proto__:null,${groupNames.map(([name, index]) => (name !== '__proto__' && JS_IDENTIFIER.test(name) ? `${name}:r[${index}]` : `[${JSON.stringify(name)}]:r[${index}]`)).join(',')}}`;
  return `const r=[${items.join(',')}];r.index=${startVar};r.input=s;r.groups=${groups};return r;`;
};

function sequenceCode(
  tokens,
  backward,
  pos,
  failCode,
  env,
  isBytes,
  keepCaps,
  pivotCode,
  aroundPivot,
) {
  const read = (at) => (isBytes ? `s[${at}]` : `s.charCodeAt(${at})`),
    limit = isBytes ? 256 : 0xd800;
  const stepCode = (test) =>
    backward
      ? `if(${pos}<=p){${failCode}}c=${read(pos + '-1')};if(!(${test})){${failCode}}${pos}--;`
      : `if(${pos}>=n){${failCode}}c=${read(pos)};if(!(${test})){${failCode}}${pos}++;`;
  let code = '',
    minLen = 0,
    unboundedLoops = 0,
    usesWordTemp = 0,
    firstTest = null,
    prevClass = null;
  for (let k = 0; k < tokens.length; k++) {
    const token = tokens[k],
      rest = withoutMarks(tokens.slice(k + 1));
    if (token.op === OPEN_MARK || token.op === CLOSE_MARK) {
      code += `${token.op === OPEN_MARK ? 'a' : 'b'}${token.min}=${pos};`;
      continue;
    }
    if (
      !backward &&
      !isBytes &&
      aroundPivot &&
      token.op === OP_STAR &&
      !(token.flags & NON_GREEDY) &&
      token.subs[0].op === OP_CLASS &&
      rest.length === 1 &&
      rest[0].op === OP_LITERAL &&
      rest[0].codePoint < 128
    ) {
      const stop = rest[0].codePoint,
        negated = negateRanges(token.subs[0].ranges);
      if (negated.length === 2 && negated[0] === stop && negated[1] === stop) {
        // A missing final delimiter rules out all later pivots, too.
        code += `const _d${k}=s.indexOf(${JSON.stringify(fromCharCode(stop))},${pos});if(_d${k}<0)break pivots;${pos}=_d${k};`;
        continue;
      }
    }
    if (token.op === OP_LITERAL && token.codePoint < limit) {
      code += backward
        ? `if(${pos}<=p||${read(pos + '-1')}!==${token.codePoint}){${failCode}}${pos}--;`
        : `if(${pos}>=n||${read(pos)}!==${token.codePoint}){${failCode}}${pos}++;`;
      prevClass = [token.codePoint, token.codePoint];
      minLen++;
      continue;
    }
    if (
      token.op === OP_CLASS &&
      (isBytes ? token.ranges[token.ranges.length - 1] < 128 : isAsciiFoldClass(token.ranges))
    ) {
      const test = classTest('c', token.ranges, isBytes, env);
      if (!test) return null;
      if (!backward && !k) firstTest = test;
      code += stepCode(test);
      prevClass = token.ranges;
      minLen++;
      continue;
    }
    if (aroundPivot && token.op === OP_WORD_BOUNDARY && (!backward || !rest.length)) {
      usesWordTemp = 1;
      code += `if((${pos}>0&&(${wordTestOf(read(pos + '-1'))}))===(${pos}<n&&(${wordTestOf(read(pos))}))){${failCode}}`;
      continue;
    }
    if (
      aroundPivot &&
      backward &&
      token.op === OP_QUEST &&
      token.subs[0].op === OP_LITERAL &&
      token.subs[0].codePoint < 128 &&
      (!rest.length ||
        (rest.length === 1 &&
          rest[0].op === OP_WORD_BOUNDARY &&
          k === 0 &&
          isWordChar(pivotCode) &&
          isWordChar(token.subs[0].codePoint)))
    ) {
      code += `if(${pos}>p&&${read(pos + '-1')}===${token.subs[0].codePoint})${pos}--;`;
      continue;
    }
    if (
      (token.op === OP_PLUS || token.op === OP_STAR || token.op === OP_REPEAT) &&
      !(token.flags & NON_GREEDY)
    ) {
      let sub = token.subs[0],
        capIndex = 0;
      if (!aroundPivot && backward && sub.op === OP_CAPTURE) {
        capIndex = sub.min;
        sub = sub.subs[0];
      }
      if (sub.op !== OP_CLASS && sub.op !== OP_LITERAL) return null;
      const cls = classOfNode(sub),
        [min, max] = repeatBounds(token),
        adjacent = backward
          ? rest.length
            ? last(tree(OP_CONCAT, 0, rest.slice().reverse()), [], { n: 200 })
            : []
          : rest.length
            ? first(tree(OP_CONCAT, 0, rest), ANY_CHAR, trailingWordKind(token), { n: 200 })
            : [];
      // A shorter run may expose a word boundary that the longest run misses.
      if (
        backward &&
        min !== max &&
        rest.some((part) => part.op === OP_WORD_BOUNDARY) &&
        rest.every(canBeEmpty) &&
        (!min || trailingWordKind(sub) < 0)
      )
        return null;
      const ok = backward
        ? (!aroundPivot || !(max < 0 && ++unboundedLoops > 1)) &&
          (aroundPivot || !prevClass || !rangesIntersect(cls, prevClass)) &&
          (!rest.length || !rangesIntersect(cls, adjacent))
        : (!rest.length || !rangesIntersect(cls, adjacent)) &&
          !(max < 0 && (++unboundedLoops > 2 || (rest.length && hasCodePoint(cls, pivotCode))));
      const test =
        ok &&
        testableByUnit(cls, isBytes) &&
        (isBytes || !(min > 1 || max > 0) || isAsciiFoldClass(cls))
          ? classTest('c', cls, isBytes, env)
          : null;
      if (!test) return null;
      if (capIndex && keepCaps) {
        // The last iteration must exist and occupy exactly one unit.
        if (!min || (!isBytes && !isAsciiFoldClass(cls))) return null;
        code += `b${capIndex}=${pos};a${capIndex}=${pos}-1;`;
      }
      if (!backward && !k && min >= 1) firstTest = test;
      if (min === max && min <= 6 && !capIndex) {
        if (backward && aroundPivot) code += `if(${pos}-${min}<p){${failCode}}`;
        for (let k = 0; k < min; k++)
          code +=
            backward && aroundPivot
              ? `c=${read('--' + pos)};if(!(${test})){${failCode}}`
              : stepCode(test);
      } else {
        code += backward
          ? `const e${k}=${pos};while(${pos}>p${max > 0 ? `&&e${k}-${pos}<${max}` : ''}){c=${read(pos + '-1')};if(!(${test}))break;${pos}--;}${min > 0 ? `if(e${k}-${pos}<${min}){${failCode}}` : ''}`
          : `let s${k}=${pos};while(${pos}<n${max > 0 ? `&&${pos}-s${k}<${max}` : ''}){c=${read(pos)};if(!(${test}))break;${pos}++;}${min > 0 ? `if(${pos}-s${k}<${min}){${failCode}}` : ''}`;
      }
      prevClass = cls;
      minLen += min;
      continue;
    }
    return null;
  }
  return { code, minLen, usesWordTemp, firstTest };
}

// What compileMatcherJS returns, by kind. A match is the array that exec() gives its caller.
const JS_FIND_AT_END = 1, // { test, find }: the pattern ends at $; find returns the start or -1
  JS_EXEC_AT_END = 2, // { exec }: the same with groups; exec returns a match or null
  JS_BOUNDS = 3, // { find }: find returns [start, end] or null
  JS_PIVOT = 4, // { test, find, replaceConst }: around a required literal; find as above
  JS_PIVOT_EXEC = 5, // { exec, makeReplace, replaceFn }: the same with groups; exec as above
  JS_TEST = 6; // { test }

function compileMatcherJS(re, groupCount, isBytes, groupNames = [], withPivot = 0) {
  if (
    !codegenEnabled() ||
    containsOp(re, OP_ANY_BYTE) ||
    containsOp(re, OP_BEGIN_LINE) ||
    containsOp(re, OP_END_LINE) ||
    containsOp(re, OP_NO_WORD_BOUNDARY)
  )
    return null;
  const keepCaps = groupCount > 0,
    tokens = [];
  tokenize(re, tokens, keepCaps);
  // Avoid quadratic suffix analysis and giant generated functions for long patterns.
  if (tokens.length > 256) return null;
  const capsDecl = keepCaps
    ? `let ${Array.from({ length: groupCount }, (_, k) => `a${k + 1}=-1,b${k + 1}=-1`).join(',')};`
    : '';
  if (tokens[tokens.length - 1].op === OP_END_TEXT && tokens[0].op !== OP_BEGIN_TEXT) {
    const found = compileEndAnchored(tokens, groupCount, groupNames, isBytes, capsDecl);
    if (found) return found;
  }
  if (!isBytes && !keepCaps) {
    const found = compileTextShapes(re, tokens);
    if (found) return found;
  }
  if (withPivot && !anchoredAtStart(re) && !anchoredAtEnd(re))
    return compileAroundPivot(tokens, groupCount, groupNames, isBytes, capsDecl);
  return null;
}

function compileEndAnchored(tokens, groupCount, groupNames, isBytes, capsDecl) {
  const keepCaps = groupCount > 0;
  const env = { names: [], values: [] };
  if (isBytes && keepCaps) {
    env.names.push('co');
    env.values.push(copyOf);
  }
  const seq = sequenceCode(
    tokens.slice(0, -1).reverse(),
    1,
    'i',
    RETURN_NULL,
    env,
    isBytes,
    keepCaps,
    -1,
    0,
  );
  if (seq) {
    if (!keepCaps) {
      const find = compileFunction(
        's,p=0',
        `let i=s.length,c;${seq.code.replaceAll(RETURN_NULL, 'return -1;')}return i;`,
        env.names,
        env.values,
      );
      if (find)
        return { kind: JS_FIND_AT_END, test: (text, from = 0) => find(text, from) >= 0, find };
    } else {
      const exec = compileFunction(
        's,p=0',
        `${DECLARE_N}let i=n,c;${capsDecl}${seq.code}${returnMatchCode(groupCount, groupNames, 'i', 'n', isBytes)}`,
        env.names,
        env.values,
      );
      if (exec) return { kind: JS_EXEC_AT_END, exec };
    }
  }
  if (
    !isBytes &&
    !keepCaps &&
    tokens.length === 3 &&
    tokens[0].op === OP_CLASS &&
    tokens[1].op === OP_PLUS &&
    tokens[1].subs[0].op === OP_CLASS &&
    isAsciiFoldClass(tokens[0].ranges) &&
    isAsciiFoldClass(tokens[1].subs[0].ranges) &&
    isSubclass(tokens[0].ranges, tokens[1].subs[0].ranges)
  ) {
    const env = { names: [], values: [] },
      firstTest = classTest('c', tokens[0].ranges, 0, env),
      loopTest = classTest('c', tokens[1].subs[0].ranges, 0, env);
    const test =
      firstTest &&
      loopTest &&
      compileFunction(
        's',
        `${DECLARE_N}if(n<2)${RETURN_FALSE}let c=s.charCodeAt(n-1);if(!(${loopTest}))${RETURN_FALSE}for(let i=n-2;i>=0;i--){c=s.charCodeAt(i);if(${firstTest})return true;if(!(${loopTest}))${RETURN_FALSE}}${RETURN_FALSE}`,
        env.names,
        env.values,
      );
    if (test) return { kind: JS_TEST, test };
  }
  return null;
}

function compileTextShapes(re, tokens) {
  if (tokens.length === 3) {
    if (
      (tokens[0].op === OP_STAR || tokens[0].op === OP_PLUS) &&
      !(tokens[0].flags & NON_GREEDY) &&
      tokens[0].subs[0].op === OP_CLASS &&
      tokens[1].op === OP_LITERAL &&
      tokens[1].codePoint < 128 &&
      tokens[2].op === OP_REPEAT &&
      tokens[2].min === tokens[2].max &&
      tokens[2].min >= 2 &&
      tokens[2].min <= 64 &&
      tokens[2].subs[0].op === OP_CLASS &&
      sameClass(tokens[0].subs[0].ranges, tokens[2].subs[0].ranges) &&
      hasCodePoint(tokens[0].subs[0].ranges, tokens[1].codePoint) &&
      isAsciiFoldClass(tokens[0].subs[0].ranges)
    ) {
      const env = { names: [], values: [] },
        test = classTest('c', tokens[0].subs[0].ranges, 0, env),
        count = tokens[2].min,
        plusExtra = tokens[0].op === OP_PLUS ? 1 : 0;
      const find =
        test &&
        compileFunction(
          's,p=0',
          `${DECLARE_N}const n4=n-3;let i=p,c;while(i<n){c=s.charCodeAt(i);if(!(${test})){i++;continue;}const r0=i;i++;while(i<n4){c=s.charCodeAt(i);if(!(${test}))break;c=s.charCodeAt(i+1);if(!(${test})){i++;break;}c=s.charCodeAt(i+2);if(!(${test})){i+=2;break;}c=s.charCodeAt(i+3);if(!(${test})){i+=3;break;}i+=4;}while(i<n){c=s.charCodeAt(i);if(!(${test}))break;i++;}for(let h=i-${count + 1};h>=r0+${plusExtra};h--)if(s.charCodeAt(h)===${tokens[1].codePoint})return[r0,h+${count + 1}];}${RETURN_NULL}`,
          env.names,
          env.values,
        );
      if (find) return { kind: JS_BOUNDS, find };
    }
    if (
      !anchoredAtStart(re) &&
      !anchoredAtEnd(re) &&
      tokens[2].op === OP_LITERAL &&
      tokens[2].codePoint < 128 &&
      tokens[1].op === OP_PLUS &&
      tokens[1].subs[0].op === OP_CLASS &&
      tokens[0].op === OP_REPEAT &&
      tokens[0].min >= 2 &&
      tokens[0].max >= tokens[0].min &&
      tokens[0].subs[0].op === OP_CONCAT &&
      tokens[0].subs[0].subs.length === 2
    ) {
      const [wordPart, gapPart] = tokens[0].subs[0].subs;
      if (
        wordPart.op === OP_PLUS &&
        gapPart.op === OP_PLUS &&
        wordPart.subs[0].op === OP_CLASS &&
        gapPart.subs[0].op === OP_CLASS &&
        !rangesIntersect(wordPart.subs[0].ranges, gapPart.subs[0].ranges) &&
        !hasCodePoint(wordPart.subs[0].ranges, tokens[2].codePoint) &&
        !hasCodePoint(gapPart.subs[0].ranges, tokens[2].codePoint) &&
        sameClass(wordPart.subs[0].ranges, tokens[1].subs[0].ranges)
      ) {
        const env = { names: [], values: [] },
          wordTest = classTest('c', wordPart.subs[0].ranges, 0, env),
          gapTest = classTest('c', gapPart.subs[0].ranges, 0, env);
        const find =
          wordTest &&
          gapTest &&
          compileFunction(
            's,p=0',
            `${DECLARE_N}let c;for(let d=p;(d=s.indexOf(${JSON.stringify(fromCharCode(tokens[2].codePoint))},d))>=0;d++){let q=d;while(q>p){c=s.charCodeAt(q-1);if(!(${wordTest}))break;q--;}if(q===d)continue;let ct=0;while(ct<${tokens[0].max}&&q>p){let sp=q;while(sp>p){c=s.charCodeAt(sp-1);if(!(${gapTest}))break;sp--;}if(sp===q)break;let wp=sp;while(wp>p){c=s.charCodeAt(wp-1);if(!(${wordTest}))break;wp--;}if(wp===sp)break;q=wp;ct++;}if(ct>=${tokens[0].min})return[q,d+1];}${RETURN_NULL}`,
            env.names,
            env.values,
          );
        if (find) return { kind: JS_BOUNDS, find };
      }
    }
  }
  if (!anchoredAtStart(re) && !anchoredAtEnd(re)) {
    if (
      tokens.length === 2 &&
      tokens[0].op === OP_CLASS &&
      tokens[1].op === OP_CLASS &&
      isAsciiFoldClass(tokens[0].ranges) &&
      isAsciiFoldClass(tokens[1].ranges) &&
      !rangesIntersect(tokens[0].ranges, tokens[1].ranges) &&
      tokens[1].ranges.length === 2 &&
      tokens[1].ranges[1] - tokens[1].ranges[0] <= 12 &&
      tokens[0].ranges.length >= 4
    ) {
      // Every adjacent pair has one odd index. The classes are disjoint,
      // so the odd character tells us which neighbor (if any) to check.
      const env = { names: [], values: [] },
        firstTest = classTest('c', tokens[0].ranges, 0, env),
        secondTest = classTest('c', tokens[1].ranges, 0, env);
      const test =
        firstTest &&
        secondTest &&
        compileFunction(
          's',
          `${DECLARE_N}let c;for(let i=1;i<n;i+=2){c=s.charCodeAt(i);if(${firstTest}){if(i+1===n)break;c=s.charCodeAt(i+1);if(${secondTest})return true;}else if(${secondTest}){c=s.charCodeAt(i-1);if(${firstTest})return true;}}${RETURN_FALSE}`,
          env.names,
          env.values,
        );
      if (test) return { kind: JS_TEST, test };
    }
    if (
      tokens.length === 5 &&
      tokens[0].op === OP_CLASS &&
      tokens[1].op === OP_CLASS &&
      tokens[2].op === OP_PLUS &&
      tokens[2].subs[0].op === OP_CLASS &&
      tokens[3].op === OP_CLASS &&
      tokens[4].op === OP_CLASS &&
      sameClass(tokens[0].ranges, tokens[2].subs[0].ranges) &&
      sameClass(tokens[0].ranges, tokens[4].ranges) &&
      sameClass(tokens[1].ranges, tokens[3].ranges) &&
      !rangesIntersect(tokens[0].ranges, tokens[1].ranges) &&
      isAsciiFoldClass(tokens[0].ranges) &&
      isAsciiFoldClass(tokens[1].ranges)
    ) {
      const env = { names: [], values: [] },
        outerTest = classTest('c', tokens[0].ranges, 0, env),
        innerTest = classTest('c', tokens[1].ranges, 0, env);
      const test =
        outerTest &&
        innerTest &&
        compileFunction(
          's',
          `${DECLARE_N}const lm=n-3;let c;for(let i=1;i<lm;i++){c=s.charCodeAt(i);if(!(${innerTest}))continue;c=s.charCodeAt(i-1);if(!(${outerTest}))continue;c=s.charCodeAt(i+1);if(!(${outerTest}))continue;let j=i+2;while(j<n){c=s.charCodeAt(j);if(!(${outerTest}))break;j++;}if(j+1<n){c=s.charCodeAt(j);if(${innerTest}){c=s.charCodeAt(j+1);if(${outerTest})return true;}}i=j;}${RETURN_FALSE}`,
          env.names,
          env.values,
        );
      if (test) return { kind: JS_TEST, test };
    }
  }
  return null;
}

function compileAroundPivot(tokens, groupCount, groupNames, isBytes, capsDecl) {
  const keepCaps = groupCount > 0;
  const runs = [],
    limit = isBytes ? 256 : 0xd800,
    read = (at) => (isBytes ? `s[${at}]` : `s.charCodeAt(${at})`);
  for (let i = 0; i < tokens.length;) {
    if (tokens[i].op === OP_LITERAL && tokens[i].codePoint < limit) {
      let j = i,
        text = '',
        marks = [];
      while (j < tokens.length) {
        if (tokens[j].op === OP_LITERAL && tokens[j].codePoint < limit) {
          text += fromCharCode(tokens[j].codePoint);
          j++;
        } else if (
          (tokens[j].op === OPEN_MARK || tokens[j].op === CLOSE_MARK) &&
          j + 1 < tokens.length &&
          tokens[j + 1].op === OP_LITERAL &&
          tokens[j + 1].codePoint < limit
        ) {
          marks.push([tokens[j].op, tokens[j].min, text.length]);
          j++;
        } else break;
      }
      runs.push({ text, start: i, end: j, marks });
      i = j;
      continue;
    }
    i++;
  }
  runs.sort((a, b) => (betterPivot(a.text, b.text) ? -1 : 1));
  for (const run of runs) {
    const before = tokens.slice(0, run.start),
      after = tokens.slice(run.end),
      beforePlain = withoutMarks(before),
      afterPlain = withoutMarks(after);
    if (!beforePlain.length && (!keepCaps || !afterPlain.length)) continue;
    const pivotCode = charCodeAt(run.text, 0);
    if (beforePlain.length && hasCodePoint(alphabetOf(tree(OP_CONCAT, 0, beforePlain)), pivotCode))
      continue;
    const env = { names: [], values: [] };
    if (isBytes && keepCaps) {
      env.names.push('co');
      env.values.push(copyOf);
    }
    let markCode = '';
    for (const [mark, index, offset] of run.marks)
      markCode += `${mark === OPEN_MARK ? 'a' : 'b'}${index}=a+${offset};`;
    const beforeSeq = sequenceCode(
      before.slice().reverse(),
      1,
      'b',
      'ok=0;break;',
      env,
      isBytes,
      keepCaps,
      pivotCode,
      1,
    );
    if (!beforeSeq) continue;
    const afterSeq = sequenceCode(
      after,
      0,
      'i',
      'ok=0;break;',
      env,
      isBytes,
      keepCaps,
      pivotCode,
      1,
    );
    if (!afterSeq) continue;
    const pivotLen = run.text.length,
      searchExpr = isBytes
        ? pivotLen === 1
          ? `s.indexOf(${pivotCode},a)`
          : (env.names.push('fL'), env.values.push(makeByteFinder(run.text)), 'fL(s,a)')
        : pivotLen === 1
          ? `s.charCodeAt(a)===${pivotCode}?a:s.indexOf(${JSON.stringify(run.text)},a+1)`
          : `s.indexOf(${JSON.stringify(run.text)},a)`;
    const precheck =
      afterSeq.firstTest && pivotLen === 1
        ? `if(a+1>=n)break;c=${read('a+1')};if(!(${afterSeq.firstTest})){a++;continue;}`
        : '';
    const loopCode = (decls, onMatch, onEnd) =>
      `${DECLARE_N}let c${beforeSeq.usesWordTemp || afterSeq.usesWordTemp ? ',_w' : ''}${decls};pivots:for(let a=p+${beforeSeq.minLen};a<n;){a=${searchExpr};if(a<0)break;${precheck}let ok=1,b=a,i=a+${pivotLen};${capsDecl}${markCode}do{${beforeSeq.code}${afterSeq.code}}while(0);if(ok){${onMatch}}else a++;}${onEnd}`;
    if (!keepCaps) {
      const test = compileFunction(
          's',
          loopCode(',p=0', 'return true;', RETURN_FALSE),
          env.names,
          env.values,
        ),
        find = compileFunction(
          's,p=0',
          loopCode('', 'return[b,i];', RETURN_NULL),
          env.names,
          env.values,
        );
      const replaceConst = !isBytes
        ? compileFunction(
            's,rp,gl',
            loopCode(
              ",o='',l=0,p=0",
              'o+=s.slice(l,b)+rp;l=i;if(!gl)return o+s.slice(l);p=i;a=i+' + beforeSeq.minLen + ';',
              'return l===0?s:o+s.slice(l);',
            ),
            env.names,
            env.values,
          )
        : null;
      if (test && find) return { kind: JS_PIVOT, test, find, replaceConst };
    } else {
      const exec = compileFunction(
        's,p=0',
        loopCode('', returnMatchCode(groupCount, groupNames, 'b', 'i', isBytes), RETURN_NULL),
        env.names,
        env.values,
      );
      const replaceConst = !isBytes
        ? compileFunction(
            's,rp,gl',
            loopCode(
              ",o='',l=0,p=0",
              'o+=s.slice(l,b)+rp;l=i;if(!gl)return o+s.slice(l);p=i;a=i+' + beforeSeq.minLen + ';',
              'return l===0?s:o+s.slice(l);',
            ),
            env.names,
            env.values,
          )
        : null;
      const makeReplace = !isBytes
        ? (parts, global) =>
            compileFunction(
              's',
              loopCode(
                ",o='',l=0,p=0",
                `o+=s.slice(l,b)+${parts.map((part) => (typeof part === 'string' ? JSON.stringify(part) : part === -1 ? 's.slice(0,b)' : part === -2 ? 's.slice(i)' : !part ? 's.slice(b,i)' : `s.slice(a${part},b${part})`)).join('+')};l=i;if(!${global})return o+s.slice(l);p=i;a=i+${beforeSeq.minLen};`,
                'return l===0?s:o+s.slice(l);',
              ),
              env.names,
              env.values,
            )
        : null;
      const replaceFn =
        !isBytes && !groupNames.length
          ? compileFunction(
              's,fn,gl,fR',
              loopCode(
                ",o='',l=0,p=0,h=0,y=0",
                `h=1;let r=fn.call(globalThis,s.slice(b,i),${Array.from({ length: groupCount }, (_, g) => `s.slice(a${g + 1},b${g + 1})`).join(',')},b,s),g=s.slice(l,b);${REPLACER_RESULT_CODE}o+=g+r;l=i;if(!gl)return ${REPLACER_END_CODE};p=i;a=i+${beforeSeq.minLen};`,
                `return h?${REPLACER_END_CODE}:s;`,
              ),
              env.names,
              env.values,
            )
          : null;
      if (exec) return { kind: JS_PIVOT_EXEC, exec, replaceConst, makeReplace, replaceFn };
    }
    break;
  }
  return null;
}

function asciiCharOf(node) {
  if (node.op === OP_LITERAL && node.codePoint < 128) return { code: node.codePoint, fold: 0 };
  if (node.op !== OP_CLASS) return null;
  const letter = bothCasesOf(node.ranges);
  if (letter >= 0) return { code: letter, fold: 1 };
  const folded = threeWayFoldOf(node.ranges);
  return folded < 0 ? null : { code: folded, fold: folded === 107 ? 2 : 3 };
}

const charTestCode = (expr, ch) =>
  !ch.fold
    ? `${expr}===${ch.code}`
    : ch.fold === 1
      ? `(${expr}|32)===${ch.code}`
      : ch.fold === 2
        ? `((${expr}|32)===107||${expr}===8490)`
        : `((${expr}|32)===115||${expr}===383)`;

function expandAlternatives(node) {
  if (node.op === OP_CAPTURE) return expandAlternatives(node.subs[0]);
  if (node.op === OP_EMPTY) return [[]];
  const ch = asciiCharOf(node);
  if (ch) return [[ch]];
  if (node.op === OP_QUEST) {
    const options = expandAlternatives(node.subs[0]);
    return !options || options.length > 8 ? null : [[]].concat(options);
  }
  if (node.op === OP_ALTERNATE) {
    const out = [];
    for (const branch of node.subs) {
      const options = expandAlternatives(branch);
      if (!options || out.length + options.length > 16) return null;
      out.push(...options);
    }
    return out;
  }
  if (node.op === OP_CONCAT) {
    let seqs = [[]];
    for (const part of node.subs) {
      const options = expandAlternatives(part);
      if (!options || seqs.length * options.length > 16) return null;
      const next = [];
      for (const head of seqs)
        for (const tail of options) {
          if (head.length + tail.length > 24) return null;
          next.push(head.concat(tail));
        }
      seqs = next;
    }
    return seqs;
  }
  return null;
}

function compileAnchoredAlternatives(re) {
  if (!codegenEnabled() || re.op !== OP_CONCAT) return null;
  const parts = re.subs,
    atStart = parts[0].op === OP_BEGIN_TEXT,
    atEnd = parts[parts.length - 1].op === OP_END_TEXT;
  if (atStart === atEnd) return null;
  let from = atStart ? 1 : 0,
    skipLeading = '',
    env = { names: [], values: [] };
  if (
    atStart &&
    parts.length > 2 &&
    parts[1].op === OP_STAR &&
    parts[1].subs[0].op === OP_CLASS &&
    isAsciiFoldClass(parts[1].subs[0].ranges)
  ) {
    const cls = parts[1].subs[0].ranges,
      test = classTest('c', cls, 0, env);
    if (!test) return null;
    // Spaces first, which is right for any class that has the space as its last member.
    const isSpaceClass = cls.length === 6 && cls[0] === 9 && cls[5] === 32;
    skipLeading = isSpaceClass
      ? `while(i<n&&s.charCodeAt(i)===32)i++;if(i<n&&s.charCodeAt(i)<32)while(i<n){c=s.charCodeAt(i);if(!(${test}))break;i++;}`
      : `while(i<n){c=s.charCodeAt(i);if(!(${test}))break;i++;}`;
    from = 2;
  }
  const body = atStart
      ? from === parts.length - 1
        ? parts[from]
        : tree(OP_CONCAT, 0, parts.slice(from))
      : parts.length === 2
        ? parts[0]
        : tree(OP_CONCAT, 0, parts.slice(0, -1)),
    seqs = expandAlternatives(body);
  if (from === 2 && rangesIntersect(parts[1].subs[0].ranges, first(body, [], -1, { n: 200 })))
    return null;
  if (!seqs || seqs.length < 2 || seqs.some((seq) => !seq.length)) return null;
  let minLen = Infinity;
  for (const seq of seqs) if (seq.length < minLen) minLen = seq.length;
  if (atStart) {
    let sharedPrefix = 0;
    while (
      sharedPrefix < minLen &&
      seqs.every(
        (seq) =>
          seq[sharedPrefix].code === seqs[0][sharedPrefix].code &&
          seq[sharedPrefix].fold === seqs[0][sharedPrefix].fold,
      )
    )
      sharedPrefix++;
    if (sharedPrefix >= minLen) return null;
    const sameLength = seqs.every((seq) => seq.length === minLen),
      sharedLast =
        sameLength &&
        minLen > sharedPrefix + 1 &&
        seqs.every(
          (seq) =>
            seq[minLen - 1].code === seqs[0][minLen - 1].code &&
            seq[minLen - 1].fold === seqs[0][minLen - 1].fold,
        )
          ? minLen - 1
          : -1;
    const sharedLastCheck =
      sharedLast >= 0
        ? `if(!(${charTestCode(`s.charCodeAt(i+${sharedLast})`, seqs[0][sharedLast])}))${RETURN_FALSE}`
        : '';
    const prefixCheck =
      sharedPrefix > 0
        ? seqs[0]
            .slice(0, sharedPrefix)
            .map((ch, k) => charTestCode(`s.charCodeAt(i+${k})`, ch))
            .join('&&')
        : '';
    let code = `${DECLARE_N}let i=0,c;${skipLeading}if(n-i<${minLen})${RETURN_FALSE}${sharedLastCheck}c=s.charCodeAt(i+${sharedPrefix});`;
    for (const seq of seqs) {
      const checks = [charTestCode('c', seq[sharedPrefix])];
      if (seq.length > minLen) checks.push(`n-i>=${seq.length}`);
      if (prefixCheck) checks.push(prefixCheck);
      for (let k = sharedPrefix + 1; k < seq.length; k++)
        if (k !== sharedLast) checks.push(charTestCode(`s.charCodeAt(i+${k})`, seq[k]));
      code += `if(${checks.join('&&')})return true;`;
    }
    return compileFunction('s', code + RETURN_FALSE, env.names, env.values);
  }
  let code = `${DECLARE_N}if(n<${minLen})${RETURN_FALSE}const c=s.charCodeAt(n-1);`;
  for (const seq of seqs) {
    const len = seq.length,
      checks = [charTestCode('c', seq[len - 1])];
    if (len > minLen) checks.push(`n>=${len}`);
    for (let k = len - 2; k >= 0; k--)
      checks.push(charTestCode(`s.charCodeAt(n-${len - k})`, seq[k]));
    code += `if(${checks.join('&&')})return true;`;
  }
  return compileFunction('s', code + RETURN_FALSE);
}

function makeEndCheck(re) {
  if (!anchoredAtEnd(re)) return null;
  const lastChars = last(re, [END, END], { n: 5000 });
  if (hasCodePoint(lastChars, END) || !lastChars.length) return null;
  if (lastChars.length === 2 && lastChars[0] === lastChars[1] && lastChars[0] < 0xd800) {
    const code = lastChars[0];
    return (text, from) => text.length > from && text.charCodeAt(text.length - 1) === code;
  }
  if (classKind(lastChars) !== 'u' || lastChars[lastChars.length - 1] >= 128) return null;
  const table = classTable(lastChars, 128);
  return (text, from) =>
    text.length > from &&
    text.charCodeAt(text.length - 1) < 128 &&
    table[text.charCodeAt(text.length - 1)] === 1;
}

function makeByteRangeTest(node) {
  let inner = node;
  if (inner.op === OP_CAPTURE) inner = inner.subs[0];
  if (inner.op === OP_PLUS) inner = inner.subs[0];
  if (inner.op !== OP_CLASS || inner.ranges.length !== 2 || inner.ranges[1] >= 128) return null;
  const low = inner.ranges[0],
    span = inner.ranges[1] - low;
  return (buf) => {
    for (let i = 0, len = buf.length; i < len; i++) if ((buf[i] - low) >>> 0 <= span) return true;
    return false;
  };
}

// What findPivot returns, by kind: a required literal (or run) that a global search can look
// for first, and what surrounds it. `lit` is the literal, `find` searches for it.
const PIVOT_TO_LINE_END = 1, // { lit }: lit[^\n]*$
  PIVOT_RUN_AT_LINE_END = 2, // { table }: class+$
  PIVOT_LINE_START_CHOICE = 3, // { lits, groups }: ^ ... (lit|lit) ...
  PIVOT_IN_LINE = 4, // { lit, find, wholeLine, prefixTable, prefixNonEmpty, suffixDelim }: ^ ... lit
  PIVOT_AFTER_RUN = 5, // { lit, table, loopNonEmpty, litNewline }: class* lit
  PIVOT_WINDOW = 6; // lit inside a bounded prefix and an optional delimiter, see execPivot

function findPivot(re, keepCaps) {
  if (anchoredAtStart(re) || anchoredAtEnd(re)) return null;
  const parts = re.op === OP_CONCAT ? re.subs : [re];
  if (
    !keepCaps &&
    !containsOp(re, OP_CAPTURE) &&
    parts.length >= 3 &&
    parts[parts.length - 1].op === OP_END_LINE &&
    parts[parts.length - 2].op === OP_STAR &&
    isNotNewlineClass(parts[parts.length - 2].subs[0])
  ) {
    const prefix = literalOf(tree(OP_CONCAT, 0, parts.slice(0, -2)));
    if (prefix && prefix.length >= 2 && !prefix.includes('\n'))
      return { kind: PIVOT_TO_LINE_END, lit: prefix };
  }
  if (
    parts.length === 2 &&
    parts[1].op === OP_END_LINE &&
    parts[0].op === OP_PLUS &&
    parts[0].subs[0].op === OP_CLASS
  ) {
    const cls = parts[0].subs[0].ranges;
    if (classKind(cls) === 'u' && cls[cls.length - 1] < 256 && !hasCodePoint(cls, 10))
      return { kind: PIVOT_RUN_AT_LINE_END, table: classTable(cls) };
  }
  if (startsWithBeginLine(re) && parts.length >= 2) {
    for (let i = 1; i < parts.length; i++) {
      let node = parts[i];
      const litGroup = node.op === OP_CAPTURE ? node.min : 0;
      if (litGroup) node = node.subs[0];
      if (node.op === OP_ALTERNATE && node.subs.length >= 2 && node.subs.length <= 4) {
        const lits = node.subs.map(literalOf);
        if (
          lits.every((lit) => lit && lit.length >= 3 && !lit.includes('\n')) &&
          !hasCodePoint(alphabetOf(tree(OP_CONCAT, 0, parts.slice(0, i))), 10)
        ) {
          let groups = null;
          if (
            i === 3 &&
            parts.length === 5 &&
            parts[0].op === OP_BEGIN_LINE &&
            parts[1].op === OP_CAPTURE &&
            parts[1].subs[0].op === OP_PLUS &&
            parts[1].subs[0].subs[0].op === OP_CLASS &&
            parts[2].op === OP_LITERAL &&
            parts[2].codePoint === 32 &&
            parts[4].op === OP_LITERAL &&
            parts[4].codePoint === 32
          ) {
            // matchAllAtLineStart reads the first group as \S+.
            if (sameClass(negateRanges(parts[1].subs[0].subs[0].ranges), SPACE_RANGES))
              groups = { wordGroup: parts[1].min, litGroup };
          }
          return { kind: PIVOT_LINE_START_CHOICE, lits, groups };
        }
      }
    }
  }
  let pivot = '',
    pivotStart = -1,
    pivotEnd = -1;
  for (let i = 0; i < parts.length;) {
    if (parts[i].op !== OP_LITERAL || !isPlainCp(parts[i].codePoint)) {
      i++;
      continue;
    }
    let end = i,
      run = '';
    while (end < parts.length && parts[end].op === OP_LITERAL && isPlainCp(parts[end].codePoint))
      run += String.fromCodePoint(parts[end++].codePoint);
    if (i > 0 && betterPivot(run, pivot)) {
      pivot = run;
      pivotStart = i;
      pivotEnd = end;
    }
    i = end;
  }
  if (!pivot || (pivot.length === 1 && rarestFrequency(pivot) >= 35)) return null;
  const before = parts.slice(0, pivotStart),
    after = parts.slice(pivotEnd),
    beforeNode = before.length === 1 ? before[0] : tree(OP_CONCAT, 0, before),
    beforeChars = alphabetOf(beforeNode),
    find = makeFinder(pivot);
  if (startsWithBeginLine(beforeNode)) {
    let suffixDelim = null;
    if (after.length === 2 && after[1].op === OP_LITERAL && after[1].codePoint < 128) {
      let loop = after[0];
      if (loop.op === OP_CAPTURE) loop = loop.subs[0];
      if (loop.op === OP_STAR && loop.subs[0].op === OP_CLASS) {
        const delim = after[1].codePoint;
        if (isAllBut(loop.subs[0].ranges, delim)) suffixDelim = fromCharCode(delim);
      }
    }
    if (!hasCodePoint(beforeChars, 10))
      return {
        kind: PIVOT_IN_LINE,
        lit: pivot,
        find,
        wholeLine:
          !keepCaps &&
          !containsOp(re, OP_CAPTURE) &&
          before.length === 2 &&
          before[0].op === OP_BEGIN_LINE &&
          before[1].op === OP_STAR &&
          isNotNewlineClass(before[1].subs[0]) &&
          after.length === 2 &&
          after[1].op === OP_END_LINE &&
          after[0].op === OP_STAR &&
          isNotNewlineClass(after[0].subs[0]),
        prefixTable: null,
        prefixNonEmpty: 0,
        suffixDelim: null,
      };
    if (
      before.length === 2 &&
      before[0].op === OP_BEGIN_LINE &&
      (before[1].op === OP_STAR || before[1].op === OP_PLUS) &&
      before[1].subs[0].op === OP_CLASS &&
      classKind(before[1].subs[0].ranges) === 'u' &&
      before[1].subs[0].ranges.at(-1) < 256
    ) {
      const prefixClass = before[1].subs[0].ranges;
      return {
        kind: PIVOT_IN_LINE,
        lit: pivot,
        find,
        wholeLine: 0,
        prefixTable: classTable(prefixClass),
        prefixNonEmpty: before[1].op === OP_PLUS,
        suffixDelim,
      };
    }
  }
  let lead = before.length === 1 ? before[0] : null;
  if (lead?.op === OP_CAPTURE) lead = lead.subs[0];
  if (
    lead &&
    (lead.op === OP_PLUS || lead.op === OP_STAR) &&
    (lead.subs[0].op === OP_CLASS || lead.subs[0].op === OP_LITERAL)
  ) {
    const cls = classOfNode(lead.subs[0]);
    if (
      classKind(cls) === 'u' &&
      cls[cls.length - 1] < 256 &&
      !hasCodePoint(cls, pivot.codePointAt(0))
    ) {
      return {
        kind: PIVOT_AFTER_RUN,
        lit: pivot,
        table: classTable(cls),
        loopNonEmpty: lead.op === OP_PLUS,
        litNewline:
          after.length === 1 && after[0].op === OP_END_LINE && !pivot.includes('\n')
            ? pivot + '\n'
            : null,
      };
    }
  }
  if (
    pivot.length >= 3 &&
    !containsOp(re, OP_BEGIN_TEXT) &&
    !containsOp(re, OP_END_TEXT) &&
    !containsOp(re, OP_BEGIN_LINE) &&
    !containsOp(re, OP_END_LINE)
  ) {
    const hasWordBoundary = containsOp(re, OP_WORD_BOUNDARY) || containsOp(re, OP_NO_WORD_BOUNDARY),
      endsAtPivot = !after.length,
      afterStart = after[0]?.op === OP_WORD_BOUNDARY ? 1 : 0;
    let suffixDelim = -1;
    if (
      after.length - afterStart === 2 &&
      after[afterStart].op === OP_STAR &&
      after[afterStart].subs[0].op === OP_CLASS &&
      after[afterStart + 1].op === OP_LITERAL
    ) {
      const delim = after[afterStart + 1].codePoint;
      if (delim < 128 && isAllBut(after[afterStart].subs[0].ranges, delim)) suffixDelim = delim;
    }
    if (
      (endsAtPivot || suffixDelim >= 0) &&
      (!hasWordBoundary ||
        (isSubclass(WORD_RANGES, beforeChars) &&
          !(
            after.length &&
            (after[after.length - 1].op === OP_WORD_BOUNDARY ||
              after[after.length - 1].op === OP_NO_WORD_BOUNDARY)
          )))
    ) {
      let prefixDelim = -1,
        prefixTable = null;
      const notPrefix = negateRanges(beforeChars);
      if (notPrefix.length === 2 && notPrefix[0] === notPrefix[1] && notPrefix[0] < 128)
        prefixDelim = notPrefix[0];
      if (
        prefixDelim < 0 &&
        classKind(beforeChars) === 'u' &&
        beforeChars[beforeChars.length - 1] < 256
      )
        prefixTable = classTable(beforeChars);
      if (prefixDelim >= 0 || prefixTable) {
        const wordBefore = before.length === 2 && before[1].op === OP_WORD_BOUNDARY,
          delimited =
            !keepCaps &&
            !containsOp(re, OP_CAPTURE) &&
            prefixDelim >= 0 &&
            suffixDelim >= 0 &&
            (before.length === 1 || wordBefore) &&
            before[0].op === OP_STAR &&
            before[0].subs[0].op === OP_CLASS;

        const mayCross =
          !(suffixDelim >= 0 && !hasCodePoint(beforeChars, suffixDelim)) &&
          [...pivot].every((ch) => hasCodePoint(beforeChars, ch.codePointAt(0)));
        // A prefix that can absorb another pivot requires a greediness check.
        // Leave fixed-width prefixes and open-ended delimiter scans to the
        // ordinary matcher rather than scanning beyond every successful hit.
        const prefixMax = maxLength(beforeNode);
        if (mayCross && (prefixDelim >= 0 || prefixMax !== Infinity)) return null;
        return {
          kind: PIVOT_WINDOW,
          lit: pivot,
          find,
          prefixDelim: prefixDelim >= 0 ? fromCharCode(prefixDelim) : null,
          prefixTable,
          prefixMax,
          suffixDelim: suffixDelim >= 0 ? fromCharCode(suffixDelim) : null,
          delimited: delimited && !mayCross,
          wordBefore,
          wordAfter: afterStart === 1,
          mayCross,
        };
      }
    }
  }
  return null;
}

const skipBackInTable = (text, from, at, table) => {
  let start = at;
  while (start > from) {
    const code = text.charCodeAt(start - 1);
    if (code >= 256 || !table[code]) break;
    start--;
  }
  return start;
};

function replaceRunsBeforeNewlines(table, text, replacement, global) {
  const len = text.length;
  let out = '',
    copied = 0,
    newline = 0;
  const replaceBefore = (end) => {
    const code = text.charCodeAt(end - 1);
    if (code >= 256 || !table[code]) return 0;
    let start = end - 1;
    while (start > copied) {
      const code = text.charCodeAt(start - 1);
      if (code >= 256 || !table[code]) break;
      start--;
    }
    out += text.slice(copied, start) + replacement;
    copied = end;
    return 1;
  };
  while ((newline = text.indexOf('\n', newline)) >= 0) {
    if (newline > copied && replaceBefore(newline) && !global) return out + text.slice(copied);
    newline++;
  }
  if (len > copied) replaceBefore(len);
  return copied === 0 ? text : out + text.slice(copied);
}

function matchAllWithPivot(pv, text) {
  const len = text.length,
    out = [],
    litLen = pv.lit?.length ?? 0,
    kind = pv.kind;
  if (kind === PIVOT_TO_LINE_END) {
    for (let from = 0; from < len;) {
      const hit = text.indexOf(pv.lit, from);
      if (hit < 0) break;
      const lineEnd = text.indexOf('\n', hit + litLen),
        end = lineEnd < 0 ? len : lineEnd;
      out.push(text.slice(hit, end));
      from = end;
    }
    return out;
  }
  if (kind === PIVOT_IN_LINE) {
    if (pv.wholeLine) {
      for (let from = 0; from <= len;) {
        const hit = pv.find(text, from);
        if (hit < 0) break;
        const lineStart = hit ? text.lastIndexOf('\n', hit - 1) + 1 : 0,
          lineEnd = text.indexOf('\n', hit + litLen),
          end = lineEnd < 0 ? len : lineEnd;
        out.push(text.slice(lineStart < from ? from : lineStart, end));
        if (lineEnd < 0) break;
        from = lineEnd + 1;
      }
      return out;
    }
    if (pv.suffixDelim && pv.prefixTable && !pv.prefixTable[pv.lit.charCodeAt(0)]) {
      for (let from = 0; from <= len;) {
        const hit = pv.find(text, from);
        if (hit < 0) break;
        const start = skipBackInTable(text, from, hit, pv.prefixTable);
        let lineStart = start;
        if (start && text.charCodeAt(start - 1) !== 10) {
          const newline = text.indexOf('\n', start);
          if (newline < 0) break;
          lineStart = newline + 1;
          // No candidate on the rejected line can satisfy the start anchor.
          if (lineStart > hit) {
            from = lineStart;
            continue;
          }
        }
        if (pv.prefixNonEmpty && lineStart === hit) {
          from = hit + 1;
          continue;
        }
        const delim = text.indexOf(pv.suffixDelim, hit + litLen);
        if (delim < 0) break;
        out.push(text.slice(lineStart, delim + 1));
        from = delim + 1;
      }
      return out;
    }
    return null;
  }
  if (kind === PIVOT_AFTER_RUN) {
    if (pv.litNewline) {
      for (let from = 0; from < len;) {
        let hit = text.indexOf(pv.litNewline, from);
        if (hit < 0) {
          if (len - from >= litLen && text.endsWith(pv.lit)) hit = len - litLen;
          else break;
        }
        const start = skipBackInTable(text, from, hit, pv.table);
        if (pv.loopNonEmpty && start === hit) {
          from = hit + 1;
          continue;
        }
        out.push(text.slice(start, hit + litLen));
        from = hit + litLen + 1;
      }
      return out;
    }
    return null;
  }
  if (kind === PIVOT_WINDOW && pv.delimited) {
    for (let from = 0, pos = 0; pos < len;) {
      const hit = pv.find(text, pos);
      if (hit < 0) break;
      const end = hit + litLen;
      if (
        (!pv.wordBefore || !hit || !isWordChar(text.charCodeAt(hit - 1))) &&
        (!pv.wordAfter || end === len || !isWordChar(text.charCodeAt(end)))
      ) {
        let start = hit;
        while (start > from && text[start - 1] !== pv.prefixDelim) start--;
        const delim = text.indexOf(pv.suffixDelim, end);
        if (delim < 0) break;
        out.push(text.slice(start, delim + 1));
        from = pos = delim + 1;
      } else pos = hit + 1;
    }
    return out;
  }
  return null;
}

function* matchAllAtLineStart(pv, text, from) {
  const len = text.length;
  const lits = pv.lits,
    litCount = lits.length,
    groups = pv.groups,
    nextHit = new Int32Array(litCount).fill(-2);
  for (let pos = from; pos <= len;) {
    let hit = -1,
      which = 0;
    for (let i = 0; i < litCount; i++) {
      let next = nextHit[i];
      if (next === -2 || (next >= 0 && next < pos)) next = nextHit[i] = text.indexOf(lits[i], pos);
      if (next >= 0 && (hit < 0 || next < hit)) {
        hit = next;
        which = i;
      }
    }
    if (hit < 0) return;
    const litLen = lits[which].length,
      end = hit + litLen + 1;
    if (
      hit > pos &&
      text.charCodeAt(hit - 1) === 32 &&
      end <= len &&
      text.charCodeAt(hit + litLen) === 32
    ) {
      let start = hit - 1;
      while (start > pos) {
        const code = text.charCodeAt(start - 1);
        if (code <= 32 && (code === 32 || (code >= 9 && code <= 13 && code !== 11))) break;
        start--;
      }
      if (start < hit - 1 && (!start || text.charCodeAt(start - 1) === 10)) {
        const match = new Array(Math.max(groups.wordGroup, groups.litGroup) + 1);
        match[0] = text.slice(start, end);
        match[groups.wordGroup] = text.slice(start, hit - 1);
        if (groups.litGroup) match[groups.litGroup] = lits[which];
        asMatch(match, start, text, undefined);
        const lineEnd = text.indexOf('\n', end);
        pos = lineEnd < 0 ? len + 1 : lineEnd + 1;
        yield match;
        continue;
      }
    }
    // A rejected hit may be inside the first word. Keep the line start
    // and the other alternatives' candidates until a match is confirmed.
    nextHit[which] = text.indexOf(lits[which], hit + 1);
  }
}

// The same long text is often tested again, by one pattern after another or in a loop.
const rememberLastLongText = (test) => {
  let lastText = null,
    lastResult = false;
  return (text) => {
    if (text.length <= 256) return test(text);
    if (text === lastText) return lastResult;
    const result = test(text);
    if (text.length <= 262144) {
      lastText = text;
      lastResult = result;
    }
    return result;
  };
};

function rarestAsciiClass(re, maxSize) {
  const node = uncapture(re);
  if (node.op !== OP_CONCAT) return null;
  let rarestClass = null,
    rarestSize = maxSize + 1;
  for (let index = 0; index < node.subs.length; index++) {
    let part = uncapture(node.subs[index]);
    if (part.op === OP_PLUS || (part.op === OP_REPEAT && part.min >= 1))
      part = uncapture(part.subs[0]);
    if (
      part.op === OP_CLASS &&
      classKind(part.ranges) === 'u' &&
      part.ranges.length &&
      part.ranges[part.ranges.length - 1] < 128
    ) {
      let size = 0;
      for (let j = 0; j < part.ranges.length; j += 2)
        size += part.ranges[j + 1] - part.ranges[j] + 1;
      if (size < rarestSize) {
        rarestSize = size;
        rarestClass = part.ranges;
      }
    }
  }
  return rarestClass;
}

// Up to eight recent failed checkpoints per loop over an immutable string.
// Never share across a nested replace callback, a different string, or a mutable byte view.
const failedTail = (text) =>
  typeof text === 'string' && text.length > 256
    ? { table: null, count: 0, next: 0, pos: null, state: null }
    : null;

// Bounded per-instance tail for consecutive global exec()/test() calls on one string.
// Resolved only when execution reaches the DFA, and stored only if a failed tail was recorded.
const resolveStringTail = (state, text) => {
  if (typeof text !== 'string' || text.length <= 256 || text.length > 1 << 20) return null;
  if (state.tail && state.tailText === text) return state.tail;
  return failedTail(text);
};

const saveStringTail = (state, text, tail) => {
  if (tail && tail.count) {
    if (state.tail !== tail) {
      state.tailText = text;
      state.tail = tail;
    }
  } else if (state.tail !== null) {
    state.tailText = state.tail = null;
  }
};

class Matcher {
  constructor(re, groupCount, groupNames = [], plainLiteral = null, utf8 = 0) {
    this.re = re;
    this.groupCount = groupCount;
    this.groupNames = groupNames;
    this.lastEnd = this.slowCalls = 0;
    this.isBinary = 0;
    this.utf8 = utf8;

    const rawLiteral = plainLiteral !== null ? plainLiteral : !groupCount ? literalOf(re) : null;
    this.literal = rawLiteral !== null && utf8 ? textCarrier(rawLiteral) : rawLiteral;
    if (this.literal !== null) {
      this.atStart = this.atEnd = this.whole = 0;
      this.needle = this.prefix = this.literal;
      this.needleAt = 0;
      this.needles = this.endCheck = null;
      this.findNeedle = makeFinder(this.literal);
      this.maxLen = this.literal.length;
    } else {
      this.atStart = anchoredAtStart(re);
      this.atEnd = !this.atStart && anchoredAtEnd(re);
      this.whole = this.atStart && anchoredAtEnd(re);

      // A bounded, anchored match only needs the prefix. Don't scan the full input first.
      this.maxLen = maxLength(re);
      const rawRequired = this.atStart && this.maxLen !== Infinity ? [] : requiredLiterals(re),
        required = utf8
          ? rawRequired.map(({ text, at }) => ({ text: textCarrier(text), at }))
          : rawRequired,
        kept = [];
      for (const lit of required)
        if (!kept.some((other) => other.text.includes(lit.text) && other.at <= lit.at))
          kept.push(lit);
      kept.sort((a, b) => (betterNeedle(a.text, b.text) ? -1 : 1));
      if (kept.length) {
        this.needle = kept[0].text;
        this.needleAt = kept[0].at;
        const useful = kept.filter(
          (lit, index) =>
            !index || lit.at > 0 || lit.text.length >= 2 || rarestFrequency(lit.text) <= 14,
        );
        this.needles = useful.length > 1 ? useful : null;
      } else {
        this.needle = '';
        this.needleAt = 0;
        this.needles = null;
      }
      this.findNeedle = this.needle ? makeFinder(this.needle) : null;
      this.endCheck = !utf8 && (this.atEnd || this.whole) ? makeEndCheck(re) : null;
      const rawPrefix = this.atStart || startsWithBeginLine(re) ? '' : literalPrefix(re);
      this.prefix = utf8 && rawPrefix ? textCarrier(rawPrefix) : rawPrefix;
    }

    this._ready = this._scannersReady = this._pivotReady = this._fastTestBuilt = 0;
    this._machine = this._trimmedMachine = this._findNeedleBytes = null;
    this._nativeRx = {};
    this._trimmed =
      this._nativeInfo =
      this._trimmedInfo =
      this._trimmedRx =
      this._jsTest =
      this._jsExec =
      this._jsPivot =
      this._stringOps =
        undefined;

    this.nativeTest =
      this.fastTest =
      this.caseInsensitiveScanner =
      this.scanner =
      this.testScanner =
      this.pivot =
        null;
  }
  findNeedleBytes(buf, from) {
    return (this._findNeedleBytes ??= makeByteFinder(this.needle))(buf, from);
  }

  trimmed() {
    return this.re ? (this._trimmed ??= trim(this.re)) : null;
  }

  nativeInfo() {
    if (this.utf8) return (this._nativeInfo = null);
    return this._nativeInfo !== undefined
      ? this._nativeInfo
      : (this._nativeInfo = !this.re
          ? {
              source: this.literal,
              unicode: 0,
              ignoreCase: 0,
              unanchored: 1,
              guard: null,
              namesOk: 1,
              singleLine: 0,
            }
          : analyzeLinear(this.re, this.groupCount > 0, this.groupNames));
  }
  trimmedInfo() {
    if (this.utf8) return (this._trimmedInfo = null);
    if (this._trimmedInfo === undefined) {
      if (!this.re) return (this._trimmedInfo = this.nativeInfo());
      const trimmed = this.trimmed();
      this._trimmedInfo =
        trimmed === this.re && !this.groupCount
          ? this.nativeInfo()
          : analyzeLinear(trimmed, 0, null);
    }
    return this._trimmedInfo;
  }

  nativeRx(flags) {
    let cached = this._nativeRx[flags];
    if (cached !== undefined) return cached;
    const info = this.nativeInfo();
    return (this._nativeRx[flags] =
      info && (flags.includes('y') || info.unanchored) ? makeNative(info, flags) : null);
  }

  trimmedRx() {
    if (this._trimmedRx === undefined) {
      const info = this.trimmedInfo();
      this._trimmedRx = info && info.unanchored ? makeNative(info, '') : null;
    }
    return this._trimmedRx;
  }

  jsTest(withPivot = 0) {
    if (this.utf8) return (this._jsTest = null);
    return this._jsTest !== undefined
      ? this._jsTest
      : (this._jsTest = this.re
          ? compileMatcherJS(this.trimmed(), 0, this.isBinary, [], withPivot)
          : null);
  }
  jsExec(withPivot = 0) {
    if (this.utf8) return null;
    return withPivot
      ? this._jsPivot !== undefined
        ? this._jsPivot
        : (this._jsPivot = this.re
            ? compileMatcherJS(this.re, this.groupCount, this.isBinary, this.groupNames, 1)
            : null)
      : this._jsExec !== undefined
        ? this._jsExec
        : (this._jsExec = this.re
            ? compileMatcherJS(this.re, this.groupCount, this.isBinary, this.groupNames, 0)
            : null);
  }

  stringOps() {
    if (this.utf8) return (this._stringOps = null);
    return this._stringOps !== undefined
      ? this._stringOps
      : (this._stringOps = this.re ? compileStringOps(this.re, this.isBinary) : null);
  }

  init() {
    if (this._ready) return;
    this._ready = 1;
    if (this.literal !== null) {
      const find = this.findNeedle;
      this.fastTest = rememberLastLongText((text) => find(text, 0) >= 0);
      return;
    }
    if (this.utf8) return;
    const re = this.re,
      parts = re.op === OP_CONCAT ? re.subs : [re];
    if (
      this.whole &&
      parts.length === 3 &&
      parts[0].op === OP_BEGIN_TEXT &&
      parts[2].op === OP_END_TEXT &&
      (parts[1].op === OP_STAR || parts[1].op === OP_PLUS) &&
      parts[1].subs[0].op === OP_CLASS
    ) {
      const negated = negateRanges(parts[1].subs[0].ranges);
      if (negated.length === 2 && negated[0] === negated[1] && negated[0] < 0xd800) {
        const absent = fromCharCode(negated[0]);
        this.fastTest =
          parts[1].op === OP_PLUS
            ? (text) => text.length > 0 && !text.includes(absent)
            : (text) => !text.includes(absent);
        if (!this.groupCount) return;
      }
    }
    if (!this.groupCount) {
      const codes = caseInsensitiveLiteral(re);
      if (codes) {
        const scanner = (this.caseInsensitiveScanner = makeCaseInsensitiveScanner(codes));
        this.nativeTest = this.trimmedRx();
        this.fastTest = (text) => scanner.find(text, 0) >= 0;
      }
    }
  }

  initScanners() {
    if (this._scannersReady) return;
    if (this.re && !this.utf8) {
      this.scanner = makeRunFinder(this.re, 0);
      this.testScanner = this.scanner ?? makeRunFinder(this.trimmed(), 1);
      if (this.scanner?.testOnly) this.scanner = null;
    }
    this._scannersReady = 1;
  }

  initPivot() {
    this.initScanners();
    if (this._pivotReady) return;
    if (this.re && !this.utf8) {
      this.pivot = findPivot(this.re, this.groupCount > 0);
    }
    this._pivotReady = 1;
  }

  buildFastTest() {
    if (this._fastTestBuilt) return this.fastTest;
    this.initScanners();
    this._fastTestBuilt = 1;
    if (this.testScanner)
      return (this.fastTest = this.testScanner.testOnly
        ? this.testScanner.test
        : rememberLastLongText(this.testScanner.test));
    const endCheck = this.endCheck,
      needle = this.needle,
      needleAt = this.needleAt,
      needles = this.needles,
      findNeedle = this.findNeedle,
      info = this.trimmedInfo();
    const trimmedLosesGuard =
      this.re && this.trimmed() !== this.re && this.nativeInfo()?.guard !== null;
    const compiled = this.isBinary
      ? null
      : this.jsTest(
          (info && info.guard !== null) ||
            trimmedLosesGuard ||
            (needle.length === 1 && rarestFrequency(needle) <= 28 && !this.atStart && !this.atEnd),
        );
    if (compiled?.test) return (this.fastTest = compiled.test);
    if (this.atStart !== this.atEnd) {
      const anchoredTest = compileAnchoredAlternatives(this.trimmed());
      if (anchoredTest) return (this.fastTest = anchoredTest);
    }
    if (info && info.unanchored && !info.singleLine && info.source.length <= 512) {
      const rx = this.trimmedRx();
      if (rx) {
        if (endCheck) return (this.fastTest = (text) => endCheck(text, 0) && rx.test(text));
        if (needles && !this.atStart && !this.atEnd) {
          // A short subject is cheaper to search once when the native pattern
          // already contains a long literal and needs no backtracking guard.
          if (!info.guard && needle.length >= 8) this.nativeTest = rx;
          const second = needles[1];
          return (this.fastTest = (text) =>
            findNeedle(text, needleAt) >= 0 &&
            text.indexOf(second.text, second.at) >= 0 &&
            rx.test(text));
        }
        if (needle && !this.atStart && !this.atEnd && !this.prefix.includes(needle)) {
          if (!((needle.length >= 3 && info.guard) || rarestFrequency(needle) <= 20))
            this.nativeTest = rx;
          return (this.fastTest = (text) => findNeedle(text, needleAt) >= 0 && rx.test(text));
        }
        this.nativeTest = rx;
        if (!this.atStart && !this.atEnd && !needle) {
          const rareClass = rarestAsciiClass(this.trimmed(), 16);
          if (rareClass) {
            const classRx = new RegExp(classSource(rareClass, 0, 0));
            return (this.fastTest = (text) => classRx.test(text) && rx.test(text));
          }
        }
        return null;
      }
    }
    const lineTest = makeLineTester(this.trimmed());
    if (lineTest) return (this.fastTest = lineTest);
    if (needles) {
      const [needle0, needle1] = needles,
        others = needles.slice(2),
        [firstCheck, secondCheck] =
          !needle0.at && needle1.at > 0 && needle1.text.length >= 3
            ? [needle1, needle0]
            : [needle0, needle1];
      return (this.fastTest = (text) => {
        if (
          text.indexOf(firstCheck.text, firstCheck.at) < 0 ||
          text.indexOf(secondCheck.text, secondCheck.at) < 0
        )
          return false;
        for (let i = 0; i < others.length; i++)
          if (text.indexOf(others[i].text, others[i].at) < 0) return false;
        return this.trimmedMachine().test(text, 0, false);
      });
    }
    if (info && info.source.length > 512) {
      const machine = this.trimmedMachine();
      return (this.fastTest = (text) => machine.test(text, 0, false));
    }
    if (!this.atEnd) {
      const rarestClass = rarestAsciiClass(this.trimmed(), 32);
      if (rarestClass) {
        const machine = this.trimmedMachine(),
          rx = new RegExp(classSource(rarestClass, 0, 0));
        return (this.fastTest = (text) => rx.test(text) && machine.test(text, 0, false));
      }
    }
    return null;
  }

  prefilter(text, from, isString) {
    if (this.endCheck && isString && !this.endCheck(text, from)) return 0;
    if (this.atEnd) return 1;
    if (this.needles && isString) {
      if (this.findNeedle(text, from + this.needleAt) < 0) return 0;
      for (let i = 1; i < this.needles.length; i++)
        if (text.indexOf(this.needles[i].text, from + this.needles[i].at) < 0) return 0;
      return 1;
    }
    return (
      !this.needle ||
      (isString
        ? this.findNeedle(text, from + this.needleAt)
        : this.findNeedleBytes(text, from + this.needleAt)) >= 0
    );
  }

  machine() {
    return (this._machine ??= new (loadEngine().Machine)(this.re, this.groupCount, this.utf8));
  }
  trimmedMachine() {
    if (!this._trimmedMachine) {
      const trimmed = this.trimmed();
      this._trimmedMachine =
        trimmed === this.re ? this.machine() : new (loadEngine().Machine)(trimmed, 0, this.utf8);
    }
    return this._trimmedMachine;
  }

  execNative(text, from, sticky, withIndices) {
    const info = this.nativeInfo();
    if (!info || (info.singleLine && text.indexOf('\n') >= 0)) return undefined;
    const rx = this.nativeRx(sticky ? (withIndices ? 'dy' : 'y') : withIndices ? 'dg' : 'g');
    if (!rx) return undefined;
    if (!sticky && from > 0 && info.guard) {
      if (hasCodePoint(info.guard, text.charCodeAt(from - 1))) {
        const stickyRx = this.nativeRx(withIndices ? 'dy' : 'y');
        if (stickyRx) {
          stickyRx.lastIndex = from;
          const match = stickyRx.exec(text);
          if (match) return match;
        }
      }
    }
    rx.lastIndex = from;
    return rx.exec(text);
  }

  endSearchStart(text, from) {
    const len = text.length;
    if (this.maxLen <= 128 && len - from > this.maxLen * 2) {
      let start = len - this.maxLen * 2;
      if (start > from && splitsPair(text, start)) start--;
      return start;
    }
    return from;
  }

  execPivot(pv, text, from) {
    if (pv.kind !== PIVOT_WINDOW || pv.delimited || typeof text !== 'string') return undefined;
    const len = text.length;
    let pos = from,
      lastEnd = -1;
    while (pos < len) {
      const hit = pv.find(text, pos);
      if (hit < 0) return null;
      let start;
      if (pv.prefixDelim) {
        // prefixMax counts code points, not UTF-16 units.
        const lower = Math.max(from, hit - 2 * pv.prefixMax);
        start = hit;
        while (start > lower && text[start - 1] !== pv.prefixDelim) start--;
        if (start > from && splitsPair(text, start)) start--;
      } else start = skipBackInTable(text, Math.max(from, hit - pv.prefixMax), hit, pv.prefixTable);
      let end = hit + pv.lit.length;
      if (start < lastEnd) return undefined;
      if (pv.suffixDelim) {
        const delim = text.indexOf(pv.suffixDelim, end);
        if (delim < 0) return null;
        end = delim + 1;
      }
      const window = text.slice(start, end),
        groups = this.machine().exec(window, 0, false);
      if (groups) {
        if (pv.mayCross) {
          // A later pivot could change a greedy match. Bound the lookahead per
          // result, even on a single long run with many global matches.
          const limit = Math.min(len, hit + 256);
          for (let at = hit + 1; at < len && pv.prefixTable[text.charCodeAt(at - 1)]; at++) {
            if (at >= limit || text.startsWith(pv.lit, at)) return undefined;
          }
        }
        for (let i = 0; i < groups.length; i++) if (groups[i] >= 0) groups[i] += start;
        return groups;
      }
      lastEnd = end;
      pos = pv.suffixDelim && pv.suffixDelim === pv.prefixDelim ? end : hit + 1;
    }
    return null;
  }
  test(text, from) {
    if (!this._ready) this.init();
    const isString = typeof text === 'string';
    if (this.atStart && from > 0) return false;
    if (this.literal !== null)
      return (isString ? this.findNeedle(text, from) : this.findNeedleBytes(text, from)) >= 0;
    if (isString && !this.utf8 && !from) {
      if (!this.nativeTest && !this.fastTest) this.buildFastTest();
      if (this.nativeTest)
        return text.length <= 256 || !this.fastTest
          ? this.nativeTest.test(text)
          : this.fastTest(text);
      if (this.fastTest) return this.fastTest(text);
    } else if (this.caseInsensitiveScanner)
      return (
        (isString
          ? this.caseInsensitiveScanner.find(text, from)
          : this.caseInsensitiveScanner.findBytes(text, from)) >= 0
      );
    if (!this.prefilter(text, from, isString)) return false;
    this.slowCalls++;
    this.initScanners();
    const find =
      this.testScanner && (isString ? this.testScanner.find : this.testScanner.findBytes);
    if (find) return find(text, from) !== null;
    return this.trimmedMachine().test(text, from, false);
  }
  testAt(text, from) {
    if (!this._ready) this.init();
    if (this.atStart && from > 0) return false;
    if (this.literal !== null) {
      if (typeof text === 'string') return text.startsWith(this.literal, from);
      if (from + this.literal.length > text.length) return false;
      for (let k = 0; k < this.literal.length; k++)
        if (text[from + k] !== charCodeAt(this.literal, k)) return false;
      return true;
    }
    if (typeof text === 'string') {
      const info = this.nativeInfo();
      if (info && (!info.singleLine || text.indexOf('\n') < 0)) {
        const stickyRx = this.nativeRx('y');
        if (stickyRx) {
          stickyRx.lastIndex = from;
          return stickyRx.test(text);
        }
      }
    }
    return this.machine().test(text, from, true);
  }
  // prefiltered: the caller has seen prefilter() pass for this text and position.
  find(text, from, sticky = false, prefiltered = false, tail, tailState) {
    if (!this._ready) this.init();
    if (this.atStart && from > 0) return -1;
    const isString = typeof text === 'string';
    if (this.literal !== null) {
      if (sticky) {
        if (this.testAt(text, from)) {
          this.lastEnd = from + this.literal.length;
          return from;
        }
        return -1;
      }
      const start = isString ? this.findNeedle(text, from) : this.findNeedleBytes(text, from);
      if (start >= 0) this.lastEnd = start + this.literal.length;
      return start;
    }
    if (!sticky) {
      if (text.length - from > 64 || !isString) this.initPivot();
      else this.initScanners();
      if (this.pivot?.kind === PIVOT_WINDOW && (text.length - from > 256 || !this.nativeRx('g'))) {
        const groups = this.execPivot(this.pivot, text, from);
        if (groups !== undefined) {
          if (!groups) return -1;
          this.lastEnd = groups[1];
          return groups[0];
        }
      }
      if (!prefiltered && !this.prefilter(text, from, isString)) return -1;
      this.slowCalls++;
    }
    if (isString && !this.utf8) {
      if (this.slowCalls < 10 && text.length - from <= 128) {
        const result = quickExec(this.re, 0, text, from, sticky);
        if (result !== undefined) {
          if (!result) return -1;
          this.lastEnd = result[1];
          return result[0];
        }
      }
      // Whole Buffer subjects may be stored as Latin-1 strings. Byte scanners
      // expect numeric indexing and cannot read a string carrier.
      if (!sticky && !this.isBinary) {
        const compiled = this.jsExec();
        if (compiled?.kind === JS_FIND_AT_END) {
          const start = compiled.find(text, from);
          if (start < 0) return -1;
          this.lastEnd = text.length;
          return start;
        }
      }
      const match = this.execNative(
        text,
        !sticky && this.atEnd ? this.endSearchStart(text, from) : from,
        sticky,
        0,
      );
      if (match !== undefined) {
        if (!match) return -1;
        this.lastEnd = match.index + match[0].length;
        return match.index;
      }
    }
    const machine = this.machine(),
      useTail = tail ?? (tailState ? resolveStringTail(tailState, text) : null),
      start = machine.find(text, from, sticky, useTail);
    if (tailState && !tail) saveStringTail(tailState, text, useTail);
    this.lastEnd = machine.lastEnd;
    return start;
  }
  exec(text, from, sticky = false, prefiltered = false, tail, tailState) {
    if (!this._ready) this.init();
    if (this.atStart && from > 0) return null;
    if (!this.groupCount) {
      const start = this.find(text, from, sticky, prefiltered, tail, tailState);
      return start < 0 ? null : [start, this.lastEnd];
    }
    const isString = typeof text === 'string';
    if (!sticky) {
      if (!prefiltered && !this.prefilter(text, from, isString)) return null;
      this.slowCalls++;
    }
    if (isString && !this.utf8 && this.slowCalls < 10 && text.length - from <= 128) {
      const result = quickExec(this.re, this.groupCount, text, from, sticky);
      if (result !== undefined) return result;
    }
    if (!sticky) {
      if (text.length - from > 64 || !isString) this.initPivot();
      if (this.pivot?.kind === PIVOT_WINDOW && (text.length - from > 256 || !this.nativeRx('g'))) {
        const groups = this.execPivot(this.pivot, text, from);
        if (groups !== undefined) return groups;
      }
    }
    if (isString && !this.utf8) {
      let start = from;
      if (!sticky && this.atEnd) start = this.endSearchStart(text, from);
      const match = this.execNative(text, start, sticky, 1);
      if (match !== undefined) {
        if (!match) return null;
        const out = [match.index, match.index + match[0].length];
        for (let k = 1; k < match.indices.length; k++) {
          const span = match.indices[k];
          out.push(span ? span[0] : -1, span ? span[1] : -1);
        }
        return out;
      }
    }
    const useTail = tail ?? (tailState ? resolveStringTail(tailState, text) : null),
      result = this.machine().exec(text, from, sticky, useTail);
    if (tailState && !tail) saveStringTail(tailState, text, useTail);
    return result;
  }
}

const flagBits = ({ ignoreCase, dotAll }) =>
  ONE_LINE | (ignoreCase ? FOLD_CASE : 0) | (dotAll ? DOT_NL : 0);

function hugeAlphabet(re) {
  const seen = new Set();
  let size = 0;
  const walk = (node) => {
    if (node.subs) node.subs.forEach(walk);
    const key =
      node.op === OP_LITERAL ? node.codePoint : node.op === OP_CLASS ? node.ranges : undefined;
    if (key === undefined || seen.has(key)) return;
    seen.add(key);
    size += node.op === OP_LITERAL ? 2 : node.ranges.length;
  };
  walk(re);
  return seen.size > 2000 || seen.size * size > 4e6;
}

const hasNonAscii = (node) =>
  node.op === OP_LITERAL
    ? node.codePoint >= 128
    : node.op === OP_CLASS
      ? node.ranges.length > 0 && node.ranges[node.ranges.length - 1] >= 128
      : node.subs !== null && node.subs.some(hasNonAscii);

// Expanding a non-ASCII pattern to bytes is the fastest way to match a Buffer while its program
// stays small. Past this many instructions the byte-level DFA keeps overflowing its cache, so the
// engine decodes UTF-8 itself and runs the much smaller code point program.
// FAST_RE2_UTF8=1 decodes in the engine for every non-ASCII pattern, which is how tests reach it.
const UTF8_ENGINE_MIN_INSTS = 1 << 14;
const decodesUtf8 = (re) =>
  hasNonAscii(re) &&
  (process.env.FAST_RE2_UTF8 === '1' ||
    (progSizeBound(re) > UTF8_ENGINE_MIN_INSTS && progSize(re) > UTF8_ENGINE_MIN_INSTS));

class Pattern {
  constructor(src, options, parsed = null) {
    this.source = src;
    this._options = options;
    this._text = this._binary = null;
    if (parsed === true) {
      this._plainLiteral = src;
      this._re = null;
      this.groupCount = 0;
      this.groupNames = [];
      this._needsBytes = false;
    } else if (parsed !== null) {
      this._plainLiteral = null;
      this._re = parsed.re;
      this.groupCount = parsed.groupCount;
      this.groupNames = parsed.groupNames ?? [];
      this._needsBytes = null;
    } else {
      const { re, groupCount, groupNames: names } = parse(src, flagBits(options));
      if ((src.length > 4000 || src.includes('{')) && tooLarge(re))
        throw new SyntaxError('pattern too large - compile failed');
      if (names && new Set(names.map(([name]) => name)).size < names.length)
        throw new SyntaxError('duplicate capture group name');
      this._plainLiteral = null;
      this._re = re;
      this.groupCount = groupCount;
      this.groupNames = names ?? [];
      this._needsBytes = null;
    }
  }
  get re() {
    return (this._re ??= parse(this.source, flagBits(this._options)).re);
  }
  get needsBytes() {
    return (this._needsBytes ??=
      containsOp(this.re, OP_ANY_BYTE) ||
      (containsOp(this.re, OP_NO_WORD_BOUNDARY) && canBeEmpty(this.re)) ||
      (this.re.subs !== null && hugeAlphabet(this.re)));
  }
  get text() {
    return (this._text ??= new Matcher(
      this._plainLiteral !== null ? null : this.re,
      this.groupCount,
      this.groupNames,
      this._plainLiteral,
    ));
  }
  get binary() {
    if (!this._binary) {
      const coalesced = coalesce(this.re),
        utf8 = !this.needsBytes && decodesUtf8(coalesced) ? 1 : 0,
        matcher = new Matcher(
          utf8 ? coalesced : toBytePattern(coalesced),
          this.groupCount,
          this.groupNames,
          null,
          utf8,
        );
      matcher.isBinary = 1;
      this._binary = matcher;
    }
    return this._binary;
  }
}

const MAX_STRING_PIECE = 1 << 24,
  MAX_COMPILED_TEMPLATES = 16,
  MAX_COMPILED_TEMPLATE_LEN = 256,
  BEFORE_MATCH = -1,
  AFTER_MATCH = -2,
  FLAG_GLOBAL = 2,
  FLAG_IGNORE_CASE = 4,
  FLAG_DOT_ALL = 16;

const alignToCodePoint = (text, pos) =>
  pos < text.length && splitsPair(text, pos) ? pos + 1 : pos;
const digitValue = (code) => (code >= 48 && code <= 57 ? code - 48 : -1);

function parseTemplate(template, inBytes, groupCount, groupNames) {
  if (!template.includes('$')) return { constant: template, expand: null, parts: null };
  const nameToIndex = new Map(groupNames);
  let usableGroups = groupCount;
  if (!nameToIndex.size) {
    let highest = 0;
    for (let i = 0; i < template.length;) {
      const code = charCodeAt(template, i);
      if (code !== 36) {
        i += inBytes ? utf8Width(code) : 1;
        continue;
      }
      const next = template[i + 1],
        digit1 = digitValue(charCodeAt(template, i + 1)),
        digit2 = digitValue(charCodeAt(template, i + 2));
      if (digit1 >= 0) highest = Math.max(highest, digit2 < 0 ? digit1 : digit1 * 10 + digit2);
      const close = next === '<' ? template.indexOf('>', i) : -1;
      i =
        close >= 0
          ? close + 1
          : digit1 >= 0 && digit2 >= 0
            ? i + 3
            : i + (digit1 >= 0 || (next && "$&`'<".includes(next)) ? 2 : 1);
    }
    usableGroups = Math.min(groupCount, highest);
  }
  const parts = [];
  let text = '';
  const addPart = (part) => {
    if (text) parts.push(text);
    text = '';
    parts.push(part);
  };
  for (let i = 0; i < template.length;) {
    const code = charCodeAt(template, i);
    if (code !== 36) {
      const width = inBytes ? utf8Width(code) : 1;
      text += template.slice(i, i + width);
      i += width;
      continue;
    }
    const next = template[i + 1],
      digit1 = digitValue(charCodeAt(template, i + 1)),
      digit2 = digitValue(charCodeAt(template, i + 2));
    i += 2;
    if (next === '$') text += '$';
    else if (next === '&') addPart(0);
    else if (next === '`') addPart(BEFORE_MATCH);
    else if (next === "'") addPart(AFTER_MATCH);
    else if (next === '<') {
      const close = nameToIndex.size ? template.indexOf('>', i) : -1;
      if (close < 0) text += '$<';
      else {
        const index = nameToIndex.get(
          inBytes ? bytesOf(template.slice(i, close)).toString() : template.slice(i, close),
        );
        if (index !== undefined) addPart(index);
        i = close + 1;
      }
    } else if (digit1 >= 0 && digit2 >= 0) {
      const number = digit1 * 10 + digit2;
      i++;
      if (number > 0 && number <= usableGroups) addPart(number);
      else if (digit1 > 0 && digit1 <= usableGroups) {
        addPart(digit1);
        text += digit2;
      } else text += `$${digit1}${digit2}`;
    } else if (digit1 > 0 && digit1 <= usableGroups) addPart(digit1);
    else if (digit1 >= 0) text += '$' + digit1;
    else {
      text += '$';
      i--;
    }
  }
  if (text) parts.push(text);
  if (parts.every((part) => typeof part === 'string'))
    return { constant: parts.join(''), expand: null, parts: null };
  return {
    constant: null,
    parts,
    expand: (input, bounds) => {
      let out = '';
      for (const part of parts)
        out +=
          typeof part === 'string'
            ? part
            : part === BEFORE_MATCH
              ? input.slice(0, bounds[0])
              : part === AFTER_MATCH
                ? input.slice(bounds[1])
                : bounds[2 * part] >= 0
                  ? input.slice(bounds[2 * part], bounds[2 * part + 1])
                  : '';
      return out;
    },
  };
}

const binaryReplacement = (value) => {
  const carrier = binaryCarrier(value);
  if (carrier === null) return null;
  const bytes = bytesOf(carrier);
  return { carrier, text: isUtf8(bytes) ? bytes.toString() : null };
};

const REPLACER_RESULT_CODE =
    "if(y||typeof r!=='string'||r.includes('\\0')||!r.isWellFormed()){r=fR(r,y);if(typeof r!=='string'){o=fR.toCarrier(o);y=1;r=r.carrier}if(y)g=fR.toCarrier(g)}",
  REPLACER_END_CODE = '(y?fR.fromCarrier(o+fR.toCarrier(s.slice(l))):o+s.slice(l))';

function replacerResult(value, inBytes) {
  if (typeof value !== 'string') {
    const bin = binaryReplacement(value);
    if (bin) return inBytes ? bin.carrier : (bin.text ?? bin);
    value = `${value}`;
  }
  const nul = value.indexOf('\0');
  if (nul >= 0) value = value.slice(0, nul);
  const text = value.isWellFormed() ? value : value.toWellFormed();
  return inBytes ? textCarrier(text) : text;
}
replacerResult.toCarrier = textCarrier;
replacerResult.fromCarrier = (carrier) => bytesOf(carrier).toString();

const wantsBuffers = (fn) => {
  const flag = fn.useBuffers;
  return flag !== undefined && flag !== null && flag !== false && flag !== 0 && flag !== '';
};

const sortedNames = (names) =>
  names.length < 2
    ? names
    : names.toSorted(([a], [b]) => Buffer.compare(Buffer.from(a), Buffer.from(b)));

const groupsObject = (names, values) => {
  const groups = { __proto__: null };
  for (let i = 0; i < names.length; i++) groups[names[i][0]] = values[names[i][1]];
  return groups;
};

const asMatch = (arr, index, input, groups) => {
  arr.index = index;
  arr.input = input;
  arr.groups = groups;
  return arr;
};

const splitLimit = (limit) =>
    typeof limit === 'number' && limit >= 1 ? Math.floor(limit) : Infinity,
  // The same limit for String.prototype.split, where undefined means none.
  nativeSplitLimit = (limit) => {
    const max = splitLimit(limit);
    return max === Infinity ? undefined : max;
  };

// How a Subject holds its input, and so what its positions count and what its pieces are.
const SUBJECT_TEXT = 0, // the string itself: UTF-16 units, strings
  SUBJECT_BYTES = 1, // a Buffer, or its Latin-1 carrier string: bytes, Buffers
  SUBJECT_UTF8 = 2; // the carrier of a string's UTF-8 bytes: bytes, strings

class Subject {
  constructor(kind, subject, input, matcher) {
    this.kind = kind;
    this.text = subject;
    this.input = input;
    this.size = (kind === SUBJECT_UTF8 ? input : subject).length;
    this.matcher = matcher;
    this.inBytes = kind !== SUBJECT_TEXT;
    this.index = this.pos = this.scanPos = this.scanUnits = 0;
  }

  seek(index) {
    if (this.kind === SUBJECT_BYTES) {
      this.pos = index > this.size ? 0 : index;
      return;
    }
    if (index === this.index) return;
    if (index < this.index || index > this.size) this.index = this.pos = 0;
    if (index <= this.size)
      this.pos = this.inBytes
        ? index === this.size
          ? this.text.length
          : byteIndex(this.text, index - this.index, this.pos)
        : alignToCodePoint(
            this.text,
            index === this.size ? index : Math.min(this.pos + index - this.index, this.size),
          );
    this.index = index;
  }

  piece(from, to) {
    const subject = this.text;
    return !this.inBytes
      ? subject.slice(from, to)
      : this.kind === SUBJECT_BYTES
        ? typeof subject === 'string'
          ? bytesOf(subject.slice(from, to))
          : copyOf(subject, from, to)
        : bytesOf(subject.slice(from, to)).toString();
  }

  finish(out) {
    return !this.inBytes
      ? out
      : this.kind === SUBJECT_BYTES
        ? bytesOf(out)
        : bytesOf(out).toString();
  }

  inputLength(from, to) {
    return this.kind === SUBJECT_UTF8 ? utf16Length(this.text, from, to) : to - from;
  }

  utf16Offset(pos) {
    if (this.kind !== SUBJECT_UTF8) return pos;
    for (;;) {
      const width = this.scanPos < pos ? utf16Width(charCodeAt(this.text, this.scanPos)) : 0,
        units = width === 4 ? 2 : width > 0 ? 1 : 0;
      if (!width || this.scanPos + width > pos) return this.scanUnits + units;
      this.scanPos += width;
      this.scanUnits += units;
    }
  }

  after(pos) {
    return !this.inBytes
      ? pos + codePointUnits(this.text, pos)
      : pos +
          utf8Width(typeof this.text === 'string' ? charCodeAt(this.text, pos) : this.text[pos]);
  }
}

const canUseNativeGlobal = (matcher, textLen, allowLineEnd = 0) => {
  const info = matcher.nativeInfo();
  if (!info || !info.unanchored || info.singleLine || matcher.atEnd || matcher.scanner) return 0;
  if (!info.unicode && matcher.literal === null && canBeEmpty(matcher.re)) return 0;
  if (info.guard) return 0;
  if (!matcher._pivotReady && textLen > 64) matcher.initPivot();
  return (
    !matcher.pivot ||
    (allowLineEnd && matcher.pivot.kind === PIVOT_RUN_AT_LINE_END) ||
    (matcher.pivot.kind !== PIVOT_RUN_AT_LINE_END && textLen <= 256)
  );
};

function* matchAllNative(rx, text, from) {
  for (const len = text.length; from <= len;) {
    rx.lastIndex = from;
    const match = rx.exec(text);
    if (!match) return;
    from = match.index + match[0].length;
    if (!match[0].length) from += codePointUnits(text, from);
    yield match;
  }
}

function bindRE2(privateAccess, RE2) {
  const patternOf = (instance, state = privateAccess.sharedState(instance)) => {
    if (!state.pattern) {
      const tree =
          privateAccess.ast(instance) ??
          (state.plainLiteral === null && state.foldedLiteral === null
            ? privateAccess.parsedAst(instance)
            : null),
        parsed =
          state.plainLiteral !== null && state.plainLiteral === state.re2Source
            ? true
            : tree
              ? { re: tree, groupCount: state.groupCount, groupNames: state.groupNames }
              : null;
      state.pattern = new Pattern(
        state.re2Source,
        {
          ignoreCase: (state.flags & FLAG_IGNORE_CASE) !== 0,
          dotAll: (state.flags & FLAG_DOT_ALL) !== 0,
        },
        parsed,
      );
    }
    return state.pattern;
  };

  const textMatcher = (instance, state = privateAccess.sharedState(instance)) => {
    if (!state.matcher) {
      const pattern = patternOf(instance, state);
      if (!pattern.needsBytes) {
        const matcher = pattern.text;
        matcher.init();
        state.matcher = matcher;
      }
    }
    return state.matcher;
  };

  const subjectOf = (instance, state, input, whole) => {
    const pattern = patternOf(instance, state),
      lastIndex = privateAccess.getLastIndex(instance);
    if (typeof input !== 'string') {
      const buf = bufferOver(input);
      if (buf) {
        state.keptSubject = null;
        const subject = new Subject(
          SUBJECT_BYTES,
          whole && buf.length <= MAX_CARRIER ? buf.latin1Slice(0, buf.length) : buf,
          undefined,
          pattern.binary,
        );
        subject.seek(lastIndex);
        return subject;
      }
      input = `${input}`;
    }
    if (state.keptSubject && state.keptSubject.input === input) {
      state.keptSubject.seek(lastIndex);
      return state.keptSubject;
    }
    const matcher = textMatcher(instance, state);
    let subject;
    if (matcher) {
      subject = new Subject(SUBJECT_TEXT, input, input, matcher);
      state.keptSubject = alignToCodePoint(input, lastIndex) === lastIndex ? null : subject;
    } else {
      const carrier = textCarrier(input);
      subject =
        carrier === input
          ? new Subject(SUBJECT_TEXT, input, input, pattern.binary)
          : new Subject(SUBJECT_UTF8, carrier, input, pattern.binary);
      state.keptSubject = state.updatesLastIndex || lastIndex > 0 ? subject : null;
    }
    subject.seek(lastIndex);
    return subject;
  };
  const resetLastIndex = (instance, state) => {
      privateAccess.setLastIndex(instance, 0);
      if (state) {
        if (!state.matcher) state.keptSubject = null;
        if (state.tail !== null) state.tailText = state.tail = null;
      }
    },
    noMatch = (instance, state) => {
      if (state.updatesLastIndex) resetLastIndex(instance, state);
      return null;
    };

  // What a global match returns; a match also resets lastIndex.
  const allMatches = (instance, state, out) => {
    if (!out.length) return null;
    resetLastIndex(instance, state);
    return out;
  };

  const pieces = (subject, bounds) => {
    const out = [];
    for (let i = 0; i < bounds.length; i += 2)
      out.push(bounds[i] < 0 ? undefined : subject.piece(bounds[i], bounds[i + 1]));
    return out;
  };

  const addGroups = (state, result, subject, bounds, from, base) => {
    const names = state.groupNames;
    result.groups = names.length ? groupsObject(names, result) : undefined;
    if (!state.hasIndices) return;
    const indices = [];
    for (let i = 0; i < bounds.length; i += 2) {
      if (bounds[i] < 0) indices.push(undefined);
      else {
        const start = base + subject.inputLength(from, bounds[i]);
        indices.push([start, start + subject.inputLength(bounds[i], bounds[i + 1])]);
      }
    }
    indices.groups = names.length ? groupsObject(names, indices) : undefined;
    result.indices = indices;
  };

  const withLastIndexExec = (instance, state, compiledExec, isBuffer) => (text) => {
    const from = privateAccess.getLastIndex(instance);
    if (from > text.length) return noMatch(instance, state);
    if (!isBuffer && from > 0 && alignToCodePoint(text, from) !== from) return exec(instance, text);
    const result = compiledExec(text, from);
    if (!result) return noMatch(instance, state);
    privateAccess.setLastIndex(instance, result.index + result[0].length);
    return result;
  };
  const withLastIndexFind = (instance, state, find, isBuffer) => (text) => {
    const from = state.updatesLastIndex ? privateAccess.getLastIndex(instance) : 0;
    if (from > text.length) return noMatch(instance, state);
    if (!isBuffer && from > 0 && alignToCodePoint(text, from) !== from) return exec(instance, text);
    const bounds = find(text, from);
    if (!bounds) return noMatch(instance, state);
    const result = asMatch(
      [isBuffer ? copyOf(text, bounds[0], bounds[1]) : text.slice(bounds[0], bounds[1])],
      bounds[0],
      text,
    );
    if (state.updatesLastIndex) privateAccess.setLastIndex(instance, bounds[1]);
    return result;
  };

  const makeBufferTest = (binary) => {
    if (binary.literal !== null) return (buf) => binary.findNeedleBytes(buf, 0) >= 0;
    if (binary.caseInsensitiveScanner) {
      const scanner = binary.caseInsensitiveScanner;
      return (buf) => scanner.findBytes(buf, 0) >= 0;
    }
    const rangeTest = binary.utf8 ? null : makeByteRangeTest(binary.re);
    if (rangeTest) return rangeTest;
    binary.initScanners();
    if (binary.testScanner?.findBytes) {
      const find = binary.testScanner.findBytes;
      return (buf) => find(buf, 0) !== null;
    }
    const compiled = binary.jsTest(1);
    if (compiled?.test) return compiled.test;
    const machine = binary.trimmedMachine();
    if (!machine.anchoredEndOnly && !machine.anchoredBothEnds) {
      const dfa = machine.searchDFA();
      if (binary.utf8)
        return binary.needle
          ? (buf) =>
              binary.findNeedleBytes(buf, binary.needleAt) >= 0 &&
              dfa.searchForwardUtf8(buf, 0, false) >= 0
          : (buf) => dfa.searchForwardUtf8(buf, 0, false) >= 0;
      return binary.needle
        ? (buf) =>
            binary.findNeedleBytes(buf, binary.needleAt) >= 0 &&
            dfa.searchForward(buf, 0, false) >= 0
        : (buf) => dfa.searchForward(buf, 0, false) >= 0;
    }
    if (machine.anchoredEndOnly) {
      const dfa = machine.backDFA();
      return (buf) => dfa.searchBackward(buf, buf.length, 0, false) >= 0;
    }
    return null;
  };
  const test = (instance, input) => {
    const state = privateAccess.sharedState(instance),
      { updatesLastIndex, sticky } = state;
    if (typeof input === 'string') {
      const matcher = textMatcher(instance, state);
      if (matcher) {
        if (!updatesLastIndex) {
          const result = matcher.test(input, 0);
          if (matcher.nativeTest) privateAccess.setTestRegExp(instance, matcher.nativeTest);
          const fastTest =
            matcher.fastTest ?? (matcher.nativeTest ? null : (text) => matcher.test(text, 0));
          if (fastTest) privateAccess.setTestFn(instance, fastTest);
          return result;
        }
        const lastIndex = privateAccess.getLastIndex(instance);
        if (
          !state.keptSubject &&
          lastIndex <= input.length &&
          alignToCodePoint(input, lastIndex) === lastIndex
        ) {
          if (matcher.find(input, lastIndex, sticky, false, null, state) < 0) {
            resetLastIndex(instance, state);
            return false;
          }
          privateAccess.setLastIndex(instance, matcher.lastEnd);
          return true;
        }
      }
    } else if (Buffer.isBuffer(input) && !updatesLastIndex) {
      const binary = patternOf(instance, state).binary;
      binary.init();
      const bufTest = makeBufferTest(binary);
      if (bufTest) return (state.bufferTest = bufTest)(input);
      return binary.test(input, 0);
    }
    const subject = subjectOf(instance, state, input, 0),
      { matcher } = subject;
    if (!updatesLastIndex) return matcher.test(subject.text, 0);
    const tailState = subject.kind !== SUBJECT_BYTES ? state : null;
    if (
      privateAccess.getLastIndex(instance) <= subject.size &&
      matcher.find(subject.text, subject.pos, sticky, false, null, tailState) >= 0
    ) {
      privateAccess.setLastIndex(
        instance,
        privateAccess.getLastIndex(instance) + subject.inputLength(subject.pos, matcher.lastEnd),
      );
      return true;
    }
    resetLastIndex(instance, state);
    return false;
  };

  // Runs a native RegExp that needs no lastIndex, and lets later calls go to it directly where
  // every text can.
  const execNativeFirst = (instance, matcher, info, input, hasIndices, rx) => {
    const needle =
        info.guard ||
        (matcher.needle.length >= 3 &&
          !matcher.atStart &&
          (hasIndices || info.unicode || !matcher.prefix.includes(matcher.needle)))
          ? matcher.needle
          : '',
      needleAt = matcher.needleAt;
    if (matcher.pivot) {
      if (input.length <= 256 && matcher.needle.length >= 2)
        privateAccess.setExecFn(instance, (text) =>
          text.length <= 256 ? rx.exec(text) : exec(instance, text),
        );
      return rx.exec(input);
    }
    if (!info.singleLine && !needle) {
      privateAccess.setExecRegExp(instance, rx);
      return rx.exec(input);
    }
    const execText = !info.singleLine
      ? (text) => (text.indexOf(needle, needleAt) < 0 ? null : rx.exec(text))
      : !needle
        ? (text) => (text.indexOf('\n') < 0 ? rx.exec(text) : exec(instance, text))
        : null;
    if (execText) {
      privateAccess.setExecFn(instance, execText);
      return execText(input);
    }
    return rx.exec(input);
  };

  const execString = (instance, state, input, matcher, lastIndex, tail = null) => {
    const { updatesLastIndex, sticky, hasIndices, groupCount, groupNames, flags } = state;
    if (!matcher.prefilter(input, lastIndex, 1)) return noMatch(instance, state);
    if (input.length > 64) matcher.initPivot();
    else matcher.initScanners();
    const info = matcher.nativeInfo(),
      global = (flags & FLAG_GLOBAL) !== 0;
    if (
      !updatesLastIndex &&
      !sticky &&
      !lastIndex &&
      info &&
      info.unanchored &&
      !info.singleLine &&
      !matcher.atEnd &&
      !matcher.scanner &&
      info.namesOk &&
      !matcher.endCheck &&
      (!info.guard || matcher.needle) &&
      (!matcher.pivot || (input.length <= 256 && matcher.needle.length >= 2))
    ) {
      const rx = matcher.nativeRx(hasIndices ? 'd' : '');
      if (rx) return execNativeFirst(instance, matcher, info, input, hasIndices, rx);
    }
    if (!sticky && !hasIndices) {
      const compiled = matcher.jsExec(info !== null && info.guard !== null);
      if (compiled) {
        if (compiled.kind === JS_EXEC_AT_END || compiled.kind === JS_PIVOT_EXEC) {
          const compiledExec = compiled.exec;
          if (!updatesLastIndex) {
            privateAccess.setExecFn(instance, compiledExec);
            if (!lastIndex) return compiledExec(input, 0);
          } else {
            const wrapped = withLastIndexExec(instance, state, compiledExec, 0);
            privateAccess.setExecFn(instance, wrapped);
            return wrapped(input);
          }
          const result = compiledExec(input, lastIndex);
          if (!result) return noMatch(instance, state);
          if (lastIndex > 0) result.index -= lastIndex;
          return result;
        }
        if (
          compiled.kind === JS_FIND_AT_END ||
          compiled.kind === JS_BOUNDS ||
          compiled.kind === JS_PIVOT
        ) {
          const endAnchored = compiled.kind === JS_FIND_AT_END,
            find = compiled.find;
          if (!groupCount) {
            if (!updatesLastIndex) {
              const wrapped = endAnchored
                ? (text) => {
                    const start = find(text, 0);
                    return start < 0 ? null : asMatch([text.slice(start)], start, text);
                  }
                : withLastIndexFind(instance, state, find, 0);
              privateAccess.setExecFn(instance, wrapped);
              if (!lastIndex) return wrapped(input);
            } else if (!endAnchored) {
              const wrapped = withLastIndexFind(instance, state, find, 0);
              privateAccess.setExecFn(instance, wrapped);
              return wrapped(input);
            }
          }
          let bounds = find(input, lastIndex);
          if (endAnchored) bounds = bounds < 0 ? null : [bounds, input.length];
          if (!bounds) return noMatch(instance, state);
          if (updatesLastIndex) privateAccess.setLastIndex(instance, bounds[1]);
          return asMatch(
            [input.slice(bounds[0], bounds[1])],
            updatesLastIndex ? bounds[0] : bounds[0] - lastIndex,
            input,
          );
        }
      }
      if (matcher.scanner && !groupCount) {
        const wrapped = withLastIndexFind(instance, state, matcher.scanner.find, 0);
        if (!updatesLastIndex) {
          privateAccess.setExecFn(instance, wrapped);
          if (!lastIndex) return wrapped(input);
        } else if (global) {
          privateAccess.setExecFn(instance, wrapped);
          return wrapped(input);
        }
      }
    }
    const usePivot = !sticky && matcher.pivot && input.length - lastIndex > 256;
    if (
      info &&
      !usePivot &&
      (!info.singleLine || input.indexOf('\n') < 0) &&
      (sticky || (info.unanchored && !matcher.scanner))
    ) {
      if (
        !updatesLastIndex &&
        !lastIndex &&
        !matcher.atEnd &&
        info.namesOk &&
        !matcher.endCheck &&
        (!info.guard || matcher.needle)
      ) {
        const rx = matcher.nativeRx(hasIndices ? 'd' : '');
        if (rx) return execNativeFirst(instance, matcher, info, input, hasIndices, rx);
      }
      const start = !sticky && matcher.atEnd ? matcher.endSearchStart(input, lastIndex) : lastIndex,
        match = matcher.execNative(input, start, sticky, hasIndices);
      if (match !== undefined) {
        if (!match) return noMatch(instance, state);
        if (!updatesLastIndex && lastIndex > 0) {
          match.index -= lastIndex;
          if (hasIndices)
            for (const span of match.indices)
              if (span) {
                span[0] -= lastIndex;
                span[1] -= lastIndex;
              }
        }
        if (!info.namesOk && groupNames.length) {
          match.groups = groupsObject(groupNames, match);
          if (hasIndices) match.indices.groups = groupsObject(groupNames, match.indices);
        }
        if (updatesLastIndex) privateAccess.setLastIndex(instance, match.index + match[0].length);
        return match;
      }
    }
    if (!hasIndices) {
      let start, end, result;
      const tailState = !tail && updatesLastIndex ? state : null;
      if (!groupCount) {
        start = matcher.find(input, lastIndex, sticky, true, tail, tailState);
        if (start < 0) return noMatch(instance, state);
        end = matcher.lastEnd;
        result = [input.slice(start, end)];
      } else {
        const bounds = matcher.exec(input, lastIndex, sticky, true, tail, tailState);
        if (!bounds) return noMatch(instance, state);
        start = bounds[0];
        end = bounds[1];
        result = [input.slice(start, end)];
        for (let k = 2; k < bounds.length; k += 2)
          result.push(bounds[k] < 0 ? undefined : input.slice(bounds[k], bounds[k + 1]));
      }
      if (updatesLastIndex) privateAccess.setLastIndex(instance, end);
      return asMatch(
        result,
        updatesLastIndex ? start : start - lastIndex,
        input,
        groupNames.length ? groupsObject(groupNames, result) : undefined,
      );
    }
  };

  const execBuffer = (instance, state, input, lastIndex) => {
    const { updatesLastIndex, sticky, hasIndices, groupCount, groupNames } = state;
    const len = input.length;
    if (lastIndex > len && updatesLastIndex) return noMatch(instance, state);
    const from = lastIndex > len ? 0 : lastIndex,
      bin = patternOf(instance, state).binary;
    if (!sticky && !hasIndices) {
      const compiled = bin.jsExec(1);
      if (
        compiled &&
        (compiled.kind === JS_PIVOT_EXEC ||
          compiled.kind === JS_EXEC_AT_END ||
          (compiled.kind === JS_PIVOT && !groupCount))
      ) {
        if (compiled.kind === JS_PIVOT) {
          if (updatesLastIndex || !from)
            return (state.bufferExec = withLastIndexFind(instance, state, compiled.find, 1))(input);
        } else {
          const compiledExec = compiled.exec;
          if (!updatesLastIndex && !from) return (state.bufferExec = compiledExec)(input, 0);
          if (updatesLastIndex && compiled.kind === JS_PIVOT_EXEC)
            return (state.bufferExec = withLastIndexExec(instance, state, compiledExec, 1))(input);
          const result = compiledExec(input, from);
          if (!result) return noMatch(instance, state);
          if (!updatesLastIndex && from > 0) result.index -= from;
          if (updatesLastIndex)
            privateAccess.setLastIndex(instance, result.index + result[0].length);
          return result;
        }
      }
    }
    const bounds = bin.exec(input, from, sticky);
    if (!bounds) return noMatch(instance, state);
    const result = [];
    for (let i = 0; i < bounds.length; i += 2)
      result.push(bounds[i] < 0 ? undefined : copyOf(input, bounds[i], bounds[i + 1]));
    asMatch(
      result,
      updatesLastIndex ? bounds[0] : bounds[0] - from,
      input,
      groupNames.length ? groupsObject(groupNames, result) : undefined,
    );
    if (hasIndices) {
      const base = updatesLastIndex ? 0 : -from,
        indices = [];
      for (let i = 0; i < bounds.length; i += 2)
        indices.push(bounds[i] < 0 ? undefined : [bounds[i] + base, bounds[i + 1] + base]);
      indices.groups = groupNames.length ? groupsObject(groupNames, indices) : undefined;
      result.indices = indices;
    }
    if (updatesLastIndex) privateAccess.setLastIndex(instance, bounds[1]);
    return result;
  };
  const exec = (instance, input, tail = null) => {
    const state = privateAccess.sharedState(instance),
      { updatesLastIndex, sticky } = state,
      lastIndex = privateAccess.getLastIndex(instance);
    if (typeof input === 'string') {
      const matcher = textMatcher(instance, state);
      if (
        matcher &&
        !state.keptSubject &&
        lastIndex <= input.length &&
        alignToCodePoint(input, lastIndex) === lastIndex
      ) {
        const result = execString(instance, state, input, matcher, lastIndex, tail);
        if (result !== undefined) return result;
      }
    } else if (Buffer.isBuffer(input)) return execBuffer(instance, state, input, lastIndex);
    else if (input instanceof Uint8Array) {
      // A plain Uint8Array takes the Buffer path over the same bytes, without a copy
      const result = execBuffer(instance, state, bufferOver(input), lastIndex);
      if (result) result.input = input;
      return result;
    }
    const subject = subjectOf(instance, state, input, 0),
      { text, matcher: subjectMatcher, pos } = subject,
      subjectTail = subject.kind !== SUBJECT_BYTES ? tail : null,
      tailState = !subjectTail && updatesLastIndex && subject.kind !== SUBJECT_BYTES ? state : null,
      bounds =
        lastIndex <= subject.size || !updatesLastIndex
          ? subjectMatcher.exec(text, pos, sticky, false, subjectTail, tailState)
          : null;
    if (!bounds) return noMatch(instance, state);
    const base = updatesLastIndex ? lastIndex : 0,
      result = pieces(subject, bounds);
    result.index = base + subject.inputLength(pos, bounds[0]);
    result.input = input;
    addGroups(state, result, subject, bounds, pos, base);
    if (updatesLastIndex)
      privateAccess.setLastIndex(instance, lastIndex + subject.inputLength(pos, bounds[1]));
    return result;
  };
  const search = (instance, input) => {
    const state = privateAccess.sharedState(instance),
      sticky = state.sticky;
    if (typeof input === 'string') {
      const matcher = textMatcher(instance, state);
      if (matcher) return matcher.find(input, 0, sticky);
    } else if (Buffer.isBuffer(input))
      return patternOf(instance, state).binary.find(input, 0, sticky);
    const subject = subjectOf(instance, state, input, 0),
      start = subject.matcher.find(subject.text, 0, sticky);
    return start < 0 ? -1 : subject.inputLength(0, start);
  };

  const matchAllString = (instance, state, input, matcher) => {
    if (!matcher._pivotReady && input.length > 64) matcher.initPivot();
    else matcher.initScanners();
    if (matcher.pivot && (input.length > 256 || matcher.pivot.kind === PIVOT_TO_LINE_END)) {
      const pivot = matcher.pivot,
        found = matchAllWithPivot(pivot, input);
      if (found !== null) {
        privateAccess.setMatchFn(instance, (text) =>
          allMatches(instance, state, matchAllWithPivot(pivot, text)),
        );
        return allMatches(instance, state, found);
      }
    }
    if (matcher.scanner) {
      const find = matcher.scanner.find,
        out = [],
        len = input.length;
      for (let pos = 0; pos <= len;) {
        const bounds = find(input, pos);
        if (!bounds) break;
        out.push(input.slice(bounds[0], bounds[1]));
        pos = bounds[1] > bounds[0] ? bounds[1] : bounds[0] + codePointUnits(input, bounds[0]);
      }
      return allMatches(instance, state, out);
    }
    if (canUseNativeGlobal(matcher, input.length)) {
      const globalRx = matcher.nativeRx('g');
      if (globalRx) {
        const matchText = (text) => {
          globalRx.lastIndex = 0;
          const result = text.match(globalRx);
          if (result) resetLastIndex(instance, state);
          return result;
        };
        if (!matcher.pivot) privateAccess.setMatchFn(instance, matchText);
        return matchText(input);
      }
    }
    const out = [],
      tail = failedTail(input);
    for (let pos = 0; pos <= input.length;) {
      const start = matcher.find(input, pos, false, false, tail);
      if (start < 0) break;
      const end = matcher.lastEnd;
      out.push(input.slice(start, end));
      pos = end > start ? end : start + codePointUnits(input, start);
    }
    return allMatches(instance, state, out);
  };

  const matchOnceString = (instance, state, input, matcher, lastIndex) => {
    if (!state.hasIndices) {
      const compiled = matcher.jsExec(1);
      if (compiled?.kind === JS_PIVOT_EXEC) {
        privateAccess.setMatchFn(instance, compiled.exec);
        return compiled.exec(input, 0);
      }
      const info = matcher.nativeInfo();
      if (
        info &&
        info.unanchored &&
        !info.singleLine &&
        !matcher.atEnd &&
        !matcher.scanner &&
        !matcher.pivot &&
        info.namesOk &&
        !matcher.endCheck &&
        !info.guard
      ) {
        const rx = matcher.nativeRx('');
        if (rx) {
          const execText = (text) => rx.exec(text);
          privateAccess.setMatchFn(instance, execText);
          return execText(input);
        }
      }
    }
    const saved = lastIndex;
    privateAccess.setLastIndex(instance, 0);
    const result = instance.exec(input);
    privateAccess.setLastIndex(instance, saved);
    return result;
  };
  const match = (instance, input) => {
    const state = privateAccess.sharedState(instance),
      global = (state.flags & FLAG_GLOBAL) !== 0,
      { sticky } = state,
      lastIndex = privateAccess.getLastIndex(instance);
    if (typeof input === 'string') {
      const matcher = textMatcher(instance, state);
      if (matcher) {
        if (lastIndex > input.length) {
          resetLastIndex(instance, state);
          return null;
        }
        if (global && !sticky) return matchAllString(instance, state, input, matcher);
        if (!global && !sticky && !state.keptSubject)
          return matchOnceString(instance, state, input, matcher, lastIndex);
      }
    } else if (Buffer.isBuffer(input) && global && !sticky && lastIndex <= input.length) {
      const ops = patternOf(instance, state).binary.stringOps();
      if (ops?.kind === OPS_BYTES)
        return (state.bufferMatch = (buf) => {
          const result = ops.matchAll(buf);
          if (result) resetLastIndex(instance, state);
          return result;
        })(input);
    }
    const subject = subjectOf(instance, state, input, global);
    if (lastIndex > subject.size) {
      resetLastIndex(instance, state);
      return null;
    }
    const { text, matcher: subjectMatcher } = subject;
    if (global) {
      const out = [],
        tail = failedTail(text);
      for (let pos = 0; pos <= text.length;) {
        const start = subjectMatcher.find(text, pos, sticky, false, tail);
        if (start < 0) break;
        const end = subjectMatcher.lastEnd;
        out.push(subject.piece(start, end));
        pos = end > start ? end : subject.after(start);
      }
      return allMatches(instance, state, out);
    }
    const pos = sticky ? subject.pos : 0,
      bounds = subjectMatcher.exec(text, pos, sticky);
    if (!bounds) {
      if (sticky) resetLastIndex(instance, state);
      return null;
    }
    const result = pieces(subject, bounds);
    result.index = subject.inputLength(0, bounds[0]);
    result.input = input;
    addGroups(state, result, subject, bounds, pos, 0);
    if (sticky)
      privateAccess.setLastIndex(instance, lastIndex + subject.inputLength(pos, bounds[1]));
    return result;
  };
  const split = (instance, input, limit) => {
    const state = privateAccess.sharedState(instance),
      maxPieces = splitLimit(limit),
      limitArg = nativeSplitLimit(limit);
    if (typeof input === 'string' && input.length > 0) {
      const matcher = textMatcher(instance, state);
      if (matcher) {
        const ops = matcher.stringOps();
        if (ops?.kind === OPS_SPLIT) {
          const splitText = (text, limit) => ops.split(text, splitLimit(limit));
          privateAccess.setSplitFn(instance, splitText);
          return splitText(input, limit);
        }
        if (ops?.kind === OPS_OPTIONAL_CHAR) {
          const rx = canUseNativeGlobal(matcher, input.length) ? matcher.nativeRx('') : null;
          if (rx) {
            const splitText = (text, limit) => {
              const max = nativeSplitLimit(limit);
              return text.includes(ops.optional) ? text.split(rx, max) : text.split(ops.lit, max);
            };
            privateAccess.setSplitFn(instance, splitText);
            return splitText(input, limit);
          }
          if (!input.includes(ops.optional)) return input.split(ops.lit, limitArg);
        }
        if (
          canUseNativeGlobal(matcher, input.length) &&
          (matcher.literal !== null || !canBeEmpty(patternOf(instance, state).re))
        ) {
          const rx = matcher.nativeRx('');
          if (rx) {
            if (!matcher.pivot)
              privateAccess.setSplitFn(instance, (text, limit) =>
                text.split(rx, nativeSplitLimit(limit)),
              );
            return input.split(rx, limitArg);
          }
        }
      }
    } else if (Buffer.isBuffer(input) && input.length > 0) {
      const ops = patternOf(instance, state).binary.stringOps();
      if (ops?.kind === OPS_BYTES)
        return (state.bufferSplit = (buf, limit) => ops.split(buf, splitLimit(limit)))(
          input,
          limit,
        );
    }
    const subject = subjectOf(instance, state, input, 1),
      { text, matcher: subjectMatcher } = subject,
      size = text.length,
      hasGroups = state.groupCount > 0,
      tail = failedTail(text),
      out = [];
    let pos = 0,
      nonEmpty = 0;
    while (pos < size && out.length < maxPieces) {
      const bounds = hasGroups ? subjectMatcher.exec(text, pos, false, false, tail) : null,
        start = hasGroups
          ? bounds
            ? bounds[0]
            : -1
          : subjectMatcher.find(text, pos, false, false, tail);
      if (start < 0) break;
      const end = hasGroups ? bounds[1] : subjectMatcher.lastEnd;
      nonEmpty = end > start;
      if (nonEmpty) {
        out.push(subject.piece(pos, start));
        pos = end;
        if (hasGroups)
          for (let i = 2; i < bounds.length; i += 2)
            out.push(bounds[i] < 0 ? undefined : subject.piece(bounds[i], bounds[i + 1]));
      } else {
        do {
          const next = Math.min(subject.after(pos), size);
          out.push(subject.piece(pos, next));
          pos = next;
        } while (pos <= start && pos < size && out.length < maxPieces);
      }
    }
    if (out.length < maxPieces && (pos < size || nonEmpty)) out.push(subject.piece(pos, size));
    if (!out.length) return [input];
    if (out.length > maxPieces) out.length = maxPieces;
    return out;
  };
  const asUtf8Subject = (instance, state, subject) => {
    const bytesSubject = new Subject(
      SUBJECT_UTF8,
      textCarrier(subject.text),
      subject.text,
      patternOf(instance, state).binary,
    );
    bytesSubject.seek(subject.pos);
    bytesSubject.index = subject.index;
    if (state.keptSubject) state.keptSubject = bytesSubject;
    return bytesSubject;
  };
  const replaceIn = (instance, state, subject, constant, expand) => {
    const { text, matcher: subjectMatcher } = subject,
      { sticky } = state,
      global = (state.flags & FLAG_GLOBAL) !== 0;
    let pos = sticky && !global ? subject.pos : 0,
      out = '',
      copied = 0,
      found = 0,
      asBytes = 0;
    const chunks = [],
      tail = global && failedTail(text);
    while (pos <= text.length) {
      let start,
        end,
        bounds = null;
      if (constant !== null) {
        start = subjectMatcher.find(text, pos, sticky, false, tail);
        if (start < 0) break;
        end = subjectMatcher.lastEnd;
      } else {
        bounds = subjectMatcher.exec(text, pos, sticky, false, tail);
        if (!bounds) break;
        start = bounds[0];
        end = bounds[1];
      }
      found = 1;
      if (sticky && !global)
        privateAccess.setLastIndex(
          instance,
          privateAccess.getLastIndex(instance) + subject.inputLength(pos, end),
        );
      let replacement = constant !== null ? constant : expand(text, bounds);
      if (out.length + start - copied > MAX_STRING_PIECE && subject.input === undefined) {
        chunks.push(bytesOf(out), subject.piece(copied, start));
        out = '';
        copied = start;
      }
      let gap = text.slice(copied, start);
      if (typeof replacement !== 'string') {
        if (!asBytes) out = textCarrier(out);
        asBytes = 1;
        replacement = replacement.carrier;
        gap = textCarrier(gap);
      } else if (asBytes) {
        replacement = textCarrier(replacement);
        gap = textCarrier(gap);
      }
      out += gap + replacement;
      copied = end;
      if (!global || (start === end && end === text.length)) break;
      pos = end > start ? end : Math.min(subject.after(start), text.length);
    }
    if (global || (sticky && !found)) resetLastIndex(instance, state);
    if (subject.input === undefined && (chunks.length || text.length - copied > MAX_STRING_PIECE))
      return Buffer.concat([...chunks, bytesOf(out), subject.piece(copied, text.length)]);
    const rest = text.slice(copied);
    return asBytes ? bytesOf(out + textCarrier(rest)).toString() : subject.finish(out + rest);
  };

  const replaceString = (instance, state, input, rep, matcher) => {
    const { groupCount, groupNames } = state,
      global = (state.flags & FLAG_GLOBAL) !== 0,
      remember = (replaceText) => {
        privateAccess.setReplaceCache(instance, { replacement: rep, global, replace: replaceText });
        if (global) resetLastIndex(instance, state);
        return replaceText(input);
      };
    const plainRep = typeof rep === 'string' && !rep.includes('$') && rep.isWellFormed(),
      ops = matcher.stringOps();
    if (ops && global) {
      if (ops.kind === OPS_TRIM_ENDS && rep === '') return remember(ops.trimEnds);
      if (ops.kind === OPS_REPLACE) {
        if (plainRep && ops.replaceConst) return remember((text) => ops.replaceConst(text, rep));
        if (typeof rep === 'function' && !wantsBuffers(rep) && !groupCount && ops.replaceFn) {
          state.stringReplace = (text, replacer) => {
            if (typeof replacer !== 'function' || wantsBuffers(replacer)) return undefined;
            const out = ops.replaceFn(text, replacer, replacerResult);
            if (out !== null) {
              resetLastIndex(instance, state);
              return out;
            }
          };
          const out = ops.replaceFn(input, rep, replacerResult);
          if (out !== null) {
            resetLastIndex(instance, state);
            return out;
          }
        }
      }
    }
    const compiled = matcher.jsExec(1);
    if (compiled?.kind === JS_PIVOT && compiled.replaceConst && plainRep)
      return remember((text) => compiled.replaceConst(text, rep, global));
    if (compiled?.kind === JS_PIVOT_EXEC) {
      const installPivotStringReplace = () => {
        if (state.stringReplace) return;
        state.stringReplace = (text, replacer) => {
          if (typeof replacer === 'string') {
            if (!replacer.includes('$') && replacer.isWellFormed() && compiled.replaceConst) {
              const out = compiled.replaceConst(text, replacer, global);
              if (global) resetLastIndex(instance, state);
              return out;
            }
            return undefined;
          }
          if (typeof replacer === 'function' && !wantsBuffers(replacer) && compiled.replaceFn) {
            const out = compiled.replaceFn(text, replacer, global, replacerResult);
            if (out !== null) {
              if (global) resetLastIndex(instance, state);
              return out;
            }
          }
        };
      };
      if (plainRep && compiled.replaceConst) {
        installPivotStringReplace();
        return remember((text) => compiled.replaceConst(text, rep, global));
      }
      if (typeof rep === 'string' && rep.isWellFormed()) {
        const template = parseTemplate(rep, 0, groupCount, groupNames);
        if (template.constant !== null && compiled.replaceConst)
          return remember((text) => compiled.replaceConst(text, template.constant, global));
        if (
          template.constant === null &&
          compiled.makeReplace &&
          rep.length <= MAX_COMPILED_TEMPLATE_LEN &&
          state.compiledTemplates < MAX_COMPILED_TEMPLATES
        ) {
          if (state.lastReplaceTemplate === rep) {
            state.lastReplaceTemplate = null;
            state.compiledTemplates++;
            const replaceText = compiled.makeReplace(template.parts, global);
            if (replaceText) return remember(replaceText);
          } else state.lastReplaceTemplate = rep;
        }
      } else if (typeof rep === 'function' && !wantsBuffers(rep) && compiled.replaceFn) {
        installPivotStringReplace();
        const out = compiled.replaceFn(input, rep, global, replacerResult);
        if (out !== null) {
          if (global) resetLastIndex(instance, state);
          return out;
        }
      }
    }
    if (!matcher._pivotReady && input.length > 64) matcher.initPivot();
    if (matcher.pivot?.kind === PIVOT_RUN_AT_LINE_END) {
      if (plainRep) {
        const table = matcher.pivot.table;
        return remember((text) => replaceRunsBeforeNewlines(table, text, rep, global));
      }
    }
    if (plainRep && canUseNativeGlobal(matcher, input.length, 1)) {
      const rx = matcher.nativeRx(global ? 'g' : '');
      if (rx) {
        const needle = matcher.needle && !matcher.atEnd && !matcher.atStart ? matcher.needle : '',
          needleAt = matcher.needleAt,
          replaceText = needle
            ? (text) =>
                text.indexOf(needle, needleAt) < 0
                  ? text
                  : ((rx.lastIndex = 0), text.replace(rx, rep))
            : (text) => ((rx.lastIndex = 0), text.replace(rx, rep));
        if (!matcher.pivot) return remember(replaceText);
        if (global) resetLastIndex(instance, state);
        return replaceText(input);
      }
    }
    if (!matcher.prefilter(input, 0, 1)) {
      if (global) resetLastIndex(instance, state);
      return input;
    }
  };
  const replace = (instance, input, rep) => {
    const state = privateAccess.sharedState(instance),
      { sticky, groupCount, groupNames } = state,
      global = (state.flags & FLAG_GLOBAL) !== 0,
      lastIndex = privateAccess.getLastIndex(instance);
    if (typeof input === 'string') {
      const matcher = textMatcher(instance, state);
      if (matcher) {
        if (lastIndex > input.length) return input;
        if (typeof rep !== 'string' && typeof rep !== 'function' && binaryCarrier(rep) === null)
          rep = `${rep}`;
        if (!sticky) {
          const result = replaceString(instance, state, input, rep, matcher);
          if (result !== undefined) return result;
        }
      }
    } else if (
      Buffer.isBuffer(input) &&
      !sticky &&
      global &&
      typeof rep === 'string' &&
      lastIndex <= input.length &&
      !rep.includes('$') &&
      rep.isWellFormed()
    ) {
      const ops = patternOf(instance, state).binary.stringOps();
      // Check the worst-case output before allocating scratch space. Long
      // replacements use the normal builder, which grows only for actual hits.
      if (
        ops?.kind === OPS_BYTES &&
        rep.length <= 4 &&
        input.length * Math.max(1, Buffer.byteLength(rep)) <= MAX_SCRATCH
      ) {
        const repBytes = Buffer.from(rep, 'utf8');
        state.bufferReplace = {
          replacement: rep,
          replacementBytes: repBytes,
          maxLength: Math.floor(MAX_SCRATCH / Math.max(1, repBytes.length)),
          replace: ops.replaceConst,
        };
        resetLastIndex(instance, state);
        return ops.replaceConst(input, repBytes);
      }
    }
    let subject = subjectOf(instance, state, input, 1);
    if (lastIndex > subject.size) return input;
    if (typeof rep === 'function') {
      const useBuffers = wantsBuffers(rep);
      if (useBuffers && !subject.inBytes) subject = asUtf8Subject(instance, state, subject);
      const { inBytes } = subject,
        view = useBuffers
          ? new Subject(SUBJECT_BYTES, subject.text, undefined, null)
          : inBytes
            ? new Subject(SUBJECT_UTF8, subject.text, '', null)
            : subject;
      if (view === subject && subject.text === subject.input && !groupCount)
        return replaceIn(instance, state, subject, null, (text, bounds) =>
          replacerResult(
            Reflect.apply(rep, globalThis, [text.slice(bounds[0], bounds[1]), bounds[0], input]),
            0,
          ),
        );
      const sortedGroupNames = sortedNames(groupNames);
      return replaceIn(instance, state, subject, null, (_text, bounds) => {
        const args = pieces(view, bounds);
        args.push(view.utf16Offset(bounds[0]), input);
        if (sortedGroupNames.length) args.push(groupsObject(sortedGroupNames, args));
        return replacerResult(Reflect.apply(rep, globalThis, args), inBytes);
      });
    }
    const bin = typeof rep === 'string' ? null : binaryReplacement(rep);
    let template = bin ? bin.text : `${rep}`.toWellFormed();
    if (template === null && !subject.inBytes) subject = asUtf8Subject(instance, state, subject);
    if (subject.inBytes) template = bin ? bin.carrier : textCarrier(template);
    if (
      state.replaceTemplate?.source !== template ||
      state.replaceTemplate.inBytes !== subject.inBytes
    )
      state.replaceTemplate = {
        source: template,
        inBytes: subject.inBytes,
        ...parseTemplate(template, subject.inBytes, groupCount, groupNames),
      };
    return replaceIn(
      instance,
      state,
      subject,
      state.replaceTemplate.constant,
      state.replaceTemplate.expand,
    );
  };
  function* matchAllFallback(re, text) {
    const clone = new RE2(re),
      state = privateAccess.sharedState(clone),
      tail = failedTail(text);
    clone.lastIndex = re.lastIndex;
    for (;;) {
      const fastExec = privateAccess.getExecFn(clone),
        match = fastExec && state.updatesLastIndex ? fastExec(text) : exec(clone, text, tail);
      if (!match) break;
      if (!match[0]) {
        const next = privateAccess.getLastIndex(clone);
        privateAccess.setLastIndex(clone, next + codePointUnits(text, next));
      }
      yield match;
    }
  }

  const matchAll = (instance, input) => {
    if (privateAccess.isRE2(instance)) {
      const state = privateAccess.sharedState(instance),
        matcher = textMatcher(instance, state),
        lastIndex = privateAccess.getLastIndex(instance);
      if (
        matcher &&
        !state.hasIndices &&
        !state.sticky &&
        alignToCodePoint(input, lastIndex) === lastIndex
      ) {
        if (!matcher._pivotReady && input.length > 64) matcher.initPivot();
        const pivot = matcher.pivot;
        if (
          pivot &&
          input.length > 256 &&
          pivot.kind === PIVOT_LINE_START_CHOICE &&
          pivot.groups &&
          !state.groupNames.length
        )
          return matchAllAtLineStart(pivot, input, lastIndex);
        if (canUseNativeGlobal(matcher, input.length) && matcher.nativeInfo().namesOk) {
          const globalRx = matcher.nativeRx('g');
          if (globalRx && (!lastIndex || !matcher.nativeInfo().guard))
            return matchAllNative(globalRx, input, lastIndex);
        }
      }
    }
    return matchAllFallback(instance, input);
  };
  return { matcherOf: textMatcher, test, exec, search, match, split, replace, matchAll };
}

module.exports = { Matcher, Pattern, flagBits, hugeAlphabet, trim, bindRE2 };
