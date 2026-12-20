import { execFileSync } from 'node:child_process';
import { readFileSync, writeFileSync, mkdtempSync, mkdirSync, cpSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { resolve, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import assert from 'node:assert/strict';

const here = fileURLToPath(new URL('.', import.meta.url));
const read = (path) => readFileSync(path, 'utf8');
const [checkout, source, output] = process.argv.slice(2).map((p) => resolve(p));
if (!output) throw Error('Usage: node build.mjs RATTLE_CHECKOUT JS_SOURCE NEW_DIRECTORY');
const reference = join(checkout, 'rattle/reference');
const work = mkdtempSync(join(tmpdir(), 'fast-re2-antt-'));
const project = {
  name: 'Kernels',
  mounts: {
    RattleReference: reference,
    'Rattle.syntax.specs': join(reference, 'mounts/syntax'),
    'Rattle.syntax.types': join(reference, 'mounts/syntax_types'),
    std: join(checkout, 'antt/lib'),
    native: join(checkout, 'antt/lib/native'),
  },
  'native-extensions': ['nat', 'char', 'string'],
};
writeFileSync(join(work, 'antt-project.json'), JSON.stringify(project));
mkdirSync(join(work, 'src'));
const bytes = readFileSync(join(here, 'kernels.rt'));
writeFileSync(
  join(work, 'src/Lib.antt'),
  read(join(here, 'Emit.antt')) + '\nvalue = build [ ' + bytes.join(', ') + ' ]\n',
);
const antt = process.env.ANTT || join(checkout, 'antt/target/debug/antt');
// The laws model the algorithms; they do not prove this emitter or its host bindings.
const laws = join(work, 'laws');
mkdirSync(laws);
cpSync(join(here, 'laws/src'), join(laws, 'src'), { recursive: true });
writeFileSync(
  join(laws, 'antt-project.json'),
  JSON.stringify({
    name: 'Laws',
    mounts: { std: project.mounts.std, native: project.mounts.native },
    'native-extensions': ['nat'],
  }),
);
execFileSync(antt, ['check', '--no-cache', 'src'], { cwd: laws, stdio: 'inherit' });
const raw = execFileSync(
  antt,
  ['nf', '--no-cache', '--step-limit', '5000000000', '--whole', 'src/Lib.antt', 'value'],
  { cwd: work, encoding: 'utf8' },
).trim();
assert.match(raw, /^(?:\d+ ∷ )+\[\]$/);
const generated = Buffer.from(raw.match(/\d+/g).map(Number)).toString();
assert(!generated.includes('@'), 'Unsupported syntax or Rattle rejected the crate: ' + generated);
writeFileSync(join(work, 'kernels.js'), generated);
console.log('Reference compilation + JS emission:', work);
const kernels = new Map(
  generated
    .trim()
    .split('\n')
    .map((line) => {
      const [, name, params, body] = /^function (\w+)\(([^)]*)\)\{(.+)\}$/.exec(line);
      return [name, { params, body }];
    }),
);
const body = (name) => kernels.get(name).body;

const classify = Function(kernels.get('classify').params, body('classify'));
const table = Array.from({ length: 128 }, (_, c) => classify(c));
for (let c = 0; c < 128; c++) {
  const ch = String.fromCharCode(c);
  assert.equal(
    table[c],
    c < 32 || c === 127
      ? 0
      : '^$.*+?()[]{}|\\'.includes(ch)
        ? 4
        : ch === '/'
          ? 3
          : /[A-Za-z]/.test(ch)
            ? 2
            : 1,
  );
}
// Host specializations: inline a string/array read rather than allocating
// a closure per call. Non-ASCII codes outside the table must map to 0.
const scan = (name, reader) =>
  body(name)
    .replaceAll('kind(i)', reader)
    .replace(/return i;$/, '');
const required = generated.split('\n').find((line) => line.startsWith('function required_end('));
function edit(str, start, end, insertion) {
  const a = str.indexOf(start),
    b = str.indexOf(end, a + start.length);
  assert(a >= 0 && b > a, 'Missing code region: ' + start);
  return str.slice(0, a) + insertion + '\n' + str.slice(b);
}
let api = read(join(source, 're2.js')),
  engine = read(join(source, 'lib/engine.js')),
  fast = read(join(source, 'lib/fast.js'));
api = edit(
  api,
  'const IS_SYNTAX_CHAR =',
  'const MAX_PLAIN_LITERAL =',
  `
const KIND = new Uint8Array([${table}]);
${required}
`,
);
api = api.replace(
  '  let unescaped =',
  `  let i=0;
  ${scan('literal', '(KIND[pattern.charCodeAt(i)]|0)')}
  if(i===n)return pattern;
  if(pattern.charCodeAt(i)!==92)return null;
  let unescaped =`,
);
api = api
  .replace('if (IS_SYNTAX_CHAR[c])', 'if (KIND[c]===4)')
  .replace('if (!IS_SYNTAX_CHAR[c])', 'if (KIND[c]!==4)')
  .replace(
    'IS_SYNTAX_CHAR[pattern.charCodeAt(open + 2)]',
    'KIND[pattern.charCodeAt(open + 2)]===4',
  );
api = edit(
  api,
  '      while (i < n) {\n        const d = pattern.charCodeAt(i);',
  '      if (folded) shape.hasLetter',
  scan('simple', '(KIND[pattern.charCodeAt(i)]|0)').replaceAll('ignore_case', 'ignoreCase'),
);
api = edit(
  api,
  '        const next = pattern.charCodeAt(i),\n          optional =',
  '          if (run.length > longestRun.length)',
  `
        const end=required_end(i,pattern.charCodeAt(i)|0,true);
        if (!folded) run += pattern.slice(start,end);
        if (end!==i||folded) {`,
);
api = api.replace('        IS_SYNTAX_CHAR,', '        KIND, required_end,');
engine = engine
  .replace('    IS_SYNTAX_CHAR,', '    KIND, required_end,')
  .replace(
    'requiredLiteral(pattern, ignoreCase, IS_SYNTAX_CHAR)',
    'requiredLiteral(pattern, ignoreCase, KIND, required_end)',
  )
  .replace(
    'requiredLiteral(source, ignoreCase, syntax)',
    'requiredLiteral(source, ignoreCase, kinds, required_end)',
  );
engine = edit(
  engine,
  '      const start = i;\n      let d = c;',
  '      quantifiable = 1;',
  `
      const start=i++;
      if (c===47) literalScanSawSlash=1;
      ${scan('set_span', '(kinds[source.charCodeAt(i)]|0)').replace('if(', 'if(k===3)literalScanSawSlash=1;if(')}
      if(!depth) {
        const end=required_end(i,source.charCodeAt(i)|0,false);
        run+=source.slice(start,end);
        if(end!==i)endRun();
      }`,
);
// A checkpoint is local to one search loop. Never reuse resized tables.
engine = edit(
  engine,
  '    if (tail.table !== this.table',
  '\n  }\n\n  searchForward',
  `
    if (tail.table !== this.table) return false;
    const {alphabet, table}=this;
    let prev=tail.state,i=tail.pos,c;
    ${body('join').replace('class_of(i)', '(c=text.charCodeAt(i),c<256?alphabet.latin1Class[c]:classAt(alphabet,text,i,text.length,c))').replace('step(prev,(cls&65535))', 'table[prev+(cls&CLASS_MASK)]').replace('65536', 'PAIR_BIT')}`,
);
// Inline the two window exits into the existing generated search loop.
// On success retain 'a' for the match position; on failure advance q.
const fragment = body('window')
  .replace('let a=q;', '')
  .replaceAll('delta', '${min-1}')
  .replace('accepts((a-1))', '(c=${read("a-1")},(${test}))')
  .replace('return (a+${min-1});', 'q=a+${min-1};continue;')
  .replace('return q;', '');
assert(!/return|accepts/.test(fragment));
fast = fast.replace(
  'isTest && !notAscii && !wordRight',
  body('enough')
    .slice(7, -1)
    .replace('test', 'isTest')
    .replace('wide', 'notAscii')
    .replace('right', 'wordRight'),
);
fast = edit(
  fast,
  '      : \`while(a>q-',
  '    const onCandidate = (onHit) => {',
  '      : \`' + fragment + '\`;',
);
for (const s of [api, fast, engine]) {
  assert(!s.includes('IS_SYNTAX_CHAR'));
  new Function(s);
}
// Fail rather than silently benchmarking the original after a source change.
for (const [file, markers] of [
  [
    api,
    ['KIND[pattern.charCodeAt(i)]', 'required_end(i,pattern.charCodeAt(i)', 'KIND, required_end,'],
  ],
  [
    engine,
    [
      'kinds[source.charCodeAt(i)]',
      'required_end(i,source.charCodeAt(i)',
      'table[prev+(cls&CLASS_MASK)]',
      'KIND, required_end,',
    ],
  ],
  [fast, [fragment, 'testWindow = ((isTest&&!(notAscii))&&!(wordRight))']],
]) {
  for (const marker of markers) assert(file.includes(marker), 'Missing specialization: ' + marker);
}
mkdirSync(output);
for (const file of ['lib', 'LICENSE', 'README.md', 'package.json', 're2.d.ts'])
  cpSync(join(source, file), join(output, file), { recursive: true });
for (const [file, s] of [
  ['re2.js', api],
  ['lib/engine.js', engine],
  ['lib/fast.js', fast],
])
  writeFileSync(join(output, file), s);
console.log('Built', output);
