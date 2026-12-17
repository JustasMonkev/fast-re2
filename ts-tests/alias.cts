// The types when the package is installed under the name of the original:
//   "re2": "npm:fast-re2"
// tsconfig.json maps the name; tests/package.test.mjs checks that it is there.
import RE2 = require('re2');

const re: RE2 = new RE2('a', 'g');
const index: number | undefined = re.exec('b')?.index;
const bytes: Buffer = re.replace(Buffer.from('a'), 'b');
const found: number[] = new RE2.Set(['a']).match('a');
const same: typeof RE2 = RE2.RE2;

export = { index, bytes, found, same };
