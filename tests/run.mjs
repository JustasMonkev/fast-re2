// Runs all tests: node tests/run.mjs [more options for node --test]
// `tape-six`, which upstream's tests import, is replaced by tests/tape-six.mjs; nothing has to be installed.
import { spawnSync } from 'node:child_process';
import { globSync } from 'node:fs';
import { fileURLToPath } from 'node:url';

const here = fileURLToPath(new URL('.', import.meta.url));
const files = globSync(
  ['*.test.{mjs,cjs}', 'upstream/test-*.{mjs,cjs}', 'upstream/manual/test-*.mjs'],
  { cwd: here },
);
const { status } = spawnSync(
  process.execPath,
  ['--import', './use-tape-six.mjs', '--test', ...process.argv.slice(2), ...files.sort()],
  { cwd: here, stdio: 'inherit' },
);
process.exitCode = status ?? 1;
