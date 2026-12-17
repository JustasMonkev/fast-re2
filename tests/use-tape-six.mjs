// Makes `import 'tape-six'` and `require('tape-six')` load tests/tape-six.mjs.
import { registerHooks } from 'node:module';

const url = new URL('./tape-six.mjs', import.meta.url).href;
registerHooks({
  resolve: (specifier, context, next) =>
    specifier === 'tape-six' ? { url, shortCircuit: true } : next(specifier, context),
});
