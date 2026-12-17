'use strict';
// The switch for generated code. Without it everything still works, on the DFA alone.
//
// No module of this package is loaded when it is first needed: the timeout of node:vm could stop that half way, and
// the process would be left with half a module.
const { generate } = require('./gen.js');

let enabled = !/^(0|off|no|false)$/i.test(process.env.FAST_RE2_CODEGEN ?? '');

/** Turns generated code on or off for functions not written yet, and returns the previous setting. */
function setCodegen(on) {
  const before = enabled;
  enabled = Boolean(on);
  return before;
}

/** generate(), or null when code generation is off or not allowed. */
function tryGenerate(options) {
  if (!enabled) return null;
  try {
    return generate(options);
  } catch (e) {
    // node --disallow-code-generation-from-strings, or a realm that forbids it
    if (!(e instanceof EvalError)) throw e;
    enabled = false;
    return null;
  }
}

module.exports = { setCodegen, tryGenerate };
