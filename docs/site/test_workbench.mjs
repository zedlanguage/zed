// Regression verification for `docs/site/workbench.js` (`P19` W2).
import assert from 'node:assert/strict';

import { createReactiveRunner } from './runtime/reactive_runner.js';
import { evaluateWorkbench, formatWorkbenchOutput, resetWorkbenchSession } from './workbench.js';

const topic = {
  id: 'frames-dbsp',
  example: { code: 'main() -> int = 1;', expectedOutput: 'int:1', expectedTypes: [] },
};

// 1. Stub runner records exact `{ sessionId, profile }` forwarded by `evaluateWorkbench`.
let recordedOpts = null;
const stubRunner = {
  evaluateTopic(_t, _code, opts) {
    recordedOpts = opts;
    return { ok: true, mode: 'live', output: 'int:1', inlays: [], dagViz: null };
  },
};
const stubOut = await evaluateWorkbench(stubRunner, topic, 'x = 1;\nx', '#tiny');
assert.equal(stubOut.res.ok, true);
assert.equal(recordedOpts?.sessionId, 'topic:frames-dbsp');
assert.equal(recordedOpts?.profile, '#tiny');

// 2. Real runner renders reactive DAG SVG with `data-viz="reactive_dag"` and tracks wave sessions.
const runner = createReactiveRunner();
const w0 = await evaluateWorkbench(runner, topic, '@reactive s = 1;\ny = s + 1;\ny', '#balanced');
assert.equal(w0.res.ok, true);
assert.equal(w0.res.output, 'int:2');
assert.ok(w0.svg.includes('data-viz="reactive_dag"'), 'expected reactive_dag SVG');

const w1 = await evaluateWorkbench(runner, topic, '@reactive s = 2;\ny = s + 1;\ny', '#balanced');
assert.equal(w1.res.ok, true);
assert.equal(w1.res.output, 'int:3');
assert.equal(w1.res.dagViz?.summary?.waveIndex, 1);
assert.equal(w1.res.dagViz?.summary?.profile, '#balanced');
assert.ok(w1.svg.includes('data-viz="reactive_dag"'));

assert.equal(
  formatWorkbenchOutput({ ok: true, mode: 'verified_offline', output: 'int:42' }),
  '[verified offline · zedc] int:42',
);
assert.equal(
  formatWorkbenchOutput({ ok: false, mode: 'unsupported_subset', error: 'Line 1: syntax' }),
  'Error: Line 1: syntax',
);

resetWorkbenchSession(runner, topic);
console.log('WORKBENCH_TESTS_OK');
