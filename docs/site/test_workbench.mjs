import assert from 'node:assert/strict';
import fs from 'node:fs';
import {createReactiveRunner, PROFILES} from './runtime/reactive_runner.js';
import {loadModule} from './runtime/lesson_wasm.js';
import {evaluateWorkbench, formatWorkbenchOutput, resetWorkbenchSession} from './workbench.js';

const topic = JSON.parse(fs.readFileSync(new URL('./toc.json', import.meta.url)))
  .tiers.flatMap(tier => tier.topics).find(t => t.id === 'ddg-parallelism');
const code = topic.example.code;
const calls = [];
const runner = createReactiveRunner(async id => {
  const run = await loadModule(id);
  return arg => { calls.push([id, arg]); return run(arg); };
});
let slots = new Set();
for (const profile of PROFILES.keys()) {
  resetWorkbenchSession(runner, topic);
  calls.length = 0;
  // Corrupting example metadata cannot change execution.
  topic.example.expectedOutput = 'int:-999';
  const initial = await evaluateWorkbench(runner, topic, code, profile, 40);
  assert.equal(formatWorkbenchOutput(initial.res), 'int:44');
  assert.deepEqual(calls, [['quantize',40],[topic.example.wasm,4],[topic.example.wasm,4]]);
  assert.match(initial.svg, /Lesson result = 44/);
  assert.match(initial.table, />44</);
  assert.match(initial.chart, /Result 44/);
  slots.add(initial.res.dagViz.summary.memoSlots);

  calls.length = 0;
  const steady = await evaluateWorkbench(runner, topic, code, profile, 42);
  assert.deepEqual(calls, [['quantize',42]]);
  assert.equal(steady.res.dagViz.summary.earlyCutoffHits, 1);
  assert.match(steady.table, /cutoff_skipped/);
  assert.equal(steady.res.dagViz.nodes.find(n => n.name === 'Reference result').evalStatus, 'cached_cold');
  const change = await evaluateWorkbench(runner, topic, code, profile, 50);
  assert.equal(change.res.output, 'int:53');
  assert.match(change.chart, /Result 53/);
  assert.deepEqual(calls.slice(1), [['quantize',50],[topic.example.wasm,5]]);
  calls.length = 0;
  const back = await evaluateWorkbench(runner, topic, code, profile, 40);
  assert.equal(back.res.output, 'int:44');
  assert.equal(calls.length, profile === '#tiny' ? 2 : 1);
}
assert.equal(slots.size, 4);
calls.length = 0;
const switched = await evaluateWorkbench(runner, topic, code, '#balanced', 40);
assert.equal(switched.res.dagViz.summary.profile, '#balanced');
assert.equal(calls.length, 0);
const changedReference = await evaluateWorkbench(runner, topic, code, '#balanced', 40, 8);
assert.deepEqual(calls, [[topic.example.wasm,8]]);
assert.equal(changedReference.res.value, 44n);
assert.equal(changedReference.res.dagViz.nodes.find(n => n.name === 'Reference result').value, 92n);
console.log('WORKBENCH_TESTS_OK');
