// Deterministic work-counter scaling benchmark for the JS reactive playground scheduler (`P19` W5 / P1-6).
// Measures `MinHeap` Kahn & wave scheduler ops across N in {1024, 2048, 4096, 8192} plus an old
// O(k^2) `sort + shift` negative control.

import { parseProgram } from './reactive_parser.js';
import { createReactiveRunner } from './reactive_runner.js';

function buildFanoutProgram(n) {
  const lines = ['@reactive r = 1;'];
  for (let i = 0; i < n; i += 1) {
    lines.push(`y_${i} = r + ${i};`);
  }
  lines.push('y_0');
  return lines.join('\n');
}

// Reference copy of the legacy O(k^2) `queue.sort + shift` wave scheduler (negative control).
function legacySortShiftWaveOps(n) {
  const q = [];
  for (let i = 1; i <= n; i += 1) q.push(i);
  let ops = 0;
  while (q.length > 0) {
    // Model comparison count of sorting `q` + shifting all remaining elements.
    ops += q.length * Math.ceil(Math.log2(q.length + 1)) + q.length;
    q.sort((a, b) => a - b);
    q.shift();
  }
  return ops;
}

const sizes = [1024, 2048, 4096, 8192];
const runner = createReactiveRunner();
const report = [];

for (const n of sizes) {
  const src = buildFanoutProgram(n);
  const parsed = parseProgram(src);
  if (!parsed.ok) throw new Error(`parse failed at N=${n}: ${parsed.error}`);
  const sid = `scale_${n}`;
  const init = runner.eval(src, { sessionId: sid, profile: '#playground' });
  if (!init.ok) throw new Error(`init failed at N=${n}: ${init.error}`);
  const wave = runner.waveEdit(sid, { r: 2n }, '#playground');
  if (!wave.ok) throw new Error(`wave failed at N=${n}: ${wave.error}`);
  runner.resetSession(sid);
  report.push({
    n,
    parseOps: parsed.schedulerOps,
    waveOps: wave.dagViz.summary.schedulerOps,
    evalCount: wave.dagViz.summary.evalCount,
    negSortOps: legacySortShiftWaveOps(n),
  });
}

console.log(`WAVE_SCALING_JSON=${JSON.stringify(report)}`);
