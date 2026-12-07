// Differential parity driver (`docs/site/runtime/diff_driver.mjs`, P19 W5).
// Reads a JSON array of DAG workloads from stdin, runs each through `createReactiveRunner()`,
// and writes per-DAG actions + per-wave `{ ok, output, error, evalCount, earlyCutoffHits }` to stdout.

import fs from 'node:fs';
import { createReactiveRunner } from './reactive_runner.js';

const input = fs.readFileSync(0, 'utf8');
const cases = JSON.parse(input);
const runner = createReactiveRunner();
const results = [];

for (let i = 0; i < cases.length; i += 1) {
  const c = cases[i];
  const sid = `diff_${i}`;
  const init = runner.eval(c.program, { sessionId: sid, profile: c.profile });
  if (!init.ok) {
    results.push({ ok: false, error: init.error, actions: [], waves: [] });
    continue;
  }
  const waveOut = [];
  for (const wv of c.waves) {
    const patch = Object.create(null);
    patch[c.waveRoot] = BigInt(wv);
    const res = runner.waveEdit(sid, patch, c.profile);
    if (!res.ok) {
      waveOut.push({ ok: false, output: null, error: res.error, evalCount: 0, earlyCutoffHits: 0 });
    } else {
      waveOut.push({
        ok: true,
        output: res.output,
        error: null,
        evalCount: res.dagViz.summary.evalCount,
        earlyCutoffHits: res.dagViz.summary.earlyCutoffHits,
      });
    }
  }
  results.push({
    ok: true,
    initOutput: init.output,
    actions: init.plan,
    waves: waveOut,
  });
  runner.resetSession(sid);
}

process.stdout.write(`${JSON.stringify(results)}\n`);
