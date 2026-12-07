// Interactive Reactive Workbench controller (`docs/site/workbench.js`).
// Bridges `app.js` topic editors with persistent `sessionId` waves, `ReactivityProfile`
// selection, and live `renderReactiveDagSvg` visualization.

import { renderReactiveDagSvg } from './visualizers/dag_viz.js';

export function formatWorkbenchOutput(res) {
  if (!res) return 'Error: evaluation failed';
  if (!res.ok) return `Error: ${res.error ?? 'evaluation failed'}`;
  if (res.mode === 'verified_offline' || res.mode === 'verified_offline_experiment') {
    return `[verified offline · zedc] ${String(res.output ?? '')}`;
  }
  return String(res.output ?? '');
}

export async function evaluateWorkbench(runner, topic, code, profile = '#playground') {
  const sessionId = `topic:${topic?.id ?? 'default'}`;
  const opts = { sessionId, profile };
  const res = typeof runner.evaluateTopic === 'function'
    ? await runner.evaluateTopic(topic, code, opts)
    : await runner.eval(code, opts);
  const svg = res && res.ok && res.dagViz ? renderReactiveDagSvg(res.dagViz) : '';
  return { res, svg };
}

export function resetWorkbenchSession(runner, topic) {
  if (runner && typeof runner.resetSession === 'function') {
    runner.resetSession(`topic:${topic?.id ?? 'default'}`);
  }
}
