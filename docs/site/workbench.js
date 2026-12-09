import { renderReactiveDagSvg } from './visualizers/dag_viz.js';
import { renderWaveTable } from './visualizers/map_table.js';
import { renderWaveHistory } from './visualizers/data_viz.js';

export function formatWorkbenchOutput(res) {
  return res?.ok ? res.output : 'Error: ' + (res?.error ?? 'evaluation failed');
}

export async function evaluateWorkbench(runner, topic, code, profile = '#playground', ticks, reference) {
  const sessionId = 'topic:' + topic.id;
  const res = await runner.evaluateTopic(topic, code, {sessionId, profile, ticks, reference});
  const dag = res.ok && res.dagViz;
  return {
    res,
    svg: dag ? renderReactiveDagSvg(dag) : '',
    table: dag ? renderWaveTable(dag) : '',
    chart: dag ? renderWaveHistory(dag.history) : '',
  };
}

export function resetWorkbenchSession(runner, topic) {
  runner?.resetSession('topic:' + topic.id);
}
