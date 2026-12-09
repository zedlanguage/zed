// Standalone zedc exports memory and a no-argument main. The lesson reads
// its decimal input from a unique string literal in the active data segment.
export async function loadModule(id) {
  if (!/^[a-z0-9-]+$/.test(id)) throw new Error('Invalid lesson module name');
  const url = new URL(`../wasm/${id}.wasm`, import.meta.url);
  let bytes;
  if (url.protocol === 'file:' && typeof process !== 'undefined' && process.versions?.node) {
    bytes = await (await import('node:fs/promises')).readFile(url);
  } else {
    const response = await fetch(url);
    if (!response.ok) throw new Error(`Cannot load ${id} (HTTP ${response.status})`);
    bytes = await response.arrayBuffer();
  }
  const {instance} = await WebAssembly.instantiate(bytes);
  const {memory, main} = instance.exports;
  const prefix = id === 'quantize' ? 'ticks:' : 'dial:';
  const width = id === 'quantize' ? 2 : 1;
  const marker = new TextEncoder().encode(prefix);
  const data = new Uint8Array(memory.buffer);
  let offset = -1;
  for (let i = 0; i <= data.length - marker.length - width; i++) {
    if (data[i] !== marker[0] || !marker.every((b, j) => data[i + j] === b)) continue;
    if (offset !== -1) throw new Error(`Ambiguous input field in ${id}`);
    offset = i + marker.length;
  }
  if (offset === -1) throw new Error(`Missing input field in ${id}`);
  return value => {
    if (!Number.isInteger(value) || value < 0 || value >= 10 ** width) throw new RangeError('Input outside the lesson range');
    // A prior invocation may have grown memory and detached the old view.
    new Uint8Array(memory.buffer, offset, width).set(new TextEncoder().encode(String(value).padStart(width, '0')));
    return main();
  };
}

const field = /"dial:(\d)"/;
export function sourceDigit(code) {
  const match = field.exec(code);
  return match ? Number(match[1]) : null;
}

// Nodes are in dependency order. A dirty node schedules its consumers only
// after producing a changed value. The reference input has a separate cone.
const stages = [
  {name: 'Slider (tenths)', deps: [], next: [2], column: 0},
  {name: 'Reference input', deps: [], next: [3], column: 0},
  {name: 'Whole units', deps: [0], next: [4], column: 1},
  {name: 'Reference result', deps: [1], next: [], column: 1},
  {name: 'Lesson result', deps: [2], next: [], column: 2},
];

function wave(last, raw, reference, quantize, run, memo, slots) {
  const values = [...(last?.values ?? [])];
  const dirty = new Set();
  const statuses = stages.map(() => 'cached_cold');
  let calls = 0, cutoffs = 0;
  for (const [id, input] of [raw, reference].entries()) {
    if (input === values[id]) continue;
    values[id] = input;
    statuses[id] = 'changed';
    for (const child of stages[id].next) dirty.add(child);
  }
  for (let id = 2; id < stages.length; id++) {
    if (!dirty.has(id)) continue;
    const stage = stages[id];
    const input = values[stage.deps[0]];
    let result;
    if (id === 4 && memo.has(input)) {
      result = memo.get(input);
      statuses[id] = 'memo_hit';
    } else {
      result = id === 2 ? Number(quantize(input)) : run(input);
      statuses[id] = 'evaluated';
      calls++;
    }
    if (result === values[id] && stage.next.length) {
      cutoffs++;
      statuses[id] = 'cutoff_hit';
      for (const child of stage.next) statuses[child] = 'cutoff_skipped';
    } else {
      values[id] = result;
      for (const child of stage.next) dirty.add(child);
    }
  }
  if (slots) {
    memo.delete(values[2]);
    memo.set(values[2], values[4]);
    if (memo.size > slots) memo.delete(memo.keys().next().value);
  }
  return {values, statuses, calls, cutoffs};
}

export function createLessonRunner(profiles, load = loadModule) {
  const modules = new Map();
  const sessions = new Map();
  const requests = new Map();
  function get(id) {
    if (!modules.has(id)) {
      modules.set(id, load(id).catch(error => { modules.delete(id); throw error; }));
    }
    return modules.get(id);
  }

  async function evaluate(topic, code, {sessionId = topic.id, profile = '#playground', ticks, reference} = {}) {
    const ticket = Symbol();
    requests.set(sessionId, ticket);
    const policy = profiles.get(profile);
    if (!policy) throw new Error('Unknown profile ' + profile);
    const digit = sourceDigit(code);
    const entries = [...(topic.examples ?? [topic.example]), ...(topic.experiments ?? [topic.experiment])].filter(Boolean);
    const template = src => src.trim().replace(field, '"dial:?"');
    const entry = entries.find(e => e.wasm && template(e.code ?? e.tryCode) === template(code));
    if (!entry || digit === null) throw new Error('This edit requires zedc. Edit the dial digit or build the edited source with zedc build --dot-assign --target wasm --standalone.');
    const raw = ticks ?? digit * 10;
    if (!Number.isInteger(raw) || raw < 0 || raw > 99) throw new RangeError('Slider must be between 0 and 9.9');
    const [quantize, run] = await Promise.all([get('quantize'), get(entry.wasm)]);
    if (requests.get(sessionId) !== ticket) throw new Error('A newer edit replaced this evaluation');
    const baseline = reference ?? sourceDigit(entry.code ?? entry.tryCode);
    if (!Number.isInteger(baseline) || baseline < 0 || baseline > 9) throw new RangeError('Reference must be a digit');
    const previous = sessions.get(sessionId);
    const last = previous?.id === entry.wasm ? previous : undefined;
    // Each retained entry consumes one of ten input slots. Charge the profile's
    // compile, code-size and memory weights against the saved work of a call.
    const slots = Math.min(10, Math.floor(policy.mMemo / 32),
      Math.floor(policy.wCompile / (policy.cw * 1000)),
      Math.floor(32 / (policy.codeW + policy.memW)));
    const memo = last?.profile === profile ? last.memo : new Map();
    const {values, statuses, calls, cutoffs} = wave(last, raw, baseline, quantize, run, memo, slots);
    const band = values[2], value = values[4];
    const waveIndex = last ? last.waveIndex + 1 : 0;
    const history = [...(last?.history ?? []).slice(-31), value];
    sessions.set(sessionId, {history, id: entry.wasm, profile, values, waveIndex, memo});
    const nodes = stages.map((stage, id) => ({
      name: stage.name, id, column: stage.column, value: values[id], evalStatus: statuses[id],
      stratum: 3, stratumLabel: 'WaveReactive',
      action: stage.deps.length === 0 ? 'Input' : (id === 4 && slots ? 'MemoCheckpoint' : 'Wasm'),
    }));
    const edges = stages.flatMap((stage, from) => stage.next.map(to => ({from, to})));
    const summary = {profile, compileBudget:policy.wCompile, lutBudget:policy.mLut, memoBudget:policy.mMemo, waveIndex, evalCount:calls, earlyCutoffHits:cutoffs, memoSlots:slots, retained:memo.size};
    return {ok:true, mode:'wasm', output:'int:' + value, value, inlays:[
      `input = ${band}`, `${calls} Wasm calls`, `${memo.size}/${slots} cached inputs`,
      `Profile budgets: ${policy.wCompile} compile work units · ${policy.mLut} LUT bytes · ${policy.mMemo} memo bytes`,
    ], dagViz:{history, nodes, edges, summary}, repairs:[]};
  }
  return {
    async evaluate(...args) {
      try { return await evaluate(...args); }
      catch (error) { return {ok:false, mode:'error', error:error.message, inlays:[], repairs:[]}; }
    },
    reset(id) {
      requests.delete(id);
      return sessions.delete(id);
    },
  };
}
