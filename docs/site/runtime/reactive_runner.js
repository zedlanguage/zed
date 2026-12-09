// Reactive scheduler and compiled tutorial entry points.
import { createLessonRunner } from './lesson_wasm.js';
import { MinHeap } from './min_heap.js';
import { checkAnnotation, evalAst, formatValue, formatZedCanonical, isFullModuleSyntax, parseProgram } from './reactive_parser.js';

const STRATA = Object.freeze(['Static', 'InitOnce', 'LoopInvariant', 'WaveReactive', 'HotTransient']);
const ACTIONS = Object.freeze([
  'FoldStatic', 'EmitStaticLut', 'HoistInitOnce', 'HoistLoopInvariant', 'MemoCheckpoint', 'InlineRecompute',
]);

const ACTION_COLORS = new Map([
  ['FoldStatic', { fill: '#182b23', stroke: '#9ece6a' }],
  ['EmitStaticLut', { fill: '#221f38', stroke: '#bb9af7' }],
  ['HoistInitOnce', { fill: '#172b32', stroke: '#4fd1c5' }],
  ['HoistLoopInvariant', { fill: '#172b32', stroke: '#4fd1c5' }],
  ['MemoCheckpoint', { fill: '#1f2d4d', stroke: '#7aa2f7' }],
  ['EarlyCutoffHit', { fill: '#1d2d22', stroke: '#9ece6a' }],
  ['InlineRecompute', { fill: '#2a2419', stroke: '#e0af68' }],
  ['SecretIsolated', { fill: '#331c24', stroke: '#f7768e' }],
]);

export const PROFILES = new Map([
  ['#tiny', Object.freeze({ id: 0, name: '#tiny', wCompile: 100000, cw: 4, mLut: 4096, codeW: 16, mMemo: 0, memW: 1000000000, maxUntrusted: 0 })],
  ['#balanced', Object.freeze({ id: 1, name: '#balanced', wCompile: 10000000, cw: 2, mLut: 65536, codeW: 4, mMemo: 4194304, memW: 2, maxUntrusted: 4096 })],
  ['#throughput', Object.freeze({ id: 2, name: '#throughput', wCompile: 100000000, cw: 1, mLut: 1048576, codeW: 1, mMemo: 67108864, memW: 1, maxUntrusted: 16384 })],
  ['#playground', Object.freeze({ id: 3, name: '#playground', wCompile: 500000, cw: 3, mLut: 32768, codeW: 8, mMemo: 16777216, memW: 1, maxUntrusted: 1024 })],
]);

function normalizeProfile(name) {
  if (name === undefined || name === null) return PROFILES.get('#playground');
  const raw = String(name).trim();
  return PROFILES.get(raw.startsWith('#') ? raw : `#${raw}`) ?? null;
}

function planNodes(parsed, profile) {
  const n = parsed.nodes.length;
  const strata = new Array(n).fill(0);
  const taintedSecret = new Array(n).fill(false);
  const adj = Array.from({ length: n }, () => []);

  for (let i = 0; i < n; i += 1) {
    const nd = parsed.nodes[i];
    let st = nd.baseStratum;
    let sec = nd.isSecret;
    for (const d of nd.deps) {
      if (parsed.nameToId.has(d)) {
        const pid = parsed.nameToId.get(d);
        if (pid < i) {
          adj[pid].push(i);
          if (strata[pid] > st) st = strata[pid];
          if (taintedSecret[pid]) sec = true;
        }
      }
    }
    if (sec || nd.isImpure) st = 4;
    strata[i] = st;
    taintedSecret[i] = sec;
  }

  const dsCost = new Array(n).fill(0);
  for (let i = n - 1; i >= 0; i -= 1) {
    let acc = parsed.nodes[i].cEval;
    for (const ch of adj[i]) acc = Math.min(1000000, acc + dsCost[ch]);
    dsCost[i] = acc;
  }
  const actions = new Array(n).fill('InlineRecompute');
  const lutUsedPer = new Array(n).fill(0);
  const memoUsedPer = new Array(n).fill(0);
  let remWork = profile.wCompile; let remLut = profile.mLut; let lutBytesUsed = 0;
  const r4Cands = [];
  for (let i = 0; i < n; i += 1) {
    const nd = parsed.nodes[i]; const st = strata[i]; const sec = taintedSecret[i]; const imp = nd.isImpure;
    const elemB = Math.max(8, nd.sVal);
    const hasFallible = nd.rhs.includes('/') || /\b(div|mod)\b/.test(nd.rhs);
    if (st === 0 && !sec && !imp && nd.cEval <= 64 && nd.sVal <= 16) { actions[i] = 'FoldStatic'; continue; }
    let lutNeed = -1; let lutWork = 0;
    if (!sec && !imp && nd.cEval > 0 && nd.sVal > 0) {
      if (st === 0) {
        const ex = Math.max(0, nd.sVal - 16);
        if (nd.cEval <= remWork && nd.sVal <= remLut && 100 * (nd.cEval - 2) > profile.cw * nd.cEval + profile.codeW * ex) { lutNeed = nd.sVal; lutWork = nd.cEval; }
      } else if (nd.domK > 0) {
        const sb = nd.domK * elemB;
        if (nd.domK * nd.cEval <= remWork && sb <= remLut && 100 * (nd.cEval - 4) > profile.codeW * sb) { lutNeed = sb; lutWork = nd.domK * nd.cEval; }
      }
    }
    if (lutNeed > 0) { actions[i] = 'EmitStaticLut'; remWork -= lutWork; remLut -= lutNeed; lutBytesUsed += lutNeed; lutUsedPer[i] = lutNeed; continue; }
    const trapSafe = !hasFallible || nd.isTotal || nd.minTrips >= 1 || nd.isLazyGuard;
    if ((st === 1 || st === 2) && !sec && !imp && trapSafe && nd.cEval > 0) {
      if ((nd.sVal <= 32 && nd.minTrips >= 2) || Math.max(1, nd.minTrips - 1) * nd.cEval > 4 + profile.memW * nd.sVal) {
        actions[i] = st === 1 ? 'HoistInitOnce' : 'HoistLoopInvariant'; continue;
      }
    }
    if (profile.mMemo > 0 && st === 3 && !nd.isWaveRoot && !sec && !imp && nd.cEval >= 48) {
      const se = 32 + elemB;
      const gain100 = 20 * 75 * (nd.cEval - 16) + (nd.isNarrow ? 20 * 75 * dsCost[i] : 0);
      const spend100 = 100 * (24 + profile.memW * se);
      if (gain100 > spend100) {
        const dens = Math.max(1, Math.min(1048575, Math.trunc((Math.trunc((gain100 - spend100) / 100) * 16) / se)));
        r4Cands.push({ id: i, dens, se, untrusted: nd.isUntrusted });
      }
    }
  }
  r4Cands.sort((a, b) => (b.dens !== a.dens ? b.dens - a.dens : b.id - a.id));
  let memoBytesUsed = 0; let untrustedUsed = 0;
  for (const c of r4Cands) {
    if (memoBytesUsed + c.se <= profile.mMemo && (!c.untrusted || untrustedUsed < profile.maxUntrusted)) {
      actions[c.id] = 'MemoCheckpoint'; memoBytesUsed += c.se; memoUsedPer[c.id] = c.se;
      if (c.untrusted) untrustedUsed += 1;
    }
  }
  return { strata, taintedSecret, adj, actions, lutUsedPer, memoUsedPer, lutBytesUsed, memoBytesUsed, untrustedUsed };
}

function buildDagViz(parsed, plan, values, unitEnv, evalStatuses, profile, waveIndex, evalCount, earlyCutoffHits, schedulerOps = 0) {
  const counts = new Map(ACTIONS.map((a) => [a, 0]));
  let skippedColdCount = 0;
  let cyclesSaved = 0;
  const nodes = parsed.nodes.map((nd, i) => {
    const act = plan.actions[i];
    counts.set(act, (counts.get(act) ?? 0) + 1);
    const status = evalStatuses[i];
    if (status === 'cached_cold' || status === 'cutoff_skipped') {
      skippedColdCount += 1;
      cyclesSaved += nd.cEval;
    }
    const paletteKey = plan.taintedSecret[i] ? 'SecretIsolated' : (status === 'cutoff_hit' ? 'EarlyCutoffHit' : act);
    const colors = ACTION_COLORS.get(paletteKey) ?? { fill: '#1a2538', stroke: '#7aa2f7' };
    const unit = unitEnv.get(nd.name);
    const v = values.get(nd.name);
    const ty = plan.taintedSecret[i]
      ? '#secret int'
      : (unit ? `f64[${unit}]` : (typeof v === 'bigint' ? 'int' : (v && typeof v === 'object' && v.atom ? v.atom : 'f64')));
    return {
      id: i, name: nd.name, stratum: plan.strata[i], stratumLabel: STRATA[plan.strata[i]],
      action: act, fill: colors.fill, stroke: colors.stroke, evalStatus: status,
      value: v, typeInlay: `${nd.name}: ${ty} (${STRATA[plan.strata[i]]} -> ${act})`,
      cEval: nd.cEval, sVal: nd.sVal, lutBytes: plan.lutUsedPer[i], memoBytes: plan.memoUsedPer[i],
      isSecret: plan.taintedSecret[i], isUntrusted: nd.isUntrusted,
    };
  });
  const edges = [];
  for (let i = 0; i < plan.adj.length; i += 1) {
    for (const to of plan.adj[i]) edges.push({ from: i, to });
  }
  return {
    nodes, edges,
    summary: {
      profile: profile.name, totalNodes: nodes.length, evalCount, skippedColdCount, earlyCutoffHits, schedulerOps,
      foldCount: counts.get('FoldStatic') ?? 0, lutCount: counts.get('EmitStaticLut') ?? 0,
      hoistCount: (counts.get('HoistInitOnce') ?? 0) + (counts.get('HoistLoopInvariant') ?? 0),
      memoCount: counts.get('MemoCheckpoint') ?? 0, inlineCount: counts.get('InlineRecompute') ?? 0,
      lutBytesUsed: plan.lutBytesUsed, memoBytesUsed: plan.memoBytesUsed,
      untrustedMemoUsed: plan.untrustedUsed, estimatedCyclesSaved: cyclesSaved, waveIndex,
    },
  };
}

function sameNodeShape(a, b) {
  return a.name === b.name && a.annot === b.annot && a.isWaveRoot === b.isWaveRoot && a.baseStratum === b.baseStratum
    && a.isSecret === b.isSecret && a.isImpure === b.isImpure && a.isUntrusted === b.isUntrusted
    && a.isNarrow === b.isNarrow && a.isTotal === b.isTotal && a.isLazyGuard === b.isLazyGuard
    && a.domK === b.domK && a.cEval === b.cEval && a.sVal === b.sVal && a.minTrips === b.minTrips
    && (a.isWaveRoot || a.rhs === b.rhs);
}

function markSubtreeSkipped(adj, startId, statuses, inQueue) {
  const stack = [...adj[startId]];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!inQueue.has(cur) && statuses[cur] === 'cached_cold') {
      statuses[cur] = 'cutoff_skipped';
      for (const nb of adj[cur]) stack.push(nb);
    }
  }
}



export function createReactiveRunner(load) {
  const sessions = new Map();
  const lessons = createLessonRunner(PROFILES, load);

  function evalBatchFresh(code, profileName = '#playground') {
    const profile = normalizeProfile(profileName);
    if (!profile) return { ok: false, unsupportedSubset: false, error: `Unknown ReactivityProfile \`${profileName}\``, repairs: [{ label: 'Use `#playground`', kind: 'profile', replacement: '#playground', hint: 'Valid: #tiny, #balanced, #throughput, #playground.' }] };
    const parsed = parseProgram(code);
    if (!parsed.ok) {
      return { ok: false, unsupportedSubset: isFullModuleSyntax(code), error: parsed.error, diagnostics: [parsed.error], repairs: parsed.repairs ?? [], inlays: [] };
    }
    const plan = planNodes(parsed, profile);
    const values = new Map();
    const unitEnv = new Map();
    const evalStatuses = new Array(parsed.nodes.length).fill('evaluated');
    for (let i = 0; i < parsed.nodes.length; i += 1) {
      const nd = parsed.nodes[i];
      const r = evalAst(nd.ast, values, unitEnv);
      if (!r.ok) return { ok: false, unsupportedSubset: false, error: `${nd.name}: ${r.error}`, diagnostics: [`${nd.name}: ${r.error}`], repairs: r.repairs ?? [], inlays: [] };
      const ann = checkAnnotation(nd.annot, r.val);
      if (!ann.ok) return { ok: false, unsupportedSubset: false, error: `${nd.name}: ${ann.error}`, diagnostics: [`${nd.name}: ${ann.error}`], repairs: ann.repairs ?? [], inlays: [] };
      values.set(nd.name, r.val);
      if (r.unit) unitEnv.set(nd.name, r.unit);
    }
    let outVal = parsed.nodes.length > 0 ? values.get(parsed.nodes[parsed.nodes.length - 1].name) : 0n;
    let outUnit = parsed.nodes.length > 0 ? (unitEnv.get(parsed.nodes[parsed.nodes.length - 1].name) ?? null) : null;
    if (parsed.returnExpr) {
      const rr = evalAst(parsed.returnExpr.ast, values, unitEnv);
      if (!rr.ok) return { ok: false, unsupportedSubset: false, error: rr.error, diagnostics: [rr.error], repairs: rr.repairs ?? [], inlays: [] };
      outVal = rr.val; outUnit = rr.unit;
    }
    const dagViz = buildDagViz(parsed, plan, values, unitEnv, evalStatuses, profile, 0, parsed.nodes.length, 0, parsed.schedulerOps);
    return {
      ok: true, unsupportedSubset: false, output: formatValue(outVal, outUnit), value: outVal, unit: outUnit, profile: profile.name,
      inlays: dagViz.nodes.map((n) => n.typeInlay), diagnostics: [], repairs: [],
      plan: plan.actions, strata: plan.strata, dagViz,
      _internal: { parsed, plan, values, unitEnv, profile, waveIndex: 0, code },
    };
  }

  function applyWave(session, changedIds, nextRootMap, profile, nextCode) {
    const { parsed } = session;
    const plan = profile.id === session.profile.id ? session.plan : planNodes(parsed, profile);
    const stagedVals = new Map(session.values);
    const stagedUnits = new Map(session.unitEnv);
    const evalStatuses = new Array(parsed.nodes.length).fill('cached_cold');
    const inQueue = new Set();
    const queue = new MinHeap();
    let evalCount = 0;
    let earlyCutoffHits = 0;

    for (const cid of changedIds) {
      const nd = parsed.nodes[cid];
      const nextEntry = nextRootMap.get(cid);
      const nextV = nextEntry.val;
      const nextU = nextEntry.unit ?? null;
      const ann = checkAnnotation(nd.annot, nextV);
      if (!ann.ok) return { ok: false, unsupportedSubset: false, error: `${nd.name}: ${ann.error}`, diagnostics: [`${nd.name}: ${ann.error}`], repairs: ann.repairs ?? [], inlays: [] };
      const prevU = stagedUnits.get(nd.name) ?? null;
      if (stagedVals.get(nd.name) === nextV && prevU === nextU) {
        earlyCutoffHits += 1;
        evalStatuses[cid] = 'cutoff_hit';
        markSubtreeSkipped(plan.adj, cid, evalStatuses, inQueue);
        continue;
      }
      stagedVals.set(nd.name, nextV);
      if (nextU !== null) stagedUnits.set(nd.name, nextU);
      else stagedUnits.delete(nd.name);
      evalStatuses[cid] = 'evaluated';
      evalCount += 1;
      for (const nb of plan.adj[cid]) {
        if (!inQueue.has(nb)) { inQueue.add(nb); queue.push(nb); }
      }
    }
    while (queue.size > 0) {
      const id = queue.pop();
      const nd = parsed.nodes[id];
      const oldVal = stagedVals.get(nd.name);
      const oldUnit = stagedUnits.get(nd.name) ?? null;
      const r = evalAst(nd.ast, stagedVals, stagedUnits);
      if (!r.ok) return { ok: false, unsupportedSubset: false, error: `${nd.name}: ${r.error}`, diagnostics: [`${nd.name}: ${r.error}`], repairs: r.repairs ?? [], inlays: [] };
      const ann = checkAnnotation(nd.annot, r.val);
      if (!ann.ok) return { ok: false, unsupportedSubset: false, error: `${nd.name}: ${ann.error}`, diagnostics: [`${nd.name}: ${ann.error}`], repairs: ann.repairs ?? [], inlays: [] };
      evalCount += 1;
      const nextUnit = r.unit ?? null;
      if (plan.actions[id] === 'MemoCheckpoint' && r.val === oldVal && nextUnit === oldUnit) {
        earlyCutoffHits += 1;
        evalStatuses[id] = 'cutoff_hit';
        markSubtreeSkipped(plan.adj, id, evalStatuses, inQueue);
        continue;
      }
      stagedVals.set(nd.name, r.val);
      if (nextUnit !== null) stagedUnits.set(nd.name, nextUnit);
      else stagedUnits.delete(nd.name);
      evalStatuses[id] = 'evaluated';
      for (const nb of plan.adj[id]) {
        if (!inQueue.has(nb)) { inQueue.add(nb); queue.push(nb); }
      }
    }
    let outVal = parsed.nodes.length > 0 ? stagedVals.get(parsed.nodes[parsed.nodes.length - 1].name) : 0n;
    let outUnit = parsed.nodes.length > 0 ? (stagedUnits.get(parsed.nodes[parsed.nodes.length - 1].name) ?? null) : null;
    if (parsed.returnExpr) {
      const rr = evalAst(parsed.returnExpr.ast, stagedVals, stagedUnits);
      if (!rr.ok) return { ok: false, unsupportedSubset: false, error: rr.error, diagnostics: [rr.error], repairs: rr.repairs ?? [], inlays: [] };
      outVal = rr.val; outUnit = rr.unit;
    }
    session.values = stagedVals;
    session.unitEnv = stagedUnits;
    session.plan = plan;
    session.profile = profile;
    session.waveIndex += 1;
    if (typeof nextCode === 'string') session.code = nextCode;
    const dagViz = buildDagViz(parsed, plan, stagedVals, stagedUnits, evalStatuses, profile, session.waveIndex, evalCount, earlyCutoffHits, queue.ops);
    return {
      ok: true, unsupportedSubset: false, output: formatValue(outVal, outUnit), value: outVal, unit: outUnit, profile: profile.name,
      inlays: dagViz.nodes.map((n) => n.typeInlay), diagnostics: [], repairs: [],
      plan: plan.actions, strata: plan.strata, dagViz,
    };
  }

  return {
    evalBatchFresh,
    supportsReactiveSubset: (code) => parseProgram(code).ok,
    evaluateTopic(topic, code, opts = {}) {
      return lessons.evaluate(topic, code, opts);
    },
    eval(code, opts = {}) {
      const profileName = opts && Object.hasOwn(opts, 'profile') ? opts.profile : '#playground';
      const sessionId = opts && Object.hasOwn(opts, 'sessionId') ? String(opts.sessionId) : null;
      if (sessionId && sessions.has(sessionId)) return this.waveEdit(sessionId, code, profileName);
      const res = evalBatchFresh(code, profileName);
      if (res.ok && sessionId) sessions.set(sessionId, res._internal);
      delete res._internal;
      return res;
    },
    waveEdit(sessionId, patch, profileName = '#playground') {
      const key = String(sessionId);
      const profile = normalizeProfile(profileName);
      if (!profile) return { ok: false, unsupportedSubset: false, error: `Unknown ReactivityProfile \`${profileName}\``, repairs: [] };
      if (typeof patch === 'string') {
        const prev = sessions.get(key);
        if (!prev) {
          const fresh = evalBatchFresh(patch, profile.name);
          if (fresh.ok) sessions.set(key, fresh._internal);
          delete fresh._internal;
          return fresh;
        }
        const nextParsed = parseProgram(patch);
        if (!nextParsed.ok) return { ok: false, unsupportedSubset: isFullModuleSyntax(patch), error: nextParsed.error, diagnostics: [nextParsed.error], repairs: nextParsed.repairs ?? [], inlays: [] };
        if (prev.parsed.canonicalHash !== null && nextParsed.canonicalHash === prev.parsed.canonicalHash) {
          return applyWave(prev, [], new Map(), profile, patch);
        }
        const sameRet = (nextParsed.returnExpr?.exprText ?? null) === (prev.parsed.returnExpr?.exprText ?? null);
        const sameTopo = sameRet && nextParsed.nodes.length === prev.parsed.nodes.length
          && nextParsed.nodes.every((nd, i) => sameNodeShape(nd, prev.parsed.nodes[i]));
        if (sameTopo) {
          const changed = [];
          const nextRoots = new Map();
          for (let i = 0; i < nextParsed.nodes.length; i += 1) {
            const nd = nextParsed.nodes[i];
            if (nd.isWaveRoot) {
              const ev = evalAst(nd.ast, prev.values, prev.unitEnv);
              if (!ev.ok) return { ok: false, unsupportedSubset: false, error: ev.error, diagnostics: [ev.error], repairs: ev.repairs ?? [], inlays: [] };
              const curVal = prev.values.get(nd.name);
              const curUnit = prev.unitEnv.get(nd.name) ?? null;
              if (ev.val !== curVal || (ev.unit ?? null) !== curUnit) {
                changed.push(i);
                nextRoots.set(i, { val: ev.val, unit: ev.unit ?? null });
              }
            }
          }
          const res = applyWave(prev, changed, nextRoots, profile, patch);
          if (res.ok) {
            for (let i = 0; i < nextParsed.nodes.length; i += 1) {
              if (nextParsed.nodes[i].isWaveRoot) {
                prev.parsed.nodes[i].rhs = nextParsed.nodes[i].rhs;
                prev.parsed.nodes[i].ast = nextParsed.nodes[i].ast;
              }
            }
            prev.parsed.canonicalHash = nextParsed.canonicalHash;
          }
          return res;
        }
        const fresh = evalBatchFresh(patch, profile.name);
        if (fresh.ok) sessions.set(key, fresh._internal);
        delete fresh._internal;
        return fresh;
      }
      const prev = sessions.get(key);
      if (!prev) return { ok: false, unsupportedSubset: false, error: `Unknown playground session \`${key}\``, repairs: [] };
      const entries = patch instanceof Map
        ? [...patch.entries()]
        : (patch && typeof patch === 'object' ? Object.keys(patch).filter((k) => Object.hasOwn(patch, k)).map((k) => [k, patch[k]]) : []);
      const changed = [];
      const nextRoots = new Map();
      for (const [name, rawVal] of entries) {
        if (!prev.parsed.nameToId.has(name)) return { ok: false, unsupportedSubset: false, error: `Unknown wave input \`${name}\``, repairs: [] };
        const id = prev.parsed.nameToId.get(name);
        if (!prev.parsed.nodes[id].isWaveRoot) return { ok: false, unsupportedSubset: false, error: `Binding \`${name}\` is not a @reactive wave input`, repairs: [] };
        const prevVal = prev.values.get(name);
        const prevU = prev.unitEnv.get(name) ?? null;
        let val;
        if (typeof prevVal === 'bigint') {
          if (typeof rawVal === 'bigint') val = rawVal;
          else if (typeof rawVal === 'number' && Number.isSafeInteger(rawVal)) val = BigInt(rawVal);
          else return { ok: false, unsupportedSubset: false, error: `Invalid int wave value for \`${name}\``, repairs: [] };
        } else if (typeof rawVal === 'number' && Number.isFinite(rawVal)) {
          val = rawVal;
        } else {
          return { ok: false, unsupportedSubset: false, error: `Invalid f64 wave value for \`${name}\``, repairs: [] };
        }
        changed.push(id);
        nextRoots.set(id, { val, unit: prevU });
      }
      const res = applyWave(prev, changed, nextRoots, profile);
      if (res.ok) {
        for (const id of changed) {
          const entry = nextRoots.get(id);
          prev.parsed.nodes[id].rhs = entry.unit ? `${entry.val} ${entry.unit}` : String(entry.val);
          prev.parsed.nodes[id].ast = { kind: 'num', val: entry.val, unit: entry.unit };
        }
        prev.parsed.canonicalHash = null;
      }
      return res;
    },
    typecheck(code, profileName = '#playground') {
      const res = evalBatchFresh(code, profileName);
      return { ok: res.ok, inlays: res.inlays ?? [], diagnostics: res.diagnostics ?? [], repairs: res.repairs ?? [] };
    },
    format(code) {
      const parsed = parseProgram(code);
      if (!parsed.ok) return { ok: false, formatted: String(code ?? ''), diagnostics: [parsed.error], repairs: parsed.repairs ?? [] };
      return { ok: true, formatted: formatZedCanonical(code), diagnostics: [] };
    },
    resetSession(sessionId) {
      const removedLesson = lessons.reset(sessionId);
      const existed = sessions.delete(String(sessionId)) || removedLesson;
      return { ok: true, existed, liveSessions: sessions.size };
    },
  };
}

if (typeof window !== 'undefined') {
  const lessons = createLessonRunner(PROFILES);
  window.ZedDocsRunner = {evaluateTopic: lessons.evaluate, resetSession: lessons.reset};
  if (typeof CustomEvent === 'function' && typeof window.dispatchEvent === 'function') {
    window.dispatchEvent(new CustomEvent('zed-runner-ready', { detail: { profiles: [...PROFILES.keys()] } }));
  }
}
