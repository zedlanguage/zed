// Automated Node 22 verification suite for `docs/site/runtime/reactive_runner.js`
// (`R9-01c/docs-live-runner`, zero external dependencies).
import assert from 'node:assert/strict';
import fs from 'node:fs';
import { DEFAULT_BROWSER_SHIM_WASM, PROFILES, createReactiveRunner } from './reactive_runner.js';
import * as zed0Entry from './zed0_runner.js';

const SAMPLE_PROGRAM = `
// Unified reactivity, soft-reactive hoisting, and multi-axis PE workbench
@static base_factor = 7;
@initOnce cfg_scale = 100;
@initOnce @cost(120) pre_table = cfg_scale * base_factor;
@reactive slider = 42;
@narrow @cost(180) band = bucket(slider, 10);
@lut(16) @cost(180) mapped = lut_mix(band, 3);
@cost(90) total = mapped + pre_table;
@cryptosafe #secret key_sched = secret_mix(slider, 99);
total
`;

async function runTests() {
  assert.equal(typeof zed0Entry.createReactiveRunner, 'function', 'zed0_runner.js re-export');
  assert.equal(PROFILES.size, 4, 'expected 4 named ReactivityProfiles');

  // 1. Live V8 WebAssembly.instantiate of Browser Runtime Shim (either external ZED_BROWSER_SHIM_WASM from wasi.zed or default).
  const runner = createReactiveRunner();
  const wasmBytes = process.env.ZED_BROWSER_SHIM_WASM
    ? new Uint8Array(fs.readFileSync(process.env.ZED_BROWSER_SHIM_WASM))
    : DEFAULT_BROWSER_SHIM_WASM;
  assert.equal(WebAssembly.validate(wasmBytes), true, 'Browser Runtime Shim must pass WebAssembly.validate');
  const shimInfo = await runner.initWasmShim(wasmBytes);
  assert.equal(shimInfo.ok, true);
  assert.equal(shimInfo.liveHandles, 0);

  // Also verify embedded default shim bytes directly in V8.
  assert.equal(WebAssembly.validate(DEFAULT_BROWSER_SHIM_WASM), true, 'default shim must pass WebAssembly.validate');

  // 2. Bit-exact `reactive_wave == fresh_batch` equivalence across ALL 4 profiles (`#tiny`, `#balanced`, `#throughput`, `#playground`).
  const profileNames = ['#tiny', '#balanced', '#throughput', '#playground'];
  const waveSequence = [45, 73, 79, 12];
  const outputsByProfile = new Map();

  for (const prof of profileNames) {
    const sid = `sess_${prof}`;
    const initRes = runner.eval(SAMPLE_PROGRAM, { sessionId: sid, profile: prof });
    assert.equal(initRes.ok, true, `init failed for ${prof}: ${initRes.error}`);
    assert.equal(initRes.wasmDigest?.ok, true, 'Wasm digest must run cleanly');
    assert.equal(initRes.wasmDigest?.liveHandles, 0, 'zero Wasm handle leaks');

    const seqOutputs = [initRes.output];
    for (const val of waveSequence) {
      const editedSrc = SAMPLE_PROGRAM.replace('@reactive slider = 42;', `@reactive slider = ${val};`);
      const waveRes = runner.waveEdit(sid, editedSrc, prof);
      const batchRes = runner.evalBatchFresh(editedSrc, prof);
      assert.equal(waveRes.ok, true, `wave failed for ${prof} @ ${val}: ${waveRes.error}`);
      assert.equal(batchRes.ok, true, `batch failed for ${prof} @ ${val}: ${batchRes.error}`);
      assert.equal(waveRes.output, batchRes.output, `Reactive != Batch for ${prof} @ ${val}`);
      assert.equal(waveRes.value, batchRes.value);
      seqOutputs.push(waveRes.output);
    }
    outputsByProfile.set(prof, seqOutputs);
    const reset = runner.resetSession(sid);
    assert.equal(reset.ok, true);
    assert.equal(reset.existed, true);
  }
  const refOutputs = outputsByProfile.get('#tiny');
  for (const prof of profileNames) {
    assert.deepEqual(outputsByProfile.get(prof), refOutputs, `Profile invariance failed for ${prof}`);
  }

  // 3. Hot-path incremental re-eval skips Static & InitOnce nodes + narrow-waist early cutoff!
  const sInit = runner.eval(SAMPLE_PROGRAM, { sessionId: 'hot', profile: '#playground' });
  assert.equal(sInit.ok, true);
  assert.equal(sInit.dagViz.nodes.find((n) => n.name === 'base_factor').action, 'FoldStatic');
  assert.equal(sInit.dagViz.nodes.find((n) => n.name === 'pre_table').action, 'HoistInitOnce');
  assert.equal(sInit.dagViz.nodes.find((n) => n.name === 'band').action, 'MemoCheckpoint');
  assert.equal(sInit.dagViz.nodes.find((n) => n.name === 'key_sched').action, 'InlineRecompute');
  assert.equal(sInit.dagViz.nodes.find((n) => n.name === 'key_sched').isSecret, true);

  // 3a. Same-bucket edit (42 -> 45, both bucket 4): skips static/InitOnce AND cuts off at `band`!
  const cutWave = runner.waveEdit('hot', { slider: 45 }, '#playground');
  assert.equal(cutWave.ok, true);
  assert.equal(cutWave.dagViz.summary.earlyCutoffHits, 1, 'narrow-waist `band` must early-cutoff');
  assert.equal(cutWave.dagViz.nodes.find((n) => n.name === 'base_factor').evalStatus, 'cached_cold');
  assert.equal(cutWave.dagViz.nodes.find((n) => n.name === 'pre_table').evalStatus, 'cached_cold');
  assert.equal(cutWave.dagViz.nodes.find((n) => n.name === 'band').evalStatus, 'cutoff_hit');
  assert.equal(cutWave.dagViz.nodes.find((n) => n.name === 'total').evalStatus, 'cutoff_skipped');

  // 3b. Comment-only edit: 0 nodes re-evaluated!
  const commentEdit = SAMPLE_PROGRAM.replace('// Unified reactivity', '// Edited comment only').replace('@reactive slider = 42;', '@reactive slider = 45;');
  const commentWave = runner.waveEdit('hot', commentEdit, '#playground');
  assert.equal(commentWave.ok, true);
  assert.equal(commentWave.dagViz.summary.evalCount, 0, 'comment-only edit must evaluate 0 nodes');
  assert.equal(commentWave.dagViz.summary.earlyCutoffHits, 0);

  // 4. Profile tradeoffs: `#tiny` has 0 MemoCheckpoints; `#throughput` admits finite-domain `EmitStaticLut`;
  //    `@cryptosafe` / `#secret` NEVER receives `EmitStaticLut` or `MemoCheckpoint` under ANY profile!
  const secretLutProg = `
@reactive x = 5;
@cryptosafe #secret @lut(8) @cost(400) @narrow sec_node = lut_mix(x, 1);
@lut(8) @cost(400) pub_lut = lut_mix(x, 1);
pub_lut
`;
  for (const prof of profileNames) {
    const r = runner.evalBatchFresh(secretLutProg, prof);
    assert.equal(r.ok, true);
    const secNode = r.dagViz.nodes.find((n) => n.name === 'sec_node');
    assert.equal(secNode.stratumLabel, 'HotTransient', `${prof}: secret must clamp to HotTransient`);
    assert.equal(secNode.action, 'InlineRecompute', `${prof}: secret must NEVER get LUT or Memo`);
    if (prof === '#tiny') assert.equal(r.dagViz.summary.memoCount, 0, '#tiny must admit 0 memo checkpoints');
    if (prof === '#throughput') {
      assert.equal(r.dagViz.nodes.find((n) => n.name === 'pub_lut').action, 'EmitStaticLut');
      assert.ok(r.dagViz.summary.lutBytesUsed > 0);
    }
  }

  // 5. Trap-safe hoisting invariant: fallible `/` with `@trips(0)` MUST NOT hoist without `@lazyGuard`/`@total`.
  const trapProg = `
@initOnce denom = 2;
@initOnce @trips(0) @cost(200) unguarded_div = 100 / denom;
@initOnce @trips(0) @lazyGuard @cost(200) guarded_div = 100 / denom;
unguarded_div + guarded_div
`;
  const trapRes = runner.evalBatchFresh(trapProg, '#balanced');
  assert.equal(trapRes.ok, true);
  assert.equal(trapRes.dagViz.nodes.find((n) => n.name === 'unguarded_div').action, 'InlineRecompute');
  assert.equal(trapRes.dagViz.nodes.find((n) => n.name === 'guarded_div').action, 'HoistInitOnce');

  // 6. Instant type/unit inlays, closed repair menus (missing `;`, `#divByZero`, affine `degC + degC`, cycle), & atomic rollback on error.
  const unitOk = runner.typecheck('t0 = 20 degC;\ndt = 5 K;\nt1 = t0 + dt;\nt1');
  assert.equal(unitOk.ok, true);
  assert.ok(unitOk.inlays.some((s) => s.includes('f64[degC]')));

  const affineErr = runner.eval('a = 20 degC;\nb = 10 degC;\nc = a + b;\nc');
  assert.equal(affineErr.ok, false);
  assert.ok(affineErr.repairs.length > 0, 'affine unit error must offer closed repair menu');

  const semiErr = runner.eval('x = 10\nx');
  assert.equal(semiErr.ok, false);
  assert.ok(semiErr.repairs.some((r) => r.kind === 'semicolon'));

  const divErr = runner.eval('@reactive d = 0;\nq = 10 / d;\nq', { sessionId: 'err_s' });
  assert.equal(divErr.ok, false);
  assert.ok(divErr.error.includes('#divByZero'));
  assert.ok(divErr.repairs.some((r) => r.kind === 'div_guard'));

  const cycErr = runner.eval('a = b + 1;\nb = a + 1;\na');
  assert.equal(cycErr.ok, false);
  assert.ok(cycErr.error.includes('#cyclicDependency'));

  // Atomic rollback: failing wave edit must NOT corrupt session state.
  const okDiv = runner.eval('@reactive d = 5;\nq = 100 / d;\nq', { sessionId: 'atomic' });
  assert.equal(okDiv.ok, true);
  assert.equal(okDiv.output, 'int:20');
  const badWave = runner.waveEdit('atomic', { d: 0 }, '#playground');
  assert.equal(badWave.ok, false);
  const recoverWave = runner.waveEdit('atomic', { d: 4 }, '#playground');
  assert.equal(recoverWave.ok, true);
  assert.equal(recoverWave.output, 'int:25');
  runner.resetSession('atomic');

  // 7. Prototype-pollution safety (`__proto__`, `constructor`, `toString`) + canonical formatter idempotence.
  const protoProg = '@reactive constructor = 10;\ntoString = constructor + 5;\ntoString';
  const protoRes = runner.eval(protoProg, { sessionId: '__proto__' });
  assert.equal(protoRes.ok, true);
  assert.equal(protoRes.output, 'int:15');
  assert.equal(({}).polluted, undefined);
  const protoBad = runner.eval('x = __proto__ + 1;\nx');
  assert.equal(protoBad.ok, false);
  assert.equal(protoBad.unsupportedSubset, false);
  assert.ok(protoBad.error.includes('Undefined identifier'));
  const protoPatch = runner.waveEdit('__proto__', JSON.parse('{"__proto__": 123}'), '#playground');
  assert.equal(protoPatch.ok, false);
  assert.equal(({}).polluted, undefined);
  runner.resetSession('__proto__');

  const f1 = runner.format('main() {\n  x = 1;\n    y = x + 2;\n  y\n}');
  const f2 = runner.format(f1.formatted);
  assert.equal(f1.ok, true);
  assert.equal(f1.formatted, f2.formatted, 'canonical formatter must be idempotent');

  // 8. Round-2 regressions (`#2259`):
  // 8a. P0-1 Repro 1: object patch followed by string edit back to initial source must NOT hit stale canonicalHash!
  const src42 = '@reactive slider = 42;\nout = slider + 10;\nout';
  const r1Init = runner.eval(src42, { sessionId: 'r2_repro1', profile: '#playground' });
  assert.equal(r1Init.output, 'int:52');
  const r1Obj = runner.waveEdit('r2_repro1', { slider: 73 }, '#playground');
  assert.equal(r1Obj.output, 'int:83');
  const r1Back = runner.waveEdit('r2_repro1', src42, '#playground');
  assert.equal(r1Back.ok, true);
  assert.equal(r1Back.output, 'int:52', 'P0-1 Repro 1: must not return stale 83 after object patch');
  runner.resetSession('r2_repro1');

  // 8b. P0-1 Repro 2: object patch on `a` followed by string patch changing `b` while reverting `a`!
  const srcAB0 = '@reactive a = 10;\n@reactive b = 20;\ns = a + b;\ns';
  const srcAB1 = '@reactive a = 10;\n@reactive b = 21;\ns = a + b;\ns';
  assert.equal(runner.eval(srcAB0, { sessionId: 'r2_repro2' }).output, 'int:30');
  assert.equal(runner.waveEdit('r2_repro2', { a: 99 }, '#playground').output, 'int:119');
  const r2Res = runner.waveEdit('r2_repro2', srcAB1, '#playground');
  assert.equal(r2Res.ok, true);
  assert.equal(r2Res.output, 'int:31', 'P0-1 Repro 2: must revert `a` to 10 -> 31, not stale 120');
  runner.resetSession('r2_repro2');

  // 8c. P0-1 Repro 3: removing/changing physical units across waveEdit must clear/update stagedUnits & break cutoff!
  const srcUnit0 = '@reactive d = 10 m;\n@reactive t = 2 s;\n@cost(180) v = d / t;\nv';
  const srcUnit1 = '@reactive d = 10;\n@reactive t = 2;\n@cost(180) v = d / t;\nv';
  assert.equal(runner.eval(srcUnit0, { sessionId: 'r2_repro3' }).output, '5 m/s');
  const r3Res = runner.waveEdit('r2_repro3', srcUnit1, '#playground');
  assert.equal(r3Res.ok, true);
  assert.equal(r3Res.output, 'int:5', 'P0-1 Repro 3: must clear stale unit m/s -> int:5');
  assert.equal(r3Res.unit, null);
  runner.resetSession('r2_repro3');

  // 8d. P0-2: Load ALL 26 topics & 26 experiments from `docs/site/toc.json` and verify 0 spurious Error: regressions!
  const tocUrl = new URL('../toc.json', import.meta.url);
  const toc = JSON.parse(fs.readFileSync(tocUrl, 'utf8'));
  let topicCount = 0;
  let expCount = 0;
  for (const tier of toc.tiers) {
    for (const topic of tier.topics) {
      topicCount += 1;
      const exUi = runner.evaluateTopic(topic, topic.example.code);
      assert.equal(exUi.ok, true, `P0-2 toc example failed for ${topic.id}: ${exUi.output}`);
      assert.equal(exUi.mode, 'verified_offline', `expected verified_offline mode on ${topic.id}`);
      assert.equal(exUi.output, topic.example.expectedOutput, `P0-2 output mismatch on ${topic.id}`);
      if (topic.experiment) {
        expCount += 1;
        const expUi = runner.evaluateTopic(topic, topic.experiment.tryCode);
        assert.equal(expUi.ok, true, `P0-2 toc experiment failed for ${topic.id}: ${expUi.output}`);
        assert.ok(!expUi.output.startsWith('Error:'), `P0-2 spurious Error on ${topic.id} experiment`);
      }
    }
  }
  assert.ok(topicCount >= 26 && expCount >= 26, `expected >= 26 toc topics & experiments, got ${topicCount}/${expCount}`);

  // 8e. P0-3: Prove `runWasmDigest` reports live Wasm global handle count (NOT hardcoded 0)!
  const rawShim = runner.getWasmShim();
  const heldPtr = rawShim.zed_browser_alloc(16);
  assert.ok(heldPtr >= 0);
  const heldRes = runner.eval('x = 1;\nx');
  assert.equal(heldRes.wasmDigest?.liveHandles, 1, 'P0-3: liveHandles must reflect real Wasm handle count (1)');
  rawShim.zed_browser_free(heldPtr);
  const cleanRes = runner.eval('x = 1;\nx');
  assert.equal(cleanRes.wasmDigest?.liveHandles, 0, 'P0-3: liveHandles must return to 0 after free');

  // 8f. P1: Symmetric affine temperature algebra (`K + degC -> degC` and `degC - K -> degC`).
  const symAdd = runner.eval('dt = 5 K;\nt0 = 20 degC;\nt1 = dt + t0;\nt1');
  assert.equal(symAdd.ok, true, `P1 K + degC failed: ${symAdd.error}`);
  assert.equal(symAdd.output, '25 degC');
  const symSub = runner.eval('t0 = 20 degC;\ndt = 5 K;\nt2 = t0 - dt;\nt2');
  assert.equal(symSub.ok, true, `P1 degC - K failed: ${symSub.error}`);
  assert.equal(symSub.output, '15 degC');

  // 9. Optional cross-validation JSON bridge when invoked from Rust `r9_docs_live_runner.rs`.
  if (process.env.ZED_CROSS_CHECK_JSON === '1') {
    const snap = {};
    for (const prof of profileNames) {
      const r0 = runner.eval(SAMPLE_PROGRAM, { sessionId: `x_${prof}`, profile: prof });
      const r1 = runner.waveEdit(`x_${prof}`, { slider: 45 }, prof);
      const r2 = runner.waveEdit(`x_${prof}`, { slider: 73 }, prof);
      snap[prof] = {
        v0: Number(r0.value), v1: Number(r1.value), v2: Number(r2.value),
        evals1: r1.dagViz.summary.evalCount, cutoffs1: r1.dagViz.summary.earlyCutoffHits,
        memoCount: r0.dagViz.summary.memoCount, hoistCount: r0.dagViz.summary.hoistCount,
        foldCount: r0.dagViz.summary.foldCount, lutCount: r0.dagViz.summary.lutCount,
      };
      runner.resetSession(`x_${prof}`);
    }
    console.log(`CROSS_CHECK_JSON=${JSON.stringify(snap)}`);
  }

  console.log('REACTIVE_RUNNER_TESTS_OK');
}

await runTests();
