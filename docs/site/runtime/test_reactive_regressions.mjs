// Regression suite for all 16 P19 W1 evaluator/unit/typing/session findings (`#1077`).
import assert from 'node:assert/strict';
import fs from 'node:fs';

import { createReactiveRunner } from './reactive_runner.js';

const runner = createReactiveRunner();

// P0-1: exact BigInt arithmetic (no double rounding or 32-bit XOR truncation).
{
  const r1 = runner.eval('x = 9007199254740993;\nx');
  assert.equal(r1.ok, true);
  assert.equal(r1.output, 'int:9007199254740993');
  assert.equal(r1.value, 9007199254740993n);

  const r2 = runner.eval('a = 94906267;\nb = a * a;\nb mod 2');
  assert.equal(r2.ok, true);
  assert.equal(r2.output, 'int:1');

  const r3 = runner.eval('x = secret_mix(2147483648, 0);\nx');
  assert.equal(r3.ok, true);
  assert.equal(r3.output, 'int:2147483655');
}

// P0-2: f64 literals stay f64; mixed int/f64 rejected; f64 division preserves fractional output.
{
  const rMix = runner.eval('x = 1.0 / 2;\nx');
  assert.equal(rMix.ok, false);
  assert.ok(rMix.error.includes('Mixed int/f64'), `expected Mixed int/f64, got ${rMix.error}`);

  const rF64 = runner.eval('x = 1.0 / 2.0;\nx');
  assert.equal(rF64.ok, true);
  assert.equal(rF64.output, 'f64:0.5');
}

// P0-3: dimensional unit algebra (*, /, comparisons, affine scaling rejection).
{
  const rArea = runner.eval('a = 2 m;\nb = 3 m;\nc = a * b;\nc');
  assert.equal(rArea.ok, true);
  assert.equal(rArea.output, '6 m^2');
  assert.equal(rArea.unit, 'm^2');

  const rRatio = runner.eval('x = 10 m / 2 m;\nx');
  assert.equal(rRatio.ok, true);
  assert.equal(rRatio.output, 'f64:5.0');
  assert.equal(rRatio.unit, null);

  const rCmp = runner.eval('t = 20 degC;\nb = t > 10 degC;\nb');
  assert.equal(rCmp.ok, true);
  assert.equal(rCmp.output, 'int:1');
  assert.equal(rCmp.unit, null);

  const rAff = runner.eval('x = 20 degC * 2.0;\nx');
  assert.equal(rAff.ok, false);
  assert.ok(rAff.error.includes('Affine'), `expected Affine error, got ${rAff.error}`);
}

// P0-4: object patch preserves root kind and unit, rejects invalid types (string/null/bool/object).
{
  const prog = '@reactive d = 10 m;\n@reactive t = 2 s;\nv = d / t;\nv';
  const init = runner.eval(prog, { sessionId: 'u_patch', profile: '#playground' });
  assert.equal(init.ok, true);
  assert.equal(init.output, '5 m/s');

  const patched = runner.waveEdit('u_patch', { d: 20 }, '#playground');
  const fresh = runner.evalBatchFresh('@reactive d = 20 m;\n@reactive t = 2 s;\nv = d / t;\nv', '#playground');
  assert.equal(patched.ok, true);
  assert.equal(patched.output, '10 m/s');
  assert.equal(patched.output, fresh.output);

  assert.equal(runner.waveEdit('u_patch', { d: '20' }, '#playground').ok, false);
  assert.equal(runner.waveEdit('u_patch', { d: null }, '#playground').ok, false);
  assert.equal(runner.waveEdit('u_patch', { d: true }, '#playground').ok, false);
  assert.equal(runner.waveEdit('u_patch', { d: {} }, '#playground').ok, false);
  runner.resetSession('u_patch');
}

// P1-8: ill-typed atom arithmetic/negation and out-of-range integer annotations fail closed.
{
  assert.equal(runner.eval('x = #divByZero + 1;\nx').ok, false);
  assert.equal(runner.eval('x = -#a;\nx').ok, false);
  assert.equal(runner.eval('x: u8 = 300;\nx').ok, false);
  assert.equal(runner.eval('x: u8 = 255;\nx').ok, true);
  // Canonical Zed `mod` uses `Int::rem_positive`: non-positive modulus returns `#divByZero`.
  const negMod = runner.eval('x = 10 mod -3;\nx');
  assert.equal(negMod.ok, false);
  assert.match(negMod.error, /#divByZero/);
  const zeroMod = runner.eval('x = 10 mod 0;\nx');
  assert.equal(zeroMod.ok, false);
  assert.match(zeroMod.error, /#divByZero/);
}

// P1-2: evaluateTopic uses verified_offline on exact example and fails closed on edited full-module code.
{
  const toc = JSON.parse(fs.readFileSync(new URL('../toc.json', import.meta.url), 'utf8'));
  const numbersTopic = toc.tiers.flatMap((t) => t.topics).find((x) => x.id === 'numbers-strings');
  assert.ok(numbersTopic, 'missing numbers-strings topic');

  const exOk = runner.evaluateTopic(numbersTopic, numbersTopic.example.code);
  assert.equal(exOk.ok, true);
  assert.equal(exOk.mode, 'verified_offline');

  const edited = runner.evaluateTopic(numbersTopic, `${numbersTopic.example.code}\nbroken = ;`);
  assert.equal(edited.ok, false);
  assert.equal(edited.mode, 'unsupported_subset');
  assert.match(edited.error, /Line \d+/);
}

// P1-1: evaluateTopic forwards { sessionId, profile } and returns dagViz with waveIndex & profile.
{
  const dummyTopic = { id: 'wb', example: { code: 'x = 1;\nx', expectedOutput: 'int:1', expectedTypes: [] } };
  const w0 = runner.evaluateTopic(dummyTopic, '@reactive s = 1;\ny = s + 1;\ny', { sessionId: 'w', profile: '#balanced' });
  assert.equal(w0.ok, true);
  assert.equal(w0.dagViz?.summary?.waveIndex, 0);
  const w1 = runner.evaluateTopic(dummyTopic, '@reactive s = 2;\ny = s + 1;\ny', { sessionId: 'w', profile: '#balanced' });
  assert.equal(w1.ok, true);
  assert.equal(w1.dagViz?.summary?.waveIndex, 1);
  assert.equal(w1.dagViz?.summary?.profile, '#balanced');
  assert.equal(w1.output, 'int:3');
  runner.resetSession('w');
}

// P1-4: no-op comment wave reports true earlyCutoffHits === 0 and evalCount === 0 (no Math.max(1, ...) override).
{
  const base = '@reactive s = 5;\ny = s + 1;\ny';
  assert.equal(runner.eval(base, { sessionId: 'c', profile: '#playground' }).ok, true);
  assert.equal(runner.waveEdit('c', { s: 6 }, '#playground').output, 'int:7');
  const noop = runner.waveEdit('c', '// comment\n@reactive s = 6;\ny = s + 1;\ny', '#playground');
  assert.equal(noop.ok, true);
  assert.equal(noop.dagViz.summary.earlyCutoffHits, 0);
  assert.equal(noop.dagViz.summary.evalCount, 0);
  runner.resetSession('c');
}

console.log('REACTIVE_REGRESSIONS_OK');
