// End-to-end verification of the live in-browser Zed compiler playground,
// declarative //@control/@output directives, and arbitrary code editing.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import { createPlaygroundRunner } from './runtime/playground_wasm.js';
import { parseDirectives, readBindingValue, snapNumericLiteral, writeBindingValue } from './runtime/directives.js';
import { renderInspectorCard, renderLineValuesBox } from './runtime/inspector_ui.js';

const runner = createPlaygroundRunner();
const toc = JSON.parse(fs.readFileSync(new URL('./toc.json', import.meta.url), 'utf8'));
const overview = toc.tiers[0].topics.find((t) => t.id === 'showcase-overview');
assert.ok(overview, 'missing showcase-overview');

// 1. Parse and strip //@control / //@output directives cleanly.
const spec = parseDirectives(overview.example.code);
assert.equal(spec.controls.length, 2);
assert.equal(spec.controls[0].kind, 'slider');
assert.equal(spec.controls[1].kind, 'checkbox');
assert.equal(spec.outputs.length, 1);
assert.equal(spec.outputs[0].display, 'meter');
assert.ok(!spec.visibleCode.includes('//@control'));
assert.ok(!spec.visibleCode.includes('//@output'));
assert.equal(readBindingValue(spec.visibleCode, 'cutoff'), '4');
assert.equal(readBindingValue(spec.visibleCode, 'bonus'), 'true');

// 2. Integer slider snaps cleanly to integer boundaries.
assert.equal(snapNumericLiteral(4.6, spec.controls[0]), '5');
assert.equal(snapNumericLiteral(4.2, spec.controls[0]), '4');

// 3. Initial evaluation matches verified canonical output.
const init = await runner.evaluate(spec.visibleCode);
assert.equal(init.ok, true);
assert.equal(init.canonical, overview.example.expectedOutput);

// 4. Updating controls updates visible bindings and live output.
let edited = writeBindingValue(spec.visibleCode, 'cutoff', '6');
edited = writeBindingValue(edited, 'bonus', 'false');
const afterCtrl = await runner.evaluate(edited);
assert.equal(afterCtrl.ok, true);
assert.equal(afterCtrl.canonical, 'int:38');

// 5. Arbitrary user code edits (unwrapped scripts + dot-exposed records + m.stdout + legacy main()) run live.
const unwrappedRec = await runner.evaluate('.speed = 12;\n.energy = speed * speed div 2;\n');
assert.equal(unwrappedRec.ok, true);
assert.equal(unwrappedRec.fields.speed.number, 12);
assert.equal(unwrappedRec.fields.energy.number, 72);

const unwrappedStdout = await runner.evaluate('m.stdout <- "Live in Wasm!\\n";\n42\n');
assert.equal(unwrappedStdout.ok, true);
assert.equal(unwrappedStdout.stdout, 'Live in Wasm!\n');
assert.equal(unwrappedStdout.canonical, 'int:42');

const customRec = await runner.evaluate('main() { .speed = 12; .energy = speed * speed / 2; }\n');
assert.equal(customRec.ok, true);
assert.equal(customRec.fields.speed.number, 12);
assert.equal(customRec.fields.energy.number, 72);

// 6. Static checker fallback (`runner.check`) inspects declaration-only code (types + units) without main().
const declOnly = await runner.check(
  'fall(t: f64 with units("s")) -> f64 with units("m") = 0.5 * (9.81 with units("m s^-2")) * t * t;\n',
);
assert.equal(declOnly.ok, true);
assert.ok(declOnly.symbols.some((s) => s.name === 'fall' && s.units === '(s) -> m'));
assert.ok(declOnly.symbols.some((s) => s.name === 't' && s.units === 's'));

// 7. Hover symbol inspector + loop stage tables + unfolded line value cards work on unwrapped loops.
assert.ok(init.symbols.length > 0 && init.lines.length > 0, 'expected symbols and line value entries');
const loopStageSym = init.symbols.find((s) => s.kind === 'loopVar' && Array.isArray(s.stages) && s.stages.length > 0);
assert.ok(loopStageSym, 'expected loop iteration stage table in showcase-overview');
assert.ok(renderInspectorCard(loopStageSym).includes('insp-stage-table'));
assert.ok(init.lines.some((ln) => renderLineValuesBox(ln.entries).includes('line-values-box')));

// 8. Real compiler diagnostics surface with exact user line/col & error code on unwrapped broken edits.
const broken = await runner.evaluate('x = 1;\n10 + "bad"\n');
assert.equal(broken.ok, false);
assert.ok(broken.diagnostics.some((d) => d.code === 'E_INVALID_OPERATOR' && d.line === 2));

// 9. Canonical formatter preserves unwrapped scripts without injecting main() and is idempotent.
const fmt1 = await runner.format('triple(x:int)->int=x*3;\ntriple(14)');
assert.equal(fmt1.ok, true);
assert.ok(!/\bmain\s*\(/.test(fmt1.formatted), 'formatter must keep unwrapped script unwrapped');
const fmt2 = await runner.format(fmt1.formatted);
assert.equal(fmt2.ok, true);
assert.equal(fmt1.formatted, fmt2.formatted);

console.log('WORKBENCH_TESTS_OK');
