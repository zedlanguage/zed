// End-to-end verification of the live in-browser Zed compiler playground,
// declarative //@control/@output directives, and arbitrary code editing.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import { createPlaygroundRunner } from './runtime/playground_wasm.js';
import { parseDirectives, readBindingValue, snapNumericLiteral, writeBindingValue } from './runtime/directives.js';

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

// 5. Arbitrary user code edits (brand-new functions, dot-exposed blocks, MainArgs stdout) run live.
const customRec = await runner.evaluate('main() { .speed = 12; .energy = speed * speed / 2; }\n');
assert.equal(customRec.ok, true);
assert.equal(customRec.fields.speed.number, 12);
assert.equal(customRec.fields.energy.number, 72);

const customStdout = await runner.evaluate('main(m: MainArgs) { m.stdout <- "Live in Wasm!\\n"; }\n');
assert.equal(customStdout.ok, true);
assert.equal(customStdout.stdout, 'Live in Wasm!\n');

// 6. Real compiler diagnostics surface with line/col & error code on broken edits.
const broken = await runner.evaluate('main() -> int = 10 + "bad";\n');
assert.equal(broken.ok, false);
assert.ok(broken.diagnostics.some((d) => d.code === 'E_INVALID_OPERATOR' && d.line === 1));

// 7. Canonical formatter works in-browser and is idempotent.
const fmt1 = await runner.format('main()->int=1+2;');
assert.equal(fmt1.ok, true);
const fmt2 = await runner.format(fmt1.formatted);
assert.equal(fmt2.ok, true);
assert.equal(fmt1.formatted, fmt2.formatted);

console.log('WORKBENCH_TESTS_OK');
