// Regression tests for JS playground parser recursion cap and Wasm bridge cleanup.
import assert from 'node:assert/strict';
import { highlightZed } from '../highlight.js';
import fs from 'node:fs/promises';
import os from 'node:os';
import path from 'node:path';
import { pathToFileURL } from 'node:url';

import { loadPlaygroundCompiler } from './playground_wasm.js';
import {
  decodeZedStringLiteral,
  encodeZedStringLiteral,
  parseDirectives,
  snapNumericLiteral,
  writeBindingValue,
} from './directives.js';
import { renderSingleOutputWidget } from './controls_ui.js';
import { parseProgram } from './reactive_parser.js';
import { attachHoverInspector, renderInspectorCard, renderUnfoldedLinesView } from './inspector_ui.js';

// 1. Deeply nested parenthesized and unary expressions must return a clean
//    diagnostic `{ ok: false, error }` instead of throwing RangeError.
{
  const deepParens = '('.repeat(5000) + '1' + ')'.repeat(5000);
  const resParens = parseProgram(`x = ${deepParens};\nx`);
  assert.equal(resParens.ok, false);
  assert.match(resParens.error, /depth/i);

  const deepUnary = '-'.repeat(5000) + '1';
  const resUnary = parseProgram(`x = ${deepUnary};\nx`);
  assert.equal(resUnary.ok, false);
  assert.match(resUnary.error, /depth/i);
}

// 2. Wasm bridge `invoke` must deallocate `inPtr` in a `finally` block when
//    a Wasm export traps, preventing permanent linear-memory leaks.
{
  // Minimal valid Wasm module:
  // - memory (1 page) exported as "memory"
  // - mutable i32 global 0 = live_allocs (starts at 0)
  // - alloc(len: i32) -> i32: if live_allocs != 0 return 0; else live_allocs = 1; return 1024
  // - dealloc(ptr: i32, len: i32): live_allocs = 0
  // - eval_zed(ptr: i32, len: i32) -> i64: unreachable (simulates Wasm trap)
  // - check_zed(ptr: i32, len: i32) -> i64: writes "{}" at 2048 and returns (2048 << 32) | 2
  const sec = (id, payload) => [id, payload.length, ...payload];
  const str = (s) => [s.length, ...Array.from(s, (c) => c.charCodeAt(0))];
  const typeSec = sec(1, [
    3, // 3 function types
    0x60, 1, 0x7f, 1, 0x7f,       // type 0: (i32) -> i32
    0x60, 2, 0x7f, 0x7f, 0,       // type 1: (i32, i32) -> ()
    0x60, 2, 0x7f, 0x7f, 1, 0x7e, // type 2: (i32, i32) -> i64
  ]);
  const funcSec = sec(3, [4, 0, 1, 2, 2]); // alloc, dealloc, eval_zed, check_zed
  const memSec = sec(5, [1, 0, 1]);        // 1 memory, min 1 page
  const globSec = sec(6, [1, 0x7f, 1, 0x41, 0, 0x0b]); // mut i32 = 0
  const expSec = sec(7, [
    5,
    ...str('memory'), 0x02, 0,
    ...str('alloc'), 0x00, 0,
    ...str('dealloc'), 0x00, 1,
    ...str('eval_zed'), 0x00, 2,
    ...str('check_zed'), 0x00, 3,
  ]);
  // Body 0 (alloc): if (global.get 0) { return 0 } global.set 0 (1); return 1024 (LEB128: 0x80, 0x08)
  const b0 = [0, 0x23, 0, 0x04, 0x40, 0x41, 0, 0x0f, 0x0b, 0x41, 1, 0x24, 0, 0x41, 0x80, 0x08, 0x0b];
  // Body 1 (dealloc): global.set 0 (0)
  const b1 = [0, 0x41, 0, 0x24, 0, 0x0b];
  // Body 2 (eval_zed): unreachable
  const b2 = [0, 0x00, 0x0b];
  // Body 3 (check_zed): store '{' (123) at 2048, '}' (125) at 2049, return (2048n << 32n) | 2n
  // 2048 in signed LEB128 = 0x80, 0x10; 2049 = 0x81, 0x10
  // (2048 << 32) | 2 = 8796093022210 = 0x800_0000_0002 -> signed LEB128: 0x82, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02
  const b3 = [
    0,
    0x41, 0x80, 0x10, 0x41, 0xfb, 0x00, 0x3a, 0, 0, // i32.store8 (2048, 123 '{')
    0x41, 0x81, 0x10, 0x41, 0xfd, 0x00, 0x3a, 0, 0, // i32.store8 (2049, 125 '}')
    0x42, 0x82, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02, // i64.const (2048 << 32) | 2
    0x0b,
  ];
  const codeSec = sec(10, [4, b0.length, ...b0, b1.length, ...b1, b2.length, ...b2, b3.length, ...b3]);
  const wasmBytes = new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, ...typeSec, ...funcSec, ...memSec, ...globSec, ...expSec, ...codeSec]);

  const tmpPath = path.join(os.tmpdir(), `zed_pg_leak_test_${process.pid}.wasm`);
  await fs.writeFile(tmpPath, wasmBytes);
  try {
    const compiler = await loadPlaygroundCompiler(pathToFileURL(tmpPath));
    assert.throws(() => compiler.evaluate('trigger trap'), /unreachable/i);
    // If `evaluate` freed `inPtr` in `finally`, `alloc` succeeds for `check`.
    const res = compiler.check('ok');
    assert.deepEqual(res, {});
  } finally {
    await fs.rm(tmpPath, { force: true });
  }
}

// 3. Text control directives & bar/table/sparkline output widgets must parse,
//    round-trip, snap integer sliders cleanly, and escape HTML safely.
{
  const src = [
    '//@control greeting text label="Greeting"',
    '//@control count slider min=1 max=10 step=1 label="Count"',
    '//@output score bar min=0 max=100 label="Score" unit="%"',
    '//@output summary table label="Summary"',
    '//@output series sparkline label="Trend"',
    'main() -> int = { greeting = "Hello"; count = 3; count };',
  ].join('\n');
  const parsed = parseDirectives(src);
  assert.equal(parsed.controls.length, 2);
  assert.equal(parsed.controls[0].kind, 'text');
  assert.equal(decodeZedStringLiteral(parsed.controls[0].initialValue), 'Hello');
  const encoded = encodeZedStringLiteral('Hi "Zed"\\ok');
  assert.equal(encoded, '"Hi \\"Zed\\"\\\\ok"');
  assert.equal(decodeZedStringLiteral(encoded), 'Hi "Zed"\\ok');
  const updated = writeBindingValue(parsed.visibleCode, 'greeting', encoded);
  assert.ok(updated.includes(`greeting = ${encoded};`));
  assert.equal(snapNumericLiteral(4.6, parsed.controls[1]), '5');

  const barHtml = renderSingleOutputWidget(parsed.outputs[0], { surface: '75', number: 75 }, '');
  assert.ok(barHtml.includes('role="meter"') && barHtml.includes('width:75.0%'));

  const tableHtml = renderSingleOutputWidget(
    parsed.outputs[1],
    { surface: '{ user = "<script>", score = 95 }' },
    '',
  );
  assert.ok(tableHtml.includes('<table class="out-table">'));
  assert.ok(!tableHtml.includes('<script>'));
  assert.ok(tableHtml.includes('&lt;script&gt;'));

  const sparkHtml = renderSingleOutputWidget(
    parsed.outputs[2],
    { surface: '[2, 5, 3, 9, 7]' },
    '',
  );
  assert.ok(sparkHtml.includes('<svg class="out-sparkline"') && sparkHtml.includes('<polyline'));
}


// 4. Hover inspector must reset overTooltip on hide() (e.g. toggling Show values while
//    the cursor is over the tooltip), so tooltips never get stuck open afterward.
{
  const makeEl = (tag) => {
    const listeners = new Map();
    const classes = new Set();
    const attrs = new Map();
    const el = {
      tagName: tag.toUpperCase(),
      hidden: false,
      style: {},
      children: [],
      isConnected: true,
      _html: '',
      get innerHTML() { return this._html; },
      set innerHTML(v) { this._html = String(v); },
      classList: {
        add: (c) => classes.add(c),
        remove: (c) => classes.delete(c),
        contains: (c) => classes.has(c),
      },
      setAttribute: (k, v) => attrs.set(k, String(v)),
      getAttribute: (k) => attrs.get(k) ?? null,
      addEventListener: (ev, fn) => {
        if (!listeners.has(ev)) listeners.set(ev, []);
        listeners.get(ev).push(fn);
      },
      dispatch: (ev, payload = {}) => {
        for (const fn of listeners.get(ev) || []) fn(payload);
      },
      appendChild: (c) => { el.children.push(c); return c; },
      remove: () => { el.isConnected = false; },
      contains: (c) => c === el || el.children.includes(c),
      querySelectorAll: (sel) => (sel.includes('sym-inspectable') ? el.children : []),
      getBoundingClientRect: () => ({ left: 10, right: 60, top: 10, bottom: 30, width: 50, height: 20 }),
      closest: () => null,
    };
    return el;
  };

  const doc = {
    body: makeEl('body'),
    defaultView: { innerWidth: 1024, innerHeight: 768 },
    createElement: (tag) => makeEl(tag),
    querySelectorAll: () => [],
  };
  const container = makeEl('div');
  container.ownerDocument = doc;
  const preEl = makeEl('pre');
  const symSpan = makeEl('span');
  symSpan.setAttribute('data-sym-idx', '0');
  symSpan.closest = (sel) => (sel.includes('sym-inspectable') ? symSpan : null);
  preEl.appendChild(symSpan);
  container.appendChild(preEl);

  const syms = [{ name: 'speed', kind: 'binding', type: 'f64', units: 'm s^-1', value: '10.0' }];
  let showVals = false;
  const hover = attachHoverInspector(container, {
    preEl,
    getSymbols: () => syms,
    isShowValues: () => showVals,
  });

  // Hover symbol -> tooltip becomes visible
  container.dispatch('mousemove', { target: symSpan, clientX: 20, clientY: 20 });
  assert.equal(hover.isVisible(), true);
  // Move cursor onto tooltip -> overTooltip = true
  hover.tooltipEl.dispatch('mouseenter');
  // Toggle Show values -> hides tooltip and must reset overTooltip
  showVals = true;
  hover.setShowValues(true);
  assert.equal(hover.isVisible(), false);
  // Toggle Show values back off -> hover symbol -> move to empty space -> must hide cleanly
  showVals = false;
  hover.setShowValues(false);
  container.dispatch('mousemove', { target: symSpan, clientX: 20, clientY: 20 });
  assert.equal(hover.isVisible(), true);
  container.dispatch('mousemove', { target: container, clientX: 500, clientY: 500 });
  assert.equal(hover.isVisible(), false, 'tooltip must not stay stuck open after overTooltip reset');
  hover.destroy();
}

// 5. Read-only unfolded "Show values" view (landing showcase) must ignore line clicks
//    and never convert lines into dead <input> fields or clear inspection state.
{
  let startEditCalled = false;
  const container = {
    _html: '',
    get innerHTML() { return this._html; },
    set innerHTML(v) { this._html = String(v); },
    classList: {
      classes: new Set(),
      add(c) { this.classes.add(c); },
      contains(c) { return this.classes.has(c); },
    },
    querySelector: () => { startEditCalled = true; return null; },
    querySelectorAll: () => [],
  };
  const view = renderUnfoldedLinesView(container, {
    source: 'x = 10;\nx + 5',
    symbols: [{ name: 'x', kind: 'binding', type: 'int', value: '10', line: 1, start: 0, end: 1 }],
    lines: [{ line: 1, entries: [{ name: 'x', kind: 'binding', type: 'int', value: '10' }] }],
    readOnly: true,
  });
  assert.equal(container.classList.contains('zed-unfolded-readonly'), true);
  container.onclick({
    target: { closest: () => ({ getAttribute: () => '1' }), classList: { contains: () => false } },
  });
  view.focus();
  assert.equal(startEditCalled, false, 'readOnly unfolded view must not start inline editing on click or focus');
}

// 6. Design spec hygiene: every design chapter <= 500 LOC and synced to 393 diag rules.
{
  const repoRoot = path.resolve(path.dirname(new URL(import.meta.url).pathname), '../../..');
  const designRoot = path.join(repoRoot, 'design');
  const walkMd = async (dir) => {
    const out = [];
    for (const ent of await fs.readdir(dir, { withFileTypes: true })) {
      const full = path.join(dir, ent.name);
      if (ent.isDirectory()) out.push(...await walkMd(full));
      else if (ent.name.endsWith('.md')) out.push(full);
    }
    return out;
  };
  const mdFiles = await walkMd(designRoot);
  assert.ok(mdFiles.length >= 44, 'expected design markdown files');
  for (const f of mdFiles) {
    const rel = path.relative(repoRoot, f);
    const txt = await fs.readFile(f, 'utf8');
    const loc = txt.split('\n').length - (txt.endsWith('\n') ? 1 : 0);
    if (rel !== 'design/ZED_AUTHORING_PROMPT.md') {
      assert.ok(loc <= 500, `${rel} exceeds 500 LOC (${loc})`);
    }
    assert.ok(
      !/\b(?:386|387)\s+(?:offline\s+)?(?:diagnostic|rule|cataloged)/i.test(txt),
      `${rel} has stale diagnostic count (expected 393)`,
    );
  }
}

// 7. renderTableWidget must split Zed record surfaces (`key: val`) and ignore
//    separators inside quoted string values while escaping HTML safely.
{
  const spec = { name: 'stats', display: 'table', label: 'Stats', unit: '' };
  const recHtml = renderSingleOutputWidget(
    spec,
    { surface: '{ count: 5, msg: "a -> b: c", xss: "<img src=x>" }' },
    '',
  );
  assert.ok(recHtml.includes('<th>count</th><td>5</td>'), 'record field must split on top-level colon');
  assert.ok(
    recHtml.includes('<th>msg</th><td>&quot;a -&gt; b: c&quot;</td>'),
    'must not split on -> inside quoted string',
  );
  assert.ok(!recHtml.includes('<th>item</th>'), 'record fields must not fall back to item');
  assert.ok(!recHtml.includes('<img '), 'HTML tags in record values must be escaped');

  const cardHtml = renderInspectorCard({
    name: "acc'",
    kind: 'loopVar',
    type: "int' <script>",
    value: "'ok'",
  });
  assert.ok(cardHtml.includes('&#39;'), 'inspector card must escape single quotes');
  assert.ok(!cardHtml.includes('<script>'), 'inspector card must escape script tags');
}

// 8. benchmarks.html and landing.js static security & eager-loading checks.
{
  const siteRoot = path.resolve(path.dirname(new URL(import.meta.url).pathname), '..');
  const benchHtml = await fs.readFile(path.join(siteRoot, 'benchmarks.html'), 'utf8');
  assert.ok(
    !/<img[^>]*id="lightbox-img"[^>]*\bsrc=""/i.test(benchHtml),
    'lightbox-img must not have empty src="" attribute',
  );
  assert.ok(
    /<img[^>]*id="scaling-chart-img"[^>]*loading="eager"/i.test(benchHtml),
    'hidden scaling-chart-img must use loading="eager" so browsers actually fetch it',
  );
  assert.ok(benchHtml.includes('escapeHtml(b.title)'), 'benchmarks.html must escape card titles');

  const landingJs = await fs.readFile(path.join(siteRoot, 'landing.js'), 'utf8');
  assert.ok(landingJs.includes('escapeHtml(ex.tab)'), 'landing.js must escape showcase tab labels');
}

// 9. Syntax highlighter parity with `crates/zed-syntax/src/token.rs` & `zed.tmLanguage.json`.
{
  const reserved = [
    'as', 'asc', 'break', 'desc', 'div', 'else', 'emit', 'false', 'for', 'grammar',
    'if', 'import', 'in', 'initial', 'interface', 'into', 'is', 'law', 'local',
    'loop', 'match', 'matching', 'mod', 'not', 'proof', 'return', 'struct', 'test',
    'this', 'true', 'type', 'unordered', 'until', 'while', 'with', 'without',
  ];
  for (const kw of reserved) {
    assert.ok(
      highlightZed(kw).includes(`<span class="tok-kw">${kw}</span>`),
      `highlightZed must highlight reserved keyword '${kw}'`,
    );
  }
  assert.ok(!highlightZed('pub').includes('tok-kw'), "'pub' is not a Zed keyword");
  for (const num of ['0b1010_01', '0o755', '0xDEAD_BEEFu32', '1.5f8e4m3fnuz', '2.0bf16', '3r']) {
    assert.ok(
      highlightZed(num).includes(`<span class="tok-num">${num}</span>`),
      `highlightZed must highlight numeric literal '${num}'`,
    );
  }
  for (const ty of ['char32', 'f8e8m0', 't1_58', 'i7', 'u24', 'i128', 'Never']) {
    assert.ok(
      highlightZed(ty).includes(`<span class="tok-type">${ty}</span>`),
      `highlightZed must highlight type '${ty}'`,
    );
  }
  assert.ok(highlightZed('//> probe').includes('tok-watch'), 'watch probe must highlight as tok-watch');
  assert.equal(
    highlightZed('/* outer /* inner */ outer */'),
    '<span class="tok-comment">/* outer /* inner */ outer */</span>',
    'nested block comments must highlight as a single comment span',
  );
  assert.ok(highlightZed('a ~plus~ b').includes('<span class="tok-op">~plus~</span>'));
  assert.ok(highlightZed('"""multi\nline"""').includes('tok-string'));
  assert.ok(highlightZed('a ++ b').includes('<span class="tok-op">++</span>'));
}

console.log('AUDIT_JS_REGRESSIONS_OK');
