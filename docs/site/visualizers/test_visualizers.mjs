import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import {
  MAP_PRESETS,
  buildKeypathTree,
  computeTableLayout,
  escapeHtml,
  parseKeypathInput,
  renderNestedMapTable,
  renderPivotMapTable,
} from './map_table.js';
import {
  renderDbspWaveSvg,
  renderDdgSvg,
  renderFrameRingSvg,
  renderReactiveDagSvg,
  renderWavefrontSvg,
} from './dag_viz.js';
import {
  renderPersistentTreeSvg,
  renderTensorLayoutSvg,
  renderTypeLatticeSvg,
  renderUnitsSvg,
  renderWaveHistory,
  tensorOffset,
} from './data_viz.js';

const here = path.dirname(fileURLToPath(import.meta.url));
const siteDir = path.resolve(here, '..');

function parseTableSection(html, sectionTag) {
  const secMatch = html.match(new RegExp(`<${sectionTag}>([\\s\\S]*?)</${sectionTag}>`));
  assert.ok(secMatch, `Missing <${sectionTag}> in HTML table`);
  const rows = [];
  for (const trMatch of secMatch[1].matchAll(/<tr>([\s\S]*?)<\/tr>/g)) {
    const cells = [];
    for (const cellMatch of trMatch[1].matchAll(/<(th|td)([^>]*)>([\s\S]*?)<\/\1>/g)) {
      const attrs = cellMatch[2];
      const cs = attrs.match(/\bcolspan="(\d+)"/);
      const rs = attrs.match(/\browspan="(\d+)"/);
      const kp = attrs.match(/\bdata-keypath="([^"]*)"/);
      cells.push({
        tag: cellMatch[1],
        colspan: cs ? Number(cs[1]) : 1,
        rowspan: rs ? Number(rs[1]) : 1,
        keypath: kp ? kp[1] : null,
        text: cellMatch[3],
      });
    }
    rows.push(cells);
  }
  return rows;
}

function assertRectangularSpanGrid(rows, expectedCols, label) {
  assert.ok(rows.length > 0, `${label}: expected at least one row`);
  const activeCarry = new Map();
  for (let r = 0; r < rows.length; r += 1) {
    let width = activeCarry.get(r) || 0;
    for (const cell of rows[r]) {
      assert.ok(cell.colspan >= 1, `${label}: invalid colspan`);
      assert.ok(cell.rowspan >= 1, `${label}: invalid rowspan`);
      assert.ok(r + cell.rowspan <= rows.length, `${label}: rowspan overflows section at row ${r}`);
      width += cell.colspan;
      for (let extra = 1; extra < cell.rowspan; extra += 1) {
        const target = r + extra;
        activeCarry.set(target, (activeCarry.get(target) || 0) + cell.colspan);
      }
    }
    assert.equal(
      width,
      expectedCols,
      `${label}: row ${r} spanned ${width} columns, expected ${expectedCols}`,
    );
  }
}

function assertValidSvg(svg, expectedViz) {
  assert.ok(svg.startsWith('<svg '), `Expected <svg> opening tag for ${expectedViz}`);
  assert.ok(svg.endsWith('</svg>'), `Expected </svg> closing tag for ${expectedViz}`);
  assert.ok(svg.includes(`data-viz="${expectedViz}"`), `Missing data-viz="${expectedViz}"`);
  assert.ok(svg.includes('viewBox="'), `Missing viewBox in ${expectedViz}`);
  assert.ok(!svg.includes('NaN'), `NaN coordinate found in ${expectedViz}`);
  assert.ok(!svg.includes('undefined'), `undefined token found in ${expectedViz}`);
}

function testCurriculumAndStaticAssets() {
  const toc = JSON.parse(fs.readFileSync(path.join(siteDir, 'toc.json'), 'utf8'));
  assert.equal(toc.schemaVersion, 1);
  assert.equal(toc.bfsOrder, true);
  assert.equal(toc.runnerContract.globalHook, 'window.ZedDocsRunner');
  assert.ok(Array.isArray(toc.tiers) && toc.tiers.length >= 6);
  assert.equal(toc.tiers[0].id, 'showcase');
  assert.equal(toc.tiers[0].bfsLevel, 0);
  assert.equal(toc.tiers[toc.tiers.length - 1].id, 'internals');

  const validViz = new Set([
    'map_table',
    'dag',
    'wavefront',
    'frame_ring',
    'dbsp',
    'persistent_tree',
    'type_lattice',
    'tensor_layout',
    'units',
  ]);
  const seenIds = new Set();
  const seenAnchors = new Set();
  let lastLevel = -1;
  let topicCount = 0;

  for (const tier of toc.tiers) {
    assert.ok(tier.bfsLevel >= lastLevel, `BFS tier order regressed at ${tier.id}`);
    lastLevel = tier.bfsLevel;
    for (const topic of tier.topics) {
      topicCount += 1;
      assert.equal(topic.bfsLevel, tier.bfsLevel, `Topic ${topic.id} bfsLevel mismatch`);
      assert.ok(!seenIds.has(topic.id), `Duplicate topic id ${topic.id}`);
      assert.ok(!seenAnchors.has(topic.anchor), `Duplicate topic anchor ${topic.anchor}`);
      seenIds.add(topic.id);
      seenAnchors.add(topic.anchor);
      assert.ok(topic.example && topic.example.code.trim().length > 0);
      assert.ok(topic.experiment && topic.experiment.tryCode.trim().length > 0);
      if (topic.visualizer) {
        assert.ok(validViz.has(topic.visualizer.kind), `Unknown visualizer kind ${topic.visualizer.kind}`);
      }
    }
  }
  assert.ok(topicCount >= 20, `Expected comprehensive curriculum, found ${topicCount} topics`);

  const siteFiles = [
    'index.html',
    'styles.css',
    'app.js',
    'landing.js',
    'highlight.js',
    'toc.json',
    'visualizers/map_table.js',
    'visualizers/dag_viz.js',
    'visualizers/data_viz.js',
  ];
  const allowedNavLinks = [
    /https:\/\/github\.com\/ZedPL\/[A-Za-z0-9._/-]+/g,
    /https:\/\/zedpl\.org\/?/g,
    /https:\/\/marketplace\.visualstudio\.com\/items\?itemName=zedpl\.zed/g,
  ];
  for (const rel of siteFiles) {
    const content = fs.readFileSync(path.join(siteDir, rel), 'utf8');
    let withoutSvgNs = content.replaceAll('xmlns="http://www.w3.org/2000/svg"', '');
    if (rel === 'index.html') {
      assert.ok(!/<(?:script|link|img|iframe)\b[^>]*https?:\/\//i.test(content), 'External CDN/asset URL in index.html');
      for (const re of allowedNavLinks) withoutSvgNs = withoutSvgNs.replace(re, '');
    }
    assert.ok(!/https?:\/\/[^\s"'<>]+/i.test(withoutSvgNs), `External URL found in ${rel}`);
    assert.ok(!/\/home\//i.test(content), `Host path leaked in ${rel}`);
    if (rel.startsWith('visualizers/') && rel.endsWith('.js')) {
      const lines = content.split(/\r?\n/).length;
      assert.ok(lines <= 500, `${rel} exceeds 500 LOC (${lines})`);
    }
  }
}

function testMapTableVisualizer() {
  const cases = [
    { name: '1-level', data: { alpha: 1, beta: 2, gamma: 3 }, depth: 1, leaves: 3 },
    { name: '2-level', data: { north: { q1: 10, q2: 20 }, south: { q1: 5 } }, depth: 2, leaves: 3 },
    { name: '3-level-preset', data: MAP_PRESETS.regionalSales, depth: 3, leaves: 8 },
    { name: '4-level-preset', data: MAP_PRESETS.benchMatrix, depth: 4, leaves: 8 },
    { name: 'ragged-preset', data: MAP_PRESETS.raggedTelemetry, depth: 3, leaves: 5 },
  ];

  for (const c of cases) {
    const tree = buildKeypathTree(c.data);
    assert.equal(tree.maxDepth, c.depth, `${c.name}: maxDepth`);
    assert.equal(tree.leafCount, c.leaves, `${c.name}: leafCount`);
    const layout = computeTableLayout(tree);
    assert.equal(layout.headerRows.length, c.depth);
    assert.equal(layout.valueCells.length, c.leaves);

    const nestedHtml = renderNestedMapTable(c.data);
    const theadRows = parseTableSection(nestedHtml, 'thead');
    const tbodyRows = parseTableSection(nestedHtml, 'tbody');
    assert.equal(theadRows.length, c.depth, `${c.name}: thead row count`);
    assertRectangularSpanGrid(theadRows, c.leaves, `${c.name} nested thead`);
    assertRectangularSpanGrid(tbodyRows, c.leaves, `${c.name} nested tbody`);
    for (const cell of tbodyRows[0]) {
      assert.ok(cell.keypath && cell.keypath.startsWith('['), `${c.name}: missing cell keypath`);
    }

    const pivotHtml = renderPivotMapTable(c.data);
    const pHead = parseTableSection(pivotHtml, 'thead');
    const pBody = parseTableSection(pivotHtml, 'tbody');
    const totalCols = pHead[0].reduce((sum, cell) => sum + cell.colspan, 0);
    assertRectangularSpanGrid(pHead, totalCols, `${c.name} pivot thead`);
    assertRectangularSpanGrid(pBody, totalCols, `${c.name} pivot tbody`);
  }

  const regionalHtml = renderNestedMapTable(MAP_PRESETS.regionalSales);
  assert.ok(regionalHtml.includes('colspan="4" data-depth="1" data-keypath="[America]"'));
  assert.ok(regionalHtml.includes('colspan="2" data-depth="2" data-keypath="[America][North]"'));

  const raggedHtml = renderNestedMapTable(MAP_PRESETS.raggedTelemetry);
  assert.ok(raggedHtml.includes('rowspan="3" data-depth="1" data-keypath="[memoryGB]"'));
  assert.ok(raggedHtml.includes('rowspan="2" data-depth="2" data-keypath="[cpu][tempAvg]"'));

  const emptyHtml = renderNestedMapTable({});
  assert.ok(emptyHtml.includes('(empty map)'));
  const scalarHtml = renderNestedMapTable(42);
  assert.ok(scalarHtml.includes('>42</td>'));

  const flatParsed = parseKeypathInput([
    { keypath: ['a', 'b'], value: 1 },
    { keypath: ['a', 'c'], value: 2 },
  ]);
  assert.deepEqual(flatParsed, { a: { b: 1, c: 2 } });

  const zedLines = parseKeypathInput('sales["America"]["North"]["Q1"] = 142\nsales["America"]["South"]["Q1"] = 95');
  assert.deepEqual(zedLines, { America: { North: { Q1: 142 }, South: { Q1: 95 } } });
  assert.throws(() => parseKeypathInput('not valid json or zed'), /Invalid map input/);

  const xssHtml = renderNestedMapTable({ '<script>alert(1)</script>': { 'a"b': "x & <y> 'z'" } });
  assert.ok(!xssHtml.includes('<script>'));
  assert.ok(xssHtml.includes('&lt;script&gt;alert(1)&lt;/script&gt;'));
  assert.ok(xssHtml.includes(escapeHtml("x & <y> 'z'")));

  // Regression: prototype pollution resistance across flat, Zed-line, and pivot paths
  const protoFlat = parseKeypathInput([
    { keypath: ['__proto__', 'zedPolluted'], value: 'PWNED' },
    { keypath: ['constructor', 'prototype', 'zedPolluted2'], value: 'PWNED2' },
  ]);
  assert.equal(({}).zedPolluted, undefined, 'Flat keypath input must not pollute Object.prototype');
  assert.equal(({}).zedPolluted2, undefined, 'constructor.prototype path must not pollute Object.prototype');
  assert.ok(Object.hasOwn(protoFlat, '__proto__'));

  parseKeypathInput('m["__proto__"]["zedPollutedLine"] = "PWNED"\nm["toString"]["safe"] = 1');
  assert.equal(({}).zedPollutedLine, undefined, 'Zed assignment lines must not pollute Object.prototype');

  const protoPivotHtml = renderPivotMapTable(protoFlat);
  assert.equal(({}).zedPolluted, undefined);
  assert.ok(protoPivotHtml.includes('PWNED'));

  // Regression: ragged colliding column paths must preserve ALL values in BOTH orderings
  for (const [label, colliding] of [
    ['nested-then-scalar', { a: { k: { sub: 111 } }, b: { k: 222 } }],
    ['scalar-then-nested', { b: { k: 222 }, a: { k: { sub: 111 } } }],
    ['literal-value-key', { a: { k: { '(value)': 333, sub: 111 } }, b: { k: 222 } }],
  ]) {
    const html = renderPivotMapTable(colliding);
    assert.ok(html.includes('>111<'), `${label}: missing 111`);
    assert.ok(html.includes('>222<'), `${label}: missing 222`);
    if (label === 'literal-value-key') {
      assert.ok(html.includes('>333<'), `${label}: missing literal (value) 333`);
    }
    const pHead = parseTableSection(html, 'thead');
    const pBody = parseTableSection(html, 'tbody');
    const totalCols = pHead[0].reduce((sum, cell) => sum + cell.colspan, 0);
    assertRectangularSpanGrid(pHead, totalCols, `${label} pivot thead`);
    assertRectangularSpanGrid(pBody, totalCols, `${label} pivot tbody`);
  }
}

function testDagVisualizers() {
  const ddgPar = renderDdgSvg({ parallelBool: true });
  const ddgSeq = renderDdgSvg({ parallelBool: false });
  assertValidSvg(ddgPar, 'ddg');
  assertValidSvg(ddgSeq, 'ddg');
  assert.equal(ddgPar, renderDdgSvg({ parallelBool: true }));
  assert.ok(ddgPar.includes('data-mode="parallel"') && ddgPar.includes('cancel'));
  assert.ok(ddgSeq.includes('data-mode="sequential"') && !ddgSeq.includes('data-lane="2"'));

  const expectedWaveCounts = [1, 2, 3, 4, 3, 2, 1];
  for (let step = 0; step < expectedWaveCounts.length; step += 1) {
    const svg = renderWavefrontSvg({ rows: 4, cols: 4, activeStep: step });
    assertValidSvg(svg, 'wavefront');
    assert.ok(
      svg.includes(`data-active-count="${expectedWaveCounts[step]}"`),
      `Step ${step} active count mismatch`,
    );
    const done = (svg.match(/data-state="done"/g) || []).length;
    const active = (svg.match(/data-state="active"/g) || []).length;
    const pending = (svg.match(/data-state="pending"/g) || []).length;
    assert.equal(active, expectedWaveCounts[step]);
    assert.equal(done + active + pending, 16);
  }
  const clampedWf = renderWavefrontSvg({ rows: 99, cols: 0, activeStep: -3 });
  assertValidSvg(clampedWf, 'wavefront');
  assert.ok(clampedWf.includes('data-step="0"'));

  for (let tick = 0; tick <= 8; tick += 1) {
    const ring = renderFrameRingSvg({ capacity: 4, windowDepth: 3, currentTick: tick });
    assertValidSvg(ring, 'frame_ring');
    assert.ok(ring.includes(`data-active-slot="${tick % 4}"`));
    const heads = (ring.match(/data-role="head"/g) || []).length;
    assert.equal(heads, 1);
  }

  const dbsp = renderDbspWaveSvg({ waveIndex: 4 });
  assertValidSvg(dbsp, 'dbsp');
  assert.ok(dbsp.includes('data-wave="4"') && dbsp.includes('data-stage="join"'));

  const rdag = renderReactiveDagSvg({
    nodes: [
      { id: 0, name: 'a', stratum: 0, action: 'FoldStatic', evalStatus: 'cached_cold', fill: '#182b23', stroke: '#9ece6a' },
      { id: 1, name: '<b>', stratum: 3, action: 'MemoCheckpoint', evalStatus: 'cutoff_hit', fill: '#1d2d22', stroke: '#9ece6a' },
      { id: 2, name: 'c', stratum: 3, action: 'InlineRecompute', evalStatus: 'cutoff_skipped', fill: '#2a2419', stroke: '#e0af68' },
    ],
    edges: [{ from: 0, to: 1 }, { from: 1, to: 2 }],
    summary: { profile: '#balanced', waveIndex: 2, evalCount: 1, earlyCutoffHits: 1 },
  });
  assertValidSvg(rdag, 'reactive_dag');
  assert.equal((rdag.match(/data-node-id="/g) || []).length, 3);
  assert.equal((rdag.match(/<line /g) || []).length, 2);
  assert.ok(rdag.includes('&lt;b&gt;') && !rdag.includes('><b><'));
  assert.ok(rdag.includes('data-eval-status="cutoff_hit"'));

  // Regression: multi-column DAGs (column >= 5) and empty history DAGs must never emit NaN or -Infinity.
  const wideDag = renderReactiveDagSvg({
    nodes: [
      { id: 0, name: 'x', stratum: 0, column: 7, value: 42, action: 'FoldStatic', evalStatus: 'evaluated' },
    ],
    edges: [],
    history: [42],
    summary: { profile: '#playground', waveIndex: 1 },
  });
  assertValidSvg(wideDag, 'reactive_dag');
  assert.ok(!wideDag.includes('Infinity'));

  const emptyHistDag = renderReactiveDagSvg({
    nodes: [],
    edges: [],
    history: [1],
    summary: { profile: '#playground', waveIndex: 0 },
  });
  assertValidSvg(emptyHistDag, 'reactive_dag');
  assert.ok(!emptyHistDag.includes('Infinity'));
}

function testDataVisualizers() {
  const rightTree = renderPersistentTreeSvg({ insertKey: 14 });
  const leftTree = renderPersistentTreeSvg({ insertKey: 3 });
  assertValidSvg(rightTree, 'persistent_tree');
  assertValidSvg(leftTree, 'persistent_tree');
  assert.ok(rightTree.includes('data-copied-count="4"') && rightTree.includes('data-node-id="new-14"'));
  assert.ok(rightTree.includes('data-node-id="v2-15"') && rightTree.includes('data-node-id="v1-15" data-node-role="v1"'));
  assert.ok(leftTree.includes('data-copied-count="4"') && leftTree.includes('data-node-id="new-3"'));
  assert.ok(leftTree.includes('data-node-id="v2-2"') && leftTree.includes('data-node-id="v1-2" data-node-role="v1"'));

  const narrowLat = renderTypeLatticeSvg({ focus: 'narrow' });
  const domainLat = renderTypeLatticeSvg({ focus: 'domain' });
  assertValidSvg(narrowLat, 'type_lattice');
  assertValidSvg(domainLat, 'type_lattice');
  assert.ok(narrowLat.includes('data-focus="narrow"'));
  assert.ok(domainLat.includes('data-focus="domain"'));

  for (const mode of ['row_major', 'col_major', 'xor_swizzle']) {
    for (const [rows, cols] of [[2, 2], [3, 3], [4, 4], [5, 5], [6, 6], [3, 5], [5, 3]]) {
      const total = rows * cols;
      const offsets = new Set();
      for (let r = 0; r < rows; r += 1) {
        for (let c = 0; c < cols; c += 1) {
          const off = tensorOffset(r, c, rows, cols, mode);
          assert.ok(off >= 0 && off < total, `${mode} ${rows}x${cols}: offset out of range ${off}`);
          offsets.add(off);
        }
      }
      assert.equal(offsets.size, total, `${mode} ${rows}x${cols}: must be a bijection over 0..${total - 1}`);
      const svg = renderTensorLayoutSvg({ rows, cols, mode });
      assertValidSvg(svg, 'tensor_layout');
      assert.ok(svg.includes(`data-mode="${mode}"`));
      assert.ok(!svg.includes('>-<'), `${mode} ${rows}x${cols}: linear memory slot left empty`);
      if (mode === 'xor_swizzle' && rows <= cols) {
        assert.ok(
          svg.includes('data-col-conflicts="0"'),
          `Swizzle ${rows}x${cols} must have 0 column bank conflicts`,
        );
      } else if (mode === 'row_major' && rows === 4 && cols === 4) {
        assert.ok(svg.includes('data-col-conflicts="12"'), 'Row-major 4x4 must have 12 column bank conflicts');
      }
    }
  }

  const uOk = renderUnitsSvg({ scenario: 'affine_ok' });
  const uErr = renderUnitsSvg({ scenario: 'affine_err' });
  const uVel = renderUnitsSvg({ scenario: 'velocity' });
  const uKe = renderUnitsSvg({ scenario: 'kinetic_energy' });
  assertValidSvg(uOk, 'units');
  assertValidSvg(uErr, 'units');
  assertValidSvg(uVel, 'units');
  assertValidSvg(uKe, 'units');
  assert.ok(uOk.includes('data-status="valid"'));
  assert.ok(uErr.includes('data-status="error"'));
  assert.ok(uVel.includes('data-status="valid"') && uVel.includes('L^1 T^-1'));
  assert.ok(uKe.includes('data-status="valid"') && uKe.includes('L^2 M^1 T^-2'));

  // Regression: renderWaveHistory must skip non-numeric values and return '' when none are finite.
  assert.equal(renderWaveHistory(['#ok', '{ a: 1 }', undefined]), '');
  const mixedHist = renderWaveHistory([1, '#err', 3]);
  assertValidSvg(mixedHist, 'wave_history');
  assert.equal((mixedHist.match(/<circle /g) || []).length, 2);
}

testCurriculumAndStaticAssets();
testMapTableVisualizer();
testDagVisualizers();
testDataVisualizers();
console.log('ALL_DOCS_VISUALIZER_TESTS_PASS');

const { createPlaygroundRunner } = await import('../runtime/playground_wasm.js');
const { parseDirectives, writeBindingValue } = await import('../runtime/directives.js');
const { readFile } = await import('node:fs/promises');
const toc = JSON.parse(await readFile(new URL('../toc.json', import.meta.url)));
const topic = toc.tiers.flatMap((tier) => tier.topics).find((t) => t.id === 'units-affine');
const runner = createPlaygroundRunner();
const spec = parseDirectives(topic.example.code);
for (const celsius of [20, 50]) {
  // Real affine units: `celsius` °C warmed by the default 5 K, converted exactly to kelvin.
  const edited = writeBindingValue(spec.visibleCode, 'celsius', String(celsius));
  const live = await runner.evaluate(edited);
  assert.equal(live.ok, true, live.error);
  assert.ok(live.canonical.startsWith('f64:'), `expected f64 kelvin, got ${live.canonical}`);
  assert.ok(Math.abs(live.fields.result.number - (celsius + 5 + 273.15)) < 1e-9, `kelvin mismatch at ${celsius} °C`);
}
// Adding two affine °C readings must stay a compile-time unit error.
const pointPlusPoint = await runner.evaluate('main() -> f64 = (20.0 with units("degC")) + (10.0 with units("degC"));\n');
assert.equal(pointPlusPoint.ok, false);
assert.ok(pointPlusPoint.diagnostics.some((d) => d.code === 'E_UNIT_MISMATCH'));
