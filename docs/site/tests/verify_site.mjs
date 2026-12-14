// Automated Node 22 end-to-end doc-site, visualizer, directive, and reactive-playground
// verification suite (zero external dependencies).
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import { PROFILES, createReactiveRunner } from '../runtime/reactive_runner.js';
import { loadPlaygroundCompiler } from '../runtime/playground_wasm.js';
import { parseDirectives, readBindingValue, snapNumericLiteral, writeBindingValue } from '../runtime/directives.js';
import { highlightZed, highlightZedWithSymbols } from '../highlight.js';
import {
  attachHoverInspector,
  renderInspectorCard,
  renderLineValuesBox,
  renderUnfoldedLinesView,
} from '../runtime/inspector_ui.js';
import { siteSources } from './site_sources.mjs';
import { SHOWCASE_EXAMPLES } from '../landing.js';
import * as zed0Entry from '../runtime/zed0_runner.js';
import {
  MAP_PRESETS,
  buildKeypathTree,
  computeTableLayout,
  parseKeypathInput,
  renderNestedMapTable,
  renderPivotMapTable,
} from '../visualizers/map_table.js';
import {
  renderDbspWaveSvg,
  renderDdgSvg,
  renderFrameRingSvg,
  renderWavefrontSvg,
} from '../visualizers/dag_viz.js';
import {
  renderPersistentTreeSvg,
  renderTensorLayoutSvg,
  renderTypeLatticeSvg,
  renderUnitsSvg,
} from '../visualizers/data_viz.js';

const here = path.dirname(fileURLToPath(import.meta.url));
const siteDir = path.resolve(here, '..');
const PROFILES_ORDER = ['#tiny', '#balanced', '#throughput', '#playground'];

const SHARED_PLAYGROUND_PROG = `
// Canonical cross-layer reactive playground workbench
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

const SHARED_WAVES = [42, 45, 73, 79, 12];

function parseTableSection(html, tag) {
  const sec = html.match(new RegExp(`<${tag}>([\\s\\S]*?)</${tag}>`));
  if (!sec) throw new Error(`Missing <${tag}> section`);
  const rows = [];
  for (const tr of sec[1].matchAll(/<tr>([\s\S]*?)<\/tr>/g)) {
    const cells = [];
    for (const c of tr[1].matchAll(/<(th|td)([^>]*)>([\s\S]*?)<\/\1>/g)) {
      const cs = c[2].match(/\bcolspan="(\d+)"/);
      const rs = c[2].match(/\browspan="(\d+)"/);
      cells.push({
        colspan: cs ? Number(cs[1]) : 1,
        rowspan: rs ? Number(rs[1]) : 1,
        text: c[3],
      });
    }
    rows.push(cells);
  }
  return rows;
}

function validateSpanGrid(rows, expectedCols) {
  if (!Array.isArray(rows) || rows.length === 0 || expectedCols <= 0) return false;
  const carry = new Map();
  for (let r = 0; r < rows.length; r += 1) {
    let w = carry.get(r) || 0;
    for (const cell of rows[r]) {
      if (cell.colspan < 1 || cell.rowspan < 1 || r + cell.rowspan > rows.length) return false;
      w += cell.colspan;
      for (let e = 1; e < cell.rowspan; e += 1) {
        carry.set(r + e, (carry.get(r + e) || 0) + cell.colspan);
      }
    }
    if (w !== expectedCols) return false;
  }
  return true;
}

function validateSvg(svg, expectedKind) {
  assert.ok(svg.startsWith('<svg ') && svg.endsWith('</svg>'), `${expectedKind}: malformed SVG`);
  assert.ok(svg.includes(`data-viz="${expectedKind}"`), `${expectedKind}: missing data-viz`);
  assert.ok(svg.includes('viewBox="'), `${expectedKind}: missing viewBox`);
  assert.ok(!svg.includes('NaN') && !svg.includes('undefined'), `${expectedKind}: bad numeric token`);
}

function verifyTocPagesAndAnchors() {
  const toc = JSON.parse(fs.readFileSync(path.join(siteDir, 'toc.json'), 'utf8'));
  const idx = JSON.parse(fs.readFileSync(path.join(siteDir, 'pages/index.json'), 'utf8'));
  const diskFiles = fs.readdirSync(path.join(siteDir, 'pages'))
    .filter((f) => f.endsWith('.json') && f !== 'index.json')
    .sort();

  assert.equal(toc.schemaVersion, 1);
  assert.equal(toc.bfsOrder, true);
  assert.equal(toc.tiers.length, 6);
  assert.equal(toc.tiers[0].id, 'showcase');
  assert.equal(toc.tiers[0].bfsLevel, 0);
  assert.equal(idx.topicCount, 26);
  assert.equal(idx.pages.length, 26);
  assert.equal(diskFiles.length, 26);

  const tocTopics = [];
  const topicIds = new Set();
  const anchors = new Set();
  let lastLevel = -1;
  for (const tier of toc.tiers) {
    assert.ok(tier.bfsLevel >= lastLevel, `BFS tier regression at ${tier.id}`);
    lastLevel = tier.bfsLevel;
    for (const t of tier.topics) {
      assert.equal(t.bfsLevel, tier.bfsLevel);
      assert.ok(!topicIds.has(t.id), `Duplicate topic id ${t.id}`);
      assert.ok(!anchors.has(t.anchor), `Duplicate anchor ${t.anchor}`);
      assert.equal(t.anchor, `#${t.id}`, `Anchor mismatch on ${t.id}`);
      topicIds.add(t.id);
      anchors.add(t.anchor);
      tocTopics.push({ ...t, tierId: tier.id });
    }
  }
  assert.equal(tocTopics.length, 26);

  const diskSet = new Set(diskFiles);
  let exampleCount = 0;
  let experimentCount = 0;
  let vizPages = 0;
  const pageRecords = [];

  for (let i = 0; i < tocTopics.length; i += 1) {
    const t = tocTopics[i];
    const ie = idx.pages[i];
    assert.equal(ie.id, t.id, `pages/index.json order mismatch at ${i}`);
    assert.equal(ie.anchor, t.anchor);
    assert.equal(ie.bfsLevel, t.bfsLevel);
    const fname = `${t.id}.json`;
    assert.ok(diskSet.has(fname), `Missing page file ${fname}`);
    diskSet.delete(fname);

    const page = JSON.parse(fs.readFileSync(path.join(siteDir, 'pages', fname), 'utf8'));
    assert.equal(page.id, t.id);
    assert.equal(page.anchor, t.anchor);
    assert.equal(page.tierId, t.tierId);
    assert.equal(page.bfsLevel, t.bfsLevel);
    assert.ok(Array.isArray(page.examples) && page.examples.length >= 1, `${t.id}: missing examples`);
    assert.ok(Array.isArray(page.experiments) && page.experiments.length >= 1, `${t.id}: missing experiments`);
    for (const ex of page.examples) {
      assert.ok(typeof ex.code === 'string' && ex.code.trim().length > 0);
      assert.ok(typeof ex.expectedOutput === 'string' && ex.expectedOutput.trim().length > 0);
      exampleCount += 1;
    }
    for (const exp of page.experiments) {
      assert.ok(typeof exp.prompt === 'string' && exp.prompt.trim().length > 0);
      assert.ok(typeof exp.hint === 'string' && exp.hint.trim().length > 0);
      assert.ok(typeof exp.tryCode === 'string' && exp.tryCode.trim().length > 0);
      experimentCount += 1;
    }
    if (page.visualizer) vizPages += 1;
    pageRecords.push(page);
  }
  assert.equal(diskSet.size, 0, `Orphan pages found: ${[...diskSet].join(', ')}`);

  // Verify every `prerequisites` and `seeAlso` cross-link resolves to a real page ID.
  let crossLinks = 0;
  for (const page of pageRecords) {
    for (const ref of [...(page.prerequisites || []), ...(page.seeAlso || [])]) {
      assert.ok(topicIds.has(ref), `${page.id}: dead cross-link ${ref}`);
      assert.notEqual(ref, page.id, `${page.id}: self-loop link`);
      crossLinks += 1;
    }
  }

  // Zero-CDN / host-path hygiene check across static site shell assets.
  // Outbound navigation anchors to official Zed repositories/Marketplace are allowed only in index.html.
  const allowedNavLinks = [
    /https:\/\/github\.com\/ZedPL\/[A-Za-z0-9._/-]+/g,
    /https:\/\/zedlang\.org\/?/g,
    /https:\/\/marketplace\.visualstudio\.com\/items\?itemName=zedlang\.zed/g,
  ];
  for (const rel of [
    'index.html',
    'styles.css',
    'app.js',
    'landing.js',
    'highlight.js',
    'runtime/inspector_ui.js',
    'runtime/code_editor.js',
    'toc.json',
  ]) {
    const raw = fs.readFileSync(path.join(siteDir, rel), 'utf8');
    if (rel.startsWith('runtime/')) {
      assert.ok(raw.split('\n').length <= 500, `${rel} exceeds 500 LOC budget`);
    }
    let cleaned = raw.replace(/xmlns="[^"]*w3\.org\/2000\/svg"/g, '');
    if (rel === 'index.html') {
      assert.ok(!/<(?:script|link|img|iframe)\b[^>]*https?:\/\//i.test(raw), 'External CDN/asset URL in index.html');
      for (const re of allowedNavLinks) cleaned = cleaned.replace(re, '');
    }
    assert.ok(!/https?:\/\/[^\s"'<>]+/i.test(cleaned), `External URL in ${rel}`);
    assert.ok(!/\/(?:home|working_dir)\//i.test(raw), `Host path in ${rel}`);
  }


  // User-facing polish & hygiene assertions:
  // 1) Zero stale `zedlanguage/zed` links across the site.
  // 2) Zero internal ring/milestone labels (R0-R10, Step 9A, Wave O1, plan_dag, MNM) in user-facing copy.
  // 3) Zero internal telemetry clutter (Evals:, Cutoffs:, Budgets:, Recent Wasm) in UI/visualizers.
  // 4) Single-example pages hide the example switcher (hasMultipleExamples guard in app.js).
  const userFacingFiles = [
    'index.html',
    'benchmarks.html',
    'landing.js',
    'app.js',
    'toc.json',
    'visualizers/dag_viz.js',
    'visualizers/data_viz.js',
    ...pageRecords.map((p) => `pages/${p.id}.json`),
  ];
  for (const rel of userFacingFiles) {
    const text = fs.readFileSync(path.join(siteDir, rel), 'utf8');
    assert.ok(
      !/zedlanguage\/(?:zed|libzed|zed-benchmarks|make-no-mistakes)|zed-live-docs\.web\.app/i.test(text),
      `Stale external link in ${rel}`,
    );
    assert.ok(!/\/(?:home|working_dir)\//i.test(text), `Host path in ${rel}`);
    assert.ok(!/\b(?:Engineering-Zed|post_bootstrap_parity_ledger|DDG\s+siblings?)\b/i.test(text), `Leaked internal term in ${rel}`);
    assert.ok(!/\bR(?:10|[0-9])(?:-[0-9a-z]+)?\b/.test(text), `Internal ring label in ${rel}`);
    assert.ok(!/\b(?:Step\s+9[A-Z]|Wave\s+O[0-9]|plan_dag|MNM)\b/.test(text), `Internal milestone label in ${rel}`);
    assert.ok(!/\b(?:Evals:|Cutoffs:|Budgets:|Recent Wasm)\b/.test(text), `Internal telemetry clutter in ${rel}`);
  }
  const appSrc = fs.readFileSync(path.join(siteDir, 'app.js'), 'utf8');
  assert.ok(
    appSrc.includes('const hasMultipleExamples = examples.length > 1;') &&
      appSrc.includes('${hasMultipleExamples ? `<div class="example-tabs"'),
    'app.js must hide the example switcher on single-example pages',
  );
  assert.ok(
    appSrc.includes('data-show-values') && appSrc.includes('Show values') && appSrc.includes('aria-pressed='),
    'app.js must wire the Show values toolbar toggle button with aria-pressed',
  );
  // Verify all 26 curriculum pages, toc.json, and landing showcase examples are unwrapped (no main() boilerplate)
  // and use current single-`else` multi-arm failure handler syntax (`else #atom -> ...`, never chained `else #a -> ... else #b -> ...` or bare `else <val>`).
  const checkFailureElseSyntax = (snippet, label) => {
    const codeLines = snippet
      .split('\n')
      .map((ln) => ln.replace(/\/\/.*$/, '').trim())
      .filter(Boolean);
    const joined = codeLines.join(' ');
    assert.ok(
      !/\belse\s+#[A-Za-z0-9_]+\s*->[^;{}()\n]*\belse\s+#/.test(joined),
      `${label}: chained failure else handlers are retired; use single-else multi-arm syntax`,
    );
    for (const ln of codeLines) {
      if (/\bif\b/.test(ln) || /^\}\s*else\b/.test(ln)) continue;
      for (const m of ln.matchAll(/\belse\s+([^\s,;]+)/g)) {
        assert.ok(
          m[1].startsWith('#') || m[1].startsWith('('),
          `${label}: bare non-atom failure fallback 'else ${m[1]}' found`,
        );
      }
    }
  };
  for (const page of pageRecords) {
    for (const ex of page.examples) {
      assert.ok(!/\bmain\s*\(/.test(ex.code), `${page.id}/${ex.id}: example still contains main(...) boilerplate`);
      checkFailureElseSyntax(ex.code, `${page.id}/${ex.id}`);
    }
    for (const exp of page.experiments) {
      assert.ok(!/\bmain\s*\(/.test(exp.tryCode), `${page.id}/${exp.id}: experiment still contains main(...) boilerplate`);
      checkFailureElseSyntax(exp.tryCode, `${page.id}/${exp.id}`);
    }
  }
  for (const ex of SHOWCASE_EXAMPLES) {
    assert.ok(!/\bmain\s*\(/.test(ex.code), `landing/${ex.id}: showcase still contains main(...) boilerplate`);
    checkFailureElseSyntax(ex.code, `landing/${ex.id}`);
  }
  // Verify flagship v0.0.1 features are showcased across the landing page and interactive curriculum.
  const allSiteCopy = userFacingFiles.map((rel) => fs.readFileSync(path.join(siteDir, rel), 'utf8')).join('\n');
  for (const [feature, pattern] of [
    ['unified PE / mix / Futamura', /\bmix\b[\s\S]*Futamura|Futamura[\s\S]*\bmix\b/],
    ['536 B static-syscall ELF', /536\s*B[\s\S]*static-syscall/i],
    ['15-float + sub-byte ints', /\bf4e2m1\b[\s\S]*\bf128\b/],
    ['SI & affine units', /units\(\\?"degC\\?"\)/],
    ['algebraic morphisms >< & scan', /\.scan\(\s*0\s*,\s*\(\+\)\s*\)/],
    ['recursive & loop wavefront DP', /families-recursive-vs-loop-dp/],
    ['Perceus zero-RAM fusion', /perceus-zero-ram-fusion/],
    ['built-in AD grad/jvp/vjp/hvp', /\bgrad\(loss\)[\s\S]*\bjvp\(loss\)[\s\S]*\bvjp\(loss\)[\s\S]*\bhvp\(loss\)/],
    ['@cryptosafe constant-time security', /@cryptosafe/],
    ['6 native targets + WASI', /6\s+native\s+targets\s*\+\s*WASI/i],
  ]) {
    assert.ok(pattern.test(allSiteCopy), `Missing flagship showcase coverage for ${feature}`);
  }
  assert.ok(pageRecords.some((p) => p.examples.length === 1), 'Expected single-example pages');
  assert.ok(pageRecords.some((p) => p.examples.length > 1), 'Expected multi-example pages');

  return {
    toc,
    tocTopics,
    pageRecords,
    topicIds,
    anchors,
    pageCount: pageRecords.length,
    exampleCount,
    experimentCount,
    snippetCount: exampleCount + experimentCount,
    vizPages,
    crossLinks,
  };
}

function verifyDocDirectives(siteInfo) {
  const knownTypes = new Set(['int', 'bool', 'f64', 'Utf8String', 'Vec(int)', 'Map(Utf8String, int[1..])']);
  const decls = new Map();
  for (const page of siteInfo.pageRecords) {
    const ex0 = page.examples[0];
    decls.set(page.id, {
      public: true,
      anchor: page.anchor,
      sig: (ex0.expectedTypes && ex0.expectedTypes[0]) || `${page.id}: () -> int`,
      source: ex0.code,
      expectedOutput: ex0.expectedOutput,
    });
  }

  function checkDirective(dir) {
    if (dir.kind === 'link') {
      const target = dir.target.startsWith('#') ? dir.target.slice(1) : dir.target;
      const d = decls.get(target);
      if (!d) return { ok: false, err: 'brokenLink' };
      if (!d.public) return { ok: false, err: 'hiddenTarget' };
      return { ok: true, rendered: `[${target}](${d.anchor})` };
    }
    if (dir.kind === 'type') {
      return knownTypes.has(dir.target) || decls.has(dir.target)
        ? { ok: true, rendered: `\`${dir.target}\`` }
        : { ok: false, err: 'unknownType' };
    }
    if (dir.kind === 'sig') {
      const d = decls.get(dir.target);
      if (!d) return { ok: false, err: 'brokenLink' };
      return dir.expected === d.sig ? { ok: true, rendered: d.sig } : { ok: false, err: 'staleSig' };
    }
    if (dir.kind === 'source') {
      const d = decls.get(dir.target);
      if (!d) return { ok: false, err: 'brokenLink' };
      return dir.expected === d.source ? { ok: true, rendered: d.source } : { ok: false, err: 'staleSource' };
    }
    if (dir.kind === 'eval') {
      if (!dir.pure) return { ok: false, err: 'impureEval' };
      return dir.actual === dir.expected ? { ok: true, rendered: dir.actual } : { ok: false, err: 'staleEval' };
    }
    return { ok: false, err: 'unknownKind' };
  }

  function runTocDirectives(tocObj) {
    let okCount = 0;
    const errs = [];
    for (const tier of tocObj.tiers) {
      for (const topic of tier.topics) {
        const ex = topic.example;
        const sig = (ex.expectedTypes && ex.expectedTypes[0]) || `${topic.id}: () -> int`;
        for (const dir of [
          { kind: 'link', target: topic.anchor },
          { kind: 'type', target: 'Map(Utf8String, int[1..])' },
          { kind: 'sig', target: topic.id, expected: sig },
          { kind: 'source', target: topic.id, expected: ex.code },
          { kind: 'eval', target: topic.id, pure: true, expected: decls.get(topic.id).expectedOutput, actual: ex.expectedOutput },
        ]) {
          const res = checkDirective(dir);
          if (res.ok) okCount += 1;
          else errs.push({ topic: topic.id, kind: dir.kind, err: res.err });
        }
      }
    }
    return { okCount, errs };
  }

  // Positive verification over ALL 26 topics comparing user-visible `toc.json` against `pages/*.json`.
  const pos = runTocDirectives(siteInfo.toc);
  assert.equal(pos.errs.length, 0, `Directive failures: ${JSON.stringify(pos.errs)}`);
  const checked = pos.okCount;

  // In-memory tamper test: mutating `toc.tiers[0].topics[0].example.code` must trigger exactly one `staleSource`.
  const tamperedToc = JSON.parse(JSON.stringify(siteInfo.toc));
  tamperedToc.tiers[0].topics[0].example.code += 'x';
  const tamRes = runTocDirectives(tamperedToc);
  assert.equal(tamRes.errs.length, 1, `expected 1 staleSource tamper error, got ${JSON.stringify(tamRes.errs)}`);
  assert.equal(tamRes.errs[0].err, 'staleSource');

  // Negative tamper checks MUST fail closed.
  assert.equal(checkDirective({ kind: 'link', target: '#nonexistent-topic' }).err, 'brokenLink');
  assert.equal(checkDirective({ kind: 'type', target: 'PhantomType' }).err, 'unknownType');
  assert.equal(checkDirective({ kind: 'sig', target: 'showcase-overview', expected: 'stale_sig' }).err, 'staleSig');
  assert.equal(checkDirective({ kind: 'source', target: 'showcase-overview', expected: 'stale_src' }).err, 'staleSource');
  assert.equal(checkDirective({ kind: 'eval', target: 'showcase-overview', pure: false, expected: '1', actual: '1' }).err, 'impureEval');
  assert.equal(checkDirective({ kind: 'eval', target: 'showcase-overview', pure: true, expected: '1', actual: '2' }).err, 'staleEval');

  return { directivesChecked: checked };
}

function verifyAllVisualizersAndMapTables(pageRecords) {
  let renderedVisualizers = 0;
  for (const page of pageRecords) {
    if (!page.visualizer) continue;
    const kind = page.visualizer.kind;
    if (kind === 'map_table') {
      for (const preset of [MAP_PRESETS.regionalSales, MAP_PRESETS.benchMatrix, MAP_PRESETS.raggedTelemetry]) {
        const tree = buildKeypathTree(preset);
        const layout = computeTableLayout(tree);
        assert.equal(layout.headerRows.length, tree.maxDepth);
        assert.equal(layout.valueCells.length, tree.leafCount);
        const nested = renderNestedMapTable(preset);
        assert.equal(validateSpanGrid(parseTableSection(nested, 'thead'), tree.leafCount), true);
        assert.equal(validateSpanGrid(parseTableSection(nested, 'tbody'), tree.leafCount), true);
        const pivot = renderPivotMapTable(preset);
        const pHead = parseTableSection(pivot, 'thead');
        const pCols = pHead[0].reduce((a, c) => a + c.colspan, 0);
        assert.equal(validateSpanGrid(pHead, pCols), true);
        assert.equal(validateSpanGrid(parseTableSection(pivot, 'tbody'), pCols), true);
      }
      renderedVisualizers += 1;
    } else if (kind === 'dag') {
      validateSvg(renderDdgSvg({ parallelBool: true }), 'ddg');
      validateSvg(renderDdgSvg({ parallelBool: false }), 'ddg');
      renderedVisualizers += 1;
    } else if (kind === 'wavefront') {
      validateSvg(renderWavefrontSvg({ rows: 4, cols: 4, activeStep: 3 }), 'wavefront');
      renderedVisualizers += 1;
    } else if (kind === 'frame_ring') {
      validateSvg(renderFrameRingSvg({ capacity: 4, windowDepth: 3, currentTick: 5 }), 'frame_ring');
      renderedVisualizers += 1;
    } else if (kind === 'dbsp') {
      validateSvg(renderDbspWaveSvg({ waveIndex: 2 }), 'dbsp');
      renderedVisualizers += 1;
    } else if (kind === 'persistent_tree') {
      validateSvg(renderPersistentTreeSvg({ insertKey: 14 }), 'persistent_tree');
      renderedVisualizers += 1;
    } else if (kind === 'type_lattice') {
      validateSvg(renderTypeLatticeSvg({ focus: 'narrow' }), 'type_lattice');
      renderedVisualizers += 1;
    } else if (kind === 'tensor_layout') {
      for (const mode of ['row_major', 'col_major', 'xor_swizzle']) {
        validateSvg(renderTensorLayoutSvg({ rows: 4, cols: 4, mode }), 'tensor_layout');
      }
      renderedVisualizers += 1;
    } else if (kind === 'units') {
      validateSvg(renderUnitsSvg({ scenario: 'affine_ok' }), 'units');
      validateSvg(renderUnitsSvg({ scenario: 'affine_err' }), 'units');
      renderedVisualizers += 1;
    } else {
      throw new Error(`Unhandled visualizer kind ${kind} on ${page.id}`);
    }
  }
  assert.equal(renderedVisualizers, 12, 'expected all 12/12 visualizer pages rendered');

  // Prototype-pollution safety & negative broken-colspan tamper detection!
  const polluted = parseKeypathInput([
    { keypath: ['__proto__', 'docsVerifyPolluted'], value: 'BLOCKED' },
    { keypath: ['constructor', 'prototype', 'docsVerifyPolluted2'], value: 'BLOCKED' },
  ]);
  assert.equal(({}).docsVerifyPolluted, undefined);
  assert.equal(({}).docsVerifyPolluted2, undefined);
  assert.ok(renderPivotMapTable(polluted).includes('BLOCKED'));

  const brokenGrid = [
    [{ colspan: 2, rowspan: 1, text: 'A' }, { colspan: 1, rowspan: 1, text: 'B' }],
    [{ colspan: 1, rowspan: 1, text: '1' }, { colspan: 1, rowspan: 1, text: '2' }, { colspan: 1, rowspan: 1, text: '3' }, { colspan: 1, rowspan: 1, text: '4' }],
  ];
  assert.equal(validateSpanGrid(brokenGrid, 4), false, 'broken colspan sum MUST fail closed');

  return { renderedVisualizers };
}

async function verifyReactivePlaygroundAndWasm() {
  assert.equal(typeof zed0Entry.createReactiveRunner, 'function');
  assert.equal(PROFILES.size, 4);
  const runner = createReactiveRunner();
  const compiler = await loadPlaygroundCompiler();

  // Verify every single shipped curriculum snippet compiles & evaluates live in zed_playground.wasm.
  const seenSources = new Set();
  for (const { id, code, expected, expectedStdout, origin } of siteSources()) {
    assert.ok(!code.includes('dial:') && !code.includes('byte_at(5)'), `${origin}: legacy dial hack found`);
    const parsed = parseDirectives(code);
    assert.ok(!parsed.visibleCode.includes('//@control'), `${origin}: //@control not stripped`);
    assert.ok(!parsed.visibleCode.includes('//@output'), `${origin}: //@output not stripped`);
    if (seenSources.has(code)) continue;
    seenSources.add(code);
    const res = compiler.evaluate(code);
    assert.equal(res.ok, true, `${origin}/${id} failed: ${res.error}`);
    assert.equal(res.canonical, expected, `${origin}/${id} output mismatch`);
    if (expectedStdout !== undefined) {
      assert.equal(res.stdout, expectedStdout, `${origin}/${id} stdout mismatch`);
    }
    for (const ctrl of parsed.controls) {
      assert.notEqual(readBindingValue(parsed.visibleCode, ctrl.name), null, `${origin}: missing binding ${ctrl.name}`);
      if (ctrl.kind === 'slider') {
        assert.equal(snapNumericLiteral(ctrl.min + 0.4, ctrl), String(ctrl.min), `${origin}: slider must snap cleanly`);
      }
    }
  }

  // Arbitrary live edits (unwrapped scripts + backwards-compatible main(), diagnostics, formatting, and inspector JSON).
  const unwrappedEdit = compiler.evaluate('triple(n: int) -> int = n * 3;\ntriple(n: 14)\n');
  assert.equal(unwrappedEdit.ok, true);
  assert.equal(unwrappedEdit.canonical, 'int:42');
  assert.ok(Array.isArray(unwrappedEdit.symbols) && unwrappedEdit.symbols.length >= 3);
  assert.ok(Array.isArray(unwrappedEdit.lines) && unwrappedEdit.lines.length >= 2);

  const compatMain = compiler.evaluate('main() -> int = 40 + 2;\n');
  assert.equal(compatMain.ok, true);
  assert.equal(compatMain.canonical, 'int:42');

  const liveErr = compiler.evaluate('x = 1;\n1 + "oops"\n');
  assert.equal(liveErr.ok, false);
  assert.ok(liveErr.diagnostics.some((d) => d.code === 'E_INVALID_OPERATOR' && d.line === 2));

  const formattedUnwrapped = compiler.format('triple(n:int)->int=n*3;\na=14;\ntriple(a)');
  assert.equal(formattedUnwrapped.ok, true);
  assert.ok(!/\bmain\s*\(/.test(formattedUnwrapped.formatted), 'format must not inject main() into unwrapped script');
  const formattedMain = compiler.format('main() -> int = 1 + 2;');
  assert.equal(formattedMain.ok, true);

  // Verify rich checker + runtime value + loop stage inspector fields from zed_playground.wasm.
  const richUnitsSrc = [
    'pos(t: f64 with units("s")) -> f64 with units("m") = (3.0 with units("m s^-2")) * t * t;',
    'mass = 2.0 with units("kg");',
    'vel = derivative(pos)(2.0 with units("s"));',
    'energy = 0.5 * mass * vel * vel;',
    'room = 20.0 with units("degC");',
    '.ke = energy;',
    '.temp = room + (5.0 with units("K"));',
  ].join('\n');
  const richUnits = compiler.evaluate(richUnitsSrc);
  assert.equal(richUnits.ok, true, richUnits.error);
  for (let i = 0; i < richUnits.symbols.length; i += 1) {
    const s = richUnits.symbols[i];
    assert.equal(richUnitsSrc.slice(s.start, s.end), s.name, `UTF-16 slice mismatch on ${s.name}`);
    if (i > 0) assert.ok(richUnits.symbols[i - 1].end <= s.start, 'overlapping symbol spans');
  }
  assert.ok(richUnits.symbols.some((s) => s.name === 'vel' && s.units === 'm/s'));
  assert.ok(richUnits.symbols.some((s) => s.name === 'energy' && s.units && s.units.includes('(J)')));
  assert.ok(richUnits.symbols.some((s) => s.name === 'room' && s.units && s.units.includes('(affine)')));
  assert.ok(richUnits.symbols.some((s) => Array.isArray(s.traits) && s.traits.includes('inexact')));

  const checkOnlyUnits = compiler.check(richUnitsSrc);
  assert.equal(checkOnlyUnits.ok, true);
  assert.ok(checkOnlyUnits.symbols.some((s) => s.name === 'vel' && s.units === 'm/s'));

  const richSecSrc = [
    '@associative',
    '@commutative',
    'combine(a: int, b: int) -> int = a + b;',
    '@cryptosafe',
    'selectShare(take: bool with taint(#secret), a: int[0..=255], b: int[0..=255]) -> int = if take then a else b;',
    'secretBit = true with taint(#secret);',
    'chosen = selectShare(secretBit, 40, 90);',
    '.out = combine(chosen, 2);',
  ].join('\n');
  const richSec = compiler.evaluate(richSecSrc);
  assert.equal(richSec.ok, true, richSec.error);
  assert.ok(richSec.symbols.some((s) => s.taints.includes('#secret')));
  assert.ok(richSec.symbols.some((s) => s.taints.includes('@cryptosafe')));
  assert.ok(richSec.symbols.some((s) => s.traits.includes('associative') && s.traits.includes('commutative')));
  assert.ok(richSec.symbols.some((s) => s.effects.includes('pure')));

  const loopTraceSrc = [
    'total = loop {',
    '  initial .i = 0;',
    '  initial .acc = 0;',
    '  while i < 120;',
    "  i' = i + 1;",
    "  acc' = acc + i';",
    '}.acc;',
    'total',
  ].join('\n');
  const loopTrace = compiler.evaluate(loopTraceSrc);
  assert.equal(loopTrace.ok, true, loopTrace.error);
  const accLoopSym = loopTrace.symbols.find((s) => s.kind === 'loopVar' && s.name === "acc'" && Array.isArray(s.stages));
  assert.ok(accLoopSym, 'expected loopVar symbol with stage table');
  assert.ok(accLoopSym.totalStages >= 120, `expected capped totalStages >= 120, got ${accLoopSym.totalStages}`);
  assert.ok(accLoopSym.stages.length <= 65, `expected capped stages <= 65, got ${accLoopSym.stages.length}`);
  assert.equal(accLoopSym.stages[accLoopSym.stages.length - 1].value, '7260');
  const accEntrySym = loopTrace.symbols.find((s) => s.kind === 'loopVar' && s.name === 'acc' && Array.isArray(s.stages));
  assert.ok(accEntrySym && accEntrySym.stages[accEntrySym.stages.length - 1].value === '7140');
  assert.ok(loopTrace.lines.some((l) => l.entries.some((e) => e.name === 'result' && e.value === '7260')));

  // Verify app.js hides Example tabs when only 1 example exists and omits internal reactive clutter.
  const appSrc = fs.readFileSync(path.join(siteDir, 'app.js'), 'utf8');
  assert.ok(appSrc.includes('hasMultipleExamples'), 'app.js must hide example selector for single-example pages');
  assert.ok(!appSrc.includes('Recent Wasm results'), 'app.js must not show internal Recent Wasm results chart');
  assert.ok(!appSrc.includes('data-reference'), 'app.js must not show internal Reference input');

  const wasmFiles = fs.readdirSync(path.join(siteDir, 'wasm')).filter((f) => f.endsWith('.wasm'));
  assert.deepEqual(wasmFiles, ['zed_playground.wasm']);
  const bytes = fs.statSync(path.join(siteDir, 'wasm/zed_playground.wasm')).size;
  assert.ok(bytes > 100000, 'zed_playground.wasm unexpectedly small');

  for (const file of ['toc.json', ...fs.readdirSync(path.join(siteDir, 'pages')).map((f) => 'pages/' + f)]) {
    assert.doesNotMatch(fs.readFileSync(path.join(siteDir, file), 'utf8'), /\blocal\s|position(?:al)/);
  }
  assert.doesNotMatch(fs.readFileSync(path.join(siteDir, 'runtime/reactive_runner.js'), 'utf8'), /DEFAULT_BROWSER_SHIM_WASM|zed_browser_eval/);

  const wasmProfiles = {};
  const profileOutputs = {};
  const profileCutoffs = {};
  const profileActions = {};

  for (const prof of PROFILES_ORDER) {
    const sid = `verify_${prof}`;
    const init = runner.eval(SHARED_PLAYGROUND_PROG, { sessionId: sid, profile: prof });
    assert.equal(init.ok, true, `${prof} init failed: ${init.error}`);

    const toSafeNum = (v) => {
      assert.equal(typeof v, 'bigint', `expected bigint wave value, got ${typeof v}`);
      const n = Number(v);
      assert.equal(Number.isSafeInteger(n), true, `unsafe integer ${v}`);
      return n;
    };
    const values = [toSafeNum(init.value)];
    let totalCutoffs = 0;
    for (let i = 1; i < SHARED_WAVES.length; i += 1) {
      const v = SHARED_WAVES[i];
      const edited = SHARED_PLAYGROUND_PROG.replace('@reactive slider = 42;', `@reactive slider = ${v};`);
      const wave = runner.waveEdit(sid, edited, prof);
      const batch = runner.evalBatchFresh(edited, prof);
      assert.equal(wave.ok, true, `${prof} wave@${v} failed: ${wave.error}`);
      assert.equal(batch.ok, true, `${prof} batch@${v} failed: ${batch.error}`);
      assert.equal(wave.output, batch.output, `${prof} wave != batch @ ${v}`);
      assert.equal(wave.value, batch.value);
      totalCutoffs += wave.dagViz.summary.earlyCutoffHits;
      if (prof === '#playground' && (v === 45 || v === 79)) {
        assert.equal(wave.dagViz.summary.earlyCutoffHits, 1, `expected early cutoff at slider=${v}`);
        assert.equal(wave.dagViz.nodes.find((n) => n.name === 'band').evalStatus, 'cutoff_hit');
        assert.equal(wave.dagViz.nodes.find((n) => n.name === 'total').evalStatus, 'cutoff_skipped');
        assert.equal(wave.dagViz.nodes.find((n) => n.name === 'base_factor').evalStatus, 'cached_cold');
        assert.equal(wave.dagViz.nodes.find((n) => n.name === 'pre_table').evalStatus, 'cached_cold');
      }
      values.push(toSafeNum(wave.value));
    }

    // Verify stratum coloring & security ceiling (`key_sched` is always SecretIsolated + InlineRecompute).
    const secretNode = init.dagViz.nodes.find((n) => n.name === 'key_sched');
    assert.equal(secretNode.isSecret, true);
    assert.equal(secretNode.action, 'InlineRecompute');
    assert.equal(secretNode.stroke, '#f7768e');
    if (prof === '#tiny') assert.equal(init.dagViz.summary.memoCount, 0);

    profileOutputs[prof] = values;
    profileCutoffs[prof] = totalCutoffs;
    profileActions[prof] = {
      fold: init.dagViz.summary.foldCount,
      lut: init.dagViz.summary.lutCount,
      hoist: init.dagViz.summary.hoistCount,
      memo: init.dagViz.summary.memoCount,
    };
    const reset = runner.resetSession(sid);
    assert.equal(reset.ok, true);
    assert.equal(reset.existed, true);
  }

  for (const prof of PROFILES_ORDER) {
    assert.deepEqual(profileOutputs[prof], profileOutputs['#tiny'], `Profile output divergence: ${prof}`);
  }

  // Negative check: unknown profile MUST fail closed.
  const badProf = runner.evalBatchFresh(SHARED_PLAYGROUND_PROG, '#bogusProfile');
  assert.equal(badProf.ok, false);

  return {
    waves: SHARED_WAVES,
    outputs: profileOutputs['#tiny'],
    profileOutputs,
    profileCutoffs,
    profileActions,
    wasmModules: wasmFiles.length, wasmBytes: bytes, wasmProfiles,
  };
}

async function verifyLandingAndControls(siteInfo) {
  const compiler = await loadPlaygroundCompiler();

  // Every landing-page showcase snippet must follow simplest-to-most-complex progression,
  // compile & run with zero warnings, carry live symbol+line inspector data, and open a real lesson.
  assert.deepEqual(
    SHOWCASE_EXAMPLES.map((ex) => ex.id),
    [
      'loops-records',
      'failure-as-data',
      'units-security',
      'collection-fusion',
      'numerics-codecs',
      'parallel-wavefronts',
      'calculus-ad',
      'partial-evaluation',
    ],
    'landing showcase must follow simplest-to-most-complex order',
  );
  const indexHtml = fs.readFileSync(path.join(siteDir, 'index.html'), 'utf8');
  const landingJs = fs.readFileSync(path.join(siteDir, 'landing.js'), 'utf8');
  assert.ok(
    indexHtml.includes('data-showcase-show-values') &&
      indexHtml.includes('data-showcase-unfolded') &&
      landingJs.includes('attachHoverInspector') &&
      landingJs.includes('renderUnfoldedLinesView'),
    'landing showcase must wire live hover tooltips and Show values toggle',
  );
  for (const ex of SHOWCASE_EXAMPLES) {
    const res = compiler.evaluate(ex.code);
    assert.equal(res.ok, true, `landing/${ex.id} failed: ${res.error}`);
    assert.equal((res.diagnostics || []).length, 0, `landing/${ex.id} emitted diagnostics`);
    assert.ok(Array.isArray(res.symbols) && res.symbols.length > 0, `landing/${ex.id} missing inspector symbols`);
    assert.ok(Array.isArray(res.lines) && res.lines.length > 0, `landing/${ex.id} missing inspector lines`);
    assert.equal(res.canonical, ex.expected, `landing/${ex.id} output mismatch`);
    assert.ok(ex.output.startsWith(res.value), `landing/${ex.id}: displayed output ${ex.output} != ${res.value}`);
    assert.ok(siteInfo.anchors.has(ex.topicAnchor), `landing/${ex.id}: dead lesson link ${ex.topicAnchor}`);
  }

  // Every interactive control must start inside its range on a valid step, offer real choices, and
  // keep the program compiling at every extreme / option it can produce. Every //@output must be filled.
  let controlsChecked = 0;
  let variantsRun = 0;
  const seen = new Set();
  for (const { id, code, origin } of siteSources()) {
    if (seen.has(code)) continue;
    seen.add(code);
    const spec = parseDirectives(code);
    const base = compiler.evaluate(spec.visibleCode);
    assert.equal(base.ok, true, `${origin}/${id}: ${base.error}`);
    for (const out of spec.outputs) {
      if (out.name === 'stdout') continue;
      assert.ok(base.fields && base.fields[out.name], `${origin}/${id}: //@output ${out.name} has no matching result field`);
    }
    for (const ctrl of spec.controls) {
      controlsChecked += 1;
      let values;
      if (ctrl.kind === 'slider' || ctrl.kind === 'number') {
        const init = Number(ctrl.initialValue);
        assert.ok(ctrl.min <= init && init <= ctrl.max, `${origin}/${id}: ${ctrl.name}=${init} outside [${ctrl.min}, ${ctrl.max}]`);
        assert.equal(snapNumericLiteral(init, ctrl), ctrl.initialValue, `${origin}/${id}: ${ctrl.name} initial value is not on a step`);
        values = [snapNumericLiteral(ctrl.min, ctrl), snapNumericLiteral(ctrl.max, ctrl)];
      } else if (ctrl.kind === 'select' || ctrl.kind === 'radio') {
        assert.ok(ctrl.options.length >= 2, `${origin}/${id}: ${ctrl.kind} ${ctrl.name} needs at least 2 options`);
        assert.ok(ctrl.options.some((o) => o.value === ctrl.initialValue), `${origin}/${id}: ${ctrl.name}=${ctrl.initialValue} is not one of its options`);
        values = ctrl.options.map((o) => o.value);
      } else if (ctrl.kind === 'checkbox') {
        assert.ok(ctrl.initialValue === 'true' || ctrl.initialValue === 'false', `${origin}/${id}: checkbox ${ctrl.name} must bind a bool`);
        values = ['true', 'false'];
      } else if (ctrl.kind === 'text') {
        assert.ok(ctrl.initialValue.startsWith('"') && ctrl.initialValue.endsWith('"'), `${origin}/${id}: text ${ctrl.name} must bind a string literal`);
        values = [ctrl.initialValue, '"Zed"'];
      } else {
        throw new Error(`${origin}/${id}: unknown control kind ${ctrl.kind}`);
      }
      for (const v of values) {
        const res = compiler.evaluate(writeBindingValue(spec.visibleCode, ctrl.name, v));
        assert.equal(res.ok, true, `${origin}/${id}: ${ctrl.name}=${v} breaks the program: ${res.error}`);
        variantsRun += 1;
      }
    }
  }
  // Both `// @control` / `// @output` (spaced) and `//@control` / `//@output` must parse identically.
  const spaced = parseDirectives('// @control n slider min=1 max=5 step=1 label="Count"\n// @output result number label="Total"\nn = 3;\nn * 2');
  assert.equal(spaced.controls.length, 1);
  assert.equal(spaced.controls[0].name, 'n');
  assert.equal(spaced.controls[0].initialValue, '3');
  assert.equal(spaced.outputs.length, 1);
  assert.equal(spaced.outputs[0].name, 'result');
  assert.ok(!spaced.visibleCode.includes('@control') && !spaced.visibleCode.includes('@output'));
  assert.equal(snapNumericLiteral(3.7, { min: 1, max: 5, step: 1 }), '4');

  return { landingExamples: SHOWCASE_EXAMPLES.length, controlsChecked, variantsRun };
}

function createMockElement(tagName, ownerDocument) {
  const listeners = new Map();
  const classSet = new Set();
  const attrs = new Map();
  const el = {
    tagName: tagName.toUpperCase(),
    ownerDocument,
    hidden: false,
    style: {},
    children: [],
    innerHTML: '',
    value: '',
    isConnected: true,
    rect: { left: 20, top: 20, right: 80, bottom: 40, width: 260, height: 120 },
    classList: {
      add(c) { classSet.add(c); },
      remove(c) { classSet.delete(c); },
      toggle(c, f) {
        const on = f === undefined ? !classSet.has(c) : Boolean(f);
        if (on) classSet.add(c); else classSet.delete(c);
        return on;
      },
      contains(c) { return classSet.has(c); },
    },
    setAttribute(k, v) { attrs.set(k, String(v)); },
    getAttribute(k) { return attrs.get(k) ?? null; },
    appendChild(child) { this.children.push(child); return child; },
    remove() { this.isConnected = false; },
    contains(other) { return other === this || this.children.includes(other); },
    getBoundingClientRect() { return this.rect; },
    querySelectorAll(sel) {
      if (sel.includes('sym-inspectable')) return this.children.filter((c) => c.classList.contains('sym-inspectable'));
      return [];
    },
    querySelector() { return null; },
    addEventListener(type, fn) {
      if (!listeners.has(type)) listeners.set(type, []);
      listeners.get(type).push(fn);
    },
    dispatch(type, eventObj = {}) {
      for (const fn of listeners.get(type) || []) fn(eventObj);
    },
  };
  return el;
}

function verifyInspectorUi() {
  // 1. highlightZedWithSymbols splits tokens (including `.speed` dotfields + non-ASCII `°C`) cleanly.
  const src = '// 20 °C\n.speed = dist / time;';
  const speedStart = src.indexOf('speed');
  const distStart = src.indexOf('dist');
  const syms = [
    {
      start: speedStart,
      end: speedStart + 5,
      line: 2,
      col: 2,
      name: 'speed',
      kind: 'binding',
      type: 'f64',
      units: 'm/s',
      taints: ['#secret'],
      traits: ['inexact'],
      effects: ['pure'],
      annotations: ['@cryptosafe'],
      value: '10.438',
    },
    {
      start: distStart,
      end: distStart + 4,
      line: 2,
      col: 11,
      name: 'dist',
      kind: 'ref',
      type: 'f64',
      units: 'm',
      taints: [],
      traits: [],
      effects: ['pure'],
      annotations: [],
      value: '100.0',
    },
  ];
  assert.ok(highlightZed(src).includes('tok-dotfield'));
  const wrappedHtml = highlightZedWithSymbols(src, syms);
  assert.ok(wrappedHtml.includes('<span class="tok-dotfield">.</span><span class="sym-inspectable" data-sym-idx="0"><span class="tok-dotfield">speed</span></span>'));
  assert.ok(wrappedHtml.includes('<span class="sym-inspectable" data-sym-idx="1">dist</span>'));

  // 2. renderInspectorCard + truncated stage table + multi-column renderLineValuesBox.
  const loopSymA = {
    name: 'i',
    kind: 'loopVar',
    type: 'int[0..=10]',
    units: null,
    taints: [],
    traits: [],
    effects: ['pure'],
    annotations: [],
    value: '10',
    stages: [{ step: 0, value: '0' }, { step: 1, value: '1' }, { step: 10, value: '10' }],
    totalStages: 11,
  };
  const loopSymB = {
    ...loopSymA,
    name: 'acc',
    value: '55',
    stages: [{ step: 0, value: '0' }, { step: 1, value: '1' }, { step: 10, value: '55' }],
  };
  const singleCard = renderInspectorCard(syms[0]);
  assert.ok(singleCard.includes('m/s') && singleCard.includes('#secret') && singleCard.includes('10.438'));
  const loopCard = renderInspectorCard(loopSymB);
  assert.ok(loopCard.includes('loop var') && loopCard.includes('Stage') && loopCard.includes('(8 more)'));
  const multiBox = renderLineValuesBox([loopSymA, loopSymB]);
  assert.ok(multiBox.includes('insp-stage-multi') && multiBox.includes('<th><code>i</code></th><th><code>acc</code></th>'));

  // 3. attachHoverInspector shows tooltip on token hover and suppresses/hides when showValues === true.
  const doc = {
    defaultView: { innerWidth: 1200, innerHeight: 800 },
    body: null,
    createElement(tag) { return createMockElement(tag, doc); },
    querySelectorAll() { return []; },
  };
  doc.body = createMockElement('body', doc);
  const container = createMockElement('div', doc);
  const preEl = createMockElement('pre', doc);
  const tokenSpan = createMockElement('span', doc);
  tokenSpan.classList.add('sym-inspectable');
  tokenSpan.setAttribute('data-sym-idx', '0');
  tokenSpan.rect = { left: 40, top: 60, right: 95, bottom: 80, width: 55, height: 20 };
  preEl.appendChild(tokenSpan);
  container.appendChild(preEl);

  let showValuesFlag = false;
  const hover = attachHoverInspector(container, {
    preEl,
    getSymbols: () => syms,
    isShowValues: () => showValuesFlag,
  });
  container.dispatch('mousemove', { clientX: 55, clientY: 70, target: container });
  assert.equal(hover.isVisible(), true, 'tooltip must open over inspectable token');
  assert.equal(tokenSpan.classList.contains('sym-hovered'), true);
  assert.ok(hover.tooltipEl.innerHTML.includes('10.438'));

  // Toggling Show values ON must immediately hide and suppress hover tooltips!
  showValuesFlag = true;
  hover.setShowValues(true);
  assert.equal(hover.isVisible(), false, 'tooltip must hide immediately when Show values is ON');
  assert.equal(tokenSpan.classList.contains('sym-hovered'), false);
  container.dispatch('mousemove', { clientX: 55, clientY: 70, target: container });
  assert.equal(hover.isVisible(), false, 'tooltip must remain suppressed while Show values is ON');
  hover.destroy();

  // 4. renderUnfoldedLinesView renders per-line unfolded `.line-values-box` drawers
  //    and clears stale drawers immediately when setSource loads a different snippet.
  const unfoldedHost = createMockElement('div', doc);
  const unfoldedView = renderUnfoldedLinesView(unfoldedHost, {
    source: src,
    symbols: syms,
    lines: [{ line: 2, entries: [syms[0]] }],
  });
  assert.ok(unfoldedHost.innerHTML.includes('data-line-num="1"'));
  assert.ok(unfoldedHost.innerHTML.includes('data-line-num="2"'));
  assert.ok(unfoldedHost.innerHTML.includes('class="line-values-box"'));
  assert.ok(unfoldedHost.innerHTML.includes('10.438'));
  unfoldedView.setSource('x = 1;\nx + 2');
  assert.ok(!unfoldedHost.innerHTML.includes('class="line-values-box"'), 'setSource must clear stale line value drawers');
}

async function main() {
  const siteInfo = verifyTocPagesAndAnchors();
  const dirInfo = verifyDocDirectives(siteInfo);
  const vizInfo = verifyAllVisualizersAndMapTables(siteInfo.pageRecords);
  verifyInspectorUi();
  const pgInfo = await verifyReactivePlaygroundAndWasm();
  const uiInfo = await verifyLandingAndControls(siteInfo);
  const summary = {
    ok: true,
    pageCount: siteInfo.pageCount,
    exampleCount: siteInfo.exampleCount,
    experimentCount: siteInfo.experimentCount,
    snippetCount: siteInfo.snippetCount,
    vizPages: siteInfo.vizPages,
    renderedVisualizers: vizInfo.renderedVisualizers,
    crossLinks: siteInfo.crossLinks,
    directivesChecked: dirInfo.directivesChecked,
    landingExamples: uiInfo.landingExamples,
    controlsChecked: uiInfo.controlsChecked,
    controlVariantsRun: uiInfo.variantsRun,
    waves: pgInfo.waves,
    outputs: pgInfo.outputs,
    profileCutoffs: pgInfo.profileCutoffs,
    profileActions: pgInfo.profileActions,
    wasmModules: pgInfo.wasmModules, wasmBytes: pgInfo.wasmBytes, wasmProfiles: pgInfo.wasmProfiles,
  };
  console.log(`ZED_DOCS_VERIFY_JSON=${JSON.stringify(summary)}`);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
