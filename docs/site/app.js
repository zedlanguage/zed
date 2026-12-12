import {
  MAP_PRESETS,
  escapeHtml,
  parseKeypathInput,
  renderNestedMapTable,
  renderPivotMapTable,
} from './visualizers/map_table.js';
import {
  renderDbspWaveSvg,
  renderDdgSvg,
  renderFrameRingSvg,
  renderWavefrontSvg,
} from './visualizers/dag_viz.js';
import {
  renderPersistentTreeSvg,
  renderTensorLayoutSvg,
  renderTypeLatticeSvg,
  renderUnitsSvg,
} from './visualizers/data_viz.js';
import { highlightZed } from './highlight.js';
import { initLandingShowcase } from './landing.js';
import { mountCodeEditor } from './runtime/code_editor.js';
import { renderControlsBar, renderOutputPanel } from './runtime/controls_ui.js';
import { parseDirectives, writeBindingValue } from './runtime/directives.js';
import { createPlaygroundRunner } from './runtime/playground_wasm.js';

const state = {
  toc: null,
  flatTopics: [],
  activeIndex: 0,
  expandedTiers: new Set(),
};

function getPlayground() {
  if (typeof window !== 'undefined' && window.ZedPlayground && typeof window.ZedPlayground.evaluate === 'function') {
    return window.ZedPlayground;
  }
  const runner = createPlaygroundRunner();
  if (typeof window !== 'undefined') window.ZedPlayground = runner;
  return runner;
}

function updateRunnerBadge() {
  const el = document.getElementById('runner-badge');
  if (!el) return;
  el.textContent = 'Live Zed Compiler (Wasm)';
}

function buildFlatTopics(toc) {
  const flat = [];
  for (const tier of toc.tiers) {
    if (tier.expandedByDefault) state.expandedTiers.add(tier.id);
    for (const topic of tier.topics) {
      flat.push({ tier, topic });
    }
  }
  return flat;
}

function renderTree(filterText = '') {
  const nav = document.getElementById('toc-tree');
  if (!nav || !state.toc) return;
  const query = filterText.trim().toLowerCase();
  const activeId = state.flatTopics[state.activeIndex]?.topic.id ?? '';
  let html = '';

  for (const tier of state.toc.tiers) {
    const matched = tier.topics.filter((t) => {
      if (!query) return true;
      return (
        t.title.toLowerCase().includes(query) ||
        t.summary.toLowerCase().includes(query) ||
        tier.title.toLowerCase().includes(query)
      );
    });
    if (matched.length === 0) continue;
    const isOpen = query.length > 0 || state.expandedTiers.has(tier.id);
    html += `<section class="toc-tier" data-tier="${escapeHtml(tier.id)}">`;
    html += `<button class="tier-toggle" type="button" data-toggle-tier="${escapeHtml(tier.id)}" aria-expanded="${isOpen}">`;
    html += `<span>${isOpen ? '&#9662;' : '&#9656;'} ${escapeHtml(tier.title)}</span>`;
    html += `<span class="tier-badge">${escapeHtml(tier.badge)}</span>`;
    html += `</button>`;
    html += `<ul class="tier-list" role="group"${isOpen ? '' : ' hidden'}>`;
    for (const t of matched) {
      const cls = t.id === activeId ? 'topic-link active' : 'topic-link';
      html += `<li role="treeitem"><a class="${cls}" href="${escapeHtml(t.anchor)}" data-topic-id="${escapeHtml(t.id)}">${escapeHtml(t.title)}</a></li>`;
    }
    html += `</ul></section>`;
  }
  nav.innerHTML = html || '<p class="topic-summary">No matching topics.</p>';
}

function wireMapTableHover(stageEl, readoutEl) {
  stageEl.addEventListener('mouseover', (ev) => {
    const cell = ev.target.closest('td[data-keypath], th[data-keypath]');
    for (const el of stageEl.querySelectorAll('.is-hovered')) el.classList.remove('is-hovered');
    if (!cell) return;
    const kp = cell.getAttribute('data-keypath') || '';
    cell.classList.add('is-hovered');
    if (readoutEl) readoutEl.textContent = `Keypath: ${kp}`;
    const parts = kp.split('][').map((s) => s.replace(/^\[|\]$/g, ''));
    let prefix = '';
    for (const part of parts) {
      prefix += `[${part}]`;
      for (const anc of stageEl.querySelectorAll(`th[data-keypath="${CSS.escape(prefix)}"]`)) {
        anc.classList.add('is-hovered');
      }
    }
  });
  stageEl.addEventListener('mouseleave', () => {
    for (const el of stageEl.querySelectorAll('.is-hovered')) el.classList.remove('is-hovered');
    if (readoutEl) readoutEl.textContent = 'Hover any header or cell to inspect its hierarchical keypath.';
  });
}

function mountVisualizer(container, vizSpec) {
  if (!vizSpec) return;
  const card = document.createElement('section');
  card.className = 'card';
  card.innerHTML = `
    <div class="card-head">
      <h2>${escapeHtml(vizSpec.title)} <small>(illustration)</small></h2>
      <div class="viz-toolbar" data-viz-controls></div>
    </div>
    <div class="viz-stage" data-viz-stage></div>
    <div class="keypath-readout" data-viz-readout></div>
  `;
  container.appendChild(card);

  const controls = card.querySelector('[data-viz-controls]');
  const stage = card.querySelector('[data-viz-stage]');
  const readout = card.querySelector('[data-viz-readout]');

  if (vizSpec.kind === 'map_table') {
    let presetKey = 'regionalSales';
    let mode = 'nested';
    controls.innerHTML = `
      <select class="mini-btn" data-preset aria-label="Choose nested map dataset">
        <option value="regionalSales">3-Level Regional Sales</option>
        <option value="benchMatrix">4-Level Benchmark Matrix</option>
        <option value="raggedTelemetry">Ragged Mixed-Depth Telemetry</option>
      </select>
      <button class="mini-btn" type="button" data-mode>Switch to Pivot Row+Col</button>
    `;
    const input = document.createElement('textarea');
    input.className = 'code-editor';
    input.style.minHeight = '105px';
    input.style.marginBottom = '0.7rem';
    input.setAttribute('aria-label', 'Nested map JSON input');
    input.value = JSON.stringify(MAP_PRESETS[presetKey], null, 2);
    stage.before(input);

    const redraw = () => {
      try {
        const parsed = parseKeypathInput(input.value);
        stage.innerHTML = mode === 'nested' ? renderNestedMapTable(parsed) : renderPivotMapTable(parsed);
        readout.textContent = 'Hover any header or cell to inspect its hierarchical keypath.';
      } catch (err) {
        stage.innerHTML = `<p style="color:var(--err)">${escapeHtml(String(err.message || err))}</p>`;
      }
    };
    controls.querySelector('[data-preset]').addEventListener('change', (e) => {
      presetKey = e.target.value;
      input.value = JSON.stringify(MAP_PRESETS[presetKey], null, 2);
      redraw();
    });
    controls.querySelector('[data-mode]').addEventListener('click', (e) => {
      mode = mode === 'nested' ? 'pivot' : 'nested';
      e.target.textContent = mode === 'nested' ? 'Switch to Pivot Row+Col' : 'Switch to Column-Colspan Tree';
      redraw();
    });
    input.addEventListener('input', redraw);
    wireMapTableHover(stage, readout);
    redraw();
    return;
  }

  if (vizSpec.kind === 'dag') {
    let parallelBool = true;
    controls.innerHTML = `<button class="mini-btn" type="button" data-toggle>Mode: Parallel &&& Active</button>`;
    const redraw = () => {
      stage.innerHTML = renderDdgSvg({ parallelBool });
      readout.textContent = parallelBool
        ? 'Independent expressions run side by side in parallel, and &&& cancels the sibling branch as soon as either side returns false.'
        : 'Sequential evaluation baseline: each branch waits for the previous one to finish.';
    };
    controls.querySelector('[data-toggle]').addEventListener('click', (e) => {
      parallelBool = !parallelBool;
      e.target.textContent = parallelBool ? 'Mode: Parallel &&& Active' : 'Mode: Sequential Baseline';
      redraw();
    });
    redraw();
    return;
  }

  if (vizSpec.kind === 'wavefront') {
    let step = 3;
    controls.innerHTML = `<label class="mini-btn">Wavefront Step <input type="range" min="0" max="6" value="3" data-step></label>`;
    const redraw = () => {
      stage.innerHTML = renderWavefrontSvg({ rows: 4, cols: 4, activeStep: step });
      readout.textContent = `Anti-diagonal i + j == ${step}: all highlighted cells run concurrently.`;
    };
    controls.querySelector('[data-step]').addEventListener('input', (e) => {
      step = Number(e.target.value);
      redraw();
    });
    redraw();
    return;
  }

  if (vizSpec.kind === 'frame_ring') {
    let tick = 5;
    controls.innerHTML = `<label class="mini-btn">Frame Tick <input type="range" min="0" max="12" value="5" data-tick></label>`;
    const redraw = () => {
      stage.innerHTML = `${renderFrameRingSvg({ capacity: 4, windowDepth: 3, currentTick: tick })}<div style="height:0.8rem"></div>${renderDbspWaveSvg({ waveIndex: tick })}`;
      readout.textContent = `Tick t=${tick}: O(1) ring slot ${tick % 4} holds frames[0]; DBSP Z-set wave ${tick} propagates incremental deltas.`;
    };
    controls.querySelector('[data-tick]').addEventListener('input', (e) => {
      tick = Number(e.target.value);
      redraw();
    });
    redraw();
    return;
  }

  if (vizSpec.kind === 'dbsp') {
    let wave = 2;
    controls.innerHTML = `<label class="mini-btn">Wave # <input type="range" min="1" max="8" value="2" data-wave></label>`;
    const redraw = () => {
      stage.innerHTML = renderDbspWaveSvg({ waveIndex: wave });
      readout.textContent = `DBSP incremental wave #${wave}: only changed weighted tuples (+1 / -1) traverse the operator graph.`;
    };
    controls.querySelector('[data-wave]').addEventListener('input', (e) => {
      wave = Number(e.target.value);
      redraw();
    });
    redraw();
    return;
  }

  if (vizSpec.kind === 'persistent_tree') {
    let inserted = 14;
    controls.innerHTML = `<label class="mini-btn">Insert Key <select data-key><option value="14">14 (Right Path)</option><option value="3">3 (Left Path)</option></select></label>`;
    const redraw = () => {
      stage.innerHTML = renderPersistentTreeSvg({ insertKey: inserted });
      readout.textContent = `Inserting key ${inserted} copies only O(log n) spine nodes while sharing all unchanged subtrees in O(1).`;
    };
    controls.querySelector('[data-key]').addEventListener('change', (e) => {
      inserted = Number(e.target.value);
      redraw();
    });
    redraw();
    return;
  }

  if (vizSpec.kind === 'type_lattice') {
    let focus = 'narrow';
    controls.innerHTML = `<select class="mini-btn" data-focus><option value="narrow">Narrowing: (int | #divByZero) \\ #divByZero</option><option value="domain">Domain alias: u8 == int[0..=255]</option></select>`;
    const redraw = () => {
      stage.innerHTML = renderTypeLatticeSvg({ focus });
      readout.textContent = focus === 'narrow'
        ? 'Flow-sensitive difference removes #divByZero after an else handler.'
        : 'Machine integer widths are exact interval subsets of mathematical int.';
    };
    controls.querySelector('[data-focus]').addEventListener('change', (e) => {
      focus = e.target.value;
      redraw();
    });
    redraw();
    return;
  }

  if (vizSpec.kind === 'tensor_layout') {
    let layoutMode = 'row_major';
    controls.innerHTML = `<select class="mini-btn" data-layout><option value="row_major">Row-Major</option><option value="col_major">Column-Major</option><option value="xor_swizzle">XOR-Swizzled (Bank-Conflict-Free)</option></select>`;
    const redraw = () => {
      stage.innerHTML = renderTensorLayoutSvg({ rows: 4, cols: 4, mode: layoutMode });
      readout.textContent = `4x4 tensor mapped via ${layoutMode.replace('_', ' ')} addressing.`;
    };
    controls.querySelector('[data-layout]').addEventListener('change', (e) => {
      layoutMode = e.target.value;
      redraw();
    });
    redraw();
    return;
  }

  if (vizSpec.kind === 'units') {
    let scenario = 'affine_ok';
    controls.innerHTML = `
      <select class="mini-btn" data-scenario>
        <option value="affine_ok">Point(20 degC) + Delta(5 K) -> Valid</option>
        <option value="affine_err">Point(20 degC) + Point(10 degC) -> Rejected</option>
        <option value="velocity">100 m / 9.58 s -> Velocity (m/s)</option>
        <option value="kinetic_energy">0.5 * 2 kg * (3 m/s)^2 -> 9 J (kg*m^2/s^2)</option>
      </select>
    `;
    const redraw = () => {
      stage.innerHTML = renderUnitsSvg({ scenario });
      readout.textContent = scenario === 'affine_err'
        ? 'Static dimensional check rejects adding two absolute affine points.'
        : 'Compile-time dimension exponents verify and cancel with zero runtime bytes.';
    };
    controls.querySelector('[data-scenario]').addEventListener('change', (e) => {
      scenario = e.target.value;
      redraw();
    });
    redraw();
  }
}

function renderTopic(index) {
  if (index < 0 || index >= state.flatTopics.length) return;
  state.activeIndex = index;
  const { tier, topic } = state.flatTopics[index];
  state.expandedTiers.add(tier.id);

  const view = document.getElementById('topic-view');
  if (!view) return;
  const highlights = (topic.highlights || [])
    .map((h) => `<li>${escapeHtml(h)}</li>`)
    .join('');
  const examples = Array.isArray(topic.examples) && topic.examples.length > 0
    ? topic.examples
    : [topic.example];
  const hasMultipleExamples = examples.length > 1;
  const experiments = Array.isArray(topic.experiments) && topic.experiments.length > 0
    ? topic.experiments
    : [topic.experiment].filter(Boolean);
  const runnableExp = experiments.find((e) => e.mode === 'executable') || experiments[0];
  const errorExps = experiments.filter((e) => e.mode === 'expected_error');

  view.innerHTML = `
    <header class="topic-header">
      <span class="topic-kicker">${escapeHtml(tier.badge)} &middot; ${escapeHtml(tier.title)}</span>
      <h1>${escapeHtml(topic.title)}</h1>
      <p class="topic-summary">${escapeHtml(topic.summary)}</p>
    </header>
    ${highlights ? `<ul class="highlight-list">${highlights}</ul>` : ''}
    <section class="card" data-example-card>
      <div class="card-head">
        <h2>Interactive Playground</h2>
        <div class="viz-toolbar">
          <button class="mini-btn" type="button" data-run>Run</button>
          <button class="mini-btn" type="button" data-format>Format</button>
          <button class="mini-btn" type="button" data-reset>Reset</button>
        </div>
      </div>
      ${hasMultipleExamples ? `<div class="example-tabs" role="tablist" aria-label="Examples" data-example-tabs>${examples.map((e, i) => `<button type="button" role="tab" class="example-tab${i === 0 ? ' is-active' : ''}" aria-selected="${i === 0}" data-example-idx="${i}">${escapeHtml(e.title)}</button>`).join('')}</div>` : ''}
      <p class="lesson-desc" data-description></p>
      <div class="controls-bar" data-controls hidden></div>
      <div data-editor-host></div>
      <div class="output-pane">
        <div class="output-label">Live Output</div>
        <div data-output-panel></div>
        <details class="types-details" data-types-wrap hidden>
          <summary>Inferred types</summary>
          <div class="types-list" data-inlays></div>
        </details>
      </div>
    </section>
    ${topic.sections.map((s) => `<section class="card"><h2>${escapeHtml(s.heading)}</h2><p>${escapeHtml(s.body)}</p><ul>${s.keyPoints.map((k) => `<li>${escapeHtml(k)}</li>`).join('')}</ul>${s.surfaceCode ? `<pre class="lesson-code-block"><code>${highlightZed(s.surfaceCode)}</code></pre>` : ''}</section>`).join('')}
    ${errorExps.map((e, i) => `<details class="card"><summary>${escapeHtml(e.title)} &mdash; <code>${escapeHtml(e.expectedErrorCode)}</code></summary><p>${escapeHtml(e.prompt)}</p><pre class="lesson-code-block"><code>${highlightZed(parseDirectives(e.tryCode).visibleCode)}</code></pre><p class="experiment-hint"><strong>Why Zed catches this:</strong> ${escapeHtml(e.hint)}</p><button class="mini-btn" type="button" data-load-err="${i}">Try in Playground</button></details>`).join('')}
    ${runnableExp ? `<section class="card experiment-card">
      <div class="card-head">
        <h2>Try It Yourself</h2>
        <button class="mini-btn" type="button" data-load-exp>Load Challenge into Editor</button>
      </div>
      <p>${escapeHtml(runnableExp.prompt)}</p>
      <p class="experiment-hint"><strong>Hint:</strong> ${escapeHtml(runnableExp.hint)}</p>
    </section>` : ''}
  `;

  const controlsEl = view.querySelector('[data-controls]');
  const editorHost = view.querySelector('[data-editor-host]');
  const outputPanel = view.querySelector('[data-output-panel]');
  const typesWrap = view.querySelector('[data-types-wrap]');
  const inlaysEl = view.querySelector('[data-inlays]');
  const description = view.querySelector('[data-description]');

  let activeExampleIdx = 0;
  let activeSpec = parseDirectives(examples[0].code);
  let activeCtrlHandle = { syncFromCode() {} };
  let requestSeq = 0;
  let debounceTimer = null;

  const editor = mountCodeEditor(editorHost, activeSpec.visibleCode, {
    ariaLabel: 'Editable Zed code example',
    onChange(code) {
      activeCtrlHandle.syncFromCode(code);
      clearTimeout(debounceTimer);
      debounceTimer = setTimeout(() => runEval(code), 140);
    },
    onRun() {
      runEval(editor.getValue());
    },
  });

  async function runEval(sourceCode = editor.getValue()) {
    const ticket = ++requestSeq;
    try {
      const res = await getPlayground().evaluate(sourceCode);
      if (ticket !== requestSeq) return;
      renderOutputPanel(outputPanel, res, activeSpec.outputs);
      const inlays = Array.isArray(res.inlays) ? res.inlays : [];
      if (res.ok && inlays.length > 0) {
        typesWrap.hidden = false;
        inlaysEl.innerHTML = inlays.map((t) => `<span class="type-chip">${escapeHtml(t)}</span>`).join('');
      } else {
        typesWrap.hidden = true;
        inlaysEl.innerHTML = '';
      }
    } catch (err) {
      if (ticket !== requestSeq) return;
      renderOutputPanel(outputPanel, { ok: false, error: String(err?.message || err) }, []);
      typesWrap.hidden = true;
    }
  }

  function loadRawSource(rawCode, descText) {
    activeSpec = parseDirectives(rawCode);
    description.textContent = descText || '';
    editor.setValue(activeSpec.visibleCode, { silent: true });
    activeCtrlHandle = renderControlsBar(controlsEl, activeSpec.controls, {
      onControlChange(varName, literal) {
        const updated = writeBindingValue(editor.getValue(), varName, literal);
        editor.setValue(updated, { silent: true });
        runEval(updated);
      },
    });
    runEval(activeSpec.visibleCode);
  }

  function selectExample(idx) {
    activeExampleIdx = idx;
    for (const btn of view.querySelectorAll('[data-example-idx]')) {
      const isCur = Number(btn.getAttribute('data-example-idx')) === idx;
      btn.classList.toggle('is-active', isCur);
      btn.setAttribute('aria-selected', String(isCur));
    }
    loadRawSource(examples[idx].code, examples[idx].description);
  }

  selectExample(0);

  for (const btn of view.querySelectorAll('[data-example-idx]')) {
    btn.addEventListener('click', () => selectExample(Number(btn.getAttribute('data-example-idx'))));
  }
  view.querySelector('[data-run]')?.addEventListener('click', () => runEval(editor.getValue()));
  view.querySelector('[data-format]')?.addEventListener('click', async () => {
    try {
      const res = await getPlayground().format(editor.getValue());
      if (res.ok && typeof res.formatted === 'string') {
        editor.setValue(res.formatted, { silent: true });
        activeCtrlHandle.syncFromCode(res.formatted);
        runEval(res.formatted);
      } else {
        renderOutputPanel(outputPanel, res, []);
      }
    } catch (err) {
      renderOutputPanel(outputPanel, { ok: false, error: String(err?.message || err) }, []);
    }
  });
  view.querySelector('[data-reset]')?.addEventListener('click', () => selectExample(activeExampleIdx));
  view.querySelector('[data-load-exp]')?.addEventListener('click', () => {
    loadRawSource(runnableExp.tryCode, runnableExp.prompt);
    editor.focus();
  });
  for (const btn of view.querySelectorAll('[data-load-err]')) {
    btn.addEventListener('click', () => {
      const errExp = errorExps[Number(btn.getAttribute('data-load-err'))];
      if (!errExp) return;
      loadRawSource(errExp.tryCode, `${errExp.title}: ${errExp.prompt}`);
      editor.focus();
      view.querySelector('[data-example-card]')?.scrollIntoView({ behavior: 'smooth', block: 'start' });
    });
  }
  if (topic.visualizer) mountVisualizer(view, topic.visualizer);

  const prevBtn = document.getElementById('prev-topic');
  const nextBtn = document.getElementById('next-topic');
  const progress = document.getElementById('bfs-progress');
  if (prevBtn) prevBtn.disabled = index === 0;
  if (nextBtn) nextBtn.disabled = index === state.flatTopics.length - 1;
  if (progress) progress.textContent = `Topic ${index + 1} of ${state.flatTopics.length}`;

  if (window.location.hash !== topic.anchor) {
    window.history.replaceState(null, '', topic.anchor);
  }
  renderTree(document.getElementById('toc-filter')?.value ?? '');
}

function setViewMode(mode) {
  const isHome = mode === 'home';
  const landing = document.getElementById('landing-view');
  const layout = document.getElementById('docs-layout');
  const sidebarToggle = document.getElementById('sidebar-toggle');
  const navHome = document.getElementById('nav-home');
  const navDocs = document.getElementById('nav-docs');
  if (landing) landing.hidden = !isHome;
  if (layout) layout.hidden = isHome;
  if (sidebarToggle) sidebarToggle.hidden = isHome;
  if (navHome) navHome.classList.toggle('is-active', isHome);
  if (navDocs) navDocs.classList.toggle('is-active', !isHome);
}

function selectByHash() {
  const hash = window.location.hash || '';
  if (!hash || hash === '#home' || hash === '#intro') {
    setViewMode('home');
    return;
  }
  setViewMode('docs');
  const idx = state.flatTopics.findIndex(({ topic, tier }) => topic.anchor === hash || tier.anchor === hash);
  renderTopic(idx >= 0 ? idx : 0);
}

async function init() {
  updateRunnerBadge();
  initLandingShowcase();
  try {
    const resp = await fetch('toc.json');
    if (!resp.ok) {
      throw new Error(`HTTP ${resp.status} loading toc.json`);
    }
    state.toc = await resp.json();
    state.flatTopics = buildFlatTopics(state.toc);
    await Promise.all(state.flatTopics.map(async ({topic}) => {
      const response = await fetch('pages/' + topic.id + '.json');
      if (!response.ok) throw new Error('Cannot load ' + topic.id);
      Object.assign(topic, await response.json());
    }));
  } catch (err) {
    const view = document.getElementById('topic-view');
    if (view) {
      view.innerHTML = `<section class="card"><h2>Curriculum Unavailable</h2><p style="color:var(--err)">${escapeHtml(String(err?.message || err))}</p></section>`;
    }
    return;
  }

  document.getElementById('toc-tree')?.addEventListener('click', (ev) => {
    const toggle = ev.target.closest('[data-toggle-tier]');
    if (toggle) {
      const id = toggle.getAttribute('data-toggle-tier');
      if (state.expandedTiers.has(id)) state.expandedTiers.delete(id);
      else state.expandedTiers.add(id);
      renderTree(document.getElementById('toc-filter')?.value ?? '');
      return;
    }
    const link = ev.target.closest('[data-topic-id]');
    if (link) {
      ev.preventDefault();
      const idx = state.flatTopics.findIndex(({ topic }) => topic.id === link.getAttribute('data-topic-id'));
      if (idx >= 0) renderTopic(idx);
    }
  });

  document.getElementById('toc-filter')?.addEventListener('input', (e) => renderTree(e.target.value));
  document.getElementById('expand-all')?.addEventListener('click', () => {
    for (const tier of state.toc.tiers) state.expandedTiers.add(tier.id);
    renderTree(document.getElementById('toc-filter')?.value ?? '');
  });
  document.getElementById('collapse-all')?.addEventListener('click', () => {
    state.expandedTiers.clear();
    renderTree(document.getElementById('toc-filter')?.value ?? '');
  });
  document.getElementById('prev-topic')?.addEventListener('click', () => renderTopic(state.activeIndex - 1));
  document.getElementById('next-topic')?.addEventListener('click', () => renderTopic(state.activeIndex + 1));
  document.getElementById('sidebar-toggle')?.addEventListener('click', (e) => {
    const layout = document.querySelector('.layout');
    const hidden = layout?.classList.toggle('sidebar-hidden');
    e.currentTarget.setAttribute('aria-expanded', String(!hidden));
  });
  document.getElementById('theme-toggle')?.addEventListener('click', (e) => {
    const root = document.documentElement;
    const next = root.getAttribute('data-theme') === 'dark' ? 'light' : 'dark';
    root.setAttribute('data-theme', next);
    e.currentTarget.textContent = next === 'dark' ? 'Light Mode' : 'Dark Mode';
  });

  window.addEventListener('hashchange', selectByHash);
  window.addEventListener('zed-runner-ready', updateRunnerBadge);
  selectByHash();
}

if (typeof document !== 'undefined') {
  init();
}
