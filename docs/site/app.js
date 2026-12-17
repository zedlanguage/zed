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

/** Escapes prose and renders `inline code` spans as <code> for friendlier lesson text. */
function richText(value) {
  return escapeHtml(value).replace(/`([^`]+)`/g, '<code>$1</code>');
}

const state = {
  toc: null,
  flatTopics: [],
  activeIndex: 0,
  expandedTiers: new Set(),
  showValues: false,
  cleanupTopic: null,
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
  el.textContent = 'Live Zed Compiler';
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
    html += `<span>${isOpen ? '&#9662;' : '&#9699;'} ${escapeHtml(tier.title)}</span>`;
    html += `<span class="tier-badge">${escapeHtml(tier.badge)}</span>`;
    html += `</button>`;
    html += `<ul class="tier-list" role="group"${isOpen ? '' : ' hidden'}>`;
    for (const t of matched) {
      const cls = t.id === activeId ? 'topic-link active' : 'topic-link';
      html += `<li role="treeitem"><a class="${cls}" href="${escapeHtml(t.anchor)}" data-topic-id="${escapeHtml(t.id)}">${escapeHtml(t.title.replaceAll('`', ''))}</a></li>`;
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
        <option value="raggedTelemetry">Mixed-Depth Sensor Metrics</option>
      </select>
      <button class="mini-btn" type="button" data-mode>Switch to pivot view</button>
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
      e.target.textContent = mode === 'nested' ? 'Switch to pivot view' : 'Switch to nested headers';
      redraw();
    });
    input.addEventListener('input', redraw);
    wireMapTableHover(stage, readout);
    redraw();
    return;
  }

  if (vizSpec.kind === 'dag') {
    let parallelBool = true;
    controls.innerHTML = `<button class="mini-btn" type="button" data-toggle>Mode: parallel</button>`;
    const redraw = () => {
      stage.innerHTML = renderDdgSvg({ parallelBool });
      readout.textContent = parallelBool
        ? 'Independent expressions run side by side in parallel, and &&& cancels the other branch as soon as either side returns false.'
        : 'One at a time: each step waits for the previous one to finish.';
    };
    controls.querySelector('[data-toggle]').addEventListener('click', (e) => {
      parallelBool = !parallelBool;
      e.target.textContent = parallelBool ? 'Mode: parallel' : 'Mode: one at a time';
      redraw();
    });
    redraw();
    return;
  }

  if (vizSpec.kind === 'wavefront') {
    let step = 3;
    controls.innerHTML = `<label class="mini-btn">Step <input type="range" min="0" max="6" step="1" value="3" data-step></label>`;
    const redraw = () => {
      stage.innerHTML = renderWavefrontSvg({ rows: 4, cols: 4, activeStep: step });
      readout.textContent = `Step ${step}: every highlighted cell (row + column == ${step}) depends only on earlier steps, so they can all be computed at once.`;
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
    controls.innerHTML = `<label class="mini-btn">Step <input type="range" min="0" max="12" step="1" value="5" data-tick></label>`;
    const redraw = () => {
      stage.innerHTML = `${renderFrameRingSvg({ capacity: 4, windowDepth: 3, currentTick: tick })}<div style="height:0.8rem"></div>${renderDbspWaveSvg({ waveIndex: tick })}`;
      readout.textContent = `Step ${tick}: the newest value lives in slot ${tick % 4}; older slots are reused, so memory stays fixed. Below, only the changed rows (+1 / -1) flow through the stream.`;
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
    controls.innerHTML = `<label class="mini-btn">Update # <input type="range" min="1" max="8" step="1" value="2" data-wave></label>`;
    const redraw = () => {
      stage.innerHTML = renderDbspWaveSvg({ waveIndex: wave });
      readout.textContent = `Update #${wave}: only the rows that changed (+1 added / -1 removed) flow through the pipeline, instead of recomputing everything.`;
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
    controls.innerHTML = `<label class="mini-btn">Insert <select data-key><option value="14">14 (Right Path)</option><option value="3">3 (Left Path)</option></select></label>`;
    const redraw = () => {
      stage.innerHTML = renderPersistentTreeSvg({ insertKey: inserted });
      readout.textContent = `Inserting ${inserted} copies only the few nodes on its path; every other subtree is shared with the old version.`;
    };
    controls.querySelector('[data-key]').addEventListener('change', (e) => {
      inserted = Number(e.target.value);
      redraw();
    });
    redraw();
    return;
  }

  if (vizSpec.kind === 'type_lattice') {
    let focus = vizSpec.defaultConfig?.focus === 'domain' ? 'domain' : 'narrow';
    controls.innerHTML = `<select class="mini-btn" data-focus><option value="narrow"${focus === 'narrow' ? ' selected' : ''}>Handling a failure: int | #divByZero → int</option><option value="domain"${focus === 'domain' ? ' selected' : ''}>u8 is the range int[0..=255]</option></select>`;
    const redraw = () => {
      stage.innerHTML = renderTypeLatticeSvg({ focus });
      readout.textContent = focus === 'narrow'
        ? 'Handling the failure with else removes #divByZero, leaving a plain int.'
        : 'Machine integer types like u8 are exact ranges inside the mathematical integers.';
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
    controls.innerHTML = `<select class="mini-btn" data-layout><option value="row_major">Row-Major</option><option value="col_major">Column-Major</option><option value="xor_swizzle">Swizzled (no bank conflicts)</option></select>`;
    const redraw = () => {
      stage.innerHTML = renderTensorLayoutSvg({ rows: 4, cols: 4, mode: layoutMode });
      readout.textContent = `A 4 × 4 tensor stored ${layoutMode === 'row_major' ? 'row by row' : layoutMode === 'col_major' ? 'column by column' : 'with a swizzle that spreads each column across memory banks'}.`;
    };
    controls.querySelector('[data-layout]').addEventListener('change', (e) => {
      layoutMode = e.target.value;
      redraw();
    });
    redraw();
    return;
  }

  if (vizSpec.kind === 'units') {
    const validScenarios = new Set(['affine_ok', 'affine_err', 'velocity', 'kinetic_energy']);
    let scenario = validScenarios.has(vizSpec.defaultConfig?.scenario) ? vizSpec.defaultConfig.scenario : 'affine_ok';
    controls.innerHTML = `
      <select class="mini-btn" data-scenario>
        <option value="affine_ok"${scenario === 'affine_ok' ? ' selected' : ''}>20 °C (reading) + 5 K (change) -> Valid</option>
        <option value="affine_err"${scenario === 'affine_err' ? ' selected' : ''}>20 °C (reading) + 10 °C (reading) -> Rejected</option>
        <option value="velocity"${scenario === 'velocity' ? ' selected' : ''}>100 m / 9.58 s -> Velocity (m/s)</option>
        <option value="kinetic_energy"${scenario === 'kinetic_energy' ? ' selected' : ''}>0.5 * 2 kg * (3 m/s)^2 -> 9 J (kg*m^2/s^2)</option>
      </select>
    `;
    const redraw = () => {
      stage.innerHTML = renderUnitsSvg({ scenario });
      readout.textContent = scenario === 'affine_err'
        ? 'Adding two temperature readings has no physical meaning, so it is rejected before the program runs.'
        : 'Units are checked and cancelled while compiling, then erased: zero runtime cost.';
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
  state.cleanupTopic?.();
  state.cleanupTopic = null;
  state.activeIndex = index;
  const { tier, topic } = state.flatTopics[index];
  state.expandedTiers.add(tier.id);

  const view = document.getElementById('topic-view');
  if (!view) return;
  const highlights = (topic.highlights || [])
    .map((h) => `<li>${richText(h)}</li>`)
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
      <h1>${richText(topic.title)}</h1>
      <p class="topic-summary">${richText(topic.summary)}</p>
    </header>
    ${highlights ? `<ul class="highlight-list">${highlights}</ul>` : ''}
    <section class="card" data-example-card>
      <div class="card-head">
        <h2>Interactive Playground</h2>
        <div class="viz-toolbar">
          <button class="mini-btn" type="button" data-run title="Evaluate code (Ctrl+Enter)">Run</button>
          <button class="mini-btn show-values-btn${state.showValues ? ' is-active' : ''}" type="button" data-show-values aria-pressed="${state.showValues}" title="Unfold computed values and checker types beneath each line">Show values</button>
          <button class="mini-btn" type="button" data-format title="Format Zed code canonically">Format</button>
          <button class="mini-btn" type="button" data-reset title="Reset example to initial code">Reset</button>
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
    ${topic.sections.map((s) => `<section class="card"><h2>${richText(s.heading)}</h2><p>${richText(s.body)}</p><ul>${s.keyPoints.map((k) => `<li>${richText(k)}</li>`).join('')}</ul>${s.surfaceCode ? `<p class="surface-note">Illustration (read-only):</p><pre class="lesson-code-block"><code>${highlightZed(s.surfaceCode)}</code></pre>` : ''}</section>`).join('')}
    ${errorExps.map((e, i) => `<details class="card"><summary>${richText(e.title)} &mdash; <code>${escapeHtml(e.expectedErrorCode)}</code></summary><p>${richText(e.prompt)}</p><pre class="lesson-code-block"><code>${highlightZed(parseDirectives(e.tryCode).visibleCode)}</code></pre><p class="experiment-hint"><strong>Why Zed catches this:</strong> ${richText(e.hint)}</p><button class="mini-btn" type="button" data-load-err="${i}">Try in Playground</button></details>`).join('')}
    ${runnableExp ? `<section class="card experiment-card">
      <div class="card-head">
        <h2>Try It Yourself</h2>
        <button class="mini-btn" type="button" data-load-exp>Load Challenge into Editor</button>
      </div>
      <p>${richText(runnableExp.prompt)}</p>
      <p class="experiment-hint"><strong>Hint:</strong> ${richText(runnableExp.hint)}</p>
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
  state.cleanupTopic = () => {
    clearTimeout(debounceTimer);
    requestSeq += 1;
  };

  const editor = mountCodeEditor(editorHost, activeSpec.visibleCode, {
    ariaLabel: 'Editable Zed code example',
    showValues: state.showValues,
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
      const playground = getPlayground();
      const res = await playground.evaluate(sourceCode);
      if (ticket !== requestSeq) return;
      renderOutputPanel(outputPanel, res, activeSpec.outputs);
      if (res.ok) {
        editor.setInspection(res.symbols || [], res.lines || []);
      } else if (
        (!Array.isArray(res.diagnostics) || res.diagnostics.length === 0) &&
        typeof playground.check === 'function'
      ) {
        const chk = await playground.check(sourceCode);
        if (ticket !== requestSeq) return;
        editor.setInspection(chk.ok ? chk.symbols || [] : [], chk.ok ? chk.lines || [] : []);
      } else {
        editor.setInspection([], []);
      }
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
      editor.setInspection([], []);
      renderOutputPanel(outputPanel, { ok: false, error: String(err?.message || err) }, []);
      typesWrap.hidden = true;
    }
  }

  function loadRawSource(rawCode, descText) {
    activeSpec = parseDirectives(rawCode);
    description.innerHTML = richText(descText || '');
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
  const showValuesBtn = view.querySelector('[data-show-values]');
  showValuesBtn?.addEventListener('click', () => {
    state.showValues = !state.showValues;
    showValuesBtn.setAttribute('aria-pressed', String(state.showValues));
    showValuesBtn.classList.toggle('is-active', state.showValues);
    editor.setShowValues(state.showValues);
  });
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
  if (progress) progress.textContent = `Lesson ${index + 1} of ${state.flatTopics.length}`;

  if (window.location.hash !== topic.anchor) {
    window.history.replaceState(null, '', topic.anchor);
  }
  renderTree(document.getElementById('toc-filter')?.value ?? '');
}

function setViewMode(mode) {
  const isHome = mode === 'home';
  if (isHome) {
    state.cleanupTopic?.();
    state.cleanupTopic = null;
  }
  for (const tip of document.querySelectorAll('.zed-hover-tooltip')) tip.hidden = true;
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
  initLandingShowcase(getPlayground);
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
