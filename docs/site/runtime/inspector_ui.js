// Rich static-checker + runtime-value symbol cards, floating hover tooltips,
// and unfolded per-line "Show values" drawers for the live Zed playground.

import { highlightZedWithSymbols } from '../highlight.js';

const KIND_LABELS = {
  binding: 'binding',
  loopVar: 'loop var',
  param: 'param',
  fn: 'fn',
  field: 'field',
  ref: 'ref',
  expr: 'result',
};

function esc(value) {
  return String(value ?? '')
    .replaceAll('&', '&amp;')
    .replaceAll('<', '&lt;')
    .replaceAll('>', '&gt;')
    .replaceAll('"', '&quot;')
    .replaceAll("'", '&#39;');
}

function renderChipGroup(items, tone) {
  if (!Array.isArray(items) || items.length === 0) return '';
  return items
    .map((item) => `<span class="insp-chip insp-chip-${tone}">${esc(item)}</span>`)
    .join('');
}

function renderSingleStageTable(stages, totalStages) {
  if (!Array.isArray(stages) || stages.length === 0) return '';
  const total = typeof totalStages === 'number' ? totalStages : stages.length;
  const hiddenCount = Math.max(0, total - stages.length);
  const gapBeforeLast =
    hiddenCount > 0 &&
    stages.length >= 2 &&
    stages[stages.length - 1].step > stages[stages.length - 2].step + 1;

  let rowsHtml = '';
  for (let i = 0; i < stages.length; i += 1) {
    if (gapBeforeLast && i === stages.length - 1) {
      rowsHtml += `<tr class="insp-stage-gap"><td colspan="2">&hellip; (${hiddenCount} more)</td></tr>`;
    }
    const row = stages[i];
    rowsHtml += `<tr><td class="insp-stage-step">${esc(row.step)}</td><td class="insp-stage-val"><code>${esc(row.value)}</code></td></tr>`;
  }
  if (hiddenCount > 0 && !gapBeforeLast) {
    rowsHtml += `<tr class="insp-stage-gap"><td colspan="2">&hellip; (${hiddenCount} more)</td></tr>`;
  }
  return `
    <div class="insp-stages-wrap">
      <table class="insp-stage-table">
        <thead><tr><th>Stage</th><th>Value</th></tr></thead>
        <tbody>${rowsHtml}</tbody>
      </table>
    </div>
  `;
}

function renderMultiVarStageTable(stageEntries) {
  const stepSet = new Set();
  let maxHidden = 0;
  for (const e of stageEntries) {
    const total = typeof e.totalStages === 'number' ? e.totalStages : e.stages.length;
    maxHidden = Math.max(maxHidden, total - e.stages.length);
    for (const r of e.stages) stepSet.add(r.step);
  }
  const steps = [...stepSet].sort((a, b) => a - b);
  if (steps.length === 0) return '';
  const maps = stageEntries.map((e) => new Map(e.stages.map((r) => [r.step, r.value])));
  const colCount = 1 + stageEntries.length;
  const headCols = stageEntries.map((e) => `<th><code>${esc(e.name)}</code></th>`).join('');

  let rowsHtml = '';
  let anyGap = false;
  for (let i = 0; i < steps.length; i += 1) {
    const step = steps[i];
    if (i > 0 && step > steps[i - 1] + 1) {
      anyGap = true;
      const gap = step - steps[i - 1] - 1;
      rowsHtml += `<tr class="insp-stage-gap"><td colspan="${colCount}">&hellip; (${gap} more)</td></tr>`;
    }
    const cells = maps
      .map((m) => `<td class="insp-stage-val"><code>${m.has(step) ? esc(m.get(step)) : '&mdash;'}</code></td>`)
      .join('');
    rowsHtml += `<tr><td class="insp-stage-step">${esc(step)}</td>${cells}</tr>`;
  }
  if (maxHidden > 0 && !anyGap) {
    rowsHtml += `<tr class="insp-stage-gap"><td colspan="${colCount}">&hellip; (${maxHidden} more)</td></tr>`;
  }
  return `
    <div class="insp-stages-wrap">
      <table class="insp-stage-table insp-stage-multi">
        <thead><tr><th>Stage</th>${headCols}</tr></thead>
        <tbody>${rowsHtml}</tbody>
      </table>
    </div>
  `;
}

export function renderInspectorCard(sym, { omitStages = false } = {}) {
  if (!sym) return '';
  const rawKind = sym.kind || 'binding';
  const kindLabel =
    rawKind === 'expr' && sym.name && sym.name !== 'result'
      ? 'port'
      : KIND_LABELS[rawKind] || rawKind;
  const chips = [
    renderChipGroup(sym.taints, 'taint'),
    renderChipGroup(sym.traits, 'trait'),
    renderChipGroup(sym.effects, 'effect'),
    renderChipGroup(sym.annotations, 'annot'),
  ]
    .filter(Boolean)
    .join('');

  const hasStages = Array.isArray(sym.stages) && sym.stages.length > 0;
  const hasValue = sym.value !== null && sym.value !== undefined && sym.value !== '';
  const valLabel = hasStages ? 'Final' : 'Value';

  return `
    <div class="insp-card" data-sym-name="${esc(sym.name)}" data-sym-kind="${esc(rawKind)}">
      <div class="insp-card-head">
        <code class="insp-sym-name">${esc(sym.name)}</code>
        <span class="insp-kind-pill insp-kind-${esc(rawKind)}">${esc(kindLabel)}</span>
      </div>
      <div class="insp-meta-grid">
        <div class="insp-row"><span class="insp-label">Type</span><code class="insp-type">${esc(sym.type || '_')}</code></div>
        ${sym.units ? `<div class="insp-row"><span class="insp-label">Units</span><code class="insp-units">${esc(sym.units)}</code></div>` : ''}
        ${chips ? `<div class="insp-chips-row">${chips}</div>` : ''}
        ${hasValue ? `<div class="insp-row insp-value-row"><span class="insp-label">${valLabel}</span><code class="insp-val">${esc(sym.value)}</code></div>` : ''}
      </div>
      ${hasStages && !omitStages ? renderSingleStageTable(sym.stages, sym.totalStages) : ''}
    </div>
  `;
}

export function renderLineValuesBox(entries) {
  if (!Array.isArray(entries) || entries.length === 0) return '';
  const stageEntries = entries.filter((e) => Array.isArray(e.stages) && e.stages.length > 0);
  const combineStages = stageEntries.length >= 2;
  const cardsHtml = entries
    .map((e) => renderInspectorCard(e, { omitStages: combineStages && stageEntries.includes(e) }))
    .join('');
  const multiHtml = combineStages ? renderMultiVarStageTable(stageEntries) : '';
  return `<div class="line-values-box"><div class="line-values-cards">${cardsHtml}</div>${multiHtml}</div>`;
}

export function attachHoverInspector(container, { preEl, getSymbols, isShowValues } = {}) {
  const doc = container.ownerDocument;
  for (const stale of doc.querySelectorAll?.('.zed-hover-tooltip') || []) {
    if (stale._ownerContainer && !stale._ownerContainer.isConnected) stale.remove();
  }
  const tooltip = doc.createElement('div');
  tooltip._ownerContainer = container;
  tooltip.className = 'zed-hover-tooltip';
  tooltip.setAttribute('role', 'tooltip');
  tooltip.hidden = true;
  (doc.body || container).appendChild(tooltip);

  let activeSpan = null;
  let overTooltip = false;
  let forcedShowValues = false;

  const showValuesActive = () => forcedShowValues || Boolean(isShowValues?.());

  function clearActiveSpan() {
    if (activeSpan) {
      activeSpan.classList.remove('sym-hovered');
      activeSpan = null;
    }
  }

  function hide() {
    clearActiveSpan();
    overTooltip = false;
    tooltip.hidden = true;
  }

  function positionTooltip(anchorRect) {
    const win = doc.defaultView || { innerWidth: 1024, innerHeight: 768 };
    const vw = win.innerWidth || 1024;
    const vh = win.innerHeight || 768;
    const tipRect = tooltip.getBoundingClientRect();
    const tipW = tipRect.width || 300;
    const tipH = tipRect.height || 140;

    let top = anchorRect.bottom + 8;
    if (top + tipH + 12 > vh && anchorRect.top - tipH - 8 >= 8) {
      top = anchorRect.top - tipH - 8;
    } else if (top + tipH + 8 > vh) {
      top = Math.max(8, vh - tipH - 8);
    }
    const left = Math.min(Math.max(10, anchorRect.left), Math.max(10, vw - tipW - 10));
    tooltip.style.top = `${Math.round(top)}px`;
    tooltip.style.left = `${Math.round(left)}px`;
  }

  function findHitSpan(ev) {
    if (ev.target?.closest?.('.zed-editor-gutter')) return null;
    const direct = ev.target?.closest?.('.sym-inspectable[data-sym-idx]');
    if (direct && (preEl || container).contains(direct)) return direct;
    const root = preEl || container;
    const spans = root.querySelectorAll('.sym-inspectable[data-sym-idx]');
    const x = ev.clientX;
    const y = ev.clientY;
    if (typeof x !== 'number' || typeof y !== 'number') return null;
    for (const sp of spans) {
      const r = sp.getBoundingClientRect();
      if (x >= r.left && x <= r.right && y >= r.top && y <= r.bottom) return sp;
    }
    return null;
  }

  function showForSpan(sp) {
    if (showValuesActive()) {
      hide();
      return;
    }
    const idx = Number(sp.getAttribute('data-sym-idx'));
    const syms = getSymbols?.() || [];
    const sym = syms[idx];
    if (!sym) {
      hide();
      return;
    }
    if (activeSpan !== sp) {
      clearActiveSpan();
      activeSpan = sp;
      activeSpan.classList.add('sym-hovered');
      tooltip.innerHTML = renderInspectorCard(sym);
    }
    tooltip.hidden = false;
    positionTooltip(sp.getBoundingClientRect());
  }

  function onMove(ev) {
    if (showValuesActive()) {
      hide();
      return;
    }
    const sp = findHitSpan(ev);
    if (sp) {
      showForSpan(sp);
    } else if (!overTooltip) {
      hide();
    }
  }

  container.addEventListener('mousemove', onMove);
  container.addEventListener('mouseleave', () => {
    if (!overTooltip) hide();
  });
  container.addEventListener('scroll', hide, true);
  container.addEventListener('keydown', (ev) => {
    if (ev.key === 'Escape') hide();
  });
  tooltip.addEventListener('mouseenter', () => {
    overTooltip = true;
  });
  tooltip.addEventListener('mouseleave', () => {
    overTooltip = false;
    hide();
  });

  return {
    tooltipEl: tooltip,
    hide,
    setShowValues(flag) {
      forcedShowValues = Boolean(flag);
      if (forcedShowValues) hide();
    },
    isVisible() {
      return !tooltip.hidden;
    },
    destroy() {
      hide();
      tooltip.remove();
    },
  };
}

function computeLineOffsets(rawLines) {
  const offsets = [];
  let acc = 0;
  for (const ln of rawLines) {
    offsets.push(acc);
    acc += ln.length + 1;
  }
  return offsets;
}

export function renderUnfoldedLinesView(
  container,
  { source = '', symbols = [], lines = [], onChange, onRun, readOnly = false } = {},
) {
  const isReadOnly = Boolean(readOnly) || typeof onChange !== 'function';
  if (isReadOnly) container.classList?.add('zed-unfolded-readonly');
  let curSource = source;
  let curSymbols = Array.isArray(symbols) ? symbols : [];
  let curLines = Array.isArray(lines) ? lines : [];
  let editingLine = null;

  function lineMap() {
    const m = new Map();
    for (const item of curLines) {
      if (item && typeof item.line === 'number' && Array.isArray(item.entries) && item.entries.length > 0) {
        m.set(item.line, item.entries);
      }
    }
    return m;
  }

  function renderCodeDisplay(lineText, offset) {
    if (lineText.length === 0) return '&nbsp;';
    return highlightZedWithSymbols(lineText, curSymbols, offset);
  }

  function rebuildAll(focusLine = null, focusCol = null) {
    const rawLines = curSource.split('\n');
    const offsets = computeLineOffsets(rawLines);
    const byLine = lineMap();
    editingLine = null;

    let html = '<div class="zed-unfolded-list">';
    for (let i = 0; i < rawLines.length; i += 1) {
      const lineNo = i + 1;
      const entries = byLine.get(lineNo);
      html += `
        <div class="unfolded-line-group" data-line-num="${lineNo}">
          <div class="unfolded-code-row" data-code-row="${lineNo}">
            <span class="unfolded-gutter" aria-hidden="true">${lineNo}</span>
            <div class="unfolded-code-cell" data-code-cell="${lineNo}">
              <code class="unfolded-code-display">${renderCodeDisplay(rawLines[i], offsets[i])}</code>
            </div>
          </div>
          <div class="unfolded-box-slot" data-box-slot="${lineNo}">${entries ? renderLineValuesBox(entries) : ''}</div>
        </div>
      `;
    }
    html += '</div>';
    container.innerHTML = html;

    if (focusLine !== null) {
      startLineEdit(Math.min(Math.max(1, focusLine), rawLines.length), focusCol);
    }
  }

  function refreshBoxesAndNonFocusedCode() {
    const rawLines = curSource.split('\n');
    const groups = container.querySelectorAll('.unfolded-line-group');
    if (groups.length !== rawLines.length) {
      rebuildAll(editingLine, null);
      return;
    }
    const offsets = computeLineOffsets(rawLines);
    const byLine = lineMap();
    for (let i = 0; i < rawLines.length; i += 1) {
      const lineNo = i + 1;
      if (editingLine !== lineNo) {
        const cell = container.querySelector(`[data-code-cell="${lineNo}"]`);
        if (cell) {
          cell.innerHTML = `<code class="unfolded-code-display">${renderCodeDisplay(rawLines[i], offsets[i])}</code>`;
        }
      }
      const slot = container.querySelector(`[data-box-slot="${lineNo}"]`);
      if (slot) {
        const entries = byLine.get(lineNo);
        slot.innerHTML = entries ? renderLineValuesBox(entries) : '';
      }
    }
  }

  function startLineEdit(lineNo, cursorCol = null) {
    const rawLines = curSource.split('\n');
    if (lineNo < 1 || lineNo > rawLines.length) return;
    if (editingLine !== null && editingLine !== lineNo) {
      editingLine = null;
      refreshBoxesAndNonFocusedCode();
    }
    const cell = container.querySelector(`[data-code-cell="${lineNo}"]`);
    if (!cell) return;
    editingLine = lineNo;

    const doc = container.ownerDocument;
    const input = doc.createElement('input');
    input.type = 'text';
    input.className = 'unfolded-line-input';
    input.spellcheck = false;
    input.autocomplete = 'off';
    input.setAttribute('aria-label', `Edit line ${lineNo}`);
    input.value = rawLines[lineNo - 1];

    input.addEventListener('input', () => {
      const nextLines = curSource.split('\n');
      nextLines[lineNo - 1] = input.value;
      curSource = nextLines.join('\n');
      curSymbols = [];
      onChange?.(curSource);
    });

    input.addEventListener('keydown', (ev) => {
      if ((ev.ctrlKey || ev.metaKey) && ev.key === 'Enter') {
        ev.preventDefault();
        onRun?.();
        return;
      }
      if (ev.key === 'Escape') {
        ev.preventDefault();
        editingLine = null;
        refreshBoxesAndNonFocusedCode();
        return;
      }
      if (ev.key === 'Enter') {
        ev.preventDefault();
        const pos = input.selectionStart ?? input.value.length;
        const before = input.value.slice(0, pos);
        const after = input.value.slice(pos);
        const indent = (before.match(/^\s*/) || [''])[0];
        const nextLines = curSource.split('\n');
        nextLines.splice(lineNo - 1, 1, before, indent + after);
        curSource = nextLines.join('\n');
        curSymbols = [];
        curLines = curLines
          .filter((item) => item.line !== lineNo)
          .map((item) => (item.line > lineNo ? { ...item, line: item.line + 1 } : item));
        rebuildAll(lineNo + 1, indent.length);
        onChange?.(curSource);
        return;
      }
      if (ev.key === 'Backspace' && input.selectionStart === 0 && input.selectionEnd === 0 && lineNo > 1) {
        ev.preventDefault();
        const nextLines = curSource.split('\n');
        const prevLen = nextLines[lineNo - 2].length;
        nextLines.splice(lineNo - 2, 2, nextLines[lineNo - 2] + input.value);
        curSource = nextLines.join('\n');
        curSymbols = [];
        curLines = curLines
          .filter((item) => item.line !== lineNo && item.line !== lineNo - 1)
          .map((item) => (item.line > lineNo ? { ...item, line: item.line - 1 } : item));
        rebuildAll(lineNo - 1, prevLen);
        onChange?.(curSource);
        return;
      }
      if (ev.key === 'ArrowUp' && lineNo > 1) {
        ev.preventDefault();
        startLineEdit(lineNo - 1, input.selectionStart ?? 0);
      } else if (ev.key === 'ArrowDown' && lineNo < curSource.split('\n').length) {
        ev.preventDefault();
        startLineEdit(lineNo + 1, input.selectionStart ?? 0);
      }
    });

    input.addEventListener('blur', () => {
      if (editingLine === lineNo) {
        editingLine = null;
        refreshBoxesAndNonFocusedCode();
      }
    });

    cell.innerHTML = '';
    cell.appendChild(input);
    input.focus();
    const col = cursorCol === null ? input.value.length : Math.min(cursorCol, input.value.length);
    input.setSelectionRange?.(col, col);
  }

  container.onclick = (ev) => {
    if (isReadOnly) return;
    const row = ev.target?.closest?.('[data-code-row]');
    if (!row || ev.target?.classList?.contains('unfolded-line-input')) return;
    startLineEdit(Number(row.getAttribute('data-code-row')));
  };

  rebuildAll();

  return {
    getSource() {
      return curSource;
    },
    setSource(nextSource) {
      if (nextSource === curSource) return;
      curSource = nextSource;
      curSymbols = [];
      curLines = [];
      rebuildAll();
    },
    setInspection(nextSymbols = [], nextLines = []) {
      curSymbols = Array.isArray(nextSymbols) ? nextSymbols : [];
      curLines = Array.isArray(nextLines) ? nextLines : [];
      refreshBoxesAndNonFocusedCode();
    },
    focus() {
      if (!isReadOnly) startLineEdit(1);
    },
  };
}
