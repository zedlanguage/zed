// Renders declarative //@control input widgets and //@output display cards
// for the interactive Zed documentation playground (zero external dependencies).

import { highlightZed } from '../highlight.js';
import { escapeHtml } from '../visualizers/map_table.js';
import {
  decodeZedStringLiteral,
  encodeZedStringLiteral,
  readBindingValue,
  snapNumericLiteral,
} from './directives.js';

export function renderControlsBar(container, controls, { onControlChange } = {}) {
  container.innerHTML = '';
  if (!controls || controls.length === 0) {
    container.hidden = true;
    return { syncFromCode() {} };
  }
  container.hidden = false;

  const syncers = [];

  for (const ctrl of controls) {
    const field = document.createElement('div');
    field.className = `ctrl-item ctrl-${ctrl.kind}`;
    const id = `ctrl-${ctrl.name}-${Math.random().toString(36).slice(2, 7)}`;
    const unitSuffix = ctrl.unit ? ` ${ctrl.unit}` : '';

    if (ctrl.kind === 'slider') {
      const initial = snapNumericLiteral(ctrl.initialValue, ctrl);
      field.innerHTML = `
        <label class="ctrl-label" for="${id}">
          <span>${escapeHtml(ctrl.label)}</span>
          <output class="ctrl-value" data-out>${escapeHtml(initial)}${escapeHtml(unitSuffix)}</output>
        </label>
        <input id="${id}" class="ctrl-range" type="range" min="${ctrl.min}" max="${ctrl.max}" step="${ctrl.step}" value="${escapeHtml(initial)}">
      `;
      const input = field.querySelector('input');
      const out = field.querySelector('[data-out]');
      input.addEventListener('input', () => {
        const snapped = snapNumericLiteral(input.value, ctrl);
        input.value = snapped;
        out.textContent = snapped + unitSuffix;
        onControlChange?.(ctrl.name, snapped);
      });
      syncers.push((code) => {
        const cur = readBindingValue(code, ctrl.name);
        if (cur !== null && Number.isFinite(Number(cur))) {
          const snapped = snapNumericLiteral(cur, ctrl);
          input.value = snapped;
          out.textContent = snapped + unitSuffix;
        }
      });
    } else if (ctrl.kind === 'number') {
      const initial = snapNumericLiteral(ctrl.initialValue, ctrl);
      field.innerHTML = `
        <label class="ctrl-label" for="${id}">
          <span>${escapeHtml(ctrl.label)}${ctrl.unit ? ` <small>(${escapeHtml(ctrl.unit)})</small>` : ''}</span>
        </label>
        <input id="${id}" class="ctrl-number" type="number" min="${ctrl.min}" max="${ctrl.max}" step="${ctrl.step}" value="${escapeHtml(initial)}">
      `;
      const input = field.querySelector('input');
      input.addEventListener('input', () => {
        if (input.value === '' || !Number.isFinite(Number(input.value))) return;
        const snapped = snapNumericLiteral(input.value, ctrl);
        onControlChange?.(ctrl.name, snapped);
      });
      syncers.push((code) => {
        const cur = readBindingValue(code, ctrl.name);
        if (cur !== null && Number.isFinite(Number(cur)) && document.activeElement !== input) {
          input.value = snapNumericLiteral(cur, ctrl);
        }
      });
    } else if (ctrl.kind === 'text') {
      const initial = decodeZedStringLiteral(ctrl.initialValue);
      field.innerHTML = `
        <label class="ctrl-label" for="${id}">${escapeHtml(ctrl.label)}</label>
        <input id="${id}" class="ctrl-text" type="text" value="${escapeHtml(initial)}">
      `;
      const input = field.querySelector('input');
      input.addEventListener('input', () => {
        onControlChange?.(ctrl.name, encodeZedStringLiteral(input.value));
      });
      syncers.push((code) => {
        const cur = readBindingValue(code, ctrl.name);
        if (cur !== null && document.activeElement !== input) {
          input.value = decodeZedStringLiteral(cur);
        }
      });
    } else if (ctrl.kind === 'checkbox') {
      const checked = ctrl.initialValue === 'true';
      field.innerHTML = `
        <label class="ctrl-check-wrap" for="${id}">
          <input id="${id}" class="ctrl-checkbox" type="checkbox"${checked ? ' checked' : ''}>
          <span class="ctrl-check-text">${escapeHtml(ctrl.label)}</span>
        </label>
      `;
      const input = field.querySelector('input');
      input.addEventListener('change', () => {
        onControlChange?.(ctrl.name, input.checked ? 'true' : 'false');
      });
      syncers.push((code) => {
        const cur = readBindingValue(code, ctrl.name);
        if (cur === 'true' || cur === 'false') {
          input.checked = cur === 'true';
        }
      });
    } else if (ctrl.kind === 'radio') {
      const groupName = `${id}-group`;
      field.innerHTML = `
        <fieldset class="ctrl-radio-group">
          <legend class="ctrl-label">${escapeHtml(ctrl.label)}</legend>
          <div class="ctrl-radio-pills">
            ${ctrl.options
              .map(
                (opt, i) => `
              <label class="ctrl-radio-pill">
                <input type="radio" name="${groupName}" value="${escapeHtml(opt.value)}"${opt.value === ctrl.initialValue || (i === 0 && !ctrl.options.some((o) => o.value === ctrl.initialValue)) ? ' checked' : ''}>
                <span>${escapeHtml(opt.label)}</span>
              </label>`,
              )
              .join('')}
          </div>
        </fieldset>
      `;
      for (const radio of field.querySelectorAll('input[type="radio"]')) {
        radio.addEventListener('change', () => {
          if (radio.checked) onControlChange?.(ctrl.name, radio.value);
        });
      }
      syncers.push((code) => {
        const cur = readBindingValue(code, ctrl.name);
        if (cur === null) return;
        for (const radio of field.querySelectorAll('input[type="radio"]')) {
          radio.checked = radio.value === cur;
        }
      });
    } else if (ctrl.kind === 'select' || ctrl.kind === 'combobox') {
      field.innerHTML = `
        <label class="ctrl-label" for="${id}">${escapeHtml(ctrl.label)}</label>
        <select id="${id}" class="ctrl-select">
          ${ctrl.options
            .map(
              (opt) =>
                `<option value="${escapeHtml(opt.value)}"${opt.value === ctrl.initialValue ? ' selected' : ''}>${escapeHtml(opt.label)}</option>`,
            )
            .join('')}
        </select>
      `;
      const select = field.querySelector('select');
      select.addEventListener('change', () => {
        onControlChange?.(ctrl.name, select.value);
      });
      syncers.push((code) => {
        const cur = readBindingValue(code, ctrl.name);
        if (cur !== null && [...select.options].some((o) => o.value === cur)) {
          select.value = cur;
        }
      });
    }

    container.appendChild(field);
  }

  return {
    syncFromCode(code) {
      for (const fn of syncers) fn(code);
    },
  };
}

function isFailureAtom(surface) {
  return typeof surface === 'string' && surface.startsWith('#') && surface !== '#ok';
}

function splitTopLevelItems(inner) {
  const items = [];
  let cur = '';
  let depth = 0;
  let inStr = false;
  for (let i = 0; i < inner.length; i += 1) {
    const ch = inner[i];
    if (inStr) {
      cur += ch;
      if (ch === '\\' && i + 1 < inner.length) {
        cur += inner[i + 1];
        i += 1;
      } else if (ch === '"') {
        inStr = false;
      }
      continue;
    }
    if (ch === '"') {
      inStr = true;
      cur += ch;
    } else if (ch === '{' || ch === '[' || ch === '(') {
      depth += 1;
      cur += ch;
    } else if (ch === '}' || ch === ']' || ch === ')') {
      depth = Math.max(0, depth - 1);
      cur += ch;
    } else if (ch === ',' && depth === 0) {
      if (cur.trim()) items.push(cur.trim());
      cur = '';
    } else {
      cur += ch;
    }
  }
  if (cur.trim()) items.push(cur.trim());
  return items;
}

function findTopLevelEntrySep(part) {
  let depth = 0;
  let inStr = false;
  let colonIdx = -1;
  let eqIdx = -1;
  for (let i = 0; i < part.length; i += 1) {
    const ch = part[i];
    if (inStr) {
      if (ch === '\\' && i + 1 < part.length) {
        i += 1;
      } else if (ch === '"') {
        inStr = false;
      }
      continue;
    }
    if (ch === '"') {
      inStr = true;
    } else if (ch === '{' || ch === '[' || ch === '(') {
      depth += 1;
    } else if (ch === '}' || ch === ']' || ch === ')') {
      depth = Math.max(0, depth - 1);
    } else if (depth === 0) {
      if (ch === '-' && part[i + 1] === '>') return { idx: i, len: 2 };
      if (ch === ':' && colonIdx === -1) colonIdx = i;
      if (ch === '=' && eqIdx === -1) eqIdx = i;
    }
  }
  if (colonIdx !== -1) return { idx: colonIdx, len: 1 };
  if (eqIdx !== -1) return { idx: eqIdx, len: 1 };
  return null;
}

function renderTableWidget(label, surface, unit) {
  const trimmed = surface.trim();
  let rows = [];
  if (trimmed.startsWith('{') && trimmed.endsWith('}')) {
    const inner = trimmed.slice(1, -1).trim();
    for (const part of splitTopLevelItems(inner)) {
      const sep = findTopLevelEntrySep(part);
      if (sep) {
        rows.push([part.slice(0, sep.idx).trim(), part.slice(sep.idx + sep.len).trim()]);
      } else {
        rows.push(['item', part]);
      }
    }
  } else if (
    (trimmed.startsWith('[') && trimmed.endsWith(']')) ||
    (trimmed.startsWith('(') && trimmed.endsWith(')'))
  ) {
    const inner = trimmed.slice(1, -1).trim();
    rows = splitTopLevelItems(inner).map((val, idx) => [`#${idx}`, val]);
  } else {
    rows = [['value', trimmed]];
  }
  return `
    <div class="out-card out-card-table">
      <div class="out-card-label">${label}</div>
      <table class="out-table">
        <tbody>
          ${rows
            .map(
              ([k, v]) =>
                `<tr><th>${escapeHtml(k)}</th><td>${escapeHtml(v)}${unit}</td></tr>`,
            )
            .join('')}
        </tbody>
      </table>
    </div>
  `;
}

function renderSparklineWidget(label, surface, unit) {
  const nums = (surface.match(/-?\d+(?:\.\d+)?/g) || [])
    .map(Number)
    .filter((n) => Number.isFinite(n));
  if (nums.length < 2) {
    return `
      <div class="out-card out-card-number">
        <div class="out-card-label">${label}</div>
        <div class="out-card-big">${escapeHtml(surface)}${unit}</div>
      </div>
    `;
  }
  const min = Math.min(...nums);
  const max = Math.max(...nums);
  const span = max - min || 1;
  const w = 180;
  const h = 44;
  const pad = 4;
  const pts = nums.map((n, idx) => {
    const x = pad + (idx / (nums.length - 1)) * (w - pad * 2);
    const y = h - pad - ((n - min) / span) * (h - pad * 2);
    return `${x.toFixed(1)},${y.toFixed(1)}`;
  });
  return `
    <div class="out-card out-card-sparkline">
      <div class="out-card-row">
        <span class="out-card-label">${label}</span>
        <span class="out-card-num">${escapeHtml(String(min))}..${escapeHtml(String(max))}${unit}</span>
      </div>
      <svg class="out-sparkline" viewBox="0 0 ${w} ${h}" role="img" aria-label="${label} sparkline">
        <polyline fill="none" stroke="currentColor" stroke-width="2" stroke-linejoin="round" stroke-linecap="round" points="${pts.join(' ')}" />
      </svg>
    </div>
  `;
}

/**
 * Display surface for one output entry. Floats keep their exact surface unless the
 * `//@output ... digits=N` directive asks for at most N decimal places.
 */
export function formatOutputSurface(spec, entry) {
  const surface = String(entry?.surface ?? '');
  if (spec?.digits === null || spec?.digits === undefined) return surface;
  if (entry?.kind !== 'f64' || typeof entry.number !== 'number' || !Number.isFinite(entry.number)) return surface;
  const rounded = Number(entry.number.toFixed(spec.digits));
  return Number.isInteger(rounded) ? rounded.toFixed(1) : String(rounded);
}

export function renderSingleOutputWidget(spec, entry, stdout) {
  const label = escapeHtml(spec.label);
  const unit = spec.unit ? ` <span class="out-unit">${escapeHtml(spec.unit)}</span>` : '';

  if (spec.name === 'stdout') {
    return `
      <div class="out-card out-card-text">
        <div class="out-card-label">${label}</div>
        <pre class="out-card-pre">${escapeHtml(stdout || '(no output)')}</pre>
      </div>
    `;
  }

  if (!entry) {
    return `
      <div class="out-card out-card-muted">
        <div class="out-card-label">${label}</div>
        <div class="out-card-value">&mdash;</div>
      </div>
    `;
  }

  const surface = formatOutputSurface(spec, entry);
  if (spec.display === 'meter' || spec.display === 'bar') {
    const num = typeof entry.number === 'number' ? entry.number : Number(surface);
    const span = spec.max - spec.min || 1;
    const pct = Number.isFinite(num)
      ? Math.max(0, Math.min(100, ((num - spec.min) / span) * 100))
      : 0;
    return `
      <div class="out-card out-card-meter">
        <div class="out-card-row">
          <span class="out-card-label">${label}</span>
          <span class="out-card-num">${escapeHtml(surface)}${unit}</span>
        </div>
        <div class="out-meter-track" role="meter" aria-valuemin="${spec.min}" aria-valuemax="${spec.max}" aria-valuenow="${Number.isFinite(num) ? num : 0}">
          <div class="out-meter-fill" style="width:${pct.toFixed(1)}%"></div>
        </div>
      </div>
    `;
  }

  if (spec.display === 'table') {
    return renderTableWidget(label, surface, unit);
  }

  if (spec.display === 'sparkline') {
    return renderSparklineWidget(label, surface, unit);
  }

  if (spec.display === 'badge' || spec.display === 'status') {
    const tone =
      entry.bool === false || isFailureAtom(surface)
        ? 'tone-warn'
        : entry.bool === true || surface === '#ok'
          ? 'tone-ok'
          : 'tone-info';
    return `
      <div class="out-card out-card-badge">
        <div class="out-card-label">${label}</div>
        <span class="out-pill ${tone}">${escapeHtml(surface)}${unit}</span>
      </div>
    `;
  }

  if (spec.display === 'number') {
    return `
      <div class="out-card out-card-number">
        <div class="out-card-label">${label}</div>
        <div class="out-card-big">${escapeHtml(surface)}${unit}</div>
      </div>
    `;
  }

  if (spec.display === 'text') {
    return `
      <div class="out-card out-card-text">
        <div class="out-card-label">${label}</div>
        <div class="out-card-copy">${escapeHtml(surface)}${unit}</div>
      </div>
    `;
  }

  return `
    <div class="out-card out-card-code">
      <div class="out-card-label">${label}</div>
      <pre class="out-card-pre"><code>${highlightZed(surface)}</code></pre>
    </div>
  `;
}

export function renderOutputPanel(container, result, outputSpecs) {
  if (!result) {
    container.innerHTML = '<div class="out-empty">Run the example to see live output.</div>';
    return;
  }

  if (!result.ok) {
    const diags = Array.isArray(result.diagnostics) ? result.diagnostics : [];
    if (diags.length > 0) {
      container.innerHTML = `
        <div class="diag-list">
          ${diags
            .map(
              (d) => `
            <div class="diag-card diag-${escapeHtml(d.severity || 'error')}">
              <div class="diag-head">
                <span class="diag-code">${escapeHtml(d.code || 'ERROR')}</span>
                <span class="diag-loc">Line ${Number(d.line) || 1}, Col ${Number(d.col) || 1}</span>
              </div>
              <p class="diag-msg">${escapeHtml(d.message || '')}</p>
            </div>`,
            )
            .join('')}
        </div>
      `;
    } else {
      container.innerHTML = `<div class="diag-card diag-error"><p class="diag-msg">${escapeHtml(result.error || 'Evaluation failed')}</p></div>`;
    }
    return;
  }

  const fields = result.fields || {};
  const stdout = result.stdout || '';

  let html = '';
  if (outputSpecs && outputSpecs.length > 0) {
    html += `<div class="out-grid">`;
    for (const spec of outputSpecs) {
      html += renderSingleOutputWidget(spec, fields[spec.name], stdout);
    }
    html += `</div>`;
  } else {
    html += `<div class="out-default">`;
    if (stdout) {
      html += `<div class="out-card out-card-text"><div class="out-card-label">Standard Output</div><pre class="out-card-pre">${escapeHtml(stdout)}</pre></div>`;
    }
    html += `
      <div class="out-card out-card-code">
        <div class="out-card-label">Result</div>
        <pre class="out-card-pre"><code>${highlightZed(String(result.value ?? ''))}</code></pre>
      </div>
    </div>`;
  }

  if (stdout && outputSpecs && outputSpecs.length > 0 && !outputSpecs.some((s) => s.name === 'stdout')) {
    html += `<div class="out-card out-card-text" style="margin-top:0.65rem"><div class="out-card-label">Standard Output</div><pre class="out-card-pre">${escapeHtml(stdout)}</pre></div>`;
  }

  container.innerHTML = html;
}
