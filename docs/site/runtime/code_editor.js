// Auto-sizing syntax-highlighted Zed code editor with live symbol hover tooltips
// and per-line unfolded "Show values" mode (zero external dependencies).

import { highlightZedWithSymbols } from '../highlight.js';
import { attachHoverInspector, renderUnfoldedLinesView } from './inspector_ui.js';

export function mountCodeEditor(
  host,
  initialCode,
  {
    ariaLabel = 'Editable Zed code example',
    showValues: initialShowValues = false,
    onChange,
    onRun,
  } = {},
) {
  host.innerHTML = `
    <div class="zed-editor-wrap" data-edit-wrap>
      <div class="zed-editor-gutter" aria-hidden="true" data-gutter></div>
      <div class="zed-editor-stack">
        <pre class="zed-editor-highlight" aria-hidden="true"><code data-hl></code></pre>
        <textarea class="zed-editor-input" spellcheck="false" autocomplete="off" autocorrect="off" autocapitalize="off" wrap="off"></textarea>
      </div>
    </div>
    <div class="zed-unfolded-wrap" data-unfolded-wrap hidden></div>
  `;

  const editWrap = host.querySelector('[data-edit-wrap]');
  const unfoldedWrap = host.querySelector('[data-unfolded-wrap]');
  const gutter = host.querySelector('[data-gutter]');
  const hlCode = host.querySelector('[data-hl]');
  const pre = host.querySelector('.zed-editor-highlight');
  const textarea = host.querySelector('.zed-editor-input');
  textarea.setAttribute('aria-label', ariaLabel);

  let showValues = Boolean(initialShowValues);
  let currentSymbols = [];
  let currentLines = [];

  const hover = attachHoverInspector(editWrap, {
    preEl: pre,
    getSymbols: () => currentSymbols,
    isShowValues: () => showValues,
  });

  const unfolded = renderUnfoldedLinesView(unfoldedWrap, {
    source: initialCode,
    symbols: currentSymbols,
    lines: currentLines,
    onChange(nextCode) {
      textarea.value = nextCode;
      currentSymbols = [];
      currentLines = [];
      onChange?.(nextCode);
    },
    onRun,
  });

  function syncEditVisuals() {
    const val = textarea.value;
    // Trailing newline keeps the final blank line's height aligned with <textarea>.
    hlCode.innerHTML = highlightZedWithSymbols(val, currentSymbols) + '\n';
    const lineCount = val.split('\n').length;
    const rows = Math.max(4, lineCount);
    gutter.textContent = Array.from({ length: rows }, (_, i) => String(i + 1)).join('\n');
    textarea.rows = rows;
    textarea.style.height = 'auto';
    const targetHeight = Math.max(textarea.scrollHeight, rows * 23 + 28);
    textarea.style.height = `${targetHeight}px`;
    pre.style.minHeight = `${targetHeight}px`;
    gutter.style.minHeight = `${targetHeight}px`;
  }

  function syncModeDisplay() {
    hover.setShowValues(showValues);
    editWrap.hidden = showValues;
    unfoldedWrap.hidden = !showValues;
    if (showValues) {
      unfolded.setSource(textarea.value);
      unfolded.setInspection(currentSymbols, currentLines);
    } else {
      syncEditVisuals();
    }
  }

  textarea.value = initialCode;
  syncModeDisplay();

  textarea.addEventListener('scroll', () => {
    pre.scrollLeft = textarea.scrollLeft;
    pre.scrollTop = textarea.scrollTop;
  });

  textarea.addEventListener('input', () => {
    currentSymbols = [];
    currentLines = [];
    hover.hide();
    syncEditVisuals();
    onChange?.(textarea.value);
  });

  textarea.addEventListener('keydown', (ev) => {
    if ((ev.ctrlKey || ev.metaKey) && ev.key === 'Enter') {
      ev.preventDefault();
      onRun?.();
      return;
    }
    if (ev.key === 'Tab') {
      ev.preventDefault();
      const start = textarea.selectionStart;
      const end = textarea.selectionEnd;
      textarea.value = textarea.value.slice(0, start) + '  ' + textarea.value.slice(end);
      textarea.selectionStart = textarea.selectionEnd = start + 2;
      currentSymbols = [];
      currentLines = [];
      hover.hide();
      syncEditVisuals();
      onChange?.(textarea.value);
    }
  });

  return {
    getValue() {
      return textarea.value;
    },
    setValue(next, { silent = false } = {}) {
      textarea.value = next;
      currentSymbols = [];
      currentLines = [];
      hover.hide();
      textarea.scrollTop = 0;
      textarea.scrollLeft = 0;
      pre.scrollTop = 0;
      pre.scrollLeft = 0;
      if (showValues) {
        unfolded.setSource(next);
      } else {
        syncEditVisuals();
      }
      if (!silent) onChange?.(next);
    },
    setInspection(symbols = [], lines = []) {
      currentSymbols = Array.isArray(symbols) ? symbols : [];
      currentLines = Array.isArray(lines) ? lines : [];
      if (showValues) {
        unfolded.setInspection(currentSymbols, currentLines);
      } else {
        hlCode.innerHTML = highlightZedWithSymbols(textarea.value, currentSymbols) + '\n';
      }
    },
    setShowValues(flag) {
      showValues = Boolean(flag);
      syncModeDisplay();
    },
    getShowValues() {
      return showValues;
    },
    focus() {
      if (showValues) unfolded.focus();
      else textarea.focus();
    },
    refreshHeight: syncEditVisuals,
  };
}
