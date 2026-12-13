// Auto-sizing syntax-highlighted Zed code editor (zero external dependencies).
// Layers a transparent-text <textarea> over a synchronized highlightZed() <pre>
// and grows vertically to fit the full code without cramped scrolling.

import { highlightZed } from '../highlight.js';

export function mountCodeEditor(host, initialCode, { ariaLabel = 'Editable Zed code example', onChange, onRun } = {}) {
  host.innerHTML = `
    <div class="zed-editor-wrap">
      <div class="zed-editor-gutter" aria-hidden="true" data-gutter></div>
      <div class="zed-editor-stack">
        <pre class="zed-editor-highlight" aria-hidden="true"><code data-hl></code></pre>
        <textarea class="zed-editor-input" spellcheck="false" autocomplete="off" autocorrect="off" autocapitalize="off" wrap="off"></textarea>
      </div>
    </div>
  `;

  const gutter = host.querySelector('[data-gutter]');
  const hlCode = host.querySelector('[data-hl]');
  const pre = host.querySelector('.zed-editor-highlight');
  const textarea = host.querySelector('.zed-editor-input');
  textarea.setAttribute('aria-label', ariaLabel);

  function syncVisuals() {
    const val = textarea.value;
    // Trailing newline keeps the final blank line's height aligned with <textarea>.
    hlCode.innerHTML = highlightZed(val) + '\n';
    const lines = val.split('\n').length;
    const rows = Math.max(4, lines);
    gutter.textContent = Array.from({ length: rows }, (_, i) => String(i + 1)).join('\n');
    textarea.rows = rows;
    textarea.style.height = 'auto';
    const targetHeight = Math.max(textarea.scrollHeight, rows * 23 + 28);
    textarea.style.height = `${targetHeight}px`;
    pre.style.minHeight = `${targetHeight}px`;
    gutter.style.minHeight = `${targetHeight}px`;
  }

  textarea.value = initialCode;
  syncVisuals();

  textarea.addEventListener('scroll', () => {
    pre.scrollLeft = textarea.scrollLeft;
    pre.scrollTop = textarea.scrollTop;
  });

  textarea.addEventListener('input', () => {
    syncVisuals();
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
      syncVisuals();
      onChange?.(textarea.value);
    }
  });

  return {
    getValue() {
      return textarea.value;
    },
    setValue(next, { silent = false } = {}) {
      textarea.value = next;
      textarea.scrollTop = 0;
      textarea.scrollLeft = 0;
      pre.scrollTop = 0;
      pre.scrollLeft = 0;
      syncVisuals();
      if (!silent) onChange?.(next);
    },
    focus() {
      textarea.focus();
    },
    refreshHeight: syncVisuals,
  };
}
