// Declarative //@control and //@output comment directive parser, stripper,
// and two-way binding helpers for live Zed documentation examples.

function parseAttrMap(rest) {
  const attrs = {};
  const re = /([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(?:"([^"]*)"|'([^']*)'|(\S+))/g;
  for (const m of rest.matchAll(re)) {
    attrs[m[1]] = m[2] ?? m[3] ?? m[4] ?? '';
  }
  return attrs;
}

function parseOptions(raw) {
  if (!raw) return [];
  return raw
    .split('|')
    .map((entry) => entry.trim())
    .filter(Boolean)
    .map((entry) => {
      const idx = entry.indexOf(':');
      if (idx === -1) return { value: entry, label: entry };
      return {
        value: entry.slice(0, idx).trim(),
        label: entry.slice(idx + 1).trim(),
      };
    });
}

function toFinite(val, fallback) {
  const n = Number(val);
  return Number.isFinite(n) ? n : fallback;
}

/**
 * Encodes plain text as a valid double-quoted Zed string literal.
 */
export function encodeZedStringLiteral(text) {
  const escaped = String(text ?? '')
    .replaceAll('\\', '\\\\')
    .replaceAll('"', '\\"')
    .replaceAll('\n', '\\n')
    .replaceAll('\r', '\\r')
    .replaceAll('\t', '\\t');
  return `"${escaped}"`;
}

/**
 * Decodes a double-quoted Zed string literal into plain text for a text input control.
 */
export function decodeZedStringLiteral(expr) {
  const trimmed = String(expr ?? '').trim();
  if (trimmed.length >= 2 && trimmed.startsWith('"') && trimmed.endsWith('"')) {
    return trimmed
      .slice(1, -1)
      .replace(/\\([\\nrt"])/g, (_, ch) => {
        if (ch === 'n') return '\n';
        if (ch === 'r') return '\r';
        if (ch === 't') return '\t';
        return ch;
      });
  }
  return trimmed;
}

/**
 * Extracts the current Zed literal expression assigned to `varName`
 * (`varName = <expr>;` or `.varName = <expr>;`).
 */
export function readBindingValue(code, varName) {
  const escaped = varName.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
  const re = new RegExp(`(^|[\\s{;])(\\.?)${escaped}\\s*=\\s*([^;\\n]+);`, 'm');
  const m = re.exec(code);
  return m ? m[3].trim() : null;
}

/**
 * Updates the first assignment to `varName` (`varName = <old>;` or `.varName = <old>;`)
 * to `newExpr`, preserving indentation and dot-exposure prefix.
 */
export function writeBindingValue(code, varName, newExpr) {
  const escaped = varName.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
  const re = new RegExp(`(^|[\\s{;])(\\.?${escaped}\\s*=\\s*)([^;\\n]+)(;)`, 'm');
  if (!re.test(code)) return code;
  return code.replace(re, (_, pre, lhs, _old, semi) => `${pre}${lhs}${newExpr}${semi}`);
}

/**
 * Parses `//@control` and `//@output` comment directives from a Zed snippet and
 * strips those directive lines from `visibleCode` before displaying to the user.
 */
export function parseDirectives(rawSource) {
  const lines = String(rawSource ?? '').split('\n');
  const controls = [];
  const outputs = [];
  const visible = [];

  for (const line of lines) {
    const trimmed = line.trim();
    const ctrlMatch = /^\/\/\s*@control\s+([A-Za-z_][A-Za-z0-9_]*)\s+([A-Za-z_][A-Za-z0-9_]*)(.*)$/.exec(trimmed);
    if (ctrlMatch) {
      const [, name, kind, rest] = ctrlMatch;
      const attrs = parseAttrMap(rest);
      const step = attrs.step !== undefined ? toFinite(attrs.step, 1) : 1;
      controls.push({
        name,
        kind: kind.toLowerCase(),
        label: attrs.label || name.replaceAll('_', ' '),
        unit: attrs.unit || '',
        min: attrs.min !== undefined ? toFinite(attrs.min, 0) : 0,
        max: attrs.max !== undefined ? toFinite(attrs.max, 100) : 100,
        step: step > 0 ? step : 1,
        options: parseOptions(attrs.options || ''),
        defaultValue: attrs.default ?? null,
      });
      continue;
    }

    const outMatch = /^\/\/\s*@output\s+([A-Za-z_][A-Za-z0-9_]*)\s+([A-Za-z_][A-Za-z0-9_]*)(.*)$/.exec(trimmed);
    if (outMatch) {
      const [, name, display, rest] = outMatch;
      const attrs = parseAttrMap(rest);
      outputs.push({
        name,
        display: display.toLowerCase(),
        label: attrs.label || name.replaceAll('_', ' '),
        unit: attrs.unit || '',
        min: attrs.min !== undefined ? toFinite(attrs.min, 0) : 0,
        max: attrs.max !== undefined ? toFinite(attrs.max, 100) : 100,
        digits: attrs.digits !== undefined ? Math.max(0, Math.min(12, Math.trunc(toFinite(attrs.digits, 6)))) : null,
      });
      continue;
    }

    visible.push(line);
  }

  // Remove leading blank lines left behind after stripping header directives.
  while (visible.length > 0 && visible[0].trim() === '') {
    visible.shift();
  }
  const visibleCode = visible.join('\n');

  for (const ctrl of controls) {
    const bound = readBindingValue(visibleCode, ctrl.name);
    if (bound !== null) {
      ctrl.initialValue = bound;
    } else if (ctrl.defaultValue !== null) {
      ctrl.initialValue = ctrl.defaultValue;
    } else if (ctrl.kind === 'checkbox') {
      ctrl.initialValue = 'false';
    } else if (ctrl.kind === 'text') {
      ctrl.initialValue = '""';
    } else if (ctrl.options.length > 0) {
      ctrl.initialValue = ctrl.options[0].value;
    } else {
      ctrl.initialValue = String(ctrl.min);
    }
  }

  return { visibleCode, controls, outputs };
}

/**
 * Formats a numeric slider/number value snapped cleanly to `step` so integer
 * controls never display spurious floating-point decimals.
 */
export function snapNumericLiteral(rawVal, ctrl) {
  const num = Number(rawVal);
  if (!Number.isFinite(num)) return String(ctrl.min);
  const clamped = Math.min(ctrl.max, Math.max(ctrl.min, num));
  const step = ctrl.step > 0 ? ctrl.step : 1;
  const snapped = Math.round((clamped - ctrl.min) / step) * step + ctrl.min;
  if (Number.isInteger(step) && Number.isInteger(ctrl.min)) {
    return String(Math.round(snapped));
  }
  const decimals = (String(step).split('.')[1] || '').length;
  return snapped.toFixed(decimals);
}
