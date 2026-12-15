// Zero-dependency tokenizer, HTML syntax highlighter, and exact symbol-span
// wrapper for DotAssign Zed.

const KEYWORDS = new Set([
  'if', 'then', 'else', 'loop', 'initial', 'while', 'until', 'for', 'in', 'where',
  'match', 'type', 'struct', 'pub', 'import', 'as', 'into', 'is', 'with', 'without',
  'break', 'test', 'units', 'assumedUnits', 'taint', 'local', 'return', 'div', 'mod', 'true', 'false',
]);

const TYPES = new Set([
  'int', 'f64', 'f32', 'f16', 'bf16', 'tf32', 'f128', 'rat', 'bool', 'Utf8String', 'Bytes',
  'f4e2m1', 'f6e2m3', 'f6e3m2', 'f8e4m3', 'f8e4m3fn', 'f8e4m3fnuz', 'f8e5m2', 'bf8', 'f8e5m2fnuz', 'e8m0',
  'u1', 'i1', 't1_58', 'i4', 'u4', 'i7', 'u7', 'i8', 'u8', 'i12', 'u12', 'i16', 'u16',
  'u24', 'i32', 'u32', 'i64', 'u64', 'i128', 'u128',
  'Vec', 'Set', 'Map', 'Range', 'Facet', 'IntervalSet', 'MainArgs', 'TargetSpec', 'never',
]);

const BUILTINS = new Set([
  'derivative', 'diff', 'integral', 'gradient', 'grad', 'jvp', 'vjp', 'hvp',
  'simplify', 'expand', 'collect', 'nnf', 'anf', 'dnf', 'cnf', 'from_codepoint',
]);

function esc(s) {
  return s
    .replaceAll('&', '&amp;')
    .replaceAll('<', '&lt;')
    .replaceAll('>', '&gt;')
    .replaceAll('"', '&quot;');
}

function span(cls, text) {
  return `<span class="tok-${cls}">${esc(text)}</span>`;
}

const TOKEN_RE = new RegExp(
  [
    '(?<watch>//>[^\\n]*)',
    '(?<comment>//[^\\n]*|/\\*[\\s\\S]*?\\*/)',
    '(?<str>"(?:\\\\.|[^"\\\\])*")',
    '(?<ann>@[A-Za-z_][A-Za-z0-9_]*)',
    '(?<atom>#[A-Za-z_][A-Za-z0-9_]*)',
    '(?<dotfield>(?<![A-Za-z0-9_])\\.[A-Za-z_][A-Za-z0-9_]*\'?)',
    '(?<num>\\b0x[0-9A-Fa-f_]+|\\b\\d[\\d_]*(?:\\.\\d[\\d_]*)?(?:[eE][+-]?\\d+|r)?\\b)',
    '(?<ident>[A-Za-z_][A-Za-z0-9_]*\'?)',
    '(?<op><->\\?|<->|->\\?|->|<-|><|\\.\\.=|\\.\\.<|\\.\\.|==|!=|<=|>=|&&&|\\|\\|\\||&&|\\|\\||::|[|+\\-*/=<>!&])',
  ].join('|'),
  'g',
);

function classifyToken(source, idx, raw, g) {
  if (g.watch) return 'watch';
  if (g.comment) return 'comment';
  if (g.str) return 'string';
  if (g.ann) return 'ann';
  if (g.atom) return 'atom';
  if (g.dotfield) return raw.endsWith("'") ? 'primed' : 'dotfield';
  if (g.num) return 'num';
  if (g.ident) {
    if (raw.endsWith("'")) return 'primed';
    if (KEYWORDS.has(raw)) return 'kw';
    if (TYPES.has(raw)) return 'type';
    if (BUILTINS.has(raw)) return 'builtin';
    return source[idx + raw.length] === '(' ? 'fn' : null;
  }
  if (g.op) return 'op';
  return null;
}

function tokenizeSegments(source) {
  const segs = [];
  let last = 0;
  TOKEN_RE.lastIndex = 0;
  for (const m of source.matchAll(TOKEN_RE)) {
    const idx = m.index ?? 0;
    if (idx > last) {
      segs.push({ start: last, end: idx, cls: null });
    }
    const raw = m[0];
    segs.push({
      start: idx,
      end: idx + raw.length,
      cls: classifyToken(source, idx, raw, m.groups),
    });
    last = idx + raw.length;
  }
  if (last < source.length) {
    segs.push({ start: last, end: source.length, cls: null });
  }
  return segs;
}

export function highlightZed(source) {
  let out = '';
  for (const seg of tokenizeSegments(source)) {
    const slice = source.slice(seg.start, seg.end);
    out += seg.cls ? span(seg.cls, slice) : esc(slice);
  }
  return out;
}

function normalizeSymbolSpans(symbols, len, baseOffset) {
  if (!Array.isArray(symbols) || symbols.length === 0 || len === 0) return [];
  const candidates = [];
  for (let i = 0; i < symbols.length; i += 1) {
    const s = symbols[i];
    if (!s || typeof s.start !== 'number' || typeof s.end !== 'number') continue;
    const relStart = s.start - baseOffset;
    const relEnd = s.end - baseOffset;
    if (relStart >= 0 && relEnd <= len && relStart < relEnd) {
      candidates.push({ idx: i, start: relStart, end: relEnd });
    }
  }
  candidates.sort((a, b) => a.start - b.start || a.end - b.end || a.idx - b.idx);
  const valid = [];
  let lastEnd = 0;
  for (const c of candidates) {
    if (c.start >= lastEnd) {
      valid.push(c);
      lastEnd = c.end;
    }
  }
  return valid;
}

/**
 * Syntax-highlights `source` while splitting tokens at exact `[start, end)` UTF-16
 * offsets of `symbols` and wrapping each inspectable symbol occurrence in
 * `<span class="sym-inspectable" data-sym-idx="N">...</span>`.
 */
export function highlightZedWithSymbols(source, symbols, baseOffset = 0) {
  const valid = normalizeSymbolSpans(symbols, source.length, baseOffset);
  if (valid.length === 0) return highlightZed(source);

  const segs = tokenizeSegments(source);
  let out = '';
  let symPtr = 0;
  let insideSym = false;

  for (const seg of segs) {
    let pos = seg.start;
    while (pos < seg.end) {
      const curSym = symPtr < valid.length ? valid[symPtr] : null;
      if (!insideSym && curSym && pos === curSym.start) {
        out += `<span class="sym-inspectable" data-sym-idx="${curSym.idx}">`;
        insideSym = true;
      }
      let nextCut = seg.end;
      if (curSym) {
        const boundary = insideSym ? curSym.end : curSym.start;
        if (boundary > pos && boundary < nextCut) nextCut = boundary;
      }
      const slice = source.slice(pos, nextCut);
      out += seg.cls ? span(seg.cls, slice) : esc(slice);
      pos = nextCut;
      if (insideSym && curSym && pos === curSym.end) {
        out += '</span>';
        insideSym = false;
        symPtr += 1;
      }
    }
  }
  if (insideSym) out += '</span>';
  return out;
}
