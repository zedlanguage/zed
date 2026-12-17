// Zero-dependency tokenizer, HTML syntax highlighter, and exact symbol-span
// wrapper for DotAssign Zed. Synced with `crates/zed-syntax/src/token.rs` and
// `editors/textmate/zed.tmLanguage.json`.

const KEYWORDS = new Set([
  // All 36 reserved keywords from `crates/zed-syntax/src/token.rs`.
  'as', 'asc', 'break', 'desc', 'div', 'else', 'emit', 'false', 'for', 'grammar',
  'if', 'import', 'in', 'initial', 'interface', 'into', 'is', 'law', 'local',
  'loop', 'match', 'matching', 'mod', 'not', 'proof', 'return', 'struct', 'test',
  'this', 'true', 'type', 'unordered', 'until', 'while', 'with', 'without',
  // Contextual clause/surface keywords synced with `zed.tmLanguage.json`.
  'then', 'where', 'units', 'assumedUnits', 'taint', 'traits', 'tree',
  'compensated', 'carryForward', 'sep', 'bits', 'from', 'by', 'select', 'order',
  'group', 'window', 'step', 'on', 'onError', 'close',
]);

const TYPES = new Set([
  // Primitive & low-precision numeric types.
  'int', 'rat', 'bool', 'char32', 't1_58',
  'f8e4m3fnuz', 'f8e5m2fnuz', 'f8e4m3fn', 'f8e4m3', 'f8e5m2', 'f8e8m0', 'e8m0',
  'f6e2m3', 'f6e3m2', 'f4e2m1', 'f128', 'tf32', 'bf16', 'f16', 'f32', 'f64', 'bf8',
  // Built-in standard library & carrier types.
  'Never', 'never', 'Utf8String', 'Bytes', 'Vec', 'Set', 'Seq', 'Stream', 'Map', 'BiMap',
  'Range', 'Facet', 'IntervalSet', 'Fixed', 'Quant', 'Ptr', 'Proof', 'MainArgs',
  'TargetSpec', 'Instant', 'Duration', 'Process', 'Signal', 'IoReason', 'Codec',
  'CanonicalCodec', 'UnitDef', 'Edit', 'Json', 'Csv', 'Picture', 'Semigroup',
  'Monoid', 'Ring', 'CommRing', 'BoolRing',
]);

const INT_WIDTH_TYPE_RE = /^[iu](?:12[0-8]|1[01][0-9]|[1-9][0-9]?)$/;

const BUILTINS = new Set([
  'derivative', 'diff', 'integral', 'gradient', 'grad', 'jvp', 'vjp', 'hvp',
  'simplify', 'expand', 'collect', 'nnf', 'anf', 'dnf', 'cnf', 'from_codepoint',
]);

const FLOAT_SUFFIX = '(?:f8e4m3fnuz|f8e5m2fnuz|f8e4m3fn|f8e4m3|f8e5m2|f8e8m0|e8m0|f6e2m3|f6e3m2|f4e2m1|f128|tf32|bf16|f16|f32|f64|bf8)';
const INT_SUFFIX = '(?:[iu](?:12[0-8]|1[01][0-9]|[1-9][0-9]?))';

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
    '(?<comment>//[^\\n]*)',
    '(?<bcomment>/\\*)',
    '(?<str>"""[\\s\\S]*?"""|"(?:\\\\.|[^"\\\\])*")',
    '(?<ann>@[A-Za-z_][A-Za-z0-9_]*)',
    '(?<atom>#[A-Za-z_][A-Za-z0-9_]*)',
    '(?<dotfield>(?<![A-Za-z0-9_)])\\.[A-Za-z_][A-Za-z0-9_]*\'?(?!\\())',
    `(?<num>\\b0[xX][0-9A-Fa-f](?:_?[0-9A-Fa-f])*${INT_SUFFIX}?\\b|\\b0[oO][0-7](?:_?[0-7])*${INT_SUFFIX}?\\b|\\b0[bB][01](?:_?[01])*${INT_SUFFIX}?\\b|\\b\\d(?:_?\\d)*(?:\\.\\d(?:_?\\d)*)?(?:[eE][+-]?\\d(?:_?\\d)*)?r\\b|\\b\\d(?:_?\\d)*(?:\\.\\d(?:_?\\d)*(?:[eE][+-]?\\d(?:_?\\d)*)?|[eE][+-]?\\d(?:_?\\d)*)${FLOAT_SUFFIX}?\\b|\\b\\d(?:_?\\d)*(?:${FLOAT_SUFFIX}|${INT_SUFFIX})?\\b)`,
    '(?<infix>~[A-Za-z_][A-Za-z0-9_]*~)',
    '(?<ident>[A-Za-z_][A-Za-z0-9_]*\'?)',
    '(?<op><->\\?|<->|->\\?|->|<-|><|\\.\\.\\.|\\.\\.=|\\.\\.<|\\.\\.|\\*\\.|\\?\\.|==|!=|<=|>=|&&&|\\|\\|\\||&&|\\|\\||::|\\+\\+|[|+\\-*/^=<>!&\\\\])',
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
  if (g.infix) return 'op';
  if (g.ident) {
    if (raw.endsWith("'")) return 'primed';
    if (idx > 0 && source[idx - 1] === '.' && source[idx - 2] !== '.') {
      return source[idx + raw.length] === '(' ? 'fn' : null;
    }
    if (idx >= 2 && source[idx - 1] === ':' && source[idx - 2] === ':') {
      return 'builtin';
    }
    if (KEYWORDS.has(raw)) return 'kw';
    if (TYPES.has(raw) || INT_WIDTH_TYPE_RE.test(raw)) return 'type';
    if (BUILTINS.has(raw)) return 'builtin';
    return source[idx + raw.length] === '(' ? 'fn' : null;
  }
  if (g.op) return 'op';
  return null;
}

function scanNestedBlockComment(source, startIdx) {
  let depth = 1;
  let pos = startIdx + 2;
  while (pos < source.length && depth > 0) {
    if (source[pos] === '/' && source[pos + 1] === '*') {
      depth += 1;
      pos += 2;
    } else if (source[pos] === '*' && source[pos + 1] === '/') {
      depth -= 1;
      pos += 2;
    } else {
      pos += 1;
    }
  }
  return pos;
}

function tokenizeSegments(source) {
  const segs = [];
  let last = 0;
  TOKEN_RE.lastIndex = 0;
  while (true) {
    const m = TOKEN_RE.exec(source);
    if (!m) break;
    const idx = m.index;
    if (idx > last) {
      segs.push({ start: last, end: idx, cls: null });
    }
    if (m.groups.bcomment) {
      const end = scanNestedBlockComment(source, idx);
      segs.push({ start: idx, end, cls: 'comment' });
      last = end;
      TOKEN_RE.lastIndex = end;
      continue;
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
