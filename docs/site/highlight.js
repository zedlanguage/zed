// Zero-dependency tokenizer and HTML syntax highlighter for DotAssign Zed.

const KEYWORDS = new Set([
  'if', 'then', 'else', 'loop', 'initial', 'while', 'until', 'for', 'in', 'where',
  'match', 'type', 'struct', 'pub', 'import', 'as', 'into', 'is', 'with', 'without',
  'break', 'test', 'units', 'assumedUnits', 'taint', 'local', 'return', 'div', 'mod', 'true', 'false',
]);

const TYPES = new Set([
  'int', 'f64', 'f32', 'f16', 'bf16', 'rat', 'bool', 'Utf8String', 'Bytes',
  'i8', 'i16', 'i32', 'i64', 'u8', 'u16', 'u32', 'u64',
  'Set', 'Map', 'Range', 'Facet', 'IntervalSet', 'MainArgs', 'TargetSpec', 'never',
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

export function highlightZed(source) {
  let out = '';
  let last = 0;
  TOKEN_RE.lastIndex = 0;
  for (const m of source.matchAll(TOKEN_RE)) {
    const idx = m.index ?? 0;
    if (idx > last) {
      out += esc(source.slice(last, idx));
    }
    const raw = m[0];
    const g = m.groups;
    if (g.watch) {
      out += span('watch', raw);
    } else if (g.comment) {
      out += span('comment', raw);
    } else if (g.str) {
      out += span('string', raw);
    } else if (g.ann) {
      out += span('ann', raw);
    } else if (g.atom) {
      out += span('atom', raw);
    } else if (g.dotfield) {
      out += span(raw.endsWith("'") ? 'primed' : 'dotfield', raw);
    } else if (g.num) {
      out += span('num', raw);
    } else if (g.ident) {
      if (raw.endsWith("'")) {
        out += span('primed', raw);
      } else if (KEYWORDS.has(raw)) {
        out += span('kw', raw);
      } else if (TYPES.has(raw)) {
        out += span('type', raw);
      } else if (BUILTINS.has(raw)) {
        out += span('builtin', raw);
      } else {
        const nextCh = source[idx + raw.length];
        out += nextCh === '(' ? span('fn', raw) : esc(raw);
      }
    } else if (g.op) {
      out += span('op', raw);
    } else {
      out += esc(raw);
    }
    last = idx + raw.length;
  }
  if (last < source.length) {
    out += esc(source.slice(last));
  }
  return out;
}
