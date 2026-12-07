// Pure-JS Zed Playground Parser, Unit Checker, Evaluator, Topological Scheduler & Formatter
// (`R9-01c/docs-live-runner`, zero external dependencies, 100% Map/Object.hasOwn prototype-safe).

import { MinHeap } from './min_heap.js';
import { combineUnits } from './unit_algebra.js';

export function ediv(a, b) {
  if (b === 0n) return 0n;
  const q = a / b;
  const r = a - q * b;
  return r < 0n ? (b > 0n ? q - 1n : q + 1n) : q;
}

export function emod(a, b) {
  if (b === 0n) return 0n;
  const r = a % b;
  return r < 0n ? r + (b < 0n ? -b : b) : r;
}

const INT_BOUNDS = new Map([
  ['u8', [0n, 255n]],
  ['u16', [0n, 65535n]],
  ['u32', [0n, 4294967295n]],
  ['u64', [0n, 18446744073709551615n]],
  ['i8', [-128n, 127n]],
  ['i16', [-32768n, 32767n]],
  ['i32', [-2147483648n, 2147483647n]],
  ['i64', [-9223372036854775808n, 9223372036854775807n]],
]);

export function checkAnnotation(annot, val) {
  if (!annot) return { ok: true };
  const t = String(annot).trim();
  if (t === 'int') {
    return typeof val === 'bigint'
      ? { ok: true }
      : { ok: false, error: 'Annotation `int` requires an int value', repairs: [] };
  }
  if (t === 'f64') {
    return typeof val === 'number'
      ? { ok: true }
      : { ok: false, error: 'Annotation `f64` requires an f64 value', repairs: [] };
  }
  if (INT_BOUNDS.has(t)) {
    const [lo, hi] = INT_BOUNDS.get(t);
    if (typeof val !== 'bigint' || val < lo || val > hi) {
      return { ok: false, error: `Value ${val} out of range for \`${t}\` ([${lo}..=${hi}])`, repairs: [] };
    }
    return { ok: true };
  }
  return { ok: false, error: `Unsupported annotation in browser subset: \`${t}\``, repairs: [] };
}

export function formatValue(val, unit) {
  if (val && typeof val === 'object' && typeof val.atom === 'string') return val.atom;
  if (unit) return `${val} ${unit}`;
  if (typeof val === 'bigint') return `int:${val.toString()}`;
  if (typeof val === 'number') {
    if (Object.is(val, -0)) return 'f64:-0.0';
    return `f64:${Number.isInteger(val) ? `${val}.0` : String(val)}`;
  }
  return String(val);
}

function kindOf(v) {
  if (typeof v === 'bigint') return 'int';
  if (typeof v === 'number') return 'f64';
  if (v && typeof v === 'object' && typeof v.atom === 'string') return 'atom';
  return 'unknown';
}

export function stripComments(src) {
  let out = '';
  let i = 0;
  let inStr = false;
  let blockDepth = 0;
  while (i < src.length) {
    const ch = src[i];
    const nxt = src[i + 1] ?? '';
    if (blockDepth > 0) {
      if (ch === '/' && nxt === '*') { blockDepth += 1; i += 2; continue; }
      if (ch === '*' && nxt === '/') { blockDepth -= 1; i += 2; continue; }
      if (ch === '\n') out += '\n';
      i += 1;
      continue;
    }
    if (inStr) {
      out += ch;
      if (ch === '\\' && i + 1 < src.length) { out += src[i + 1]; i += 2; continue; }
      if (ch === '"') inStr = false;
      i += 1;
      continue;
    }
    if (ch === '"') { inStr = true; out += ch; i += 1; continue; }
    if (ch === '/' && nxt === '/') {
      while (i < src.length && src[i] !== '\n') i += 1;
      continue;
    }
    if (ch === '/' && nxt === '*') { blockDepth = 1; i += 2; continue; }
    out += ch;
    i += 1;
  }
  return out;
}

function tokenizeExpr(expr) {
  const toks = [];
  let i = 0;
  while (i < expr.length) {
    const ch = expr[i];
    if (/\s/.test(ch)) { i += 1; continue; }
    const two = expr.slice(i, i + 2);
    if (two === '==' || two === '!=' || two === '<=' || two === '>=') {
      toks.push({ kind: 'op', text: two }); i += 2; continue;
    }
    if ('+-*/(),'.includes(ch) || ch === '<' || ch === '>') {
      toks.push({ kind: 'op', text: ch }); i += 1; continue;
    }
    if (ch === '#' && /[A-Za-z_]/.test(expr[i + 1] ?? '')) {
      let j = i + 1;
      while (j < expr.length && /[A-Za-z0-9_]/.test(expr[j])) j += 1;
      toks.push({ kind: 'atom', text: expr.slice(i, j) }); i = j; continue;
    }
    if (/[0-9]/.test(ch)) {
      let j = i;
      while (j < expr.length && /[0-9._]/.test(expr[j])) j += 1;
      const raw = expr.slice(i, j);
      let unit = null;
      let k = j;
      while (k < expr.length && expr[k] === ' ') k += 1;
      const um = /^(degC|m\/s|kg|m|s|K)\b/.exec(expr.slice(k));
      if (um) { unit = um[1]; j = k + um[1].length; }
      const cleaned = raw.replaceAll('_', '');
      let val;
      if (/^\d[\d_]*\.\d[\d_]*$/.test(raw)) {
        val = Number(cleaned);
        if (!Number.isFinite(val)) return { ok: false, error: `Invalid numeric literal "${raw}"` };
      } else if (/^\d[\d_]*$/.test(raw)) {
        if (unit !== null) {
          val = Number(cleaned);
          if (!Number.isFinite(val)) return { ok: false, error: `Invalid numeric literal "${raw}"` };
        } else {
          val = BigInt(cleaned);
        }
      } else {
        return { ok: false, error: `Invalid numeric literal "${raw}"` };
      }
      toks.push({ kind: 'num', val, unit }); i = j; continue;
    }
    if (/[A-Za-z_]/.test(ch)) {
      let j = i;
      while (j < expr.length && /[A-Za-z0-9_]/.test(expr[j])) j += 1;
      const word = expr.slice(i, j);
      if (word === 'div' || word === 'mod') toks.push({ kind: 'op', text: word });
      else toks.push({ kind: 'ident', text: word });
      i = j; continue;
    }
    return { ok: false, error: `Unexpected character "${ch}" in expression` };
  }
  return { ok: true, toks };
}

function parseExpressionAst(expr) {
  const lexed = tokenizeExpr(expr);
  if (!lexed.ok) return lexed;
  const toks = lexed.toks;
  let pos = 0;
  const peek = () => toks[pos] ?? null;
  const take = () => toks[pos++] ?? null;

  function parseCmp() {
    let left = parseAdd();
    if (!left.ok) return left;
    while (peek()?.kind === 'op' && ['==', '!=', '<', '>', '<=', '>='].includes(peek().text)) {
      const op = take().text;
      const right = parseAdd();
      if (!right.ok) return right;
      left = { ok: true, node: { kind: 'bin', op, left: left.node, right: right.node } };
    }
    return left;
  }
  function parseAdd() {
    let left = parseMul();
    if (!left.ok) return left;
    while (peek()?.kind === 'op' && (peek().text === '+' || peek().text === '-')) {
      const op = take().text;
      const right = parseMul();
      if (!right.ok) return right;
      left = { ok: true, node: { kind: 'bin', op, left: left.node, right: right.node } };
    }
    return left;
  }
  function parseMul() {
    let left = parseUnary();
    if (!left.ok) return left;
    while (peek()?.kind === 'op' && ['*', '/', 'div', 'mod'].includes(peek().text)) {
      const op = take().text;
      const right = parseUnary();
      if (!right.ok) return right;
      left = { ok: true, node: { kind: 'bin', op, left: left.node, right: right.node } };
    }
    return left;
  }
  function parseUnary() {
    if (peek()?.kind === 'op' && peek().text === '-') {
      take();
      const inner = parseUnary();
      return inner.ok ? { ok: true, node: { kind: 'neg', inner: inner.node } } : inner;
    }
    return parsePrimary();
  }
  function parsePrimary() {
    const t = peek();
    if (!t) return { ok: false, error: 'Unexpected end of expression' };
    if (t.kind === 'num') { take(); return { ok: true, node: { kind: 'num', val: t.val, unit: t.unit } }; }
    if (t.kind === 'atom') { take(); return { ok: true, node: { kind: 'atom', text: t.text } }; }
    if (t.kind === 'op' && t.text === '(') {
      take();
      const inner = parseCmp();
      if (!inner.ok) return inner;
      if (peek()?.kind !== 'op' || peek().text !== ')') return { ok: false, error: 'Missing closing parenthesis `)`' };
      take();
      return inner;
    }
    if (t.kind === 'ident') {
      take();
      if (peek()?.kind === 'op' && peek().text === '(') {
        take();
        const args = [];
        if (!(peek()?.kind === 'op' && peek().text === ')')) {
          while (true) {
            const a = parseCmp();
            if (!a.ok) return a;
            args.push(a.node);
            if (peek()?.kind === 'op' && peek().text === ',') { take(); continue; }
            break;
          }
        }
        if (peek()?.kind !== 'op' || peek().text !== ')') return { ok: false, error: `Missing ')' after call to ${t.text}` };
        take();
        return { ok: true, node: { kind: 'call', fn: t.text, args } };
      }
      return { ok: true, node: { kind: 'var', name: t.text } };
    }
    return { ok: false, error: `Unexpected token "${t.text}"` };
  }

  const res = parseCmp();
  if (!res.ok) return res;
  if (pos !== toks.length) return { ok: false, error: `Unexpected trailing token "${toks[pos].text}"` };
  return res;
}

function collectDeps(ast, out) {
  const stack = ast ? [ast] : [];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (cur.kind === 'var') out.add(cur.name);
    else if (cur.kind === 'neg') stack.push(cur.inner);
    else if (cur.kind === 'bin') { stack.push(cur.left); stack.push(cur.right); }
    else if (cur.kind === 'call') { for (const a of cur.args) stack.push(a); }
  }
}

export function evalAst(ast, env, unitEnv) {
  if (ast.kind === 'num') return { ok: true, val: ast.val, unit: ast.unit };
  if (ast.kind === 'atom') return { ok: true, val: { atom: ast.text }, unit: null };
  if (ast.kind === 'var') {
    if (!env.has(ast.name)) {
      const repairs = [...env.keys()].slice(0, 3).map((k) => ({
        label: `Use \`${k}\``, kind: 'rename', replacement: k, hint: `Replace unknown identifier \`${ast.name}\` with \`${k}\`.`,
      }));
      return { ok: false, error: `Undefined identifier \`${ast.name}\``, repairs };
    }
    return { ok: true, val: env.get(ast.name), unit: unitEnv.get(ast.name) ?? null };
  }
  if (ast.kind === 'neg') {
    const r = evalAst(ast.inner, env, unitEnv);
    if (!r.ok) return r;
    if (kindOf(r.val) === 'atom') {
      return { ok: false, error: `Arithmetic on atom ${r.val.atom} is ill-typed`, repairs: [] };
    }
    return { ok: true, val: -r.val, unit: r.unit };
  }
  if (ast.kind === 'bin') {
    const l = evalAst(ast.left, env, unitEnv);
    if (!l.ok) return l;
    const r = evalAst(ast.right, env, unitEnv);
    if (!r.ok) return r;
    const lk = kindOf(l.val);
    const rk = kindOf(r.val);
    if (lk === 'atom' || rk === 'atom') {
      if ((ast.op === '==' || ast.op === '!=') && lk === 'atom' && rk === 'atom') {
        const eq = l.val.atom === r.val.atom;
        return { ok: true, val: (ast.op === '==' ? eq : !eq) ? 1n : 0n, unit: null };
      }
      const atomName = lk === 'atom' ? l.val.atom : r.val.atom;
      return { ok: false, error: `Arithmetic on atom ${atomName} is ill-typed`, repairs: [] };
    }
    if (lk !== rk) {
      return {
        ok: false,
        error: 'Mixed int/f64 operands: Zed has no implicit numeric coercion',
        repairs: [{ label: 'Align numeric types', kind: 'type_fix', replacement: 'use 2.0 / to_f64(x)', hint: 'use 2.0 / to_f64(x)' }],
      };
    }
    const u = combineUnits(ast.op, l.unit, r.unit);
    if (!u.ok) return u;
    if ((ast.op === 'div' || ast.op === 'mod') && lk !== 'int') {
      return { ok: false, error: `Operator \`${ast.op}\` requires int operands`, repairs: [] };
    }
    if (((ast.op === '/' || ast.op === 'div') && (r.val === 0n || r.val === 0)) || (ast.op === 'mod' && r.val <= 0n)) {
      const msg = ast.op === 'mod' && r.val < 0n ? '#divByZero: modulo requires a strictly positive modulus' : '#divByZero: division or modulo by zero';
      return {
        ok: false, error: msg,
        repairs: [{ label: 'Guard with `div_safe(a, b, 0)`', kind: 'div_guard', replacement: 'div_safe(a, b, 0)', hint: 'Narrow divisor to `!= 0` (or `> 0` for `mod`) or handle `#divByZero`.' }],
      };
    }
    let val = 0n;
    if (ast.op === '+') val = l.val + r.val;
    else if (ast.op === '-') val = l.val - r.val;
    else if (ast.op === '*') val = l.val * r.val;
    else if (ast.op === '/') val = lk === 'int' ? ediv(l.val, r.val) : l.val / r.val;
    else if (ast.op === 'div') val = ediv(l.val, r.val);
    else if (ast.op === 'mod') val = emod(l.val, r.val);
    else if (ast.op === '==') val = l.val === r.val ? 1n : 0n;
    else if (ast.op === '!=') val = l.val !== r.val ? 1n : 0n;
    else if (ast.op === '<') val = l.val < r.val ? 1n : 0n;
    else if (ast.op === '>') val = l.val > r.val ? 1n : 0n;
    else if (ast.op === '<=') val = l.val <= r.val ? 1n : 0n;
    else if (ast.op === '>=') val = l.val >= r.val ? 1n : 0n;
    return { ok: true, val, unit: u.unit };
  }
  if (ast.kind === 'call') {
    const evs = [];
    for (const a of ast.args) { const r = evalAst(a, env, unitEnv); if (!r.ok) return r; evs.push(r); }
    if (!evs.every((e) => typeof e.val === 'bigint')) {
      return { ok: false, error: `Helper \`${ast.fn}\` requires int arguments`, repairs: [] };
    }
    if (ast.fn === 'threshold' && evs.length === 2) return { ok: true, val: evs[0].val > evs[1].val ? 1n : 0n, unit: null };
    if (ast.fn === 'bucket' && evs.length === 2) return { ok: true, val: ediv(evs[0].val, evs[1].val < 1n ? 1n : evs[1].val), unit: null };
    if ((ast.fn === 'lut' || ast.fn === 'lut_mix') && evs.length === 2) return { ok: true, val: emod(evs[0].val * evs[0].val + evs[1].val * 17n, 997n), unit: null };
    if (ast.fn === 'secret_mix' && evs.length === 2) return { ok: true, val: (evs[0].val ^ evs[1].val) + 7n, unit: null };
    if (ast.fn === 'div_safe' && evs.length === 3) return { ok: true, val: evs[1].val === 0n ? evs[2].val : ediv(evs[0].val, evs[1].val), unit: null };
    return { ok: false, error: `Unknown function \`${ast.fn}\` (arity ${evs.length})`, repairs: [{ label: 'Use reactive helper', kind: 'fn_fix', replacement: 'threshold(x, 10)', hint: 'Available: threshold, bucket, lut_mix, secret_mix, div_safe.' }] };
  }
  return { ok: false, error: 'Unsupported AST node', repairs: [] };
}

export function parseProgram(code) {
  const cleaned = stripComments(String(code ?? ''));
  const lines = cleaned.split('\n');
  const rawNodes = [];
  const rawByName = new Map();
  let returnExpr = null;

  for (let idx = 0; idx < lines.length; idx += 1) {
    let line = lines[idx].trim();
    if (!line || line === '{' || line === '}' || line === '};' || /^main\s*\(/.test(line)) continue;
    const annots = new Set();
    let domK = 0; let cEval = null; let minTrips = 8; let sVal = 8;
    while (line.startsWith('@') || line.startsWith('#')) {
      const m = /^([@#][A-Za-z_][A-Za-z0-9_]*)(?:\((\d+)\))?\s*/.exec(line);
      if (!m) break;
      annots.add(m[1]);
      if (m[1] === '@lut' && m[2]) domK = Number(m[2]);
      if (m[1] === '@cost' && m[2]) cEval = Number(m[2]);
      if (m[1] === '@trips' && m[2]) minTrips = Number(m[2]);
      if (m[1] === '@bytes' && m[2]) sVal = Number(m[2]);
      line = line.slice(m[0].length);
    }
    const isLocal = line.startsWith('local ');
    if (isLocal) line = line.slice(6).trim();
    const bm = /^([A-Za-z_][A-Za-z0-9_]*)\s*(?::\s*([^=]+))?\s*=\s*(.+)$/.exec(line);
    if (!bm) {
      const exprText = line.endsWith(';') ? line.slice(0, -1).trim() : line;
      if (exprText.includes('=')) return { ok: false, error: `Line ${idx + 1}: Malformed binding`, repairs: [{ label: 'Fix `name = expr;`', kind: 'syntax', replacement: 'x = 1;', hint: 'Bindings use `name = expr;`.' }] };
      const parsed = parseExpressionAst(exprText);
      if (!parsed.ok) return { ok: false, error: `Line ${idx + 1}: ${parsed.error}`, repairs: parsed.repairs ?? [] };
      returnExpr = { exprText, ast: parsed.node };
      continue;
    }
    const name = bm[1];
    const annot = bm[2] ? bm[2].trim() : null;
    let rhs = bm[3].trim();
    if (!rhs.endsWith(';')) {
      return { ok: false, error: `Line ${idx + 1}: Missing trailing ';' for \`${name}\``, repairs: [{ label: `Append ';' to \`${name}\``, kind: 'semicolon', replacement: `${line};`, hint: 'Statements end with `;`.' }] };
    }
    rhs = rhs.slice(0, -1).trim();
    if (rawByName.has(name)) {
      return { ok: false, error: `Line ${idx + 1}: Duplicate binding \`${name}\``, repairs: [{ label: `Rename \`${name}\``, kind: 'rename', replacement: `${name}_2`, hint: 'Bindings in a Zed block must be unique.' }] };
    }
    const parsed = parseExpressionAst(rhs);
    if (!parsed.ok) return { ok: false, error: `Line ${idx + 1} (${name}): ${parsed.error}`, repairs: parsed.repairs ?? [] };
    const deps = new Set();
    collectDeps(parsed.node, deps);
    const isNarrow = annots.has('@narrow') || (parsed.node.kind === 'call' && (parsed.node.fn === 'threshold' || parsed.node.fn === 'bucket'));
    const isLutCall = parsed.node.kind === 'call' && (parsed.node.fn === 'lut' || parsed.node.fn === 'lut_mix');
    const isSecret = annots.has('@cryptosafe') || annots.has('#secret') || (parsed.node.kind === 'call' && parsed.node.fn === 'secret_mix');
    const isImpure = annots.has('@impure') || annots.has('@effect');
    const isUntrusted = annots.has('#untrusted') || annots.has('@untrusted');
    let baseStratum = 0;
    if (isSecret || isImpure) baseStratum = 4;
    else if (annots.has('@reactive') || annots.has('@wave')) baseStratum = 3;
    else if (annots.has('@loopInvariant')) baseStratum = 2;
    else if (annots.has('@initOnce')) baseStratum = 1;
    const isWaveRoot = (annots.has('@reactive') || annots.has('@wave')) && deps.size === 0;
    const estCost = cEval !== null ? cEval : (isNarrow ? 160 : isLutCall ? 180 : baseStratum === 1 ? 80 : deps.size === 0 ? 10 : 64);
    rawByName.set(name, rawNodes.length);
    rawNodes.push({
      rawIdx: rawNodes.length, name, annot, rhs, ast: parsed.node, deps: [...deps], isLocal,
      baseStratum, isWaveRoot, isNarrow, isSecret, isImpure, isUntrusted,
      isLazyGuard: annots.has('@lazyGuard'), isTotal: annots.has('@total'),
      domK: domK > 0 ? domK : (isLutCall ? 16 : 0), cEval: estCost, sVal, minTrips,
    });
  }
  if (rawNodes.length === 0 && !returnExpr) {
    return { ok: false, error: 'Empty program: add at least one binding or expression', repairs: [{ label: 'Insert sample binding', kind: 'snippet', replacement: '@reactive x = 42;\nx', hint: 'Add a binding or expression.' }] };
  }
  const indeg = new Array(rawNodes.length).fill(0);
  const outAdj = Array.from({ length: rawNodes.length }, () => []);
  for (const nd of rawNodes) {
    for (const d of nd.deps) {
      if (rawByName.has(d)) {
        const pid = rawByName.get(d);
        outAdj[pid].push(nd.rawIdx);
        indeg[nd.rawIdx] += 1;
      }
    }
  }
  const ready = new MinHeap();
  for (let i = 0; i < rawNodes.length; i += 1) if (indeg[i] === 0) ready.push(i);
  const nodes = [];
  const nameToId = new Map();
  while (ready.size > 0) {
    const rIdx = ready.pop();
    const nd = { ...rawNodes[rIdx], id: nodes.length };
    nameToId.set(nd.name, nd.id);
    nodes.push(nd);
    for (const nxt of outAdj[rIdx]) {
      indeg[nxt] -= 1;
      if (indeg[nxt] === 0) ready.push(nxt);
    }
  }
  if (nodes.length !== rawNodes.length) {
    return { ok: false, error: '#cyclicDependency: bindings form a dependency cycle', repairs: [{ label: 'Break cycle with explicit base value', kind: 'cycle_fix', replacement: 'x = 0;', hint: 'Pure Zed bindings must form an acyclic DAG.' }] };
  }
  return { ok: true, nodes, nameToId, returnExpr, canonicalHash: cleaned.replace(/\s+/g, ' ').trim(), schedulerOps: ready.ops };
}

export function isFullModuleSyntax(code) {
  const s = stripComments(String(code ?? ''));
  return /\b(struct|enum|trait|impl|type|unit|extern|module|import|for|match|loop|while|fn|with|gives|ensures|requires)\b/.test(s)
    || /<-|->|::|\[|\]|\.\w+\s*\(|\bmain\s*\(/.test(s)
    || /^\s*[A-Za-z_][A-Za-z0-9_]*\s*\([^)]*\)\s*(?:->|=|\{)/m.test(s);
}

export function evaluateTopicForUi(runner, topic, code, opts = {}) {
  const res = runner.eval(code, opts);
  if (res && res.ok) {
    return {
      ok: true, mode: 'live', output: String(res.output ?? ''),
      inlays: Array.isArray(res.inlays) ? res.inlays : [], repairs: [], error: null, dagViz: res.dagViz ?? null,
    };
  }
  if (res && res.unsupportedSubset) {
    if (topic && code.trim() === topic.example.code.trim()) {
      return { ok: true, mode: 'verified_offline', output: topic.example.expectedOutput, inlays: topic.example.expectedTypes ?? [], repairs: [], error: null, dagViz: null };
    }
    if (topic?.experiment && code.trim() === topic.experiment.tryCode.trim()) {
      return { ok: true, mode: 'verified_offline_experiment', output: '(Full-module Zed experiment loaded — verified offline via zedc)', inlays: topic.example.expectedTypes ?? [], repairs: [], error: null, dagViz: null };
    }
  }
  const errMsg = res?.error ?? 'evaluation failed';
  const mode = res?.unsupportedSubset ? 'unsupported_subset' : 'error';
  return { ok: false, mode, error: errMsg, output: `Error: ${errMsg}`, inlays: [], repairs: Array.isArray(res?.repairs) ? res.repairs : [], dagViz: null };
}

export function formatZedCanonical(code) {
  const lines = String(code ?? '').split('\n');
  let indent = 0;
  const out = [];
  for (const raw of lines) {
    const t = raw.trim();
    if (!t) continue;
    if (t.startsWith('}')) indent = Math.max(0, indent - 1);
    out.push(`${'  '.repeat(indent)}${t}`);
    if (t.endsWith('{')) indent += 1;
  }
  return `${out.join('\n')}\n`;
}
