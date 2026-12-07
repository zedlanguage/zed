// Dimensional and Affine Unit Algebra for the Interactive Zed Playground (`docs/site/runtime/unit_algebra.js`).
// Represents physical dimensions as `[m, s, kg, K]` plus an `affine` flag (`degC` = `{K:1, affine:true}`).

const BASE_INDEX = new Map([
  ['m', 0],
  ['s', 1],
  ['kg', 2],
  ['K', 3],
]);

const CANON_ORDER = [
  { sym: 'kg', idx: 2 },
  { sym: 'm', idx: 0 },
  { sym: 's', idx: 1 },
  { sym: 'K', idx: 3 },
];

export function parseUnit(str) {
  if (str === null || str === undefined || str === '') {
    return { dims: [0, 0, 0, 0], affine: false };
  }
  const s = String(str).trim();
  if (s === 'degC') return { dims: [0, 0, 0, 1], affine: true };
  const parts = s.split('/');
  if (parts.length > 2) return null;
  const dims = [0, 0, 0, 0];
  for (let p = 0; p < parts.length; p += 1) {
    const sign = p === 0 ? 1 : -1;
    const factors = parts[p].split('*');
    for (const raw of factors) {
      const tok = raw.trim();
      if (!tok || tok === '1') continue;
      const m = /^([A-Za-z]+)(?:\^(-?\d+))?$/.exec(tok);
      if (!m || !BASE_INDEX.has(m[1])) return null;
      const exp = m[2] ? Number(m[2]) : 1;
      if (!Number.isInteger(exp)) return null;
      dims[BASE_INDEX.get(m[1])] += sign * exp;
    }
  }
  return { dims, affine: false };
}

export function formatUnit(vec) {
  if (!vec || !Array.isArray(vec.dims) || vec.dims.length !== 4) return null;
  if (vec.affine) {
    if (vec.dims[0] === 0 && vec.dims[1] === 0 && vec.dims[2] === 0 && vec.dims[3] === 1) {
      return 'degC';
    }
    return null;
  }
  const num = [];
  const den = [];
  for (const { sym, idx } of CANON_ORDER) {
    const e = vec.dims[idx];
    if (e > 0) num.push(e === 1 ? sym : `${sym}^${e}`);
    else if (e < 0) den.push(e === -1 ? sym : `${sym}^${-e}`);
  }
  if (num.length === 0 && den.length === 0) return null;
  const numStr = num.length > 0 ? num.join('*') : '1';
  return den.length > 0 ? `${numStr}/${den.join('*')}` : numStr;
}

function sameDims(a, b) {
  return a[0] === b[0] && a[1] === b[1] && a[2] === b[2] && a[3] === b[3];
}

export function combineUnits(op, lu, ru) {
  if (!lu && !ru) return { ok: true, unit: null };
  const lv = parseUnit(lu);
  const rv = parseUnit(ru);
  if (!lv || !rv) {
    return { ok: false, error: `Unknown unit in expression: ${lu ?? '1'} ${op} ${ru ?? '1'}`, repairs: [] };
  }
  if (op === '+') {
    if (!sameDims(lv.dims, rv.dims)) {
      return {
        ok: false,
        error: `Incompatible unit addition: ${lu ?? '1'} + ${ru ?? '1'}`,
        repairs: [{ label: 'Align operand units', kind: 'unit_fix', replacement: lu ?? ru, hint: 'Operands of + must have matching physical dimensions.' }],
      };
    }
    if (lv.affine && rv.affine) {
      return {
        ok: false,
        error: 'Affine unit error: cannot add two absolute Point(degC) values',
        repairs: [{ label: 'Convert RHS to Delta(K)', kind: 'unit_fix', replacement: 'K', hint: 'Add a temperature delta (K) to an absolute point (degC).' }],
      };
    }
    return { ok: true, unit: formatUnit({ dims: lv.dims, affine: lv.affine || rv.affine }) };
  }
  if (op === '-') {
    if (!sameDims(lv.dims, rv.dims)) {
      return { ok: false, error: `Incompatible unit subtraction: ${lu ?? '1'} - ${ru ?? '1'}`, repairs: [] };
    }
    if (lv.affine && rv.affine) return { ok: true, unit: 'K' };
    if (lv.affine && !rv.affine) return { ok: true, unit: 'degC' };
    if (!lv.affine && rv.affine) {
      return { ok: false, error: 'Affine unit error: cannot subtract Point(degC) from Delta(K)', repairs: [] };
    }
    return { ok: true, unit: formatUnit({ dims: lv.dims, affine: false }) };
  }
  if (op === '*' || op === '/' || op === 'div' || op === 'mod') {
    if (lv.affine || rv.affine) {
      return {
        ok: false,
        error: 'Affine unit error: cannot scale Point(degC)',
        repairs: [{ label: 'Convert to Kelvin delta', kind: 'unit_fix', replacement: 'K', hint: 'Convert absolute temperature to a delta before scaling.' }],
      };
    }
    const sign = op === '*' ? 1 : -1;
    const dims = [
      lv.dims[0] + sign * rv.dims[0],
      lv.dims[1] + sign * rv.dims[1],
      lv.dims[2] + sign * rv.dims[2],
      lv.dims[3] + sign * rv.dims[3],
    ];
    return { ok: true, unit: formatUnit({ dims, affine: false }) };
  }
  if (op === '==' || op === '!=' || op === '<' || op === '>' || op === '<=' || op === '>=') {
    if (!sameDims(lv.dims, rv.dims)) {
      return { ok: false, error: `Incompatible unit comparison: ${lu ?? '1'} ${op} ${ru ?? '1'}`, repairs: [] };
    }
    if (lv.affine !== rv.affine) {
      return { ok: false, error: 'Affine unit error: cannot compare Point(degC) with Delta(K)', repairs: [] };
    }
    return { ok: true, unit: null };
  }
  return { ok: false, error: `Unsupported operator ${op} for unit operands`, repairs: [] };
}
