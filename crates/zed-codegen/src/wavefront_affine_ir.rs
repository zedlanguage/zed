//! Native Cranelift SIMD (`I64X2` / `I32X4`) wavefront strip kernel IR: computes `W`
//! mutually independent cells `base + j * v` (`n . v == 0`) of one affine hyperplane in
//! a single vector pass using lane-coordinate `icmp` validity masks, gathered neighbor
//! lanes, vector `iadd`, `smin` / `icmp` + `bitselect` min-plus or wrapping-sum
//! combination, and a `bitselect` boundary blend (`100% #![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Function, InstBuilder, MachMemFlags, Type, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use crate::CodegenError;

/// Lane combination rule of the strip kernel.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AffineStripCombine {
    /// `min_k (D(p - d_k) + w_k [+ cost(p)])` (Levenshtein, grid paths, LCS distance).
    MinPlus,
    /// Wrapping `sum_k (D(p - d_k) + w_k [+ cost(p)])` (skewed counting stencils).
    SumWrap,
}

/// SIMD register shape of the strip kernel.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AffineStripElem {
    /// Two `i64` lanes per 128-bit vector (`W = 2`).
    I64X2,
    /// Four `i32` lanes per 128-bit vector (`W = 4`, `MinPlus` only).
    I32X4,
}

impl AffineStripElem {
    /// Returns the strip width `W`.
    #[must_use]
    pub const fn lanes(self) -> usize {
        match self {
            Self::I64X2 => 2,
            Self::I32X4 => 4,
        }
    }

    const fn vec_ty(self) -> Type {
        match self {
            Self::I64X2 => types::I64X2,
            Self::I32X4 => types::I32X4,
        }
    }
}

/// Compile-time geometry of one validated strip kernel.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct StripKernelGeom {
    pub(crate) dims: Vec<usize>,
    pub(crate) step: Vec<i64>,
    pub(crate) deps: Vec<Vec<i32>>,
    pub(crate) offsets: Vec<i64>,
    pub(crate) weights: Vec<i64>,
    pub(crate) cost_dep: Option<usize>,
    pub(crate) combine: AffineStripCombine,
    pub(crate) elem: AffineStripElem,
}

/// Checked row-major flat offset `sum_r d_r * stride_r` of dependence `dep`.
pub(crate) fn checked_dep_offset(dims: &[usize], dep: &[i32]) -> Option<i64> {
    let mut off = 0i128;
    let mut stride = 1i128;
    for (i, (&n, &x)) in dims.iter().zip(dep).rev().enumerate() {
        let term = i128::from(x).checked_mul(stride)?;
        off = off.checked_add(term)?;
        if i + 1 < dims.len() {
            stride = stride.checked_mul(i128::try_from(n).ok()?)?;
        }
    }
    i64::try_from(off).ok()
}

/// Validates that all lane coordinates, ramp strides, volume byte offsets, and
/// `dep_mask` bounds fit in the target lane width (`i32` for `I32X4`, `i64` for `I64X2`).
fn bad_strip(why: &str) -> CodegenError {
    CodegenError::Backend(format!("affine strip kernel: {why}"))
}

pub(crate) fn validate_strip_geom(
    dims: &[usize],
    step: &[i64],
    deps: &[Vec<i32>],
    volume: usize,
    elem: AffineStripElem,
) -> Result<(), CodegenError> {
    if volume > (i64::MAX >> 3) as usize {
        return Err(bad_strip("domain volume overflows i64 byte address range"));
    }
    let max_j = (elem.lanes() - 1) as i128;
    let (min_lane, max_lane) = match elem {
        AffineStripElem::I32X4 => (i128::from(i32::MIN), i128::from(i32::MAX)),
        AffineStripElem::I64X2 => (i128::from(i64::MIN), i128::from(i64::MAX)),
    };
    for (&n, &v) in dims.iter().zip(step) {
        let n128 = n as i128;
        let ramp = max_j * i128::from(v);
        let hi = (n128 - 1) + ramp.max(0);
        if n128 > max_lane || ramp.min(0) < min_lane || hi > max_lane {
            return Err(bad_strip(
                "lane coordinates exceed SIMD element integer range",
            ));
        }
    }
    for dep in deps {
        for (&n, &dk) in dims.iter().zip(dep) {
            let lim = (n as i128 - 1) + i128::from(dk);
            if lim < min_lane || lim > max_lane {
                return Err(bad_strip(
                    "dependence limit exceeds SIMD element integer range",
                ));
            }
        }
    }
    Ok(())
}

fn trusted() -> MachMemFlags {
    MachMemFlags::trusted()
}

/// Lane-typed constant (`i32` constants via `ireduce` of an `i64` immediate).
fn lane_const(b: &mut FunctionBuilder<'_>, elem: AffineStripElem, v: i64) -> Value {
    let c = b.ins().iconst(types::I64, v);
    match elem {
        AffineStripElem::I64X2 => c,
        AffineStripElem::I32X4 => b.ins().ireduce(types::I32, c),
    }
}

fn to_lane(b: &mut FunctionBuilder<'_>, elem: AffineStripElem, x: Value) -> Value {
    match elem {
        AffineStripElem::I64X2 => x,
        AffineStripElem::I32X4 => b.ins().ireduce(types::I32, x),
    }
}

fn splat_const(b: &mut FunctionBuilder<'_>, elem: AffineStripElem, v: i64) -> Value {
    let c = lane_const(b, elem, v);
    b.ins().splat(elem.vec_ty(), c)
}

/// Vector whose lane `j` holds `j * scale`.
fn lane_ramp(b: &mut FunctionBuilder<'_>, elem: AffineStripElem, scale: i64) -> Value {
    let mut v = splat_const(b, elem, 0);
    for j in 1..elem.lanes() {
        let c = lane_const(b, elem, (j as i64).wrapping_mul(scale));
        v = b.ins().insertlane(v, c, j as u8);
    }
    v
}

/// Per-axis lane coordinate vectors `base_r + j * v_r`.
fn coord_vectors(b: &mut FunctionBuilder<'_>, g: &StripKernelGeom, base_ptr: Value) -> Vec<Value> {
    let mut out = Vec::with_capacity(g.dims.len());
    for (r, &v) in g.step.iter().enumerate() {
        let raw = b
            .ins()
            .load(types::I64, trusted(), base_ptr, (r * 8) as i32);
        let s = to_lane(b, g.elem, raw);
        let base = b.ins().splat(g.elem.vec_ty(), s);
        let ramp = lane_ramp(b, g.elem, v);
        out.push(b.ins().iadd(base, ramp));
    }
    out
}

/// Lane mask `p - d_k in domain` (all-ones lanes are valid).
fn dep_mask(b: &mut FunctionBuilder<'_>, g: &StripKernelGeom, k: usize, coords: &[Value]) -> Value {
    let mut mask = splat_const(b, g.elem, -1);
    for ((&dk, &c), &n) in g.deps[k].iter().zip(coords).zip(&g.dims) {
        let cond = match dk.signum() {
            1 => {
                let lim = splat_const(b, g.elem, i64::from(dk));
                b.ins().icmp(IntCC::SignedGreaterThanOrEqual, c, lim)
            }
            -1 => {
                let lim = splat_const(b, g.elem, (n as i64 - 1).wrapping_add(i64::from(dk)));
                b.ins().icmp(IntCC::SignedLessThanOrEqual, c, lim)
            }
            _ => continue,
        };
        mask = b.ins().band(mask, cond);
    }
    mask
}

/// Shared per-strip scalar state (runtime lane flats and activity).
struct StripScalars {
    base_flat: Value,
    flats: Vec<Value>,
    active: Vec<Value>,
}

fn strip_scalars(b: &mut FunctionBuilder<'_>, g: &StripKernelGeom, ps: &[Value]) -> StripScalars {
    let (base_flat, lane_stride, lanes) = (ps[3], ps[4], ps[5]);
    let mut flats = Vec::with_capacity(g.elem.lanes());
    let mut active = Vec::with_capacity(g.elem.lanes());
    for j in 0..g.elem.lanes() {
        let jv = b.ins().iconst(types::I64, j as i64);
        let off = b.ins().imul(jv, lane_stride);
        flats.push(b.ins().iadd(base_flat, off));
        active.push(b.ins().icmp(IntCC::SignedLessThan, jv, lanes));
    }
    StripScalars {
        base_flat,
        flats,
        active,
    }
}

/// Gathers `table[flat_j - offset]` per lane (safe index `base_flat` for masked lanes).
fn gather(
    b: &mut FunctionBuilder<'_>,
    g: &StripKernelGeom,
    s: &StripScalars,
    table: Value,
    offset: i64,
    mask: Option<Value>,
) -> Value {
    let mut v = splat_const(b, g.elem, 0);
    for (j, (&flat, &act)) in s.flats.iter().zip(&s.active).enumerate() {
        let mut ok = act;
        if let Some(m) = mask {
            let lane = b.ins().extractlane(m, j as u8);
            let nz = b.ins().icmp_imm_s(IntCC::NotEqual, lane, 0);
            ok = b.ins().band(ok, nz);
        }
        let off = b.ins().iconst(types::I64, offset);
        let nb = b.ins().isub(flat, off);
        let idx = b.ins().select(ok, nb, s.base_flat);
        let eight = b.ins().iconst(types::I64, 8);
        let byte = b.ins().imul(idx, eight);
        let addr = b.ins().iadd(table, byte);
        let raw = b.ins().load(types::I64, trusted(), addr, 0);
        let x = to_lane(b, g.elem, raw);
        v = b.ins().insertlane(v, x, j as u8);
    }
    v
}

fn combine(b: &mut FunctionBuilder<'_>, g: &StripKernelGeom, acc: Value, term: Value) -> Value {
    match (g.combine, g.elem) {
        (AffineStripCombine::SumWrap, _) => b.ins().iadd(acc, term),
        (AffineStripCombine::MinPlus, AffineStripElem::I32X4) => b.ins().smin(acc, term),
        (AffineStripCombine::MinPlus, AffineStripElem::I64X2) => {
            let lt = b.ins().icmp(IntCC::SignedLessThan, term, acc);
            b.ins().bitselect(lt, term, acc)
        }
    }
}

/// Emits the `WavefrontAffineStripCb`-compatible SIMD strip kernel body:
/// `(base, step, dims, base_flat, lane_stride, lanes, grid, env, out, fail) -> 0`.
pub(crate) fn build_affine_strip_ir(
    func: &mut Function,
    cfg: TargetFrontendConfig,
    g: &StripKernelGeom,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let ps: Vec<Value> = b.block_params(entry).to_vec();
    let (grid, env, out) = (ps[6], ps[7], ps[8]);
    let s = strip_scalars(&mut b, g, &ps);
    let coords = coord_vectors(&mut b, g, ps[0]);
    let cost = g.cost_dep.map(|_| gather(&mut b, g, &s, env, 0, None));
    let mut all_valid = splat_const(&mut b, g.elem, -1);
    let mut acc: Option<Value> = None;
    for (k, (&off, &w)) in g.offsets.iter().zip(&g.weights).enumerate() {
        let mask = dep_mask(&mut b, g, k, &coords);
        all_valid = b.ins().band(all_valid, mask);
        let nb = gather(&mut b, g, &s, grid, off, Some(mask));
        let wv = splat_const(&mut b, g.elem, w);
        let mut term = b.ins().iadd(nb, wv);
        if let (Some(cv), Some(ck)) = (cost, g.cost_dep)
            && ck == k
        {
            term = b.ins().iadd(term, cv);
        }
        acc = Some(match acc {
            None => term,
            Some(a) => combine(&mut b, g, a, term),
        });
    }
    let mut csum = splat_const(&mut b, g.elem, 0);
    for &c in &coords {
        csum = b.ins().iadd(csum, c);
    }
    let res = match acc {
        Some(a) => b.ins().bitselect(all_valid, a, csum),
        None => csum,
    };
    for j in 0..g.elem.lanes() {
        let lane = b.ins().extractlane(res, j as u8);
        let wide = match g.elem {
            AffineStripElem::I64X2 => lane,
            AffineStripElem::I32X4 => b.ins().sextend(types::I64, lane),
        };
        b.ins().store(trusted(), wide, out, (j * 8) as i32);
    }
    let zero = b.ins().iconst(types::I64, 0);
    b.ins().return_(&[zero]);
    b.finalize(cfg);
}
