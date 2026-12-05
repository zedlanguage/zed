//! Bit-exact IEEE 754 float comparison narrowing across `f64`, `f32`, `f16`,
//! and `bf16` carriers (`design/04-02 §1.2.1`).

#![forbid(unsafe_code)]

use zed_domains::{
    CanonFloat, FloatInterval16, FloatInterval32, FloatInterval64, FloatIntervalBf16,
};
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64};
use zed_types::{FloatDomain, FloatKind, TypeArena, TypeId, TypeNode, is_subtype};

use super::normalize::{RefinedType, apply_polarity};
use super::predicate::WhereBinOp;

struct FloatCutInputs {
    k_neg_inf: u64,
    k_pos_inf: u64,
    k_nz: u64,
    k_pz: u64,
    v: f64,
    lo_f64: f64,
    k_lo: u64,
    hi_f64: f64,
    k_hi: u64,
}

struct FloatCutKeys {
    k_neg_inf: u64,
    k_pos_inf: u64,
    eq_range: Option<(u64, u64)>,
    lt_hi: Option<u64>,
    le_hi: Option<u64>,
    gt_lo: Option<u64>,
    ge_lo: Option<u64>,
}

/// Evaluates `x op rhs` (or its negation when `pol == false`) bit-exactly
/// over the matching IEEE 754 float carrier of `base_ty`.
///
/// Returns `None` when `base_ty` does not belong to a single float precision
/// carrier (falling back soundly to an opaque predicate).
pub(crate) fn try_apply_float_cmp(
    arena: &mut TypeArena,
    base_ty: TypeId,
    op: WhereBinOp,
    rhs: CanonF64,
    pol: bool,
) -> Option<RefinedType> {
    let kind = detect_float_kind(arena, base_ty)?;
    let (eff_op, eff_pol) = if op == WhereBinOp::Ne {
        (WhereBinOp::Eq, !pol)
    } else {
        (op, pol)
    };
    let pos_dom = exact_float_pos_domain(kind, eff_op, rhs)?;
    let pos_ty = if pos_dom.is_empty() {
        arena.never
    } else {
        arena.float(pos_dom)
    };
    let base = apply_polarity(arena, base_ty, pos_ty, eff_pol);
    Some(RefinedType::unrefined(base))
}

fn detect_float_kind(arena: &TypeArena, base_ty: TypeId) -> Option<FloatKind> {
    if let Some(TypeNode::Float(fd)) = arena.get(base_ty) {
        return Some(fd.kind());
    }
    let candidates = [
        (arena.f64_ty, FloatKind::F64),
        (arena.f32_ty, FloatKind::F32),
        (arena.f16_ty, FloatKind::F16),
        (arena.bf16_ty, FloatKind::Bf16),
    ];
    for (top_ty, kind) in candidates {
        if is_subtype(arena, base_ty, top_ty).unwrap_or(false) {
            return Some(kind);
        }
    }
    None
}

fn exact_float_pos_domain(kind: FloatKind, op: WhereBinOp, rhs: CanonF64) -> Option<FloatDomain> {
    if rhs.is_nan() {
        return Some(FloatDomain::empty(kind));
    }
    let inputs = match kind {
        FloatKind::F64 => extract_inputs::<CanonF64>(rhs.get(), |v| {
            FloatDomain::F64(FloatInterval64::singleton(v))
        }),
        FloatKind::F32 => extract_inputs::<CanonF32>(rhs.get(), |v| {
            FloatDomain::F32(FloatInterval32::singleton(v))
        }),
        FloatKind::F16 => extract_inputs::<CanonF16>(rhs.get(), |v| {
            FloatDomain::F16(FloatInterval16::singleton(v))
        }),
        FloatKind::Bf16 => extract_inputs::<CanonBf16>(rhs.get(), |v| {
            FloatDomain::Bf16(FloatIntervalBf16::singleton(v))
        }),
    };
    let cuts = compute_cuts(inputs);
    let range = match op {
        WhereBinOp::Eq => cuts.eq_range,
        WhereBinOp::Lt => cuts.lt_hi.map(|hi| (cuts.k_neg_inf, hi)),
        WhereBinOp::Le => cuts.le_hi.map(|hi| (cuts.k_neg_inf, hi)),
        WhereBinOp::Gt => cuts.gt_lo.map(|lo| (lo, cuts.k_pos_inf)),
        WhereBinOp::Ge => cuts.ge_lo.map(|lo| (lo, cuts.k_pos_inf)),
        _ => return None,
    };
    Some(FloatDomain::from_key_range(kind, range, false))
}

fn float_key(dom: FloatDomain) -> u64 {
    dom.key_range().map_or(0, |(k, _)| k)
}

fn extract_inputs<F: CanonFloat>(v: f64, mk: fn(F) -> FloatDomain) -> FloatCutInputs {
    let lo_f = F::from_f64_down(v);
    let hi_f = F::from_f64_up(v);
    FloatCutInputs {
        k_neg_inf: float_key(mk(F::neg_inf())),
        k_pos_inf: float_key(mk(F::pos_inf())),
        k_nz: float_key(mk(F::neg_zero())),
        k_pz: float_key(mk(F::pos_zero())),
        v,
        lo_f64: lo_f.to_f64(),
        k_lo: float_key(mk(lo_f)),
        hi_f64: hi_f.to_f64(),
        k_hi: float_key(mk(hi_f)),
    }
}

fn compute_cuts(inp: FloatCutInputs) -> FloatCutKeys {
    if inp.v == 0.0 {
        return FloatCutKeys {
            k_neg_inf: inp.k_neg_inf,
            k_pos_inf: inp.k_pos_inf,
            eq_range: Some((inp.k_nz, inp.k_pz)),
            lt_hi: Some(inp.k_nz - 1),
            le_hi: Some(inp.k_pz),
            gt_lo: Some(inp.k_pz + 1),
            ge_lo: Some(inp.k_nz),
        };
    }
    if inp.lo_f64 == inp.v {
        let k = inp.k_lo;
        return FloatCutKeys {
            k_neg_inf: inp.k_neg_inf,
            k_pos_inf: inp.k_pos_inf,
            eq_range: Some((k, k)),
            lt_hi: (k > inp.k_neg_inf).then(|| k - 1),
            le_hi: Some(k),
            gt_lo: (k < inp.k_pos_inf).then(|| k + 1),
            ge_lo: Some(k),
        };
    }
    let k_below = if inp.lo_f64 == 0.0 {
        inp.k_pz
    } else {
        inp.k_lo
    };
    let k_above = if inp.hi_f64 == 0.0 {
        inp.k_nz
    } else {
        inp.k_hi
    };
    FloatCutKeys {
        k_neg_inf: inp.k_neg_inf,
        k_pos_inf: inp.k_pos_inf,
        eq_range: None,
        lt_hi: Some(k_below),
        le_hi: Some(k_below),
        gt_lo: Some(k_above),
        ge_lo: Some(k_above),
    }
}
