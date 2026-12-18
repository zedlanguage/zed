//! Sound integer interval (`DomainSummary`) propagation for e-graph ZIR emission.
//!
//! Preserves exact singleton intervals on emitted `ConstVal::Int` nodes and
//! propagates closed `i64`-representable [`IntInterval`] bounds across integer
//! bitwise, shift, and arithmetic primitives so `zed-codegen` keeps unboxed
//! `i64` fast paths after e-graph simplification (including inside `@cryptosafe`).

use zed_num::Int;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, PrimOp, ValueId, ZirModule, ZirType,
};

/// Builds an [`EdgeFact`] for an emitted constant, attaching an exact singleton
/// [`IntInterval`] for `i64`-representable integer constants.
pub(super) fn const_edge_fact(cv: &ConstVal, ty: ZirType) -> EdgeFact {
    let base = EdgeFact::typed(ty);
    match cv {
        ConstVal::Int(v) if v.to_i64().is_some() => base.with_domain(DomainSummary::from_interval(
            IntInterval::closed(v.clone(), v.clone()),
        )),
        _ => base,
    }
}

/// Builds an [`EdgeFact`] for an emitted primitive node by propagating sound
/// closed integer intervals from its operand [`EdgeFact`]s.
pub(super) fn prim_edge_fact(
    module: &ZirModule,
    op: PrimOp,
    ins: &[ValueId],
    out_ty: ZirType,
) -> EdgeFact {
    let base = EdgeFact::typed(out_ty.clone());
    if out_ty != ZirType::Int {
        return base;
    }
    let Some((lo, hi)) = infer_i64_bounds(module, op, ins) else {
        return base;
    };
    base.with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

/// Preserves the original root's [`DomainSummary`] on `new_root` when `new_root`
/// is a newly emitted equivalent value that does not yet carry a domain summary.
pub(super) fn preserve_root_domain(module: &mut ZirModule, old_root: ValueId, new_root: ValueId) {
    if old_root == new_root {
        return;
    }
    let Some(old_fact) = module.edge_fact(old_root).cloned() else {
        return;
    };
    if let Some(new_fact) = module.edge_fact_mut(new_root)
        && new_fact.ty == old_fact.ty
    {
        new_fact.domain = old_fact.domain;
    }
}

fn closed_i64(module: &ZirModule, v: ValueId) -> Option<(i64, i64)> {
    let iv = module
        .edge_fact(v)
        .and_then(|f| f.domain.as_ref())
        .and_then(|d| d.interval.as_ref())?;
    let (Some(lo), Some(hi)) = (
        iv.lo.as_ref().and_then(Int::to_i64),
        iv.hi.as_ref().and_then(Int::to_i64),
    ) else {
        return None;
    };
    (lo <= hi).then_some((lo, hi))
}

fn nonneg_upper(bounds: Option<(i64, i64)>) -> Option<i64> {
    let (lo, hi) = bounds?;
    (lo >= 0 && hi >= 0).then_some(hi)
}

fn bit_mask_ceil(hi: i64) -> i64 {
    if hi <= 0 {
        return 0;
    }
    let bits = 64 - (hi as u64).leading_zeros();
    if bits >= 63 {
        return i64::MAX;
    }
    ((1_u64 << bits) - 1) as i64
}

fn infer_i64_bounds(module: &ZirModule, op: PrimOp, ins: &[ValueId]) -> Option<(i64, i64)> {
    match (op, ins) {
        (PrimOp::BitAnd, [a, b]) => {
            let ua = nonneg_upper(closed_i64(module, *a));
            let ub = nonneg_upper(closed_i64(module, *b));
            let hi = match (ua, ub) {
                (Some(x), Some(y)) => x.min(y),
                (Some(x), None) | (None, Some(x)) => x,
                (None, None) => return None,
            };
            Some((0, hi))
        }
        (PrimOp::BitOr | PrimOp::BitXor, [a, b]) => {
            let ua = nonneg_upper(closed_i64(module, *a))?;
            let ub = nonneg_upper(closed_i64(module, *b))?;
            Some((0, bit_mask_ceil(ua.max(ub))))
        }
        (PrimOp::Shl, [a, s]) => {
            let ((alo, ahi), (slo, shi)) = (closed_i64(module, *a)?, closed_i64(module, *s)?);
            if alo < 0 || slo < 0 || shi > 62 {
                return None;
            }
            let lo = i64::try_from(i128::from(alo) << (slo as u32)).ok()?;
            let hi = i64::try_from(i128::from(ahi) << (shi as u32)).ok()?;
            Some((lo, hi))
        }
        (PrimOp::Shr, [a, s]) => {
            let ((alo, ahi), (slo, shi)) = (closed_i64(module, *a)?, closed_i64(module, *s)?);
            if alo < 0 || slo < 0 || shi > 62 {
                return None;
            }
            Some((alo >> (shi as u32), ahi >> (slo as u32)))
        }
        (PrimOp::Add, [a, b]) => {
            let ((alo, ahi), (blo, bhi)) = (closed_i64(module, *a)?, closed_i64(module, *b)?);
            Some((alo.checked_add(blo)?, ahi.checked_add(bhi)?))
        }
        (PrimOp::Sub, [a, b]) => {
            let ((alo, ahi), (blo, bhi)) = (closed_i64(module, *a)?, closed_i64(module, *b)?);
            Some((alo.checked_sub(bhi)?, ahi.checked_sub(blo)?))
        }
        (PrimOp::Neg, [a]) => {
            let (alo, ahi) = closed_i64(module, *a)?;
            Some((ahi.checked_neg()?, alo.checked_neg()?))
        }
        _ => None,
    }
}
