//! `ScalarRing1D` planning for bounded non-escaping 1D `IndexedDef` families
//! whose recurrence reads only constant positive lags `f[i - d]` (`1 <= d <= 8`)
//! and whose post-construction reads touch only the final index `f[hi]`.
//!
//! Such a family lowers (see [`super::indexed_dense_scalar_lower`]) to `K`
//! unboxed scalar registers carried through one `Theta` (zero heap allocation,
//! `O(1)` space). Every precondition is checked structurally; any unproven
//! precondition returns `None` so the caller falls back to the dense flat-array
//! (`W5`) or `Map` lowering unchanged. Both lowerings compute identical values
//! for every input, so the lag cap is an equal-output strategy boundary, never a
//! semantic threshold.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{BoundaryItem, Expr, ExprId, IndexKey};
use zed_zir::ZirType;

use super::indexed_dense_plan::{DenseFamilyPlan, extract_hi_spec, parse_closed_range};
use super::indexed_dense_scan::{
    HiSpec, collect_def_index_reads, expr_matches_hi, expr_mentions_def,
};
use crate::elab::lower_expr_step::ZirLowerer;
use crate::gen_check::boundary_expr::{
    RelativeOffset, classify_relative_offset, extract_const_i64,
};
use crate::gen_check::bounds_prop::type_int_bounds;

/// Maximum constant lag (and constant base-point count) carried in registers.
pub(crate) const MAX_SCALAR_RING_LAG: u32 = 8;

/// One constant base clause `f[index] = value` (kept in source order).
#[derive(Clone, Copy, Debug)]
pub(crate) struct ScalarRingBase {
    /// Constant base index (`main_lo - count <= index < main_lo`).
    pub(crate) index: i64,
    /// Base value expression (never mentions the family).
    pub(crate) value: ExprId,
}

/// Register-ring plan for a 1D family `f[i in main_lo..=hi] = body with f[c] = v, ...`.
#[derive(Clone, Debug)]
pub(crate) struct ScalarRing1DPlan {
    /// Bound recurrence index symbol `i`.
    pub(crate) i_sym: SymId,
    /// Span of the `i in lo..=hi` key (binder lookup key).
    pub(crate) i_span: Span,
    /// First recurrence index (`lo` of the main clause range).
    pub(crate) main_lo: i64,
    /// Loop-invariant inclusive upper bound `hi`.
    pub(crate) hi_spec: HiSpec,
    /// Upper-bound endpoint expression of the main clause range.
    pub(crate) hi_expr: ExprId,
    /// `true` for `lo..<end` (`hi = end - 1`).
    pub(crate) hi_below: bool,
    /// Proven lower bound of `hi`, when known.
    pub(crate) hi_min: Option<i64>,
    /// Proven upper bound of `hi`.
    pub(crate) hi_max: i64,
    /// Register count `K` (`1 <= K <= MAX_SCALAR_RING_LAG`, `K <= bases.len()`).
    pub(crate) lag: u32,
    /// Scalar element type carried by each register.
    pub(crate) elem_ty: ZirType,
    /// Constant base clauses exactly covering `[main_lo - bases.len(), main_lo)`.
    pub(crate) bases: Vec<ScalarRingBase>,
}

/// Peels `dims` levels of `Map(_, V)` from a family type, returning the element type.
pub(super) fn peel_map_elem_ty(ty: &ZirType, dims: usize) -> ZirType {
    let mut cur = ty;
    for _ in 0..dims {
        match cur {
            ZirType::Map(_, v) => cur = v,
            _ => return ZirType::Unknown,
        }
    }
    cur.clone()
}

/// Attempts to plan a `ScalarRing1D` lowering for a 1D family (fail-closed).
pub(super) fn try_plan_scalar_ring_1d(
    ctx: &ZirLowerer<'_>,
    (def_id, name): (DefId, SymId),
    key: IndexKey,
    value: ExprId,
    boundaries: &[BoundaryItem],
    post_reads: &[Vec<ExprId>],
) -> Option<DenseFamilyPlan> {
    let IndexKey::Bound {
        name: i_sym,
        iter,
        span: i_span,
    } = key
    else {
        return None;
    };
    let elem_ty = scalar_elem_ty(ctx, def_id)?;
    let (main_lo, hi_expr, hi_below) = parse_closed_range(ctx.ast, ctx.interner, iter)?;
    let (hi_spec, hi_max) = extract_hi_spec(
        ctx.ast,
        ctx.resolved,
        ctx.interner,
        ctx.typed,
        hi_expr,
        hi_below,
    )?;
    let only_final_reads = post_reads.iter().all(|r| match r.as_slice() {
        [k] => expr_matches_hi(ctx.ast, ctx.resolved, ctx.interner, *k, hi_spec),
        _ => false,
    });
    if !only_final_reads {
        return None;
    }
    let i_def = *ctx.binder_defs.get(&(i_sym, i_span))?;
    let lag = scalar_ring_max_lag(ctx, def_id, (i_sym, i_def), value)?.max(1);
    let bases = classify_scalar_bases(ctx, (def_id, name), boundaries, main_lo)?;
    if bases.len() < usize::try_from(lag).ok()? {
        return None;
    }
    Some(DenseFamilyPlan::ScalarRing1D {
        ring: ScalarRing1DPlan {
            i_sym,
            i_span,
            main_lo,
            hi_spec,
            hi_expr,
            hi_below,
            hi_min: hi_spec_min(ctx, hi_spec),
            hi_max,
            lag,
            elem_ty,
            bases,
        },
    })
}

/// Returns the family element type when it is an unboxed-capable scalar.
fn scalar_elem_ty(ctx: &ZirLowerer<'_>, def_id: DefId) -> Option<ZirType> {
    let elem = peel_map_elem_ty(&ctx.def_fact(def_id).ty, 1);
    match elem {
        ZirType::Int | ZirType::Bool | ZirType::F64 | ZirType::F32 => Some(elem),
        _ => None,
    }
}

/// Returns the maximum lag `d` over all self-reads `f[i - d]` in `value`, or
/// `None` if any self-read is not a constant lag `1..=MAX_SCALAR_RING_LAG` on
/// the family's own binder `i`.
fn scalar_ring_max_lag(
    ctx: &ZirLowerer<'_>,
    def_id: DefId,
    (i_sym, i_def): (SymId, DefId),
    value: ExprId,
) -> Option<u32> {
    let mut reads = Vec::new();
    collect_def_index_reads(ctx, def_id, 1, value, &mut reads)?;
    let mut max_lag = 0u32;
    for read in &reads {
        let [idx] = read.as_slice() else {
            return None;
        };
        let RelativeOffset::NegativeLookback(d) =
            classify_relative_offset(ctx.ast, ctx.interner, *idx, Some(i_sym))
        else {
            return None;
        };
        let Some(Expr::Binary { lhs, .. }) = ctx.ast.expr(*idx) else {
            return None;
        };
        if ctx.resolved.expr_resolution(*lhs) != Some(&Resolution::Single(i_def)) {
            return None;
        }
        let d = u32::try_from(d)
            .ok()
            .filter(|d| (1..=MAX_SCALAR_RING_LAG).contains(d))?;
        max_lag = max_lag.max(d);
    }
    Some(max_lag)
}

/// Classifies base clauses: each must be a single constant key `f[c] = v` with
/// `v` not mentioning the family, and together they must exactly cover the
/// contiguous window `[main_lo - count, main_lo)` with `1 <= count <= 8`.
fn classify_scalar_bases(
    ctx: &ZirLowerer<'_>,
    (def_id, name): (DefId, SymId),
    boundaries: &[BoundaryItem],
    main_lo: i64,
) -> Option<Vec<ScalarRingBase>> {
    let count = boundaries.len();
    if count == 0 || count > usize::try_from(MAX_SCALAR_RING_LAG).ok()? {
        return None;
    }
    let first = main_lo.checked_sub(i64::try_from(count).ok()?)?;
    let mut seen = vec![false; count];
    let mut out = Vec::with_capacity(count);
    for b in boundaries {
        let [IndexKey::Expr { expr, .. }] = b.keys.as_slice() else {
            return None;
        };
        if b.name != name || expr_mentions_def(ctx, def_id, b.value) {
            return None;
        }
        let c = extract_const_i64(ctx.ast, ctx.interner, *expr)?;
        if c < first || c >= main_lo {
            return None;
        }
        let slot = seen.get_mut(usize::try_from(c.checked_sub(first)?).ok()?)?;
        if *slot {
            return None;
        }
        *slot = true;
        out.push(ScalarRingBase {
            index: c,
            value: b.value,
        });
    }
    Some(out)
}

/// Returns the proven lower bound of `hi`, when known.
fn hi_spec_min(ctx: &ZirLowerer<'_>, spec: HiSpec) -> Option<i64> {
    match spec {
        HiSpec::Const(c) => Some(c),
        HiSpec::Def { def, offset } => ctx
            .typed
            .def_type(def)
            .and_then(|ty| type_int_bounds(&ctx.typed.arena, ty))
            .and_then(|(l, _)| l)
            .and_then(|l| l.to_i64())
            .and_then(|l| l.checked_add(offset)),
    }
}

#[cfg(test)]
#[path = "indexed_dense_scalar_tests.rs"]
mod tests;
