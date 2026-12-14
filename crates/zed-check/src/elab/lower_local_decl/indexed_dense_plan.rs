//! Bounded-domain extraction, `ScalarRing1D` register-ring dispatch,
//! `FixedRing(2)` row retention planning (`W6`), and family `ThetaLoopPlan` /
//! `ThetaWavefrontSpec` attachment (`W5`) backing [`super::indexed_dense`].

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BoundaryItem, Expr, ExprId, IndexKey, RangeKind};

pub(crate) use super::indexed_dense_ops::{bounded_int_fact, widen_axis_step_fact};

use super::indexed::derive_indexed_axis_schedule;
use super::indexed_dense_scalar::{ScalarRing1DPlan, try_plan_scalar_ring_1d};
use super::indexed_dense_scan::{
    HiSpec, all_expr_refs_full_index, collect_def_index_reads, expr_matches_hi, expr_mentions_def,
    scan_block_family_reads,
};
use crate::elab::lower_expr_step::ZirLowerer;
use crate::env::TypedUnit;
use crate::gen_check::boundary_expr::{
    RelativeOffset, classify_relative_offset, extract_const_i64,
};
use crate::gen_check::bounds_prop::type_int_bounds;
use crate::gen_check::retention::{FamilyRetentionMode, infer_2d_family_retention};

/// Bounded integer axis specification for dense flat-array / ring-buffer lowering.
#[derive(Clone, Copy, Debug)]
pub(crate) struct DenseAxisPlan {
    pub(crate) lo: i64,
    pub(crate) main_lo: i64,
    pub(crate) hi_spec: HiSpec,
    pub(crate) hi_expr: ExprId,
    pub(crate) hi_below: bool,
    pub(crate) hi_max: i64,
}

/// Classified row-0 boundary clause for `FixedRing(2)` 2D lowering (`W6`).
#[derive(Clone, Debug)]
pub(crate) struct Ring2Row0Boundary {
    pub(crate) col_key: IndexKey,
    pub(crate) value: ExprId,
    pub(crate) span: Span,
}

/// Classified per-row fixed-column boundary clause (`d[i in 1..=m][c] = expr`) (`W6`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Ring2ColBoundary {
    pub(crate) row_sym: SymId,
    pub(crate) row_span: Span,
    pub(crate) col_const: i64,
    pub(crate) value: ExprId,
    pub(crate) span: Span,
}

/// Storage strategy selected for a bounded non-escaping 1D or 2D indexed family.
#[derive(Clone, Debug)]
pub(crate) enum DenseFamilyPlan {
    Flat1D {
        axis0: DenseAxisPlan,
    },
    Flat2D {
        axis0: DenseAxisPlan,
        axis1: DenseAxisPlan,
        outer_max_lag: u32,
    },
    Ring2 {
        axis0: DenseAxisPlan,
        axis1: DenseAxisPlan,
        i_sym: SymId,
        i_span: Span,
        j_sym: SymId,
        j_span: Span,
        row0_bounds: Vec<Ring2Row0Boundary>,
        col_bounds: Vec<Ring2ColBoundary>,
        needs_last_col: bool,
        outer_max_lag: u32,
    },
    /// 1D constant-lag family read only at `f[hi]`: `K` scalar registers in one `Theta`.
    ScalarRing1D {
        ring: ScalarRing1DPlan,
    },
}

/// Attempts to plan dense flat-array (`W5`) or `FixedRing(2)` (`W6`) lowering for
/// a non-escaping 1D or 2D block-local `IndexedDef`.
pub(crate) fn plan_dense_family(
    ctx: &ZirLowerer<'_>,
    def_id: DefId,
    name: SymId,
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    span: Span,
) -> Option<DenseFamilyPlan> {
    let dims = keys.len();
    if dims != 1 && dims != 2 {
        return None;
    }
    let block_expr = ctx.active_blocks.last().copied()?;
    let post_reads = scan_block_family_reads(ctx, block_expr, def_id, name, dims)?;
    if !all_expr_refs_full_index(ctx, def_id, name, dims, value)
        || boundaries
            .iter()
            .any(|b| !all_expr_refs_full_index(ctx, def_id, name, dims, b.value))
    {
        return None;
    }
    if dims == 1
        && let Some(ring) =
            try_plan_scalar_ring_1d(ctx, (def_id, name), keys[0], value, boundaries, &post_reads)
    {
        return Some(ring);
    }
    let (axis0, i_sym, i_span) = extract_axis_plan(ctx, keys[0], boundaries, 0)?;
    if dims == 1 {
        return Some(DenseFamilyPlan::Flat1D { axis0 });
    }
    let (axis1, j_sym, j_span) = extract_axis_plan(ctx, keys[1], boundaries, 1)?;
    if let Some(ring) = try_plan_ring2(
        ctx,
        (def_id, name, keys, value, boundaries, span),
        ((axis0, i_sym, i_span), (axis1, j_sym, j_span)),
        &post_reads,
    ) {
        return Some(ring);
    }
    let outer_max_lag = compute_outer_lag(ctx, def_id, i_sym, value).unwrap_or(1);
    Some(DenseFamilyPlan::Flat2D {
        axis0,
        axis1,
        outer_max_lag,
    })
}

fn extract_axis_plan(
    ctx: &ZirLowerer<'_>,
    main_key: IndexKey,
    boundaries: &[BoundaryItem],
    ax: usize,
) -> Option<(DenseAxisPlan, SymId, Span)> {
    let IndexKey::Bound {
        name, iter, span, ..
    } = main_key
    else {
        return None;
    };
    let (main_lo, hi_expr, hi_below) = parse_closed_range(ctx.ast, ctx.interner, iter)?;
    let mut lo = main_lo;
    let mut min_req_hi = i64::MIN;
    let (hi_spec, hi_max) = extract_hi_spec(
        ctx.ast,
        ctx.resolved,
        ctx.interner,
        ctx.typed,
        hi_expr,
        hi_below,
    )?;
    for b in boundaries {
        let &bk = b.keys.get(ax)?;
        match bk {
            IndexKey::Expr { expr, .. } => {
                let c = extract_const_i64(ctx.ast, ctx.interner, expr)?;
                lo = lo.min(c);
                min_req_hi = min_req_hi.max(c);
                if c > hi_max {
                    return None;
                }
            }
            IndexKey::Bound { iter: b_iter, .. } => {
                let (b_lo, b_end, b_below) = parse_closed_range(ctx.ast, ctx.interner, b_iter)?;
                lo = lo.min(b_lo);
                let (b_hi, _) = extract_hi_spec(
                    ctx.ast,
                    ctx.resolved,
                    ctx.interner,
                    ctx.typed,
                    b_end,
                    b_below,
                )?;
                if !hi_le_spec(b_hi, hi_spec) {
                    return None;
                }
            }
        }
    }
    let req_hi = lo.max(min_req_hi);
    if !hi_proven_ge(ctx.typed, hi_spec, req_hi)
        || hi_max.checked_sub(lo).is_none_or(|d| d > i64::MAX - 4)
    {
        return None;
    }
    Some((
        DenseAxisPlan {
            lo,
            main_lo,
            hi_spec,
            hi_expr,
            hi_below,
            hi_max,
        },
        name,
        span,
    ))
}

pub(super) fn parse_closed_range(
    ast: &AstArena,
    interner: &Interner,
    iter: ExprId,
) -> Option<(i64, ExprId, bool)> {
    let Expr::Range {
        start,
        kind,
        end: Some(end_e),
    } = ast.expr(iter)?
    else {
        return None;
    };
    let below = matches!(kind, RangeKind::Below);
    let lo = extract_const_i64(ast, interner, *start)?;
    Some((lo, *end_e, below))
}

pub(super) fn extract_hi_spec(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    typed: &TypedUnit,
    expr: ExprId,
    below: bool,
) -> Option<(HiSpec, i64)> {
    if let Some(c) = extract_const_i64(ast, interner, expr) {
        let hi = if below { c.checked_sub(1)? } else { c };
        return (hi <= i64::MAX - 4).then_some((HiSpec::Const(hi), hi));
    }
    if matches!(ast.expr(expr), Some(Expr::Name(_)))
        && let Some(Resolution::Single(def)) = resolved.expr_resolution(expr)
        && let Some(ty) = typed.def_type(*def)
        && let Some((_, Some(hi_int))) = type_int_bounds(&typed.arena, ty)
        && let Some(raw_hi) = hi_int.to_i64()
    {
        let off = if below { -1 } else { 0 };
        let hi_max = raw_hi.checked_add(off)?;
        if hi_max <= i64::MAX - 4 {
            return Some((
                HiSpec::Def {
                    def: *def,
                    offset: off,
                },
                hi_max,
            ));
        }
    }
    None
}

fn hi_le_spec(a: HiSpec, b: HiSpec) -> bool {
    match (a, b) {
        (HiSpec::Const(x), HiSpec::Const(y)) => x <= y,
        (
            HiSpec::Def {
                def: d1,
                offset: o1,
            },
            HiSpec::Def {
                def: d2,
                offset: o2,
            },
        ) => d1 == d2 && o1 <= o2,
        _ => false,
    }
}

fn hi_proven_ge(typed: &TypedUnit, spec: HiSpec, lo: i64) -> bool {
    match spec {
        HiSpec::Const(c) => c >= lo,
        HiSpec::Def { def, offset } => typed
            .def_type(def)
            .and_then(|ty| type_int_bounds(&typed.arena, ty))
            .and_then(|(l, _)| l)
            .and_then(|l| l.to_i64())
            .and_then(|l| l.checked_add(offset))
            .is_some_and(|min_hi| min_hi >= lo),
    }
}

fn try_plan_ring2(
    ctx: &ZirLowerer<'_>,
    meta: (DefId, SymId, &[IndexKey], ExprId, &[BoundaryItem], Span),
    axes: ((DenseAxisPlan, SymId, Span), (DenseAxisPlan, SymId, Span)),
    post_reads: &[Vec<ExprId>],
) -> Option<DenseFamilyPlan> {
    let (def_id, name, keys, value, boundaries, span) = meta;
    let ((axis0, i_sym, i_span), (axis1, j_sym, j_span)) = axes;
    let sched =
        derive_indexed_axis_schedule(ctx.ast, ctx.interner, ctx.typed, name, keys, value, span)
            .ok()?;
    if sched.len() != 2
        || sched[0].axis != 0
        || sched[0].descending
        || sched[1].axis != 1
        || sched[1].descending
        || axis0.main_lo != axis0.lo.checked_add(1)?
    {
        return None;
    }
    let outer_max_lag = check_ring2_self_reads(ctx, def_id, i_sym, j_sym, axis1.main_lo, value)?;
    let (row0_bounds, col_bounds) =
        classify_ring2_boundaries(ctx, def_id, boundaries, axis0, axis1)?;
    let all_last_row = post_reads
        .iter()
        .all(|r| expr_matches_hi(ctx.ast, ctx.resolved, ctx.interner, r[0], axis0.hi_spec));
    let all_last_row_or_col = post_reads.iter().all(|r| {
        expr_matches_hi(ctx.ast, ctx.resolved, ctx.interner, r[0], axis0.hi_spec)
            || expr_matches_hi(ctx.ast, ctx.resolved, ctx.interner, r[1], axis1.hi_spec)
    });
    match infer_2d_family_retention(outer_max_lag, all_last_row, all_last_row_or_col) {
        FamilyRetentionMode::FixedRing2 { needs_last_col } => Some(DenseFamilyPlan::Ring2 {
            axis0,
            axis1,
            i_sym,
            i_span,
            j_sym,
            j_span,
            row0_bounds,
            col_bounds,
            needs_last_col,
            outer_max_lag,
        }),
        FamilyRetentionMode::FullGrid => None,
    }
}

fn check_ring2_self_reads(
    ctx: &ZirLowerer<'_>,
    def_id: DefId,
    i_sym: SymId,
    j_sym: SymId,
    main_lo1: i64,
    value: ExprId,
) -> Option<u32> {
    let mut reads = Vec::new();
    collect_def_index_reads(ctx, def_id, 2, value, &mut reads)?;
    let mut max_lag = 0u32;
    for pair in reads {
        let r_rel = classify_relative_offset(ctx.ast, ctx.interner, pair[0], Some(i_sym));
        match r_rel {
            RelativeOffset::NegativeLookback(1) => max_lag = max_lag.max(1),
            RelativeOffset::ZeroOffset => {
                let c_rel = classify_relative_offset(ctx.ast, ctx.interner, pair[1], Some(j_sym));
                let ok_same_row = matches!(c_rel, RelativeOffset::NegativeLookback(k) if k >= 1)
                    || extract_const_i64(ctx.ast, ctx.interner, pair[1])
                        .is_some_and(|c| c < main_lo1);
                if !ok_same_row {
                    return None;
                }
            }
            _ => return None,
        }
    }
    Some(max_lag)
}

fn classify_ring2_boundaries(
    ctx: &ZirLowerer<'_>,
    def_id: DefId,
    boundaries: &[BoundaryItem],
    axis0: DenseAxisPlan,
    axis1: DenseAxisPlan,
) -> Option<(Vec<Ring2Row0Boundary>, Vec<Ring2ColBoundary>)> {
    let mut row0_bounds = Vec::new();
    let mut col_bounds = Vec::new();
    let mut covered_cols = Vec::new();
    for b in boundaries {
        if b.keys.len() != 2 || expr_mentions_def(ctx, def_id, b.value) {
            return None;
        }
        match (b.keys[0], b.keys[1]) {
            (IndexKey::Expr { expr: r_e, .. }, col_key)
                if extract_const_i64(ctx.ast, ctx.interner, r_e) == Some(axis0.lo) =>
            {
                row0_bounds.push(Ring2Row0Boundary {
                    col_key,
                    value: b.value,
                    span: b.span,
                });
            }
            (
                IndexKey::Bound {
                    name: row_sym,
                    iter: r_iter,
                    span: row_span,
                },
                IndexKey::Expr { expr: c_e, .. },
            ) => {
                let (b_lo, b_end, b_below) = parse_closed_range(ctx.ast, ctx.interner, r_iter)?;
                let (b_hi, _) = extract_hi_spec(
                    ctx.ast,
                    ctx.resolved,
                    ctx.interner,
                    ctx.typed,
                    b_end,
                    b_below,
                )?;
                let c_const = extract_const_i64(ctx.ast, ctx.interner, c_e)?;
                if b_lo != axis0.main_lo
                    || b_hi != axis0.hi_spec
                    || c_const < axis1.lo
                    || c_const >= axis1.main_lo
                {
                    return None;
                }
                covered_cols.push(c_const);
                col_bounds.push(Ring2ColBoundary {
                    row_sym,
                    row_span,
                    col_const: c_const,
                    value: b.value,
                    span: b.span,
                });
            }
            _ => return None,
        }
    }
    let need_cols = axis1.main_lo.checked_sub(axis1.lo)?;
    if !(0..=16).contains(&need_cols)
        || (axis1.lo..axis1.main_lo).any(|c| !covered_cols.contains(&c))
    {
        return None;
    }
    Some((row0_bounds, col_bounds))
}

fn compute_outer_lag(
    ctx: &ZirLowerer<'_>,
    def_id: DefId,
    i_sym: SymId,
    value: ExprId,
) -> Option<u32> {
    let mut reads = Vec::new();
    collect_def_index_reads(ctx, def_id, 2, value, &mut reads)?;
    let mut lag = 0u32;
    for pair in reads {
        if let RelativeOffset::NegativeLookback(k) =
            classify_relative_offset(ctx.ast, ctx.interner, pair[0], Some(i_sym))
        {
            lag = lag.max(u32::try_from(k).unwrap_or(1));
        }
    }
    Some(lag)
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_span::FileId;
    use zed_syntax::{SyntaxMode, parse_module_with_mode};

    #[test]
    fn parse_closed_range_and_hi_spec_edge_branches() {
        let mut interner = Interner::new();
        let src = "main() -> int = { a = 0..; b = 42; 0 };\n";
        let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
        let (mut open_hit, mut non_range_hit) = (false, false);
        for raw in 0..parsed.arena.expr_count() {
            let eid = ExprId(u32::try_from(raw).unwrap_or(0));
            match parsed.arena.expr(eid) {
                Some(Expr::Range {
                    kind: RangeKind::Open,
                    ..
                }) => {
                    assert!(parse_closed_range(&parsed.arena, &interner, eid).is_none());
                    open_hit = true;
                }
                Some(Expr::Block { .. }) => {
                    assert!(parse_closed_range(&parsed.arena, &interner, eid).is_none());
                    non_range_hit = true;
                }
                _ => {}
            }
        }
        assert!(open_hit && non_range_hit);
        assert!(!hi_le_spec(HiSpec::Const(5), HiSpec::Const(4)));
        let v = HiSpec::Def {
            def: DefId(1),
            offset: 0,
        };
        assert!(!hi_le_spec(v, HiSpec::Const(4)));
    }
}
