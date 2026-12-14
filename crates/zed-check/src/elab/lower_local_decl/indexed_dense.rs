//! Dense flat contiguous array (`W5`) lowering for bounded non-escaping 1D and
//! 2D `IndexedDef` families, `ScalarRing1D` / `FixedRing(2)` dispatch, and
//! `ThetaLoopPlan` / `ThetaWavefrontSpec` attachment.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{BoundaryItem, ExprId, IndexKey};
use zed_zir::{
    ConstVal, EdgeFact, ParamSpec, PrimOp, RegionKind, ThetaRetentionSpec, ValueId, ZirType,
};

use super::indexed::{derive_indexed_axis_schedule, lower_zir_range_bounds};
use super::indexed_dense_ops::{emit_axis_len, emit_prefill_array, lower_axis_hi};
use super::indexed_dense_plan::{
    DenseAxisPlan, DenseFamilyPlan, bounded_int_fact, plan_dense_family, widen_axis_step_fact,
};
use super::indexed_dense_read::{DenseFamilyEntry, emit_flat_2d_idx, emit_offset_idx};
use super::indexed_dense_ring::{Ring2Build, lower_ring2_family};
use super::indexed_dense_scalar::peel_map_elem_ty;
use super::indexed_dense_scalar_lower::lower_scalar_ring_1d;
use super::indexed_dense_scan::{HiSpec, attach_family_theta_plan};
use crate::elab::ElabError;
use crate::elab::lower_expr::lower_expr_iter;
use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::lower_gen::unpacked::int_const_fact;
use crate::gen_check::IndexedDefKey;
use crate::gen_check::boundary::hyperplane::SignedAxisStep;

/// Attempts to lower a block-local 1D or 2D `IndexedDef` using dense flat-array
/// (`W5`) or `FixedRing(2)` ping-pong (`W6`) storage. Returns `Ok(true)` if handled.
#[expect(
    clippy::too_many_arguments,
    reason = "dense indexed-def entry threads plan key, def_id, family name, AST parts, map fact, and span"
)]
pub(super) fn try_lower_zir_dense_indexed_def(
    ctx: &mut ZirLowerer<'_>,
    plan_key: IndexedDefKey,
    def_id: DefId,
    name: SymId,
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    map_fact: &EdgeFact,
    span: Span,
) -> Result<bool, ElabError> {
    let Some(plan) = plan_dense_family(ctx, def_id, name, keys, value, boundaries, span) else {
        return Ok(false);
    };
    let elem_ty = peel_map_elem_ty(&map_fact.ty, keys.len());
    match plan {
        DenseFamilyPlan::Ring2 {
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
        } => {
            let build = Ring2Build {
                plan_key,
                def_id,
                name,
                elem_ty,
                value,
                span,
                axis0,
                axis1,
                i_sym,
                i_span,
                j_sym,
                j_span,
                row0_bounds: &row0_bounds,
                col_bounds: &col_bounds,
                needs_last_col,
                outer_max_lag,
            };
            lower_ring2_family(ctx, &build)?;
            Ok(true)
        }
        DenseFamilyPlan::ScalarRing1D { ring } => {
            lower_scalar_ring_1d(ctx, (plan_key, def_id, name, value, span), &ring)?;
            Ok(true)
        }
        DenseFamilyPlan::Flat1D { axis0 } => {
            lower_flat_1d_family(
                ctx,
                (plan_key, def_id, name, keys, value, boundaries, span),
                axis0,
            )?;
            Ok(true)
        }
        DenseFamilyPlan::Flat2D {
            axis0,
            axis1,
            outer_max_lag,
        } => {
            lower_flat_2d_family(
                ctx,
                (plan_key, def_id, name, keys, value, boundaries, span),
                (axis0, axis1, outer_max_lag),
            )?;
            Ok(true)
        }
    }
}

fn lower_flat_1d_family(
    ctx: &mut ZirLowerer<'_>,
    meta: (
        IndexedDefKey,
        DefId,
        SymId,
        &[IndexKey],
        ExprId,
        &[BoundaryItem],
        Span,
    ),
    axis0: DenseAxisPlan,
) -> Result<(), ElabError> {
    let (plan_key, def_id, name, keys, value, boundaries, span) = meta;
    let parent = ctx.cur_region;
    let hi0_v = lower_axis_hi(ctx, axis0, span)?;
    let (len_v, len_max) = emit_axis_len(ctx, parent, axis0.lo, hi0_v, axis0.hi_max, span);
    let nf = ctx.interner.get("notFound").unwrap_or(SymId(0));
    let fill = ctx.emit_const(
        parent,
        ConstVal::Atom(nf),
        EdgeFact::typed(ZirType::Atom(Some(nf))),
        span,
    );
    let buf_fact = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown)));
    let mut buf = emit_prefill_array(ctx, parent, len_v, Some(len_max), fill, &buf_fact, span);
    let geo = FlatGeo::D1 {
        lo0: axis0.lo,
        hi0_max: axis0.hi_max,
    };
    for b in boundaries {
        buf = lower_flat_clause(
            ctx,
            (def_id, name, &buf_fact, geo),
            (&b.keys, b.value, b.span),
            buf,
        )?;
    }
    buf = lower_flat_clause(
        ctx,
        (def_id, name, &buf_fact, geo),
        (keys, value, span),
        buf,
    )?;
    ctx.dense_families.insert(
        def_id,
        DenseFamilyEntry::PostFlat1D {
            buf,
            lo0: axis0.lo,
            hi0_v,
            hi0_max: axis0.hi_max,
        },
    );
    ctx.bind_local(def_id, Some(name), buf);
    let exact_len = match axis0.hi_spec {
        HiSpec::Const(c) => {
            u64::try_from(c.saturating_sub(axis0.main_lo).saturating_add(1).max(0)).ok()
        }
        HiSpec::Def { .. } => None,
    };
    attach_family_theta_plan(
        ctx,
        plan_key,
        name,
        buf_fact.ty,
        ThetaRetentionSpec::FullHistory,
        1,
        exact_len,
        span,
    );
    Ok(())
}

fn lower_flat_2d_family(
    ctx: &mut ZirLowerer<'_>,
    meta: (
        IndexedDefKey,
        DefId,
        SymId,
        &[IndexKey],
        ExprId,
        &[BoundaryItem],
        Span,
    ),
    cfg: (DenseAxisPlan, DenseAxisPlan, u32),
) -> Result<(), ElabError> {
    let (plan_key, def_id, name, keys, value, boundaries, span) = meta;
    let (axis0, axis1, outer_max_lag) = cfg;
    let parent = ctx.cur_region;
    let hi0_v = lower_axis_hi(ctx, axis0, span)?;
    let hi1_v = lower_axis_hi(ctx, axis1, span)?;
    let (rows_v, rows_max) = emit_axis_len(ctx, parent, axis0.lo, hi0_v, axis0.hi_max, span);
    let (stride_v, stride_max) = emit_axis_len(ctx, parent, axis1.lo, hi1_v, axis1.hi_max, span);
    let total_max = rows_max
        .checked_mul(stride_max)
        .filter(|&t| t <= i64::MAX - 4);
    let total_f = match total_max {
        Some(m) => bounded_int_fact(1, m),
        None => EdgeFact::typed(ZirType::Int),
    };
    let total_v = ctx.emit_prim(parent, PrimOp::Mul, &[rows_v, stride_v], total_f, span);
    let nf = ctx.interner.get("notFound").unwrap_or(SymId(0));
    let fill = ctx.emit_const(
        parent,
        ConstVal::Atom(nf),
        EdgeFact::typed(ZirType::Atom(Some(nf))),
        span,
    );
    let buf_fact = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown)));
    let mut buf = emit_prefill_array(ctx, parent, total_v, total_max, fill, &buf_fact, span);
    let geo = FlatGeo::D2 {
        lo0: axis0.lo,
        lo1: axis1.lo,
        stride_v,
        total_max,
    };
    for b in boundaries {
        buf = lower_flat_clause(
            ctx,
            (def_id, name, &buf_fact, geo),
            (&b.keys, b.value, b.span),
            buf,
        )?;
    }
    buf = lower_flat_clause(
        ctx,
        (def_id, name, &buf_fact, geo),
        (keys, value, span),
        buf,
    )?;
    ctx.dense_families.insert(
        def_id,
        DenseFamilyEntry::PostFlat2D {
            buf,
            lo0: axis0.lo,
            hi0_v,
            lo1: axis1.lo,
            hi1_v,
            stride_v,
            total_max,
        },
    );
    ctx.bind_local(def_id, Some(name), buf);
    let exact_outer = match axis0.hi_spec {
        HiSpec::Const(c) => {
            u64::try_from(c.saturating_sub(axis0.main_lo).saturating_add(1).max(0)).ok()
        }
        HiSpec::Def { .. } => None,
    };
    attach_family_theta_plan(
        ctx,
        plan_key,
        name,
        buf_fact.ty,
        ThetaRetentionSpec::FullHistory,
        outer_max_lag,
        exact_outer,
        span,
    );
    Ok(())
}

#[derive(Clone, Copy)]
enum FlatGeo {
    D1 {
        lo0: i64,
        hi0_max: i64,
    },
    D2 {
        lo0: i64,
        lo1: i64,
        stride_v: ValueId,
        total_max: Option<i64>,
    },
}

fn lower_flat_clause(
    ctx: &mut ZirLowerer<'_>,
    meta: (DefId, SymId, &EdgeFact, FlatGeo),
    clause: (&[IndexKey], ExprId, Span),
    buf: ValueId,
) -> Result<ValueId, ElabError> {
    let (keys, value, span) = clause;
    let sched =
        derive_indexed_axis_schedule(ctx.ast, ctx.interner, ctx.typed, meta.1, keys, value, span)?;
    let mut kvals = vec![ValueId(0); keys.len()];
    lower_flat_axis(ctx, meta, (keys, &sched, 0, value), &mut kvals, buf, span)
}

fn lower_flat_axis(
    ctx: &mut ZirLowerer<'_>,
    meta: (DefId, SymId, &EdgeFact, FlatGeo),
    plan: (&[IndexKey], &[SignedAxisStep], usize, ExprId),
    kvals: &mut [ValueId],
    buf: ValueId,
    span: Span,
) -> Result<ValueId, ElabError> {
    let (def_id, _name, buf_fact, geo) = meta;
    let (keys, sched, step_idx, value) = plan;
    if step_idx >= sched.len() {
        let entry = match geo {
            FlatGeo::D1 { lo0, hi0_max } => DenseFamilyEntry::RecFlat1D { buf, lo0, hi0_max },
            FlatGeo::D2 {
                lo0,
                lo1,
                stride_v,
                total_max,
            } => DenseFamilyEntry::RecFlat2D {
                buf,
                lo0,
                lo1,
                stride_v,
                total_max,
            },
        };
        ctx.dense_families.insert(def_id, entry);
        let rhs = lower_expr_iter(ctx, value);
        let _ = ctx.dense_families.remove(&def_id);
        let rhs_v = rhs?;
        let reg = ctx.cur_region;
        let flat = match geo {
            FlatGeo::D1 { lo0, hi0_max } => emit_offset_idx(ctx, reg, kvals[0], lo0, hi0_max, span),
            FlatGeo::D2 {
                lo0,
                lo1,
                stride_v,
                total_max,
            } => emit_flat_2d_idx(
                ctx,
                reg,
                (kvals[0], kvals[1]),
                (lo0, lo1, stride_v, total_max),
                span,
            ),
        };
        return Ok(ctx.emit_prim(
            reg,
            PrimOp::ArraySet,
            &[buf, flat, rhs_v],
            buf_fact.clone(),
            span,
        ));
    }
    let step = sched[step_idx];
    match keys[step.axis] {
        IndexKey::Expr { expr, .. } => {
            kvals[step.axis] = lower_expr_iter(ctx, expr)?;
            lower_flat_axis(
                ctx,
                meta,
                (keys, sched, step_idx + 1, value),
                kvals,
                buf,
                span,
            )
        }
        IndexKey::Bound {
            name: k_sym,
            iter,
            span: k_span,
        } => lower_flat_bound_axis(
            ctx,
            meta,
            (k_sym, iter, k_span, step),
            (keys, sched, step_idx, value),
            kvals,
            buf,
            span,
        ),
    }
}

fn lower_flat_bound_axis(
    ctx: &mut ZirLowerer<'_>,
    meta: (DefId, SymId, &EdgeFact, FlatGeo),
    bound: (SymId, ExprId, Span, SignedAxisStep),
    rest: (&[IndexKey], &[SignedAxisStep], usize, ExprId),
    kvals: &mut [ValueId],
    buf: ValueId,
    span: Span,
) -> Result<ValueId, ElabError> {
    let (_, name, buf_fact, _) = meta;
    let (k_sym, iter, k_span, step) = bound;
    let (keys, sched, step_idx, value) = rest;
    let (lo_v, hi_v) = lower_zir_range_bounds(ctx, iter, k_span)?;
    let (init_i, op, cmp, bound_v) = flat_axis_loop_ops(step.descending, lo_v, hi_v);
    let parent = ctx.cur_region;
    let axis_f = match ctx.binder_defs.get(&(k_sym, k_span)) {
        Some(&d) => widen_axis_step_fact(
            ctx.builder.module(),
            init_i,
            &ctx.def_fact(d),
            step.descending,
        ),
        None => EdgeFact::typed(ZirType::Int),
    };
    let enter = ctx.emit_prim(
        parent,
        PrimOp::Le,
        &[lo_v, hi_v],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    let (br_z, pz) =
        ctx.create_region(RegionKind::GammaBranch, &[ParamSpec::new(buf_fact.clone())]);
    ctx.set_region_results(br_z, &[pz[0]]);
    let (br_r, pr) =
        ctx.create_region(RegionKind::GammaBranch, &[ParamSpec::new(buf_fact.clone())]);
    let specs = [
        ParamSpec::named(k_sym, axis_f.clone()),
        ParamSpec::named(name, buf_fact.clone()),
    ];
    let (tbody, tp) = ctx.create_region(RegionKind::ThetaBody, &specs);
    ctx.cur_region = tbody;
    let mark = ctx.mark_scope();
    if let Some(&k_def) = ctx.binder_defs.get(&(k_sym, k_span)) {
        ctx.bind_local(k_def, Some(k_sym), tp[0]);
    }
    kvals[step.axis] = tp[0];
    let next_buf = lower_flat_axis(
        ctx,
        meta,
        (keys, sched, step_idx + 1, value),
        kvals,
        tp[1],
        span,
    )?;
    ctx.rollback_scope(mark);
    let one = ctx.emit_const(tbody, ConstVal::Int(Int::from(1)), int_const_fact(1), span);
    let next_i = ctx.emit_prim(tbody, op, &[tp[0], one], axis_f.clone(), span);
    let cont = ctx.emit_prim(
        tbody,
        cmp,
        &[next_i, bound_v],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    ctx.set_region_results(tbody, &[cont, next_i, next_buf]);
    let th = ctx.builder.emit_theta(
        br_r,
        tbody,
        &[init_i, pr[0]],
        &[axis_f, buf_fact.clone()],
        span,
    );
    let touts = ctx.try_zir(th, (zed_zir::NodeId(0), Vec::new())).1;
    ctx.set_region_results(br_r, &[touts.get(1).copied().unwrap_or(pr[0])]);
    ctx.cur_region = parent;
    Ok(ctx.emit_gamma(parent, enter, &[buf], &[br_z, br_r], buf_fact, span))
}

fn flat_axis_loop_ops(
    descending: bool,
    lo_v: ValueId,
    hi_v: ValueId,
) -> (ValueId, PrimOp, PrimOp, ValueId) {
    if descending {
        (hi_v, PrimOp::Sub, PrimOp::Ge, lo_v)
    } else {
        (lo_v, PrimOp::Add, PrimOp::Le, hi_v)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn peel_map_elem_ty_and_loop_ops_cover_edge_branches() {
        assert_eq!(peel_map_elem_ty(&ZirType::Int, 1), ZirType::Unknown);
        let (lo, hi) = (ValueId(1), ValueId(2));
        assert_eq!(
            flat_axis_loop_ops(false, lo, hi),
            (lo, PrimOp::Add, PrimOp::Le, hi)
        );
        assert_eq!(
            flat_axis_loop_ops(true, lo, hi),
            (hi, PrimOp::Sub, PrimOp::Ge, lo)
        );
    }
}
