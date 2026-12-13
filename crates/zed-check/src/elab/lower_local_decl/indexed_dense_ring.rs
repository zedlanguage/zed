//! `O(min(m, n))` `FixedRing(2)` two-row ping-pong lowering for bounded 2D
//! `IndexedDef` families (`W6`) and shared dense buffer prefill helpers.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{ExprId, IndexKey};
use zed_zir::{
    ConstVal, EdgeFact, ParamSpec, PrimOp, RegionId, RegionKind, ThetaRetentionSpec, ValueId,
    ZirType,
};

use super::indexed::lower_zir_range_bounds;
use super::indexed_dense_ops::{
    bounded_int_fact, emit_axis_len, emit_dummy_elem, emit_offset_idx, emit_prefill_array,
    lower_axis_hi, widen_axis_step_fact,
};
use super::indexed_dense_plan::{DenseAxisPlan, Ring2ColBoundary, Ring2Row0Boundary};
use super::indexed_dense_read::DenseFamilyEntry;
use super::indexed_dense_scan::{HiSpec, attach_family_theta_plan};
use crate::elab::ElabError;
use crate::elab::lower_expr::lower_expr_iter;
use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::lower_gen::unpacked::int_const_fact;
use crate::gen_check::IndexedDefKey;

pub(super) struct Ring2Build<'a> {
    pub(super) plan_key: IndexedDefKey,
    pub(super) def_id: DefId,
    pub(super) name: SymId,
    pub(super) elem_ty: ZirType,
    pub(super) value: ExprId,
    pub(super) span: Span,
    pub(super) axis0: DenseAxisPlan,
    pub(super) axis1: DenseAxisPlan,
    pub(super) i_sym: SymId,
    pub(super) i_span: Span,
    pub(super) j_sym: SymId,
    pub(super) j_span: Span,
    pub(super) row0_bounds: &'a [Ring2Row0Boundary],
    pub(super) col_bounds: &'a [Ring2ColBoundary],
    pub(super) needs_last_col: bool,
    pub(super) outer_max_lag: u32,
}

/// Lowers a lag-1 2D family with final-row/col reads using two ping-pong rows (`W6`).
pub(super) fn lower_ring2_family(
    ctx: &mut ZirLowerer<'_>,
    b: &Ring2Build<'_>,
) -> Result<(), ElabError> {
    let parent = ctx.cur_region;
    let hi0_v = lower_axis_hi(ctx, b.axis0, b.span)?;
    let hi1_v = lower_axis_hi(ctx, b.axis1, b.span)?;
    let (stride_v, stride_max) =
        emit_axis_len(ctx, parent, b.axis1.lo, hi1_v, b.axis1.hi_max, b.span);
    let row_fact = EdgeFact::typed(ZirType::Array(Box::new(b.elem_ty.clone())));
    let dummy = emit_dummy_elem(ctx, parent, &b.elem_ty, b.span);
    let mut row0 = emit_prefill_array(
        ctx,
        parent,
        stride_v,
        Some(stride_max),
        dummy,
        &row_fact,
        b.span,
    );
    for rb in b.row0_bounds {
        row0 = apply_ring2_row0_boundary(ctx, row0, rb, b.axis1, &row_fact)?;
    }
    let scratch_row = emit_prefill_array(
        ctx,
        parent,
        stride_v,
        Some(stride_max),
        dummy,
        &row_fact,
        b.span,
    );
    let last_col_idx = emit_offset_idx(ctx, parent, hi1_v, b.axis1.lo, b.axis1.hi_max, b.span);
    let init_col = if b.needs_last_col {
        let c0 = ctx.emit_prim(
            parent,
            PrimOp::ArrayGet,
            &[row0, last_col_idx],
            EdgeFact::typed(b.elem_ty.clone()),
            b.span,
        );
        Some(ctx.emit_prim(parent, PrimOp::ArrayMake, &[c0], row_fact.clone(), b.span))
    } else {
        None
    };

    let (final_row, last_col) = emit_ring2_outer_gamma(
        ctx,
        b,
        (hi0_v, hi1_v, last_col_idx, &row_fact),
        (row0, scratch_row, init_col),
    )?;
    ctx.dense_families.insert(
        b.def_id,
        DenseFamilyEntry::PostRing2 {
            lo0: b.axis0.lo,
            hi0_spec: b.axis0.hi_spec,
            hi0_v,
            hi0_max: b.axis0.hi_max,
            lo1: b.axis1.lo,
            hi1_spec: b.axis1.hi_spec,
            hi1_v,
            hi1_max: b.axis1.hi_max,
            final_row,
            last_col,
        },
    );
    ctx.bind_local(b.def_id, Some(b.name), final_row);
    let exact_outer = match b.axis0.hi_spec {
        HiSpec::Const(c) => {
            u64::try_from(c.saturating_sub(b.axis0.main_lo).saturating_add(1).max(0)).ok()
        }
        HiSpec::Def { .. } => None,
    };
    attach_family_theta_plan(
        ctx,
        b.plan_key,
        b.name,
        row_fact.ty,
        ThetaRetentionSpec::FixedRing(2),
        b.outer_max_lag.max(1),
        exact_outer,
        b.span,
    );
    Ok(())
}

fn emit_ring2_outer_gamma(
    ctx: &mut ZirLowerer<'_>,
    b: &Ring2Build<'_>,
    vals: (ValueId, ValueId, ValueId, &EdgeFact),
    inits: (ValueId, ValueId, Option<ValueId>),
) -> Result<(ValueId, Option<ValueId>), ElabError> {
    let (hi0_v, hi1_v, last_col_idx, row_fact) = vals;
    let (row0, scratch_row, init_col) = inits;
    let parent = ctx.cur_region;
    let i_fact = bounded_int_fact(b.axis0.main_lo, b.axis0.hi_max.saturating_add(1));
    let lo0_v = ctx.emit_const(
        parent,
        ConstVal::Int(Int::from(b.axis0.main_lo)),
        i_fact.clone(),
        b.span,
    );
    let enter = ctx.emit_prim(
        parent,
        PrimOp::Le,
        &[lo0_v, hi0_v],
        EdgeFact::typed(ZirType::Bool),
        b.span,
    );
    let mut fwd = vec![row0, scratch_row];
    let mut fwd_specs = vec![
        ParamSpec::new(row_fact.clone()),
        ParamSpec::new(row_fact.clone()),
    ];
    let mut out_facts = vec![row_fact.clone()];
    if let Some(ic) = init_col {
        fwd.push(ic);
        fwd_specs.push(ParamSpec::new(row_fact.clone()));
        out_facts.push(row_fact.clone());
    }
    let (br_zero, pz) = ctx.create_region(RegionKind::GammaBranch, &fwd_specs);
    let zres = if b.needs_last_col {
        vec![pz[0], pz[2]]
    } else {
        vec![pz[0]]
    };
    ctx.set_region_results(br_zero, &zres);
    let (br_run, pr) = ctx.create_region(RegionKind::GammaBranch, &fwd_specs);
    emit_ring2_outer_theta(
        ctx,
        b,
        br_run,
        &pr,
        (lo0_v, hi0_v, hi1_v, last_col_idx, &i_fact, row_fact),
    )?;
    ctx.cur_region = parent;
    let g = ctx
        .builder
        .emit_gamma(parent, enter, &fwd, &[br_zero, br_run], &out_facts, b.span);
    let gouts = ctx.try_zir(g, (zed_zir::NodeId(0), Vec::new())).1;
    Ok((gouts[0], b.needs_last_col.then(|| gouts[1])))
}

fn emit_ring2_outer_theta(
    ctx: &mut ZirLowerer<'_>,
    b: &Ring2Build<'_>,
    br_run: RegionId,
    pr: &[ValueId],
    cfg: (ValueId, ValueId, ValueId, ValueId, &EdgeFact, &EdgeFact),
) -> Result<(), ElabError> {
    let (lo0_v, hi0_v, hi1_v, last_col_idx, i_fact, row_fact) = cfg;
    let j_fact = bounded_int_fact(b.axis1.main_lo, b.axis1.hi_max.saturating_add(1));
    let mut t_specs = vec![
        ParamSpec::named(b.i_sym, i_fact.clone()),
        ParamSpec::new(row_fact.clone()),
        ParamSpec::new(row_fact.clone()),
    ];
    let mut t_out = vec![i_fact.clone(), row_fact.clone(), row_fact.clone()];
    if b.needs_last_col {
        t_specs.push(ParamSpec::new(row_fact.clone()));
        t_out.push(row_fact.clone());
    }
    let (obody, tp) = ctx.create_region(RegionKind::ThetaBody, &t_specs);
    ctx.cur_region = obody;
    let i_mark = ctx.mark_scope();
    if let Some(&i_def) = ctx.binder_defs.get(&(b.i_sym, b.i_span)) {
        ctx.bind_local(i_def, Some(b.i_sym), tp[0]);
    }
    let mut cur_row = tp[2];
    for cb in b.col_bounds {
        let cb_mark = ctx.mark_scope();
        if let Some(&cb_def) = ctx.binder_defs.get(&(cb.row_sym, cb.row_span)) {
            ctx.bind_local(cb_def, Some(cb.row_sym), tp[0]);
        }
        let bv = lower_expr_iter(ctx, cb.value)?;
        ctx.rollback_scope(cb_mark);
        let c_idx = ctx.emit_const(
            obody,
            ConstVal::Int(Int::from(cb.col_const - b.axis1.lo)),
            int_const_fact(cb.col_const - b.axis1.lo),
            cb.span,
        );
        cur_row = ctx.emit_prim(
            obody,
            PrimOp::ArraySet,
            &[cur_row, c_idx, bv],
            row_fact.clone(),
            cb.span,
        );
    }
    cur_row = emit_ring2_inner_j_loop(ctx, b, (&j_fact, hi1_v, row_fact), (tp[1], cur_row))?;
    ctx.rollback_scope(i_mark);
    let one = ctx.emit_const(
        obody,
        ConstVal::Int(Int::from(1)),
        int_const_fact(1),
        b.span,
    );
    let next_i = ctx.emit_prim(obody, PrimOp::Add, &[tp[0], one], i_fact.clone(), b.span);
    let cont_i = ctx.emit_prim(
        obody,
        PrimOp::Le,
        &[next_i, hi0_v],
        EdgeFact::typed(ZirType::Bool),
        b.span,
    );
    let mut ores = vec![cont_i, next_i, cur_row, tp[1]];
    if b.needs_last_col {
        let ci = ctx.emit_prim(
            obody,
            PrimOp::ArrayGet,
            &[cur_row, last_col_idx],
            EdgeFact::typed(b.elem_ty.clone()),
            b.span,
        );
        let ncol = ctx.emit_prim(
            obody,
            PrimOp::ArrayPush,
            &[tp[3], ci],
            row_fact.clone(),
            b.span,
        );
        ores.push(ncol);
    }
    ctx.set_region_results(obody, &ores);
    let mut t_in = vec![lo0_v, pr[0], pr[1]];
    if b.needs_last_col {
        t_in.push(pr[2]);
    }
    let th = ctx.builder.emit_theta(br_run, obody, &t_in, &t_out, b.span);
    let touts = ctx.try_zir(th, (zed_zir::NodeId(0), Vec::new())).1;
    let rres = if b.needs_last_col {
        vec![touts[1], touts[3]]
    } else {
        vec![touts[1]]
    };
    ctx.set_region_results(br_run, &rres);
    Ok(())
}

fn emit_ring2_1d_row_theta(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    (k_sym, lo_v, hi_v, k_fact): (SymId, ValueId, ValueId, &EdgeFact),
    (row, row_fact, span): (ValueId, &EdgeFact, Span),
    body: impl FnOnce(&mut ZirLowerer<'_>, RegionId, ValueId, ValueId) -> Result<ValueId, ElabError>,
) -> Result<ValueId, ElabError> {
    let enter = ctx.emit_prim(
        reg,
        PrimOp::Le,
        &[lo_v, hi_v],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    let (br_z, pz) =
        ctx.create_region(RegionKind::GammaBranch, &[ParamSpec::new(row_fact.clone())]);
    ctx.set_region_results(br_z, &[pz[0]]);
    let (br_r, pr) =
        ctx.create_region(RegionKind::GammaBranch, &[ParamSpec::new(row_fact.clone())]);
    let specs = [
        ParamSpec::named(k_sym, k_fact.clone()),
        ParamSpec::new(row_fact.clone()),
    ];
    let (tbody, tp) = ctx.create_region(RegionKind::ThetaBody, &specs);
    ctx.cur_region = tbody;
    let next_r = body(ctx, tbody, tp[0], tp[1])?;
    let one = ctx.emit_const(tbody, ConstVal::Int(Int::from(1)), int_const_fact(1), span);
    let next_k = ctx.emit_prim(tbody, PrimOp::Add, &[tp[0], one], k_fact.clone(), span);
    let cont = ctx.emit_prim(
        tbody,
        PrimOp::Le,
        &[next_k, hi_v],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    ctx.set_region_results(tbody, &[cont, next_k, next_r]);
    let th = ctx.builder.emit_theta(
        br_r,
        tbody,
        &[lo_v, pr[0]],
        &[k_fact.clone(), row_fact.clone()],
        span,
    );
    let touts = ctx.try_zir(th, (zed_zir::NodeId(0), Vec::new())).1;
    ctx.set_region_results(br_r, &[touts.get(1).copied().unwrap_or(pr[0])]);
    ctx.cur_region = reg;
    Ok(ctx.emit_gamma(reg, enter, &[row], &[br_z, br_r], row_fact, span))
}

fn emit_ring2_inner_j_loop(
    ctx: &mut ZirLowerer<'_>,
    b: &Ring2Build<'_>,
    cfg: (&EdgeFact, ValueId, &EdgeFact),
    rows: (ValueId, ValueId),
) -> Result<ValueId, ElabError> {
    let (j_fact, hi1_v, row_fact) = cfg;
    let (prev_row, cur_row) = rows;
    let obody = ctx.cur_region;
    let lo1_v = ctx.emit_const(
        obody,
        ConstVal::Int(Int::from(b.axis1.main_lo)),
        j_fact.clone(),
        b.span,
    );
    emit_ring2_1d_row_theta(
        ctx,
        obody,
        (b.j_sym, lo1_v, hi1_v, j_fact),
        (cur_row, row_fact, b.span),
        |c, ibody, p_j, p_cur| {
            let j_mark = c.mark_scope();
            if let Some(&j_def) = c.binder_defs.get(&(b.j_sym, b.j_span)) {
                c.bind_local(j_def, Some(b.j_sym), p_j);
            }
            c.dense_families.insert(
                b.def_id,
                DenseFamilyEntry::RecRing2 {
                    i_sym: b.i_sym,
                    prev_row,
                    cur_row: p_cur,
                    lo1: b.axis1.lo,
                    hi1_max: b.axis1.hi_max,
                },
            );
            let rhs = lower_expr_iter(c, b.value);
            let _ = c.dense_families.remove(&b.def_id);
            c.rollback_scope(j_mark);
            let j_idx = emit_offset_idx(c, ibody, p_j, b.axis1.lo, b.axis1.hi_max, b.span);
            Ok(c.emit_prim(
                ibody,
                PrimOp::ArraySet,
                &[p_cur, j_idx, rhs?],
                row_fact.clone(),
                b.span,
            ))
        },
    )
}

fn apply_ring2_row0_boundary(
    ctx: &mut ZirLowerer<'_>,
    row0: ValueId,
    rb: &Ring2Row0Boundary,
    axis1: DenseAxisPlan,
    row_fact: &EdgeFact,
) -> Result<ValueId, ElabError> {
    let reg = ctx.cur_region;
    match rb.col_key {
        IndexKey::Expr { expr, .. } => {
            let (kv, vv) = (lower_expr_iter(ctx, expr)?, lower_expr_iter(ctx, rb.value)?);
            let idx = emit_offset_idx(ctx, reg, kv, axis1.lo, axis1.hi_max, rb.span);
            Ok(ctx.emit_prim(
                reg,
                PrimOp::ArraySet,
                &[row0, idx, vv],
                row_fact.clone(),
                rb.span,
            ))
        }
        IndexKey::Bound {
            name: k_sym,
            iter,
            span: k_span,
        } => {
            let (lo_v, hi_v) = lower_zir_range_bounds(ctx, iter, k_span)?;
            let k_fact = match ctx.binder_defs.get(&(k_sym, k_span)) {
                Some(&d) => {
                    widen_axis_step_fact(ctx.builder.module(), lo_v, &ctx.def_fact(d), false)
                }
                None => EdgeFact::typed(ZirType::Int),
            };
            emit_ring2_1d_row_theta(
                ctx,
                reg,
                (k_sym, lo_v, hi_v, &k_fact),
                (row0, row_fact, rb.span),
                |c, tbody, p_k, p_r| {
                    let mark = c.mark_scope();
                    if let Some(&k_def) = c.binder_defs.get(&(k_sym, k_span)) {
                        c.bind_local(k_def, Some(k_sym), p_k);
                    }
                    let vv = lower_expr_iter(c, rb.value)?;
                    c.rollback_scope(mark);
                    let idx = emit_offset_idx(c, tbody, p_k, axis1.lo, axis1.hi_max, rb.span);
                    Ok(c.emit_prim(
                        tbody,
                        PrimOp::ArraySet,
                        &[p_r, idx, vv],
                        row_fact.clone(),
                        rb.span,
                    ))
                },
            )
        }
    }
}
