//! Shared ZIR array prefill, axis bound, and dense index arithmetic helpers backing
//! [`super::indexed_dense`], [`super::indexed_dense_plan`], [`super::indexed_dense_read`],
//! and [`super::indexed_dense_ring`].

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ParamSpec, PrimOp, RegionId, RegionKind,
    ValueId, ZirType,
};

use super::indexed_dense_plan::DenseAxisPlan;
use crate::elab::ElabError;
use crate::elab::lower_expr::lower_expr_iter;
use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::lower_gen::unpacked::int_const_fact;

/// Builds an `EdgeFact` for an integer axis with closed bounds `[lo..=hi]` when safe for `i64`.
#[must_use]
pub(crate) fn bounded_int_fact(lo: i64, hi: i64) -> EdgeFact {
    let eff_hi = if hi <= lo { lo.saturating_add(1) } else { hi };
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(eff_hi),
    )))
}

/// Widens a bound-key `DefId`'s `EdgeFact` by one step in `descending` direction
/// so both `p_i` and `next_i` remain unboxed `i64` without singleton folding (`W3`).
/// Falls back to bare `ZirType::Int` if `init_v` itself requires RC so `Theta`
/// input and parameter ownership modes always agree.
#[must_use]
pub(crate) fn widen_axis_step_fact(
    module: &zed_zir::ZirModule,
    init_v: ValueId,
    base: &EdgeFact,
    descending: bool,
) -> EdgeFact {
    if module.edge_fact(init_v).is_none_or(EdgeFact::needs_rc) {
        return EdgeFact::typed(ZirType::Int);
    }
    let Some(iv) = base.domain.as_ref().and_then(|d| d.interval.as_ref()) else {
        return EdgeFact::typed(ZirType::Int);
    };
    let (Some(lo), Some(hi)) = (
        iv.lo.as_ref().and_then(Int::to_i64),
        iv.hi.as_ref().and_then(Int::to_i64),
    ) else {
        return EdgeFact::typed(ZirType::Int);
    };
    if lo < i64::MIN + 2 || hi > i64::MAX - 2 || lo > hi {
        return EdgeFact::typed(ZirType::Int);
    }
    let (nlo, nhi) = if descending {
        ((lo - 1).min(hi - 1), hi)
    } else {
        (lo, (hi + 1).max(lo + 1))
    };
    bounded_int_fact(nlo, nhi)
}

pub(super) fn lower_axis_hi(
    ctx: &mut ZirLowerer<'_>,
    ax: DenseAxisPlan,
    span: Span,
) -> Result<ValueId, ElabError> {
    let raw = lower_expr_iter(ctx, ax.hi_expr)?;
    if !ax.hi_below {
        return Ok(raw);
    }
    let reg = ctx.cur_region;
    let one = ctx.emit_const(reg, ConstVal::Int(Int::from(1)), int_const_fact(1), span);
    let f = bounded_int_fact(ax.lo, ax.hi_max);
    Ok(ctx.emit_prim(reg, PrimOp::Sub, &[raw, one], f, span))
}

pub(super) fn emit_axis_len(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    lo: i64,
    hi_v: ValueId,
    hi_max: i64,
    span: Span,
) -> (ValueId, i64) {
    let len_max = hi_max.saturating_sub(lo).saturating_add(1);
    let off = 1i64.saturating_sub(lo);
    if off == 0 {
        return (hi_v, len_max);
    }
    let c = ctx.emit_const(
        reg,
        ConstVal::Int(Int::from(off)),
        int_const_fact(off),
        span,
    );
    let len_f = bounded_int_fact(1, len_max);
    let v = ctx.emit_prim(reg, PrimOp::Add, &[hi_v, c], len_f, span);
    (v, len_max)
}

pub(super) fn emit_prefill_array(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    len_v: ValueId,
    len_max: Option<i64>,
    fill_val: ValueId,
    arr_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let empty = ctx.emit_prim(reg, PrimOp::ArrayMake, &[], arr_fact.clone(), span);
    let idx_f = match len_max {
        Some(m) => bounded_int_fact(0, m.saturating_add(1)),
        None => EdgeFact::typed(ZirType::Int),
    };
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let z0 = ctx.emit_const(reg, ConstVal::Int(Int::from(0)), idx_f.clone(), span);
    let enter = ctx.emit_prim(reg, PrimOp::Lt, &[z0, len_v], bool_f.clone(), span);
    let (br_zero, pz) =
        ctx.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_fact.clone())]);
    ctx.set_region_results(br_zero, &[pz[0]]);
    let (br_run, pr) =
        ctx.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_fact.clone())]);
    let specs = [
        ParamSpec::new(idx_f.clone()),
        ParamSpec::new(arr_fact.clone()),
    ];
    let (tbody, tp) = ctx.create_region(RegionKind::ThetaBody, &specs);
    let next_a = ctx.emit_prim(
        tbody,
        PrimOp::ArrayPush,
        &[tp[1], fill_val],
        arr_fact.clone(),
        span,
    );
    let one = ctx.emit_const(tbody, ConstVal::Int(Int::from(1)), int_const_fact(1), span);
    let next_k = ctx.emit_prim(tbody, PrimOp::Add, &[tp[0], one], idx_f.clone(), span);
    let cont = ctx.emit_prim(tbody, PrimOp::Lt, &[next_k, len_v], bool_f, span);
    ctx.set_region_results(tbody, &[cont, next_k, next_a]);
    let th = ctx.builder.emit_theta(
        br_run,
        tbody,
        &[z0, pr[0]],
        &[idx_f, arr_fact.clone()],
        span,
    );
    let touts = ctx.try_zir(th, (zed_zir::NodeId(0), Vec::new())).1;
    ctx.set_region_results(br_run, &[touts.get(1).copied().unwrap_or(pr[0])]);
    ctx.emit_gamma(reg, enter, &[empty], &[br_zero, br_run], arr_fact, span)
}

pub(super) fn emit_dummy_elem(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    elem_ty: &ZirType,
    span: Span,
) -> ValueId {
    match elem_ty {
        ZirType::Int => ctx.emit_const(reg, ConstVal::Int(Int::from(0)), int_const_fact(0), span),
        ZirType::Bool => ctx.emit_const(
            reg,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            span,
        ),
        _ => ctx.emit_const(reg, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), span),
    }
}

pub(super) fn emit_offset_idx(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    k_v: ValueId,
    lo: i64,
    hi_max: i64,
    span: Span,
) -> ValueId {
    if lo == 0 {
        return k_v;
    }
    let lo_v = ctx.emit_const(reg, ConstVal::Int(Int::from(lo)), int_const_fact(lo), span);
    let unboxed = ctx
        .builder
        .module()
        .edge_fact(k_v)
        .is_some_and(|f| !f.needs_rc());
    let out_f = if unboxed {
        bounded_int_fact(0, hi_max.saturating_sub(lo).max(1))
    } else {
        EdgeFact::typed(ZirType::Int)
    };
    ctx.emit_prim(reg, PrimOp::Sub, &[k_v, lo_v], out_f, span)
}

pub(super) fn emit_flat_2d_idx(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    (r_v, c_v): (ValueId, ValueId),
    (lo0, lo1, stride_v, total_max): (i64, i64, ValueId, Option<i64>),
    span: Span,
) -> ValueId {
    let cap = total_max.unwrap_or(i64::MAX - 4);
    let r_off = emit_offset_idx(ctx, reg, r_v, lo0, cap, span);
    let c_off = emit_offset_idx(ctx, reg, c_v, lo1, cap, span);
    let both_unboxed = ctx
        .builder
        .module()
        .edge_fact(r_off)
        .is_some_and(|f| !f.needs_rc())
        && ctx
            .builder
            .module()
            .edge_fact(c_off)
            .is_some_and(|f| !f.needs_rc());
    let f = match (both_unboxed, total_max) {
        (true, Some(m)) => bounded_int_fact(0, m),
        _ => EdgeFact::typed(ZirType::Int),
    };
    let prod = ctx.emit_prim(reg, PrimOp::Mul, &[r_off, stride_v], f.clone(), span);
    ctx.emit_prim(reg, PrimOp::Add, &[prod, c_off], f, span)
}

pub(super) fn emit_checked_1d_get(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    arr: ValueId,
    k_v: ValueId,
    (lo, hi_v, hi_max): (i64, ValueId, i64),
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let ok = emit_in_range(ctx, reg, k_v, lo, hi_v, span);
    emit_checked_get_gamma(ctx, reg, ok, fact, span, |c, br_ok| {
        let idx = emit_offset_idx(c, br_ok, k_v, lo, hi_max, span);
        c.emit_prim(br_ok, PrimOp::ArrayGet, &[arr, idx], fact.clone(), span)
    })
}

pub(super) fn emit_checked_2d_get(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    buf: ValueId,
    (r_v, c_v): (ValueId, ValueId),
    (lo0, hi0_v, lo1, hi1_v, stride_v, total_max): (
        i64,
        ValueId,
        i64,
        ValueId,
        ValueId,
        Option<i64>,
    ),
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let ok0 = emit_in_range(ctx, reg, r_v, lo0, hi0_v, span);
    let ok1 = emit_in_range(ctx, reg, c_v, lo1, hi1_v, span);
    let ok = ctx.emit_prim(
        reg,
        PrimOp::And,
        &[ok0, ok1],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    emit_checked_get_gamma(ctx, reg, ok, fact, span, |c, br_ok| {
        let flat = emit_flat_2d_idx(c, br_ok, (r_v, c_v), (lo0, lo1, stride_v, total_max), span);
        c.emit_prim(br_ok, PrimOp::ArrayGet, &[buf, flat], fact.clone(), span)
    })
}

fn emit_in_range(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    k_v: ValueId,
    lo: i64,
    hi_v: ValueId,
    span: Span,
) -> ValueId {
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let lo_v = ctx.emit_const(reg, ConstVal::Int(Int::from(lo)), int_const_fact(lo), span);
    let ge = ctx.emit_prim(reg, PrimOp::Ge, &[k_v, lo_v], bool_f.clone(), span);
    let le = ctx.emit_prim(reg, PrimOp::Le, &[k_v, hi_v], bool_f.clone(), span);
    ctx.emit_prim(reg, PrimOp::And, &[ge, le], bool_f, span)
}

fn emit_checked_get_gamma(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    ok: ValueId,
    fact: &EdgeFact,
    span: Span,
    build_ok: impl FnOnce(&mut ZirLowerer<'_>, RegionId) -> ValueId,
) -> ValueId {
    let nf = ctx.interner.get("notFound").unwrap_or(SymId(0));
    let (br_oob, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let nf_v = ctx.emit_const(
        br_oob,
        ConstVal::Atom(nf),
        EdgeFact::typed(ZirType::Atom(Some(nf))),
        span,
    );
    ctx.set_region_results(br_oob, &[nf_v]);
    let (br_ok, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let got = build_ok(ctx, br_ok);
    ctx.set_region_results(br_ok, &[got]);
    ctx.emit_gamma(reg, ok, &[], &[br_oob, br_ok], fact, span)
}
