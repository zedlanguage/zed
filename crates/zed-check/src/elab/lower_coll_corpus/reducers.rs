//! ZIR lowering for Wave Q2 stubbed reducers (`.foldr`, `.reduce(op, init)`, `.reduce(op)`).

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_zir::{
    ApplyTarget, EdgeFact, NodeId, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType,
};

use crate::elab::lower_expr_step::ZirLowerer;

use super::search::emit_atom;
use super::{bool_f, emit_int, guard_non_atom, int_f};

pub(super) fn is_direct_array_ty(ty: &ZirType) -> bool {
    match ty {
        ZirType::Array(_) => true,
        ZirType::Union(members) => {
            members.iter().any(|m| matches!(m, ZirType::Array(_)))
                && members
                    .iter()
                    .all(|m| matches!(m, ZirType::Array(_) | ZirType::Atom(_)))
        }
        _ => false,
    }
}

pub(super) fn fn_returns_direct_array(ty: &ZirType) -> bool {
    matches!(
        ty,
        ZirType::Function { results, .. }
            if results.len() == 1 && is_direct_array_ty(&results[0])
    )
}

pub(super) fn fn_returns_non_atom_array(ty: &ZirType) -> bool {
    matches!(
        ty,
        ZirType::Function { results, .. }
            if results.len() == 1 && matches!(results[0], ZirType::Array(_))
    )
}

pub(super) fn maybe_seq_ordered_values(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    coll: ValueId,
    fallback_fact: EdgeFact,
    span: Span,
) -> ValueId {
    if ctx
        .builder
        .module()
        .edge_fact(coll)
        .is_some_and(|f| is_direct_array_ty(&f.ty))
    {
        coll
    } else {
        ctx.emit_prim(reg, PrimOp::SeqOrderedValues, &[coll], fallback_fact, span)
    }
}

pub(super) fn emit_zir_foldr(
    ctx: &mut ZirLowerer<'_>,
    coll: ValueId,
    init: ValueId,
    step_fn: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    guard_non_atom(ctx, reg, coll, fact, span, |c, br0| {
        guard_non_atom(c, br0, step_fn, fact, span, |c1, br| {
            let vals = maybe_seq_ordered_values(c1, br, coll, EdgeFact::unknown(), span);
            let len = c1.emit_prim(br, PrimOp::ArrayLen, &[vals], int_f(), span);
            let zero = emit_int(c1, br, 0, span);
            let has_any = c1.emit_prim(br, PrimOp::Lt, &[zero, len], bool_f(), span);
            let (br_skip, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            c1.set_region_results(br_skip, &[init]);
            let (br_run, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            let one = emit_int(c1, br_run, 1, span);
            let start = c1.emit_prim(br_run, PrimOp::Sub, &[len, one], int_f(), span);
            let (th, tp) = c1.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(int_f()), ParamSpec::new(fact.clone())],
            );
            let (idx, acc) = (tp[0], tp[1]);
            let elem = c1.emit_prim(
                th,
                PrimOp::ArrayGet,
                &[vals, idx],
                EdgeFact::unknown(),
                span,
            );
            let next_acc =
                c1.emit_apply(th, ApplyTarget::Indirect, &[step_fn, elem, acc], fact, span);
            let one_t = emit_int(c1, th, 1, span);
            let next_idx = c1.emit_prim(th, PrimOp::Sub, &[idx, one_t], int_f(), span);
            let zt = emit_int(c1, th, 0, span);
            let cont = c1.emit_prim(th, PrimOp::Ge, &[next_idx, zt], bool_f(), span);
            c1.set_region_results(th, &[cont, next_idx, next_acc]);
            let th_res =
                c1.builder
                    .emit_theta(br_run, th, &[start, init], &[int_f(), fact.clone()], span);
            let outs = c1.try_zir(th_res, (NodeId(0), Vec::new())).1;
            c1.set_region_results(br_run, &[outs.get(1).copied().unwrap_or(init)]);
            c1.emit_gamma(br, has_any, &[], &[br_skip, br_run], fact, span)
        })
    })
}

pub(super) fn emit_zir_reduce2(
    ctx: &mut ZirLowerer<'_>,
    coll: ValueId,
    op_fn: ValueId,
    init: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    guard_non_atom(ctx, reg, coll, fact, span, |c, br0| {
        guard_non_atom(c, br0, op_fn, fact, span, |c1, br| {
            let vals = maybe_seq_ordered_values(c1, br, coll, EdgeFact::unknown(), span);
            let len = c1.emit_prim(br, PrimOp::ArrayLen, &[vals], int_f(), span);
            super::emit_counted_theta(c1, br, len, init, fact, span, |c2, th, idx, acc| {
                let elem = c2.emit_prim(
                    th,
                    PrimOp::ArrayGet,
                    &[vals, idx],
                    EdgeFact::unknown(),
                    span,
                );
                c2.emit_apply(th, ApplyTarget::Indirect, &[op_fn, acc, elem], fact, span)
            })
        })
    })
}

pub(super) fn emit_zir_reduce1(
    ctx: &mut ZirLowerer<'_>,
    coll: ValueId,
    op_fn: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    guard_non_atom(ctx, reg, coll, fact, span, |c, br0| {
        guard_non_atom(c, br0, op_fn, fact, span, |c1, br| {
            let vals = maybe_seq_ordered_values(c1, br, coll, EdgeFact::unknown(), span);
            let len = c1.emit_prim(br, PrimOp::ArrayLen, &[vals], int_f(), span);
            let zero = emit_int(c1, br, 0, span);
            let has_any = c1.emit_prim(br, PrimOp::Lt, &[zero, len], bool_f(), span);
            let (br_emp, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            let emp = emit_atom(c1, br_emp, "empty", span);
            c1.set_region_results(br_emp, &[emp]);
            let (br_run, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            let first = c1.emit_prim(br_run, PrimOp::ArrayGet, &[vals, zero], fact.clone(), span);
            let one = emit_int(c1, br_run, 1, span);
            let rem = c1.emit_prim(br_run, PrimOp::Sub, &[len, one], int_f(), span);
            let out =
                super::emit_counted_theta(c1, br_run, rem, first, fact, span, |c2, th, i, acc| {
                    let one_t = emit_int(c2, th, 1, span);
                    let pos = c2.emit_prim(th, PrimOp::Add, &[i, one_t], int_f(), span);
                    let el = c2.emit_prim(
                        th,
                        PrimOp::ArrayGet,
                        &[vals, pos],
                        EdgeFact::unknown(),
                        span,
                    );
                    c2.emit_apply(th, ApplyTarget::Indirect, &[op_fn, acc, el], fact, span)
                });
            c1.set_region_results(br_run, &[out]);
            c1.emit_gamma(br, has_any, &[], &[br_emp, br_run], fact, span)
        })
    })
}
