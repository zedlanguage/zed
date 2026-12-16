//! ZIR lowering for Wave Q2 witness searches, uniqueness, `.foldr`,
//! `.reduce`, and `.toArray` (`design/03-03 §3.4.1`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, NodeId, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirType,
};

use crate::coll_search::{CollKeyKind, CollSearchOp, SearchKind};
use crate::elab::lower_expr_step::ZirLowerer;

use super::extrema::{emit_zir_extrema_by, emit_zir_min_max_pair, emit_zir_minmax_elem};
use super::reducers::{emit_zir_foldr, emit_zir_reduce1, emit_zir_reduce2};
use super::topk::emit_zir_top_bottom_k;
use super::{bool_f, emit_int, guard_non_atom, int_f};

/// Emits canonical RVSDG ZIR for every Wave Q2 [`CollSearchOp`].
pub(crate) fn emit_zir_search_op(
    ctx: &mut ZirLowerer<'_>,
    op: CollSearchOp,
    args: &[ValueId],
    fact: &EdgeFact,
    ct: bool,
    span: Span,
) -> ValueId {
    match op.kind {
        SearchKind::Find
        | SearchKind::FindLast
        | SearchKind::FindAny
        | SearchKind::FindKey
        | SearchKind::FindEntry
        | SearchKind::FindMap => emit_zir_witness_search(ctx, op, args[0], args[1], fact, ct, span),
        SearchKind::Only => emit_zir_only_zero(ctx, args[0], fact, span),
        SearchKind::OnlyPred => emit_zir_only_pred(ctx, op, args[0], args[1], fact, ct, span),
        SearchKind::Min | SearchKind::Max => {
            emit_zir_minmax_elem(ctx, op.kind == SearchKind::Min, args[0], fact, span)
        }
        SearchKind::MinMax => emit_zir_min_max_pair(ctx, args[0], fact, span),
        SearchKind::MinBy | SearchKind::MaxBy | SearchKind::ArgMin | SearchKind::ArgMax => {
            emit_zir_extrema_by(ctx, op, args[0], args[1], fact, span)
        }
        SearchKind::TopK | SearchKind::BottomK => {
            let by_fn = op.has_by.then(|| args[2]);
            emit_zir_top_bottom_k(ctx, op, args[0], args[1], by_fn, fact, span)
        }
        SearchKind::Foldr => emit_zir_foldr(ctx, args[0], args[1], args[2], fact, span),
        SearchKind::Reduce2 => emit_zir_reduce2(ctx, args[0], args[1], args[2], fact, span),
        SearchKind::Reduce1 => emit_zir_reduce1(ctx, args[0], args[1], fact, span),
        SearchKind::ToArray => guard_non_atom(ctx, ctx.cur_region, args[0], fact, span, |c, br| {
            c.emit_prim(br, PrimOp::SeqOrderedValues, &[args[0]], fact.clone(), span)
        }),
    }
}

pub(super) fn emit_atom(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    name: &str,
    span: Span,
) -> ValueId {
    let sym = ctx.interner.get(name).unwrap_or(SymId(0));
    ctx.emit_const(
        reg,
        ConstVal::Atom(sym),
        EdgeFact::typed(ZirType::Atom(Some(sym))),
        span,
    )
}

pub(super) fn extract_kv(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    coll: ValueId,
    key_kind: CollKeyKind,
    span: Span,
) -> (Option<ValueId>, ValueId, ValueId) {
    let vals = ctx.emit_prim(
        reg,
        PrimOp::SeqOrderedValues,
        &[coll],
        EdgeFact::unknown(),
        span,
    );
    let keys = if key_kind == CollKeyKind::MapKeys {
        Some(ctx.emit_prim(reg, PrimOp::MapKeys, &[coll], EdgeFact::unknown(), span))
    } else {
        None
    };
    let len = ctx.emit_prim(reg, PrimOp::ArrayLen, &[vals], int_f(), span);
    (keys, vals, len)
}

pub(super) fn key_at(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    keys: Option<ValueId>,
    elem: ValueId,
    idx: ValueId,
    key_kind: CollKeyKind,
    span: Span,
) -> ValueId {
    match key_kind {
        CollKeyKind::Index => idx,
        CollKeyKind::SelfVal => elem,
        CollKeyKind::MapKeys => match keys {
            Some(ks) => ctx.emit_prim(reg, PrimOp::ArrayGet, &[ks, idx], EdgeFact::unknown(), span),
            None => idx,
        },
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "callback helper handles 1-arg and 2-arg (k, v) invocation uniformly"
)]
pub(super) fn call_cb(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    cb: ValueId,
    two_arg: bool,
    keys: Option<ValueId>,
    elem: ValueId,
    idx: ValueId,
    key_kind: CollKeyKind,
    out_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    if two_arg {
        let k = key_at(ctx, reg, keys, elem, idx, key_kind, span);
        ctx.emit_apply(reg, ApplyTarget::Indirect, &[cb, k, elem], out_fact, span)
    } else {
        ctx.emit_apply(reg, ApplyTarget::Indirect, &[cb, elem], out_fact, span)
    }
}

fn emit_zir_witness_search(
    ctx: &mut ZirLowerer<'_>,
    op: CollSearchOp,
    coll: ValueId,
    cb: ValueId,
    fact: &EdgeFact,
    ct: bool,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    let reverse = op.kind == SearchKind::FindLast && !ct;
    guard_non_atom(ctx, reg, coll, fact, span, |c, br0| {
        guard_non_atom(c, br0, cb, fact, span, |c1, br| {
            let (keys, vals, len) = extract_kv(c1, br, coll, op.key_kind, span);
            let zero = emit_int(c1, br, 0, span);
            let has_any = c1.emit_prim(br, PrimOp::Lt, &[zero, len], bool_f(), span);
            let none_v = emit_atom(c1, br, "none", span);
            let (br_empty, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            c1.set_region_results(br_empty, &[none_v]);

            let (br_run, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            let init_idx = if reverse {
                let one = emit_int(c1, br_run, 1, span);
                c1.emit_prim(br_run, PrimOp::Sub, &[len, one], int_f(), span)
            } else {
                zero
            };
            let res_v = emit_witness_theta(
                c1, br_run, op, ct, reverse, cb, keys, vals, len, init_idx, none_v, fact, span,
            );
            c1.set_region_results(br_run, &[res_v]);
            c1.emit_gamma(br, has_any, &[], &[br_empty, br_run], fact, span)
        })
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "witness search theta loop threads mode, ct flag, direction, callback, kv arrays, and fact"
)]
fn emit_witness_theta(
    c1: &mut ZirLowerer<'_>,
    br_run: RegionId,
    op: CollSearchOp,
    ct: bool,
    reverse: bool,
    cb: ValueId,
    keys: Option<ValueId>,
    vals: ValueId,
    len: ValueId,
    init_idx: ValueId,
    none_v: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let overwrite_on_match = op.kind == SearchKind::FindLast && ct;
    let init_found = c1.emit_const(br_run, ConstVal::Bool(false), bool_f(), span);
    let (th, tp) = c1.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(bool_f()),
            ParamSpec::new(fact.clone()),
        ],
    );
    let (idx, found, cur_out) = (tp[0], tp[1], tp[2]);
    let elem = c1.emit_prim(
        th,
        PrimOp::ArrayGet,
        &[vals, idx],
        EdgeFact::unknown(),
        span,
    );
    let (matched, cand_val) = eval_witness_cand(c1, th, op, cb, keys, elem, idx, span);
    let take_cand = if overwrite_on_match {
        matched
    } else {
        let not_found = c1.emit_prim(th, PrimOp::Not, &[found], bool_f(), span);
        c1.emit_prim(th, PrimOp::And, &[not_found, matched], bool_f(), span)
    };
    let (br_keep, _) = c1.create_region(RegionKind::GammaBranch, &[]);
    c1.set_region_results(br_keep, &[cur_out]);
    let (br_take, _) = c1.create_region(RegionKind::GammaBranch, &[]);
    c1.set_region_results(br_take, &[cand_val]);
    let next_out = c1.emit_gamma(th, take_cand, &[], &[br_keep, br_take], fact, span);
    let next_found = c1.emit_prim(th, PrimOp::Or, &[found, matched], bool_f(), span);
    let one_t = emit_int(c1, th, 1, span);
    let (next_idx, in_bounds) = if reverse {
        let ni = c1.emit_prim(th, PrimOp::Sub, &[idx, one_t], int_f(), span);
        let zt = emit_int(c1, th, 0, span);
        let ib = c1.emit_prim(th, PrimOp::Ge, &[ni, zt], bool_f(), span);
        (ni, ib)
    } else {
        let ni = c1.emit_prim(th, PrimOp::Add, &[idx, one_t], int_f(), span);
        let ib = c1.emit_prim(th, PrimOp::Lt, &[ni, len], bool_f(), span);
        (ni, ib)
    };
    let cont = if ct {
        in_bounds
    } else {
        let not_nf = c1.emit_prim(th, PrimOp::Not, &[next_found], bool_f(), span);
        c1.emit_prim(th, PrimOp::And, &[not_nf, in_bounds], bool_f(), span)
    };
    c1.set_region_results(th, &[cont, next_idx, next_found, next_out]);
    let th_res = c1.builder.emit_theta(
        br_run,
        th,
        &[init_idx, init_found, none_v],
        &[int_f(), bool_f(), fact.clone()],
        span,
    );
    c1.try_zir(th_res, (NodeId(0), Vec::new()))
        .1
        .get(2)
        .copied()
        .unwrap_or(none_v)
}

#[expect(
    clippy::too_many_arguments,
    reason = "evaluates predicate/mapper callback and constructs witness candidate value"
)]
fn eval_witness_cand(
    c1: &mut ZirLowerer<'_>,
    th: RegionId,
    op: CollSearchOp,
    cb: ValueId,
    keys: Option<ValueId>,
    elem: ValueId,
    idx: ValueId,
    span: Span,
) -> (ValueId, ValueId) {
    if op.kind == SearchKind::FindMap {
        let mapped = call_cb(
            c1,
            th,
            cb,
            op.two_arg,
            keys,
            elem,
            idx,
            op.key_kind,
            &EdgeFact::unknown(),
            span,
        );
        let none_sym = c1.interner.get("none").unwrap_or(SymId(0));
        let is_none = c1.emit_prim(th, PrimOp::AtomIs(none_sym), &[mapped], bool_f(), span);
        let is_some = c1.emit_prim(th, PrimOp::Not, &[is_none], bool_f(), span);
        (is_some, mapped)
    } else {
        let pred = call_cb(
            c1,
            th,
            cb,
            op.two_arg,
            keys,
            elem,
            idx,
            op.key_kind,
            &bool_f(),
            span,
        );
        let cand = match op.kind {
            SearchKind::FindKey => key_at(c1, th, keys, elem, idx, op.key_kind, span),
            SearchKind::FindEntry => {
                let k = key_at(c1, th, keys, elem, idx, op.key_kind, span);
                c1.emit_prim(th, PrimOp::TupleMake, &[k, elem], EdgeFact::unknown(), span)
            }
            _ => elem,
        };
        (pred, cand)
    }
}

fn emit_zir_only_zero(
    ctx: &mut ZirLowerer<'_>,
    coll: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    guard_non_atom(ctx, reg, coll, fact, span, |c, br| {
        let vals = c.emit_prim(
            br,
            PrimOp::SeqOrderedValues,
            &[coll],
            EdgeFact::unknown(),
            span,
        );
        let len = c.emit_prim(br, PrimOp::ArrayLen, &[vals], int_f(), span);
        let zero = emit_int(c, br, 0, span);
        let one = emit_int(c, br, 1, span);
        let is_empty = c.emit_prim(br, PrimOp::Eq, &[len, zero], bool_f(), span);
        let (br_non, _) = c.create_region(RegionKind::GammaBranch, &[]);
        let is_one = c.emit_prim(br_non, PrimOp::Eq, &[len, one], bool_f(), span);
        let (br_mult, _) = c.create_region(RegionKind::GammaBranch, &[]);
        let mult_v = emit_atom(c, br_mult, "multiple", span);
        c.set_region_results(br_mult, &[mult_v]);
        let (br_one, _) = c.create_region(RegionKind::GammaBranch, &[]);
        let sole = c.emit_prim(br_one, PrimOp::ArrayGet, &[vals, zero], fact.clone(), span);
        c.set_region_results(br_one, &[sole]);
        let non_res = c.emit_gamma(br_non, is_one, &[], &[br_mult, br_one], fact, span);
        c.set_region_results(br_non, &[non_res]);
        let (br_emp, _) = c.create_region(RegionKind::GammaBranch, &[]);
        let emp_v = emit_atom(c, br_emp, "empty", span);
        c.set_region_results(br_emp, &[emp_v]);
        c.emit_gamma(br, is_empty, &[], &[br_non, br_emp], fact, span)
    })
}

fn emit_zir_only_pred(
    ctx: &mut ZirLowerer<'_>,
    op: CollSearchOp,
    coll: ValueId,
    cb: ValueId,
    fact: &EdgeFact,
    ct: bool,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    guard_non_atom(ctx, reg, coll, fact, span, |c, br0| {
        guard_non_atom(c, br0, cb, fact, span, |c1, br| {
            let (keys, vals, len) = extract_kv(c1, br, coll, op.key_kind, span);
            let zero = emit_int(c1, br, 0, span);
            let has_any = c1.emit_prim(br, PrimOp::Lt, &[zero, len], bool_f(), span);
            let none_v = emit_atom(c1, br, "none", span);
            let (br_empty, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            c1.set_region_results(br_empty, &[none_v]);
            let (br_run, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            let res_v = emit_only_pred_theta(
                c1, br_run, op, ct, cb, keys, vals, len, zero, none_v, fact, span,
            );
            c1.set_region_results(br_run, &[res_v]);
            c1.emit_gamma(br, has_any, &[], &[br_empty, br_run], fact, span)
        })
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "only(pred) theta loop threads op, ct flag, callback, kv arrays, seed values, and fact"
)]
fn emit_only_pred_theta(
    c1: &mut ZirLowerer<'_>,
    br_run: RegionId,
    op: CollSearchOp,
    ct: bool,
    cb: ValueId,
    keys: Option<ValueId>,
    vals: ValueId,
    len: ValueId,
    zero: ValueId,
    none_v: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let (th, tp) = c1.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(int_f()),
            ParamSpec::new(fact.clone()),
        ],
    );
    let (idx, cnt, cur_out) = (tp[0], tp[1], tp[2]);
    let elem = c1.emit_prim(
        th,
        PrimOp::ArrayGet,
        &[vals, idx],
        EdgeFact::unknown(),
        span,
    );
    let pred = call_cb(
        c1,
        th,
        cb,
        op.two_arg,
        keys,
        elem,
        idx,
        op.key_kind,
        &bool_f(),
        span,
    );
    let one_t = emit_int(c1, th, 1, span);
    let zero_t = emit_int(c1, th, 0, span);
    let two_t = emit_int(c1, th, 2, span);
    let (br_no, _) = c1.create_region(RegionKind::GammaBranch, &[]);
    c1.set_region_results(br_no, &[cnt]);
    let (br_yes, _) = c1.create_region(RegionKind::GammaBranch, &[]);
    let inc = c1.emit_prim(br_yes, PrimOp::Add, &[cnt, one_t], int_f(), span);
    c1.set_region_results(br_yes, &[inc]);
    let next_cnt = c1.emit_gamma(th, pred, &[], &[br_no, br_yes], &int_f(), span);

    let (br_keep, _) = c1.create_region(RegionKind::GammaBranch, &[]);
    c1.set_region_results(br_keep, &[cur_out]);
    let (br_upd, _) = c1.create_region(RegionKind::GammaBranch, &[]);
    let is_first = c1.emit_prim(br_upd, PrimOp::Eq, &[cnt, zero_t], bool_f(), span);
    let (br_mult, _) = c1.create_region(RegionKind::GammaBranch, &[]);
    let mv = emit_atom(c1, br_mult, "multiple", span);
    c1.set_region_results(br_mult, &[mv]);
    let (br_fst, _) = c1.create_region(RegionKind::GammaBranch, &[]);
    c1.set_region_results(br_fst, &[elem]);
    let upd_v = c1.emit_gamma(br_upd, is_first, &[], &[br_mult, br_fst], fact, span);
    c1.set_region_results(br_upd, &[upd_v]);
    let next_out = c1.emit_gamma(th, pred, &[], &[br_keep, br_upd], fact, span);

    let next_idx = c1.emit_prim(th, PrimOp::Add, &[idx, one_t], int_f(), span);
    let in_b = c1.emit_prim(th, PrimOp::Lt, &[next_idx, len], bool_f(), span);
    let cont = if ct {
        in_b
    } else {
        let lt2 = c1.emit_prim(th, PrimOp::Lt, &[next_cnt, two_t], bool_f(), span);
        c1.emit_prim(th, PrimOp::And, &[lt2, in_b], bool_f(), span)
    };
    c1.set_region_results(th, &[cont, next_idx, next_cnt, next_out]);
    let th_res = c1.builder.emit_theta(
        br_run,
        th,
        &[zero, zero, none_v],
        &[int_f(), int_f(), fact.clone()],
        span,
    );
    c1.try_zir(th_res, (NodeId(0), Vec::new()))
        .1
        .get(2)
        .copied()
        .unwrap_or(none_v)
}
