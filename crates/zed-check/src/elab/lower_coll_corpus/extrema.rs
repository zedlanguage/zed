//! ZIR lowering for Wave Q2 extrema operations (`.min`, `.max`, `.minMax`,
//! `.minBy`, `.maxBy`, `.argMin`, `.argMax`, `design/03-03 §3.4.1`).

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_zir::{EdgeFact, NodeId, ParamSpec, PrimOp, RegionId, RegionKind, ValueId};

use crate::coll_search::{CollKeyKind, CollSearchOp, SearchKind};
use crate::elab::lower_expr_step::ZirLowerer;

use super::search::{call_cb, emit_atom, extract_kv, key_at};
use super::{bool_f, emit_int, guard_non_atom, int_f};

pub(super) fn emit_zir_minmax_elem(
    ctx: &mut ZirLowerer<'_>,
    is_min: bool,
    coll: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    let cmp_op = if is_min { PrimOp::Lt } else { PrimOp::Gt };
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
        let has_any = c.emit_prim(br, PrimOp::Lt, &[zero, len], bool_f(), span);
        let (br_emp, _) = c.create_region(RegionKind::GammaBranch, &[]);
        let emp = emit_atom(c, br_emp, "empty", span);
        c.set_region_results(br_emp, &[emp]);

        let (br_run, _) = c.create_region(RegionKind::GammaBranch, &[]);
        let first = c.emit_prim(br_run, PrimOp::ArrayGet, &[vals, zero], fact.clone(), span);
        let one = emit_int(c, br_run, 1, span);
        let has_more = c.emit_prim(br_run, PrimOp::Lt, &[one, len], bool_f(), span);
        let (br_one, _) = c.create_region(RegionKind::GammaBranch, &[]);
        c.set_region_results(br_one, &[first]);
        let (br_loop, _) = c.create_region(RegionKind::GammaBranch, &[]);
        let loop_v = emit_minmax_theta(c, br_loop, vals, len, one, first, cmp_op, fact, span);
        c.set_region_results(br_loop, &[loop_v]);
        let run_v = c.emit_gamma(br_run, has_more, &[], &[br_one, br_loop], fact, span);
        c.set_region_results(br_run, &[run_v]);
        c.emit_gamma(br, has_any, &[], &[br_emp, br_run], fact, span)
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "theta loop helper threads values array, length, start index, initial best, comparator, and fact"
)]
fn emit_minmax_theta(
    c: &mut ZirLowerer<'_>,
    br_loop: RegionId,
    vals: ValueId,
    len: ValueId,
    one: ValueId,
    first: ValueId,
    cmp_op: PrimOp,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let (th, tp) = c.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f()), ParamSpec::new(fact.clone())],
    );
    let (idx, best) = (tp[0], tp[1]);
    let cand = c.emit_prim(th, PrimOp::ArrayGet, &[vals, idx], fact.clone(), span);
    let better = c.emit_prim(th, cmp_op, &[cand, best], bool_f(), span);
    let (bk, _) = c.create_region(RegionKind::GammaBranch, &[]);
    c.set_region_results(bk, &[best]);
    let (bt, _) = c.create_region(RegionKind::GammaBranch, &[]);
    c.set_region_results(bt, &[cand]);
    let next_best = c.emit_gamma(th, better, &[], &[bk, bt], fact, span);
    let one_t = emit_int(c, th, 1, span);
    let next_idx = c.emit_prim(th, PrimOp::Add, &[idx, one_t], int_f(), span);
    let cont = c.emit_prim(th, PrimOp::Lt, &[next_idx, len], bool_f(), span);
    c.set_region_results(th, &[cont, next_idx, next_best]);
    let th_res = c
        .builder
        .emit_theta(br_loop, th, &[one, first], &[int_f(), fact.clone()], span);
    c.try_zir(th_res, (NodeId(0), Vec::new()))
        .1
        .get(1)
        .copied()
        .unwrap_or(first)
}

pub(super) fn emit_zir_min_max_pair(
    ctx: &mut ZirLowerer<'_>,
    coll: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    let unk = EdgeFact::unknown();
    guard_non_atom(ctx, reg, coll, fact, span, |c, br| {
        let vals = c.emit_prim(br, PrimOp::SeqOrderedValues, &[coll], unk.clone(), span);
        let len = c.emit_prim(br, PrimOp::ArrayLen, &[vals], int_f(), span);
        let zero = emit_int(c, br, 0, span);
        let has_any = c.emit_prim(br, PrimOp::Lt, &[zero, len], bool_f(), span);
        let (br_emp, _) = c.create_region(RegionKind::GammaBranch, &[]);
        let emp = emit_atom(c, br_emp, "empty", span);
        c.set_region_results(br_emp, &[emp]);

        let (br_run, _) = c.create_region(RegionKind::GammaBranch, &[]);
        let first = c.emit_prim(br_run, PrimOp::ArrayGet, &[vals, zero], unk.clone(), span);
        let one = emit_int(c, br_run, 1, span);
        let has_more = c.emit_prim(br_run, PrimOp::Lt, &[one, len], bool_f(), span);
        let (br_one, _) = c.create_region(RegionKind::GammaBranch, &[]);
        let p0 = c.emit_prim(
            br_one,
            PrimOp::TupleMake,
            &[first, first],
            fact.clone(),
            span,
        );
        c.set_region_results(br_one, &[p0]);
        let (br_loop, _) = c.create_region(RegionKind::GammaBranch, &[]);
        let pair = emit_min_max_pair_theta(c, br_loop, vals, len, one, first, fact, span);
        c.set_region_results(br_loop, &[pair]);
        let run_v = c.emit_gamma(br_run, has_more, &[], &[br_one, br_loop], fact, span);
        c.set_region_results(br_run, &[run_v]);
        c.emit_gamma(br, has_any, &[], &[br_emp, br_run], fact, span)
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "minMax theta loop requires values array, length, start index, seed element, and fact"
)]
fn emit_min_max_pair_theta(
    c: &mut ZirLowerer<'_>,
    br_loop: RegionId,
    vals: ValueId,
    len: ValueId,
    one: ValueId,
    first: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let unk = EdgeFact::unknown();
    let (th, tp) = c.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(unk.clone()),
            ParamSpec::new(unk.clone()),
        ],
    );
    let (idx, cmin, cmax) = (tp[0], tp[1], tp[2]);
    let cand = c.emit_prim(th, PrimOp::ArrayGet, &[vals, idx], unk.clone(), span);
    let is_lt = c.emit_prim(th, PrimOp::Lt, &[cand, cmin], bool_f(), span);
    let (b1, _) = c.create_region(RegionKind::GammaBranch, &[]);
    c.set_region_results(b1, &[cmin]);
    let (b2, _) = c.create_region(RegionKind::GammaBranch, &[]);
    c.set_region_results(b2, &[cand]);
    let nmin = c.emit_gamma(th, is_lt, &[], &[b1, b2], &unk, span);
    let is_gt = c.emit_prim(th, PrimOp::Gt, &[cand, cmax], bool_f(), span);
    let (b3, _) = c.create_region(RegionKind::GammaBranch, &[]);
    c.set_region_results(b3, &[cmax]);
    let (b4, _) = c.create_region(RegionKind::GammaBranch, &[]);
    c.set_region_results(b4, &[cand]);
    let nmax = c.emit_gamma(th, is_gt, &[], &[b3, b4], &unk, span);
    let one_t = emit_int(c, th, 1, span);
    let ni = c.emit_prim(th, PrimOp::Add, &[idx, one_t], int_f(), span);
    let cont = c.emit_prim(th, PrimOp::Lt, &[ni, len], bool_f(), span);
    c.set_region_results(th, &[cont, ni, nmin, nmax]);
    let th_res = c.builder.emit_theta(
        br_loop,
        th,
        &[one, first, first],
        &[int_f(), unk.clone(), unk],
        span,
    );
    let outs = c.try_zir(th_res, (NodeId(0), Vec::new())).1;
    let fmin = outs.get(1).copied().unwrap_or(first);
    let fmax = outs.get(2).copied().unwrap_or(first);
    c.emit_prim(
        br_loop,
        PrimOp::TupleMake,
        &[fmin, fmax],
        fact.clone(),
        span,
    )
}

pub(super) fn emit_zir_extrema_by(
    ctx: &mut ZirLowerer<'_>,
    op: CollSearchOp,
    coll: ValueId,
    cb: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    let unk = EdgeFact::unknown();
    let cmp_op = if matches!(op.kind, SearchKind::MinBy | SearchKind::ArgMin) {
        PrimOp::Lt
    } else {
        PrimOp::Gt
    };
    let ret_key = matches!(op.kind, SearchKind::ArgMin | SearchKind::ArgMax);
    guard_non_atom(ctx, reg, coll, fact, span, |c, br0| {
        guard_non_atom(c, br0, cb, fact, span, |c1, br| {
            let (keys, vals, len) = extract_kv(c1, br, coll, op.key_kind, span);
            let zero = emit_int(c1, br, 0, span);
            let has_any = c1.emit_prim(br, PrimOp::Lt, &[zero, len], bool_f(), span);
            let (br_emp, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            let emp = emit_atom(c1, br_emp, "empty", span);
            c1.set_region_results(br_emp, &[emp]);

            let (br_run, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            let e0 = c1.emit_prim(br_run, PrimOp::ArrayGet, &[vals, zero], unk.clone(), span);
            let s0 = call_cb(
                c1,
                br_run,
                cb,
                op.two_arg,
                keys,
                e0,
                zero,
                op.key_kind,
                &unk,
                span,
            );
            let out_f = if ret_key && op.key_kind == CollKeyKind::Index {
                int_f()
            } else {
                unk.clone()
            };
            let b0 = if ret_key {
                key_at(c1, br_run, keys, e0, zero, op.key_kind, span)
            } else {
                e0
            };
            let one = emit_int(c1, br_run, 1, span);
            let has_more = c1.emit_prim(br_run, PrimOp::Lt, &[one, len], bool_f(), span);
            let (br_one, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            c1.set_region_results(br_one, &[b0]);
            let (br_loop, _) = c1.create_region(RegionKind::GammaBranch, &[]);
            let best = emit_extrema_by_theta(
                c1, br_loop, op, cmp_op, ret_key, cb, keys, vals, len, one, s0, b0, &out_f, span,
            );
            c1.set_region_results(br_loop, &[best]);
            let run_v = c1.emit_gamma(br_run, has_more, &[], &[br_one, br_loop], &out_f, span);
            c1.set_region_results(br_run, &[run_v]);
            c1.emit_gamma(br, has_any, &[], &[br_emp, br_run], fact, span)
        })
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "keyed extrema theta loop requires op metadata, comparator, callback, kv arrays, seed score/output, and fact"
)]
fn emit_extrema_by_theta(
    c1: &mut ZirLowerer<'_>,
    br_loop: RegionId,
    op: CollSearchOp,
    cmp_op: PrimOp,
    ret_key: bool,
    cb: ValueId,
    keys: Option<ValueId>,
    vals: ValueId,
    len: ValueId,
    one: ValueId,
    s0: ValueId,
    b0: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let unk = EdgeFact::unknown();
    let (th, tp) = c1.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(unk.clone()),
            ParamSpec::new(fact.clone()),
        ],
    );
    let (idx, bscore, bout) = (tp[0], tp[1], tp[2]);
    let el = c1.emit_prim(th, PrimOp::ArrayGet, &[vals, idx], unk.clone(), span);
    let sc = call_cb(
        c1,
        th,
        cb,
        op.two_arg,
        keys,
        el,
        idx,
        op.key_kind,
        &unk,
        span,
    );
    let cand_out = if ret_key {
        key_at(c1, th, keys, el, idx, op.key_kind, span)
    } else {
        el
    };
    let better = c1.emit_prim(th, cmp_op, &[sc, bscore], bool_f(), span);
    let (bs_k, _) = c1.create_region(RegionKind::GammaBranch, &[]);
    c1.set_region_results(bs_k, &[bscore]);
    let (bs_t, _) = c1.create_region(RegionKind::GammaBranch, &[]);
    c1.set_region_results(bs_t, &[sc]);
    let nscore = c1.emit_gamma(th, better, &[], &[bs_k, bs_t], &unk, span);
    let (bo_k, _) = c1.create_region(RegionKind::GammaBranch, &[]);
    c1.set_region_results(bo_k, &[bout]);
    let (bo_t, _) = c1.create_region(RegionKind::GammaBranch, &[]);
    c1.set_region_results(bo_t, &[cand_out]);
    let nout = c1.emit_gamma(th, better, &[], &[bo_k, bo_t], fact, span);
    let one_t = emit_int(c1, th, 1, span);
    let ni = c1.emit_prim(th, PrimOp::Add, &[idx, one_t], int_f(), span);
    let cont = c1.emit_prim(th, PrimOp::Lt, &[ni, len], bool_f(), span);
    c1.set_region_results(th, &[cont, ni, nscore, nout]);
    let th_res = c1.builder.emit_theta(
        br_loop,
        th,
        &[one, s0, b0],
        &[int_f(), unk, fact.clone()],
        span,
    );
    c1.try_zir(th_res, (NodeId(0), Vec::new()))
        .1
        .get(2)
        .copied()
        .unwrap_or(b0)
}
