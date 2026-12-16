//! `O(n log k)` bounded binary-heap ZIR lowering for `.topK(k, by: f)` and
//! `.bottomK(k, by: f)` with deterministic stable source-key tie-breaking
//! (`design/03-03 §3.4.1`).

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_zir::{EdgeFact, NodeId, ParamSpec, PrimOp, RegionId, RegionKind, ValueId};

use crate::coll_search::{CollSearchOp, SearchKind};
use crate::elab::lower_expr_step::ZirLowerer;

use super::search::{call_cb, extract_kv};
use super::{bool_f, emit_int, guard_non_atom, int_f};

/// Emits an `O(n log k)` bounded binary-heap ZIR implementation for `topK` / `bottomK`.
pub(super) fn emit_zir_top_bottom_k(
    ctx: &mut ZirLowerer<'_>,
    op: CollSearchOp,
    coll: ValueId,
    k_val: ValueId,
    by_fn: Option<ValueId>,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    let is_top = op.kind == SearchKind::TopK;
    guard_non_atom(ctx, reg, coll, fact, span, |c, br0| {
        guard_non_atom(c, br0, k_val, fact, span, |c1, br1| {
            if let Some(cb) = by_fn {
                guard_non_atom(c1, br1, cb, fact, span, |c2, br| {
                    emit_topk_body(c2, br, op, is_top, coll, k_val, Some(cb), fact, span)
                })
            } else {
                emit_topk_body(c1, br1, op, is_top, coll, k_val, None, fact, span)
            }
        })
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "bounded heap body requires collection, k, optional key callback, op metadata, and fact"
)]
fn emit_topk_body(
    c: &mut ZirLowerer<'_>,
    br: RegionId,
    op: CollSearchOp,
    is_top: bool,
    coll: ValueId,
    k_val: ValueId,
    by_fn: Option<ValueId>,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let (keys, vals, len) = extract_kv(c, br, coll, op.key_kind, span);
    let zero = emit_int(c, br, 0, span);
    let k_pos = c.emit_prim(br, PrimOp::Lt, &[zero, k_val], bool_f(), span);
    let len_pos = c.emit_prim(br, PrimOp::Lt, &[zero, len], bool_f(), span);
    let do_work = c.emit_prim(br, PrimOp::And, &[k_pos, len_pos], bool_f(), span);
    let (br_empty, _) = c.create_region(RegionKind::GammaBranch, &[]);
    let emp = c.emit_prim(br_empty, PrimOp::ArrayMake, &[], fact.clone(), span);
    c.set_region_results(br_empty, &[emp]);

    let (br_run, _) = c.create_region(RegionKind::GammaBranch, &[]);
    let heap = emit_build_bounded_heap(c, br_run, op, is_top, keys, vals, len, k_val, by_fn, span);
    let sorted = emit_heapsort_extract(c, br_run, heap, is_top, span);
    let out = emit_project_vals(c, br_run, sorted, fact, span);
    c.set_region_results(br_run, &[out]);
    c.emit_gamma(br, do_work, &[], &[br_empty, br_run], fact, span)
}

/// Returns `true` iff tuple `a = (score, idx, val)` is strictly worse than `b`
/// (so `a` belongs closer to the bounded-heap root).
fn emit_is_worse(
    c: &mut ZirLowerer<'_>,
    reg: RegionId,
    a: ValueId,
    b: ValueId,
    is_top: bool,
    span: Span,
) -> ValueId {
    let unk = EdgeFact::unknown();
    let a_sc = c.emit_prim(reg, PrimOp::TupleGet(0), &[a], unk.clone(), span);
    let b_sc = c.emit_prim(reg, PrimOp::TupleGet(0), &[b], unk, span);
    let a_ix = c.emit_prim(reg, PrimOp::TupleGet(1), &[a], int_f(), span);
    let b_ix = c.emit_prim(reg, PrimOp::TupleGet(1), &[b], int_f(), span);
    let cmp_op = if is_top { PrimOp::Lt } else { PrimOp::Gt };
    let sc_worse = c.emit_prim(reg, cmp_op, &[a_sc, b_sc], bool_f(), span);
    let sc_eq = c.emit_prim(reg, PrimOp::Eq, &[a_sc, b_sc], bool_f(), span);
    let ix_later = c.emit_prim(reg, PrimOp::Gt, &[a_ix, b_ix], bool_f(), span);
    let tie_worse = c.emit_prim(reg, PrimOp::And, &[sc_eq, ix_later], bool_f(), span);
    c.emit_prim(reg, PrimOp::Or, &[sc_worse, tie_worse], bool_f(), span)
}

fn emit_swap(
    c: &mut ZirLowerer<'_>,
    reg: RegionId,
    heap: ValueId,
    i: ValueId,
    j: ValueId,
    span: Span,
) -> ValueId {
    let unk = EdgeFact::unknown();
    let vi = c.emit_prim(reg, PrimOp::ArrayGet, &[heap, i], unk.clone(), span);
    let vj = c.emit_prim(reg, PrimOp::ArrayGet, &[heap, j], unk.clone(), span);
    let h1 = c.emit_prim(reg, PrimOp::ArraySet, &[heap, i, vj], unk.clone(), span);
    c.emit_prim(reg, PrimOp::ArraySet, &[h1, j, vi], unk, span)
}

fn emit_sift_up(
    c: &mut ZirLowerer<'_>,
    reg: RegionId,
    heap: ValueId,
    start_pos: ValueId,
    is_top: bool,
    span: Span,
) -> ValueId {
    let unk = EdgeFact::unknown();
    let zero = emit_int(c, reg, 0, span);
    let can_up = c.emit_prim(reg, PrimOp::Gt, &[start_pos, zero], bool_f(), span);
    let (br_done, _) = c.create_region(RegionKind::GammaBranch, &[]);
    c.set_region_results(br_done, &[heap]);

    let (br_run, _) = c.create_region(RegionKind::GammaBranch, &[]);
    let (th, tp) = c.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f()), ParamSpec::new(unk.clone())],
    );
    let (pos, cur_h) = (tp[0], tp[1]);
    let one = emit_int(c, th, 1, span);
    let two = emit_int(c, th, 2, span);
    let pm1 = c.emit_prim(th, PrimOp::Sub, &[pos, one], int_f(), span);
    let par = c.emit_prim(th, PrimOp::Div, &[pm1, two], int_f(), span);
    let cur_el = c.emit_prim(th, PrimOp::ArrayGet, &[cur_h, pos], unk.clone(), span);
    let par_el = c.emit_prim(th, PrimOp::ArrayGet, &[cur_h, par], unk.clone(), span);
    let need_swap = emit_is_worse(c, th, cur_el, par_el, is_top, span);
    let (br_no, _) = c.create_region(RegionKind::GammaBranch, &[]);
    c.set_region_results(br_no, &[cur_h]);
    let (br_yes, _) = c.create_region(RegionKind::GammaBranch, &[]);
    let swapped = emit_swap(c, br_yes, cur_h, pos, par, span);
    c.set_region_results(br_yes, &[swapped]);
    let next_h = c.emit_gamma(th, need_swap, &[], &[br_no, br_yes], &unk, span);
    let zt = emit_int(c, th, 0, span);
    let par_pos = c.emit_prim(th, PrimOp::Gt, &[par, zt], bool_f(), span);
    let cont = c.emit_prim(th, PrimOp::And, &[need_swap, par_pos], bool_f(), span);
    c.set_region_results(th, &[cont, par, next_h]);
    let th_res = c.builder.emit_theta(
        br_run,
        th,
        &[start_pos, heap],
        &[int_f(), unk.clone()],
        span,
    );
    let outs = c.try_zir(th_res, (NodeId(0), Vec::new())).1;
    c.set_region_results(br_run, &[outs.get(1).copied().unwrap_or(heap)]);
    c.emit_gamma(reg, can_up, &[], &[br_done, br_run], &unk, span)
}

fn emit_sift_down(
    c: &mut ZirLowerer<'_>,
    reg: RegionId,
    heap: ValueId,
    bound: ValueId,
    is_top: bool,
    span: Span,
) -> ValueId {
    let unk = EdgeFact::unknown();
    let one = emit_int(c, reg, 1, span);
    let has_child = c.emit_prim(reg, PrimOp::Lt, &[one, bound], bool_f(), span);
    let (br_done, _) = c.create_region(RegionKind::GammaBranch, &[]);
    c.set_region_results(br_done, &[heap]);

    let (br_run, _) = c.create_region(RegionKind::GammaBranch, &[]);
    let zero = emit_int(c, br_run, 0, span);
    let (th, tp) = c.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f()), ParamSpec::new(unk.clone())],
    );
    let (pos, cur_h) = (tp[0], tp[1]);
    let (worst, did_swap, next_h) = emit_sift_down_step(c, th, cur_h, pos, bound, is_top, span);
    let two_t = emit_int(c, th, 2, span);
    let one_t = emit_int(c, th, 1, span);
    let next_left = {
        let m = c.emit_prim(th, PrimOp::Mul, &[worst, two_t], int_f(), span);
        c.emit_prim(th, PrimOp::Add, &[m, one_t], int_f(), span)
    };
    let more = c.emit_prim(th, PrimOp::Lt, &[next_left, bound], bool_f(), span);
    let cont = c.emit_prim(th, PrimOp::And, &[did_swap, more], bool_f(), span);
    c.set_region_results(th, &[cont, worst, next_h]);
    let th_res = c
        .builder
        .emit_theta(br_run, th, &[zero, heap], &[int_f(), unk.clone()], span);
    let outs = c.try_zir(th_res, (NodeId(0), Vec::new())).1;
    c.set_region_results(br_run, &[outs.get(1).copied().unwrap_or(heap)]);
    c.emit_gamma(reg, has_child, &[], &[br_done, br_run], &unk, span)
}

fn emit_sift_down_step(
    c: &mut ZirLowerer<'_>,
    th: RegionId,
    cur_h: ValueId,
    pos: ValueId,
    bound: ValueId,
    is_top: bool,
    span: Span,
) -> (ValueId, ValueId, ValueId) {
    let unk = EdgeFact::unknown();
    let two = emit_int(c, th, 2, span);
    let one = emit_int(c, th, 1, span);
    let mul = c.emit_prim(th, PrimOp::Mul, &[pos, two], int_f(), span);
    let left = c.emit_prim(th, PrimOp::Add, &[mul, one], int_f(), span);
    let right = c.emit_prim(th, PrimOp::Add, &[left, one], int_f(), span);
    let cur_el = c.emit_prim(th, PrimOp::ArrayGet, &[cur_h, pos], unk.clone(), span);
    let l_el = c.emit_prim(th, PrimOp::ArrayGet, &[cur_h, left], unk.clone(), span);
    let l_worse = emit_is_worse(c, th, l_el, cur_el, is_top, span);
    let (bl_no, _) = c.create_region(RegionKind::GammaBranch, &[]);
    c.set_region_results(bl_no, &[pos]);
    let (bl_yes, _) = c.create_region(RegionKind::GammaBranch, &[]);
    c.set_region_results(bl_yes, &[left]);
    let w1 = c.emit_gamma(th, l_worse, &[], &[bl_no, bl_yes], &int_f(), span);

    let has_r = c.emit_prim(th, PrimOp::Lt, &[right, bound], bool_f(), span);
    let (br_no_r, _) = c.create_region(RegionKind::GammaBranch, &[]);
    c.set_region_results(br_no_r, &[w1]);
    let (br_has_r, _) = c.create_region(RegionKind::GammaBranch, &[]);
    let w1_el = c.emit_prim(br_has_r, PrimOp::ArrayGet, &[cur_h, w1], unk.clone(), span);
    let r_el = c.emit_prim(
        br_has_r,
        PrimOp::ArrayGet,
        &[cur_h, right],
        unk.clone(),
        span,
    );
    let r_worse = emit_is_worse(c, br_has_r, r_el, w1_el, is_top, span);
    let (br_rn, _) = c.create_region(RegionKind::GammaBranch, &[]);
    c.set_region_results(br_rn, &[w1]);
    let (br_ry, _) = c.create_region(RegionKind::GammaBranch, &[]);
    c.set_region_results(br_ry, &[right]);
    let w2_r = c.emit_gamma(br_has_r, r_worse, &[], &[br_rn, br_ry], &int_f(), span);
    c.set_region_results(br_has_r, &[w2_r]);
    let worst = c.emit_gamma(th, has_r, &[], &[br_no_r, br_has_r], &int_f(), span);

    let did_swap = c.emit_prim(th, PrimOp::Ne, &[worst, pos], bool_f(), span);
    let (bs_no, _) = c.create_region(RegionKind::GammaBranch, &[]);
    c.set_region_results(bs_no, &[cur_h]);
    let (bs_yes, _) = c.create_region(RegionKind::GammaBranch, &[]);
    let sw = emit_swap(c, bs_yes, cur_h, pos, worst, span);
    c.set_region_results(bs_yes, &[sw]);
    let next_h = c.emit_gamma(th, did_swap, &[], &[bs_no, bs_yes], &unk, span);
    (worst, did_swap, next_h)
}

#[expect(
    clippy::too_many_arguments,
    reason = "heap construction loop passes collection arrays, length, k, callback, and span"
)]
fn emit_build_bounded_heap(
    c: &mut ZirLowerer<'_>,
    reg: RegionId,
    op: CollSearchOp,
    is_top: bool,
    keys: Option<ValueId>,
    vals: ValueId,
    len: ValueId,
    k_val: ValueId,
    by_fn: Option<ValueId>,
    span: Span,
) -> ValueId {
    let unk = EdgeFact::unknown();
    let zero = emit_int(c, reg, 0, span);
    let init_h = c.emit_prim(reg, PrimOp::ArrayMake, &[], unk.clone(), span);
    let (th, tp) = c.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f()), ParamSpec::new(unk.clone())],
    );
    let (idx, cur_h) = (tp[0], tp[1]);
    let elem = c.emit_prim(th, PrimOp::ArrayGet, &[vals, idx], unk.clone(), span);
    let score = match by_fn {
        Some(cb) => call_cb(
            c,
            th,
            cb,
            op.two_arg,
            keys,
            elem,
            idx,
            op.key_kind,
            &unk,
            span,
        ),
        None => elem,
    };
    let entry = c.emit_prim(
        th,
        PrimOp::TupleMake,
        &[score, idx, elem],
        unk.clone(),
        span,
    );
    let hlen = c.emit_prim(th, PrimOp::ArrayLen, &[cur_h], int_f(), span);
    let has_room = c.emit_prim(th, PrimOp::Lt, &[hlen, k_val], bool_f(), span);

    let (br_full, _) = c.create_region(RegionKind::GammaBranch, &[]);
    let zf = emit_int(c, br_full, 0, span);
    let root = c.emit_prim(br_full, PrimOp::ArrayGet, &[cur_h, zf], unk.clone(), span);
    let beats_root = emit_is_worse(c, br_full, root, entry, is_top, span);
    let (bf_no, _) = c.create_region(RegionKind::GammaBranch, &[]);
    c.set_region_results(bf_no, &[cur_h]);
    let (bf_yes, _) = c.create_region(RegionKind::GammaBranch, &[]);
    let replaced = c.emit_prim(
        bf_yes,
        PrimOp::ArraySet,
        &[cur_h, zf, entry],
        unk.clone(),
        span,
    );
    let sifted = emit_sift_down(c, bf_yes, replaced, hlen, is_top, span);
    c.set_region_results(bf_yes, &[sifted]);
    let full_h = c.emit_gamma(br_full, beats_root, &[], &[bf_no, bf_yes], &unk, span);
    c.set_region_results(br_full, &[full_h]);

    let (br_push, _) = c.create_region(RegionKind::GammaBranch, &[]);
    let pushed = c.emit_prim(
        br_push,
        PrimOp::ArrayPush,
        &[cur_h, entry],
        unk.clone(),
        span,
    );
    let up = emit_sift_up(c, br_push, pushed, hlen, is_top, span);
    c.set_region_results(br_push, &[up]);

    let next_h = c.emit_gamma(th, has_room, &[], &[br_full, br_push], &unk, span);
    let one_t = emit_int(c, th, 1, span);
    let ni = c.emit_prim(th, PrimOp::Add, &[idx, one_t], int_f(), span);
    let cont = c.emit_prim(th, PrimOp::Lt, &[ni, len], bool_f(), span);
    c.set_region_results(th, &[cont, ni, next_h]);
    let th_res = c
        .builder
        .emit_theta(reg, th, &[zero, init_h], &[int_f(), unk], span);
    c.try_zir(th_res, (NodeId(0), Vec::new()))
        .1
        .get(1)
        .copied()
        .unwrap_or(init_h)
}

fn emit_heapsort_extract(
    c: &mut ZirLowerer<'_>,
    reg: RegionId,
    heap: ValueId,
    is_top: bool,
    span: Span,
) -> ValueId {
    let unk = EdgeFact::unknown();
    let m = c.emit_prim(reg, PrimOp::ArrayLen, &[heap], int_f(), span);
    let one = emit_int(c, reg, 1, span);
    let need = c.emit_prim(reg, PrimOp::Lt, &[one, m], bool_f(), span);
    let (br_skip, _) = c.create_region(RegionKind::GammaBranch, &[]);
    c.set_region_results(br_skip, &[heap]);
    let (br_run, _) = c.create_region(RegionKind::GammaBranch, &[]);
    let last0 = c.emit_prim(br_run, PrimOp::Sub, &[m, one], int_f(), span);
    let (th, tp) = c.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f()), ParamSpec::new(unk.clone())],
    );
    let (end_idx, cur_h) = (tp[0], tp[1]);
    let zt = emit_int(c, th, 0, span);
    let sw = emit_swap(c, th, cur_h, zt, end_idx, span);
    let next_h = emit_sift_down(c, th, sw, end_idx, is_top, span);
    let one_t = emit_int(c, th, 1, span);
    let next_end = c.emit_prim(th, PrimOp::Sub, &[end_idx, one_t], int_f(), span);
    let cont = c.emit_prim(th, PrimOp::Gt, &[next_end, zt], bool_f(), span);
    c.set_region_results(th, &[cont, next_end, next_h]);
    let th_res = c
        .builder
        .emit_theta(br_run, th, &[last0, heap], &[int_f(), unk.clone()], span);
    let outs = c.try_zir(th_res, (NodeId(0), Vec::new())).1;
    c.set_region_results(br_run, &[outs.get(1).copied().unwrap_or(heap)]);
    c.emit_gamma(reg, need, &[], &[br_skip, br_run], &unk, span)
}

fn emit_project_vals(
    c: &mut ZirLowerer<'_>,
    reg: RegionId,
    sorted: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let m = c.emit_prim(reg, PrimOp::ArrayLen, &[sorted], int_f(), span);
    let init_out = c.emit_prim(reg, PrimOp::ArrayMake, &[], fact.clone(), span);
    super::emit_counted_theta(c, reg, m, init_out, fact, span, |c2, th, i, acc| {
        let tup = c2.emit_prim(
            th,
            PrimOp::ArrayGet,
            &[sorted, i],
            EdgeFact::unknown(),
            span,
        );
        let v = c2.emit_prim(th, PrimOp::TupleGet(2), &[tup], EdgeFact::unknown(), span);
        c2.emit_prim(th, PrimOp::ArrayPush, &[acc, v], fact.clone(), span)
    })
}
