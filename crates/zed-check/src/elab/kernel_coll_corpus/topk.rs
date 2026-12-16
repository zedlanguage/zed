//! `zed-kernel` reference oracle lowering for `.topK(k, by: f)` and
//! `.bottomK(k, by: f)` with deterministic stable source-key tie-breaking
//! (`design/03-03 §3.4.1`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_kernel::{Prim, TermId};
use zed_span::Span;

use crate::coll_search::{CollSearchOp, SearchKind};
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_coll::emit_kcounted_gen;

use super::search::{kbool, kcall_cb, kif, ktget, ktup, with_kv_bindings};
use super::{kguard_non_atom, klet, klit_int, kprim, kvar};

/// Emits the `zed-kernel` reference oracle for `topK` / `bottomK`.
pub(super) fn emit_ktop_bottom_k(
    ctx: &mut KernelLowerer<'_>,
    op: CollSearchOp,
    coll: TermId,
    k_val: TermId,
    by_fn: Option<TermId>,
    span: Span,
) -> TermId {
    let is_top = op.kind == SearchKind::TopK;
    kguard_non_atom(ctx, coll, span, |c, cs| {
        kguard_non_atom(c, k_val, span, |c1, ks_val| {
            if let Some(cb) = by_fn {
                kguard_non_atom(c1, cb, span, |c2, fs| {
                    emit_ktopk_body(c2, op, is_top, cs, ks_val, Some(fs), span)
                })
            } else {
                emit_ktopk_body(c1, op, is_top, cs, ks_val, None, span)
            }
        })
    })
}

fn emit_ktopk_body(
    c: &mut KernelLowerer<'_>,
    op: CollSearchOp,
    is_top: bool,
    coll_s: SymId,
    k_s: SymId,
    fn_s: Option<SymId>,
    span: Span,
) -> TermId {
    with_kv_bindings(c, coll_s, op.key_kind, span, |c1, keys_s, vals_s, len_s| {
        let z0 = klit_int(c1, 0, span);
        let kv0 = kvar(c1, k_s, span);
        let k_pos = kprim(c1, Prim::Lt, vec![z0, kv0], span);
        let z1 = klit_int(c1, 0, span);
        let lv0 = kvar(c1, len_s, span);
        let l_pos = kprim(c1, Prim::Lt, vec![z1, lv0], span);
        let do_work = kprim(c1, Prim::And, vec![k_pos, l_pos], span);
        let empty = ktup(c1, Vec::new(), span);

        let init_best = ktup(c1, Vec::new(), span);
        let sorted_s = c1.fresh_sym();
        let lv1 = kvar(c1, len_s, span);
        let build = emit_kcounted_gen(c1, lv1, init_best, span, |c2, i, acc| {
            emit_kinsert_bounded(c2, op, is_top, keys_s, vals_s, k_s, fn_s, i, acc, span)
        });
        let proj = emit_kproject_vals(c1, sorted_s, span);
        let run = klet(c1, sorted_s, build, proj, span);
        kif(c1, do_work, run, empty, span)
    })
}

/// Returns `true` iff entry `a = (score, idx, val)` ranks strictly better than `b`.
fn emit_kbetter(
    c: &mut KernelLowerer<'_>,
    a_s: SymId,
    b_s: SymId,
    is_top: bool,
    span: Span,
) -> TermId {
    let av0 = kvar(c, a_s, span);
    let a_sc = ktget(c, av0, 0, span);
    let bv0 = kvar(c, b_s, span);
    let b_sc = ktget(c, bv0, 0, span);
    let av1 = kvar(c, a_s, span);
    let a_ix = ktget(c, av1, 1, span);
    let bv1 = kvar(c, b_s, span);
    let b_ix = ktget(c, bv1, 1, span);
    let cmp = if is_top { Prim::Gt } else { Prim::Lt };
    let sc_better = kprim(c, cmp, vec![a_sc, b_sc], span);
    let av2 = kvar(c, a_s, span);
    let a_sc2 = ktget(c, av2, 0, span);
    let bv2 = kvar(c, b_s, span);
    let b_sc2 = ktget(c, bv2, 0, span);
    let sc_eq = kprim(c, Prim::Eq, vec![a_sc2, b_sc2], span);
    let ix_earlier = kprim(c, Prim::Lt, vec![a_ix, b_ix], span);
    let tie_better = kprim(c, Prim::And, vec![sc_eq, ix_earlier], span);
    kprim(c, Prim::Or, vec![sc_better, tie_better], span)
}

#[expect(
    clippy::too_many_arguments,
    reason = "bounded sorted insertion threads op metadata, direction, kv bindings, k, callback, index, and accumulator"
)]
fn emit_kinsert_bounded(
    c: &mut KernelLowerer<'_>,
    op: CollSearchOp,
    is_top: bool,
    keys_s: Option<SymId>,
    vals_s: SymId,
    k_s: SymId,
    fn_s: Option<SymId>,
    idx: TermId,
    acc: TermId,
    span: Span,
) -> TermId {
    let (acc_s, pos_s, el_s, ent_s, alen_s) = (
        c.fresh_sym(),
        c.fresh_sym(),
        c.fresh_sym(),
        c.fresh_sym(),
        c.fresh_sym(),
    );
    let vv = kvar(c, vals_s, span);
    let pv = kvar(c, pos_s, span);
    let el = kprim(c, Prim::TupleGet, vec![vv, pv], span);
    let sc = match fn_s {
        Some(fs) => kcall_cb(c, fs, op.two_arg, keys_s, el_s, pos_s, op.key_kind, span),
        None => kvar(c, el_s, span),
    };
    let pv2 = kvar(c, pos_s, span);
    let ev2 = kvar(c, el_s, span);
    let ent = ktup(c, vec![sc, pv2, ev2], span);
    let av0 = kvar(c, acc_s, span);
    let alen = kprim(c, Prim::ArrayLen, vec![av0], span);

    let emp = ktup(c, Vec::new(), span);
    let f_val = kbool(c, false, span);
    let init_st = ktup(c, vec![emp, f_val], span);
    let st_res_s = c.fresh_sym();
    let alv = kvar(c, alen_s, span);
    let scan = emit_kcounted_gen(c, alv, init_st, span, |c2, j, st| {
        emit_kinsert_step(c2, is_top, acc_s, ent_s, k_s, j, st, span)
    });
    let srv0 = kvar(c, st_res_s, span);
    let out_arr = ktget(c, srv0, 0, span);
    let srv1 = kvar(c, st_res_s, span);
    let inserted = ktget(c, srv1, 1, span);
    let out_s = c.fresh_sym();
    let ov0 = kvar(c, out_s, span);
    let out_len = kprim(c, Prim::ArrayLen, vec![ov0], span);
    let kv0 = kvar(c, k_s, span);
    let can_append = kprim(c, Prim::Lt, vec![out_len, kv0], span);
    let ov1 = kvar(c, out_s, span);
    let entv = kvar(c, ent_s, span);
    let pushed = kprim(c, Prim::ArrayPush, vec![ov1, entv], span);
    let ov2 = kvar(c, out_s, span);
    let maybe_tail = kif(c, can_append, pushed, ov2, span);
    let ov3 = kvar(c, out_s, span);
    let final_arr = kif(c, inserted, ov3, maybe_tail, span);
    let w_out = klet(c, out_s, out_arr, final_arr, span);
    let w_st = klet(c, st_res_s, scan, w_out, span);
    let w_al = klet(c, alen_s, alen, w_st, span);
    let w_ent = klet(c, ent_s, ent, w_al, span);
    let w_el = klet(c, el_s, el, w_ent, span);
    let w_pos = klet(c, pos_s, idx, w_el, span);
    klet(c, acc_s, acc, w_pos, span)
}

#[expect(
    clippy::too_many_arguments,
    reason = "insertion scan step threads direction, source array, candidate, k, index, and state"
)]
fn emit_kinsert_step(
    c: &mut KernelLowerer<'_>,
    is_top: bool,
    acc_s: SymId,
    ent_s: SymId,
    k_s: SymId,
    j: TermId,
    st: TermId,
    span: Span,
) -> TermId {
    let (st_s, cur_s, out_s, ins_s) = (c.fresh_sym(), c.fresh_sym(), c.fresh_sym(), c.fresh_sym());
    let av = kvar(c, acc_s, span);
    let cur = kprim(c, Prim::TupleGet, vec![av, j], span);
    let sv0 = kvar(c, st_s, span);
    let out = ktget(c, sv0, 0, span);
    let sv1 = kvar(c, st_s, span);
    let ins = ktget(c, sv1, 1, span);

    let beats = emit_kbetter(c, ent_s, cur_s, is_top, span);
    let o1_s = c.fresh_sym();
    let ov0 = kvar(c, out_s, span);
    let entv = kvar(c, ent_s, span);
    let o1 = kprim(c, Prim::ArrayPush, vec![ov0, entv], span);
    let o1v0 = kvar(c, o1_s, span);
    let o1_len = kprim(c, Prim::ArrayLen, vec![o1v0], span);
    let kv0 = kvar(c, k_s, span);
    let room_after = kprim(c, Prim::Lt, vec![o1_len, kv0], span);
    let o1v1 = kvar(c, o1_s, span);
    let cur_v0 = kvar(c, cur_s, span);
    let o2 = kprim(c, Prim::ArrayPush, vec![o1v1, cur_v0], span);
    let o1v2 = kvar(c, o1_s, span);
    let ins_arr = kif(c, room_after, o2, o1v2, span);
    let t_val = kbool(c, true, span);
    let yes_pair = ktup(c, vec![ins_arr, t_val], span);
    let yes_st = klet(c, o1_s, o1, yes_pair, span);

    let ov1 = kvar(c, out_s, span);
    let out_len = kprim(c, Prim::ArrayLen, vec![ov1], span);
    let kv1 = kvar(c, k_s, span);
    let has_room = kprim(c, Prim::Lt, vec![out_len, kv1], span);
    let ov2 = kvar(c, out_s, span);
    let cur_v1 = kvar(c, cur_s, span);
    let pushed_cur = kprim(c, Prim::ArrayPush, vec![ov2, cur_v1], span);
    let ov3 = kvar(c, out_s, span);
    let keep_arr = kif(c, has_room, pushed_cur, ov3, span);
    let iv0 = kvar(c, ins_s, span);
    let no_st = ktup(c, vec![keep_arr, iv0], span);

    let iv1 = kvar(c, ins_s, span);
    let not_ins = kprim(c, Prim::Not, vec![iv1], span);
    let do_ins = kprim(c, Prim::And, vec![not_ins, beats], span);
    let body = kif(c, do_ins, yes_st, no_st, span);
    let w_ins = klet(c, ins_s, ins, body, span);
    let w_out = klet(c, out_s, out, w_ins, span);
    let w_cur = klet(c, cur_s, cur, w_out, span);
    klet(c, st_s, st, w_cur, span)
}

fn emit_kproject_vals(c: &mut KernelLowerer<'_>, sorted_s: SymId, span: Span) -> TermId {
    let sv0 = kvar(c, sorted_s, span);
    let m = kprim(c, Prim::ArrayLen, vec![sv0], span);
    let init = ktup(c, Vec::new(), span);
    emit_kcounted_gen(c, m, init, span, |c2, i, acc| {
        let sv1 = kvar(c2, sorted_s, span);
        let tup = kprim(c2, Prim::TupleGet, vec![sv1, i], span);
        let val = ktget(c2, tup, 2, span);
        kprim(c2, Prim::ArrayPush, vec![acc, val], span)
    })
}
