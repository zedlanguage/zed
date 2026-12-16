//! `zed-kernel` reference oracle lowering for Wave Q2 extrema operations
//! (`.min`, `.max`, `.minMax`, `.minBy`, `.maxBy`, `.argMin`, `.argMax`).

#![forbid(unsafe_code)]

use zed_kernel::{Prim, TermId};
use zed_span::Span;

use crate::coll_search::{CollKeyKind, CollSearchOp, SearchKind};
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_coll::emit_kcounted_gen;

use super::search::{katom, kcall_cb, kif, kkey_at, ktget, ktup, with_kv_bindings};
use super::{kguard_non_atom, klet, klit_int, kprim, kvar};

pub(super) fn emit_kminmax_elem(
    ctx: &mut KernelLowerer<'_>,
    is_min: bool,
    coll: TermId,
    span: Span,
) -> TermId {
    let cmp = if is_min { Prim::Lt } else { Prim::Gt };
    kguard_non_atom(ctx, coll, span, |c, cs| {
        with_kv_bindings(c, cs, CollKeyKind::Index, span, |c1, _, vs, ls| {
            let z0 = klit_int(c1, 0, span);
            let lv0 = kvar(c1, ls, span);
            let has_any = kprim(c1, Prim::Lt, vec![z0, lv0], span);
            let vv0 = kvar(c1, vs, span);
            let z1 = klit_int(c1, 0, span);
            let first = kprim(c1, Prim::TupleGet, vec![vv0, z1], span);
            let lv1 = kvar(c1, ls, span);
            let one = klit_int(c1, 1, span);
            let rem = kprim(c1, Prim::Sub, vec![lv1, one], span);
            let lp = emit_kcounted_gen(c1, rem, first, span, |c2, i, best| {
                let (b_s, e_s) = (c2.fresh_sym(), c2.fresh_sym());
                let o2 = klit_int(c2, 1, span);
                let pos = kprim(c2, Prim::Add, vec![i, o2], span);
                let vv = kvar(c2, vs, span);
                let el = kprim(c2, Prim::TupleGet, vec![vv, pos], span);
                let ev1 = kvar(c2, e_s, span);
                let bv1 = kvar(c2, b_s, span);
                let better = kprim(c2, cmp, vec![ev1, bv1], span);
                let ev2 = kvar(c2, e_s, span);
                let bv2 = kvar(c2, b_s, span);
                let sel = kif(c2, better, ev2, bv2, span);
                let w_e = klet(c2, e_s, el, sel, span);
                klet(c2, b_s, best, w_e, span)
            });
            let emp = katom(c1, "empty", span);
            kif(c1, has_any, lp, emp, span)
        })
    })
}

pub(super) fn emit_kmin_max_pair(ctx: &mut KernelLowerer<'_>, coll: TermId, span: Span) -> TermId {
    kguard_non_atom(ctx, coll, span, |c, cs| {
        with_kv_bindings(c, cs, CollKeyKind::Index, span, |c1, _, vs, ls| {
            let z0 = klit_int(c1, 0, span);
            let lv0 = kvar(c1, ls, span);
            let has_any = kprim(c1, Prim::Lt, vec![z0, lv0], span);
            let f_s = c1.fresh_sym();
            let vv0 = kvar(c1, vs, span);
            let z1 = klit_int(c1, 0, span);
            let first = kprim(c1, Prim::TupleGet, vec![vv0, z1], span);
            let fv1 = kvar(c1, f_s, span);
            let fv2 = kvar(c1, f_s, span);
            let init = ktup(c1, vec![fv1, fv2], span);
            let lv1 = kvar(c1, ls, span);
            let one = klit_int(c1, 1, span);
            let rem = kprim(c1, Prim::Sub, vec![lv1, one], span);
            let lp = emit_kcounted_gen(c1, rem, init, span, |c2, i, st| {
                let (s_s, e_s) = (c2.fresh_sym(), c2.fresh_sym());
                let o2 = klit_int(c2, 1, span);
                let pos = kprim(c2, Prim::Add, vec![i, o2], span);
                let vv = kvar(c2, vs, span);
                let el = kprim(c2, Prim::TupleGet, vec![vv, pos], span);
                let sv0 = kvar(c2, s_s, span);
                let cmin = ktget(c2, sv0, 0, span);
                let sv1 = kvar(c2, s_s, span);
                let cmax = ktget(c2, sv1, 1, span);
                let ev0 = kvar(c2, e_s, span);
                let lt = kprim(c2, Prim::Lt, vec![ev0, cmin], span);
                let ev1 = kvar(c2, e_s, span);
                let sv2 = kvar(c2, s_s, span);
                let cmin2 = ktget(c2, sv2, 0, span);
                let nmin = kif(c2, lt, ev1, cmin2, span);
                let ev2 = kvar(c2, e_s, span);
                let gt = kprim(c2, Prim::Gt, vec![ev2, cmax], span);
                let ev3 = kvar(c2, e_s, span);
                let sv3 = kvar(c2, s_s, span);
                let cmax2 = ktget(c2, sv3, 1, span);
                let nmax = kif(c2, gt, ev3, cmax2, span);
                let nxt = ktup(c2, vec![nmin, nmax], span);
                let w_e = klet(c2, e_s, el, nxt, span);
                klet(c2, s_s, st, w_e, span)
            });
            let run = klet(c1, f_s, first, lp, span);
            let emp = katom(c1, "empty", span);
            kif(c1, has_any, run, emp, span)
        })
    })
}

pub(super) fn emit_kextrema_by(
    ctx: &mut KernelLowerer<'_>,
    op: CollSearchOp,
    coll: TermId,
    cb: TermId,
    span: Span,
) -> TermId {
    let cmp = if matches!(op.kind, SearchKind::MinBy | SearchKind::ArgMin) {
        Prim::Lt
    } else {
        Prim::Gt
    };
    let ret_key = matches!(op.kind, SearchKind::ArgMin | SearchKind::ArgMax);
    kguard_non_atom(ctx, coll, span, |c, cs| {
        kguard_non_atom(c, cb, span, |c1, fs| {
            with_kv_bindings(c1, cs, op.key_kind, span, |c2, ks, vs, ls| {
                let z0 = klit_int(c2, 0, span);
                let lv0 = kvar(c2, ls, span);
                let has_any = kprim(c2, Prim::Lt, vec![z0, lv0], span);
                let (p0_s, e0_s, res_s) = (c2.fresh_sym(), c2.fresh_sym(), c2.fresh_sym());
                let vv0 = kvar(c2, vs, span);
                let p0v = kvar(c2, p0_s, span);
                let e0 = kprim(c2, Prim::TupleGet, vec![vv0, p0v], span);
                let s0 = kcall_cb(c2, fs, op.two_arg, ks, e0_s, p0_s, op.key_kind, span);
                let b0 = if ret_key {
                    kkey_at(c2, ks, e0_s, p0_s, op.key_kind, span)
                } else {
                    kvar(c2, e0_s, span)
                };
                let init = ktup(c2, vec![s0, b0], span);
                let lv1 = kvar(c2, ls, span);
                let one = klit_int(c2, 1, span);
                let rem = kprim(c2, Prim::Sub, vec![lv1, one], span);
                let lp = emit_kcounted_gen(c2, rem, init, span, |c3, i, st| {
                    let (st_s, pos_s, el_s, sc_s) = (
                        c3.fresh_sym(),
                        c3.fresh_sym(),
                        c3.fresh_sym(),
                        c3.fresh_sym(),
                    );
                    let o2 = klit_int(c3, 1, span);
                    let pos = kprim(c3, Prim::Add, vec![i, o2], span);
                    let vv = kvar(c3, vs, span);
                    let pv = kvar(c3, pos_s, span);
                    let el = kprim(c3, Prim::TupleGet, vec![vv, pv], span);
                    let sc = kcall_cb(c3, fs, op.two_arg, ks, el_s, pos_s, op.key_kind, span);
                    let sv0 = kvar(c3, st_s, span);
                    let bsc = ktget(c3, sv0, 0, span);
                    let scv0 = kvar(c3, sc_s, span);
                    let better = kprim(c3, cmp, vec![scv0, bsc], span);
                    let cand_out = if ret_key {
                        kkey_at(c3, ks, el_s, pos_s, op.key_kind, span)
                    } else {
                        kvar(c3, el_s, span)
                    };
                    let scv1 = kvar(c3, sc_s, span);
                    let take = ktup(c3, vec![scv1, cand_out], span);
                    let sv1 = kvar(c3, st_s, span);
                    let sel = kif(c3, better, take, sv1, span);
                    let w_sc = klet(c3, sc_s, sc, sel, span);
                    let w_el = klet(c3, el_s, el, w_sc, span);
                    let w_pos = klet(c3, pos_s, pos, w_el, span);
                    klet(c3, st_s, st, w_pos, span)
                });
                let rv = kvar(c2, res_s, span);
                let out = ktget(c2, rv, 1, span);
                let w_res = klet(c2, res_s, lp, out, span);
                let w_e0 = klet(c2, e0_s, e0, w_res, span);
                let z1 = klit_int(c2, 0, span);
                let run = klet(c2, p0_s, z1, w_e0, span);
                let emp = katom(c2, "empty", span);
                kif(c2, has_any, run, emp, span)
            })
        })
    })
}
