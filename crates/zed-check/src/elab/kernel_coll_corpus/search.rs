//! `zed-kernel` reference oracle lowering for Wave Q2 witness searches,
//! uniqueness, `.foldr`, `.reduce`, and `.toArray` (`design/03-03 §3.4.1`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_kernel::{Prim, Term, TermId, Value};
use zed_span::Span;

use crate::coll_search::{CollKeyKind, CollSearchOp, SearchKind};
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_coll::emit_kcounted_gen;

use super::extrema::{emit_kextrema_by, emit_kmin_max_pair, emit_kminmax_elem};
use super::topk::emit_ktop_bottom_k;
use super::{kguard_non_atom, klet, klit_int, kprim, kvar};

/// Emits `zed-kernel` oracle terms for every Wave Q2 [`CollSearchOp`].
pub(crate) fn emit_kernel_search_op(
    ctx: &mut KernelLowerer<'_>,
    op: CollSearchOp,
    args: &[TermId],
    span: Span,
) -> TermId {
    match op.kind {
        SearchKind::Find
        | SearchKind::FindLast
        | SearchKind::FindAny
        | SearchKind::FindKey
        | SearchKind::FindEntry
        | SearchKind::FindMap => emit_kwitness_search(ctx, op, args[0], args[1], span),
        SearchKind::Only => emit_konly_zero(ctx, args[0], span),
        SearchKind::OnlyPred => emit_konly_pred(ctx, op, args[0], args[1], span),
        SearchKind::Min | SearchKind::Max => {
            emit_kminmax_elem(ctx, op.kind == SearchKind::Min, args[0], span)
        }
        SearchKind::MinMax => emit_kmin_max_pair(ctx, args[0], span),
        SearchKind::MinBy | SearchKind::MaxBy | SearchKind::ArgMin | SearchKind::ArgMax => {
            emit_kextrema_by(ctx, op, args[0], args[1], span)
        }
        SearchKind::TopK | SearchKind::BottomK => {
            let by_fn = op.has_by.then(|| args[2]);
            emit_ktop_bottom_k(ctx, op, args[0], args[1], by_fn, span)
        }
        SearchKind::Foldr => emit_kfoldr(ctx, args[0], args[1], args[2], span),
        SearchKind::Reduce2 => emit_kreduce2(ctx, args[0], args[1], args[2], span),
        SearchKind::Reduce1 => emit_kreduce1(ctx, args[0], args[1], span),
        SearchKind::ToArray => kguard_non_atom(ctx, args[0], span, |c, cs| {
            let cv = kvar(c, cs, span);
            kprim(c, Prim::SeqOrderedValues, vec![cv], span)
        }),
    }
}

pub(super) fn katom(ctx: &mut KernelLowerer<'_>, name: &str, span: Span) -> TermId {
    let sym = ctx.interner.get(name).unwrap_or(SymId(0));
    ctx.arena.alloc_spanned(
        Term::Atom {
            name: sym,
            payload: Vec::new(),
        },
        span,
    )
}

pub(super) fn kbool(ctx: &mut KernelLowerer<'_>, b: bool, span: Span) -> TermId {
    ctx.arena.alloc_spanned(Term::Lit(Value::Bool(b)), span)
}

pub(super) fn kif(
    ctx: &mut KernelLowerer<'_>,
    cond: TermId,
    then_br: TermId,
    else_br: TermId,
    span: Span,
) -> TermId {
    ctx.arena.alloc_spanned(
        Term::If {
            cond,
            then_br,
            else_br,
        },
        span,
    )
}

pub(super) fn ktup(ctx: &mut KernelLowerer<'_>, items: Vec<TermId>, span: Span) -> TermId {
    ctx.arena.alloc_spanned(Term::Tuple(items), span)
}

pub(super) fn ktget(ctx: &mut KernelLowerer<'_>, tup: TermId, idx: i64, span: Span) -> TermId {
    let i = klit_int(ctx, idx, span);
    kprim(ctx, Prim::TupleGet, vec![tup, i], span)
}

pub(super) fn kkey_at(
    ctx: &mut KernelLowerer<'_>,
    keys_s: Option<SymId>,
    elem_s: SymId,
    pos_s: SymId,
    key_kind: CollKeyKind,
    span: Span,
) -> TermId {
    match key_kind {
        CollKeyKind::Index => kvar(ctx, pos_s, span),
        CollKeyKind::SelfVal => kvar(ctx, elem_s, span),
        CollKeyKind::MapKeys => match keys_s {
            Some(ks) => {
                let kv = kvar(ctx, ks, span);
                let pv = kvar(ctx, pos_s, span);
                kprim(ctx, Prim::TupleGet, vec![kv, pv], span)
            }
            None => kvar(ctx, pos_s, span),
        },
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "kernel callback helper handles 1-arg and 2-arg (k, v) invocation uniformly"
)]
pub(super) fn kcall_cb(
    ctx: &mut KernelLowerer<'_>,
    fn_s: SymId,
    two_arg: bool,
    keys_s: Option<SymId>,
    elem_s: SymId,
    pos_s: SymId,
    key_kind: CollKeyKind,
    span: Span,
) -> TermId {
    let callee = kvar(ctx, fn_s, span);
    let ev = kvar(ctx, elem_s, span);
    let args = if two_arg {
        let kv = kkey_at(ctx, keys_s, elem_s, pos_s, key_kind, span);
        vec![kv, ev]
    } else {
        vec![ev]
    };
    ctx.arena.alloc_spanned(Term::App { callee, args }, span)
}

pub(super) fn with_kv_bindings<F>(
    ctx: &mut KernelLowerer<'_>,
    coll_s: SymId,
    key_kind: CollKeyKind,
    span: Span,
    build: F,
) -> TermId
where
    F: FnOnce(&mut KernelLowerer<'_>, Option<SymId>, SymId, SymId) -> TermId,
{
    let vals_s = ctx.fresh_sym();
    let len_s = ctx.fresh_sym();
    let keys_s = (key_kind == CollKeyKind::MapKeys).then(|| ctx.fresh_sym());
    let body = build(ctx, keys_s, vals_s, len_s);
    let v1 = kvar(ctx, vals_s, span);
    let len = kprim(ctx, Prim::ArrayLen, vec![v1], span);
    let with_len = klet(ctx, len_s, len, body, span);
    let with_keys = if let Some(ks) = keys_s {
        let cv = kvar(ctx, coll_s, span);
        let mk = kprim(ctx, Prim::MapKeys, vec![cv], span);
        klet(ctx, ks, mk, with_len, span)
    } else {
        with_len
    };
    let cv = kvar(ctx, coll_s, span);
    let sv = kprim(ctx, Prim::SeqOrderedValues, vec![cv], span);
    klet(ctx, vals_s, sv, with_keys, span)
}

fn emit_kwitness_search(
    ctx: &mut KernelLowerer<'_>,
    op: CollSearchOp,
    coll: TermId,
    cb: TermId,
    span: Span,
) -> TermId {
    let rev = op.kind == SearchKind::FindLast;
    kguard_non_atom(ctx, coll, span, |c, cs| {
        kguard_non_atom(c, cb, span, |c1, fs| {
            with_kv_bindings(c1, cs, op.key_kind, span, |c2, ks, vs, ls| {
                let init_f = kbool(c2, false, span);
                let init_o = katom(c2, "none", span);
                let init = ktup(c2, vec![init_f, init_o], span);
                let lv = kvar(c2, ls, span);
                let res_s = c2.fresh_sym();
                let lp = emit_kcounted_gen(c2, lv, init, span, |c3, idx, st| {
                    emit_kwitness_step(c3, op, rev, fs, ks, vs, ls, idx, st, span)
                });
                let rv = kvar(c2, res_s, span);
                let out = ktget(c2, rv, 1, span);
                klet(c2, res_s, lp, out, span)
            })
        })
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "witness loop step threads op, direction, callback, kv bindings, and state"
)]
fn emit_kwitness_step(
    c: &mut KernelLowerer<'_>,
    op: CollSearchOp,
    rev: bool,
    fs: SymId,
    ks: Option<SymId>,
    vs: SymId,
    ls: SymId,
    idx: TermId,
    st: TermId,
    span: Span,
) -> TermId {
    let (st_s, pos_s, el_s) = (c.fresh_sym(), c.fresh_sym(), c.fresh_sym());
    let st_v0 = kvar(c, st_s, span);
    let st_found = ktget(c, st_v0, 0, span);
    let pos_val = if rev {
        let lv = kvar(c, ls, span);
        let one = klit_int(c, 1, span);
        let lm1 = kprim(c, Prim::Sub, vec![lv, one], span);
        kprim(c, Prim::Sub, vec![lm1, idx], span)
    } else {
        idx
    };
    let vv = kvar(c, vs, span);
    let pv = kvar(c, pos_s, span);
    let elem = kprim(c, Prim::TupleGet, vec![vv, pv], span);
    let check_body = if op.kind == SearchKind::FindMap {
        let m_s = c.fresh_sym();
        let mapped = kcall_cb(c, fs, op.two_arg, ks, el_s, pos_s, op.key_kind, span);
        let mv1 = kvar(c, m_s, span);
        let nv = katom(c, "none", span);
        let is_none = kprim(c, Prim::Eq, vec![mv1, nv], span);
        let tb = kbool(c, true, span);
        let mv2 = kvar(c, m_s, span);
        let take = ktup(c, vec![tb, mv2], span);
        let sv1 = kvar(c, st_s, span);
        let br = kif(c, is_none, sv1, take, span);
        klet(c, m_s, mapped, br, span)
    } else {
        let pred = kcall_cb(c, fs, op.two_arg, ks, el_s, pos_s, op.key_kind, span);
        let cand = match op.kind {
            SearchKind::FindKey => kkey_at(c, ks, el_s, pos_s, op.key_kind, span),
            SearchKind::FindEntry => {
                let kv = kkey_at(c, ks, el_s, pos_s, op.key_kind, span);
                let ev = kvar(c, el_s, span);
                ktup(c, vec![kv, ev], span)
            }
            _ => kvar(c, el_s, span),
        };
        let tb = kbool(c, true, span);
        let take = ktup(c, vec![tb, cand], span);
        let sv1 = kvar(c, st_s, span);
        kif(c, pred, take, sv1, span)
    };
    let with_el = klet(c, el_s, elem, check_body, span);
    let with_pos = klet(c, pos_s, pos_val, with_el, span);
    let sv2 = kvar(c, st_s, span);
    let br = kif(c, st_found, sv2, with_pos, span);
    klet(c, st_s, st, br, span)
}

fn emit_konly_zero(ctx: &mut KernelLowerer<'_>, coll: TermId, span: Span) -> TermId {
    kguard_non_atom(ctx, coll, span, |c, cs| {
        with_kv_bindings(c, cs, CollKeyKind::Index, span, |c1, _, vs, ls| {
            let l0 = kvar(c1, ls, span);
            let z0 = klit_int(c1, 0, span);
            let is_emp = kprim(c1, Prim::Eq, vec![l0, z0], span);
            let l1 = kvar(c1, ls, span);
            let o1 = klit_int(c1, 1, span);
            let is_one = kprim(c1, Prim::Eq, vec![l1, o1], span);
            let vv = kvar(c1, vs, span);
            let z1 = klit_int(c1, 0, span);
            let sole = kprim(c1, Prim::TupleGet, vec![vv, z1], span);
            let mult = katom(c1, "multiple", span);
            let non_emp = kif(c1, is_one, sole, mult, span);
            let emp = katom(c1, "empty", span);
            kif(c1, is_emp, emp, non_emp, span)
        })
    })
}

fn emit_konly_pred(
    ctx: &mut KernelLowerer<'_>,
    op: CollSearchOp,
    coll: TermId,
    cb: TermId,
    span: Span,
) -> TermId {
    kguard_non_atom(ctx, coll, span, |c, cs| {
        kguard_non_atom(c, cb, span, |c1, fs| {
            with_kv_bindings(c1, cs, op.key_kind, span, |c2, ks, vs, ls| {
                let z0 = klit_int(c2, 0, span);
                let nv = katom(c2, "none", span);
                let init = ktup(c2, vec![z0, nv], span);
                let lv = kvar(c2, ls, span);
                let res_s = c2.fresh_sym();
                let lp = emit_kcounted_gen(c2, lv, init, span, |c3, idx, st| {
                    emit_konly_pred_step(c3, op, fs, ks, vs, idx, st, span)
                });
                let rv = kvar(c2, res_s, span);
                let out = ktget(c2, rv, 1, span);
                klet(c2, res_s, lp, out, span)
            })
        })
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "only(pred) step threads op, callback, kv bindings, index, and state"
)]
fn emit_konly_pred_step(
    c3: &mut KernelLowerer<'_>,
    op: CollSearchOp,
    fs: SymId,
    ks: Option<SymId>,
    vs: SymId,
    idx: TermId,
    st: TermId,
    span: Span,
) -> TermId {
    let (st_s, pos_s, el_s) = (c3.fresh_sym(), c3.fresh_sym(), c3.fresh_sym());
    let sv0 = kvar(c3, st_s, span);
    let cnt = ktget(c3, sv0, 0, span);
    let two = klit_int(c3, 2, span);
    let done = kprim(c3, Prim::Ge, vec![cnt, two], span);
    let vv = kvar(c3, vs, span);
    let pv = kvar(c3, pos_s, span);
    let elem = kprim(c3, Prim::TupleGet, vec![vv, pv], span);
    let pred = kcall_cb(c3, fs, op.two_arg, ks, el_s, pos_s, op.key_kind, span);
    let sv1 = kvar(c3, st_s, span);
    let c0 = ktget(c3, sv1, 0, span);
    let one = klit_int(c3, 1, span);
    let c1v = kprim(c3, Prim::Add, vec![c0, one], span);
    let sv2 = kvar(c3, st_s, span);
    let c0b = ktget(c3, sv2, 0, span);
    let z0 = klit_int(c3, 0, span);
    let is_first = kprim(c3, Prim::Eq, vec![c0b, z0], span);
    let ev = kvar(c3, el_s, span);
    let mult = katom(c3, "multiple", span);
    let out_v = kif(c3, is_first, ev, mult, span);
    let upd = ktup(c3, vec![c1v, out_v], span);
    let sv3 = kvar(c3, st_s, span);
    let body = kif(c3, pred, upd, sv3, span);
    let w_el = klet(c3, el_s, elem, body, span);
    let w_pos = klet(c3, pos_s, idx, w_el, span);
    let sv4 = kvar(c3, st_s, span);
    let br = kif(c3, done, sv4, w_pos, span);
    klet(c3, st_s, st, br, span)
}

fn emit_kfoldr(
    ctx: &mut KernelLowerer<'_>,
    coll: TermId,
    init: TermId,
    step_fn: TermId,
    span: Span,
) -> TermId {
    kguard_non_atom(ctx, coll, span, |c, cs| {
        kguard_non_atom(c, step_fn, span, |c1, fs| {
            with_kv_bindings(c1, cs, CollKeyKind::Index, span, |c2, _, vs, ls| {
                let init_s = c2.fresh_sym();
                let lv = kvar(c2, ls, span);
                let iv = kvar(c2, init_s, span);
                let lp = emit_kcounted_gen(c2, lv, iv, span, |c3, i, acc| {
                    let lv2 = kvar(c3, ls, span);
                    let one = klit_int(c3, 1, span);
                    let lm1 = kprim(c3, Prim::Sub, vec![lv2, one], span);
                    let pos = kprim(c3, Prim::Sub, vec![lm1, i], span);
                    let vv = kvar(c3, vs, span);
                    let el = kprim(c3, Prim::TupleGet, vec![vv, pos], span);
                    let callee = kvar(c3, fs, span);
                    c3.arena.alloc_spanned(
                        Term::App {
                            callee,
                            args: vec![el, acc],
                        },
                        span,
                    )
                });
                klet(c2, init_s, init, lp, span)
            })
        })
    })
}

fn emit_kreduce2(
    ctx: &mut KernelLowerer<'_>,
    coll: TermId,
    op_fn: TermId,
    init: TermId,
    span: Span,
) -> TermId {
    kguard_non_atom(ctx, coll, span, |c, cs| {
        kguard_non_atom(c, op_fn, span, |c1, fs| {
            with_kv_bindings(c1, cs, CollKeyKind::Index, span, |c2, _, vs, ls| {
                let init_s = c2.fresh_sym();
                let lv = kvar(c2, ls, span);
                let iv = kvar(c2, init_s, span);
                let lp = emit_kcounted_gen(c2, lv, iv, span, |c3, i, acc| {
                    let vv = kvar(c3, vs, span);
                    let el = kprim(c3, Prim::TupleGet, vec![vv, i], span);
                    let callee = kvar(c3, fs, span);
                    c3.arena.alloc_spanned(
                        Term::App {
                            callee,
                            args: vec![acc, el],
                        },
                        span,
                    )
                });
                klet(c2, init_s, init, lp, span)
            })
        })
    })
}

fn emit_kreduce1(ctx: &mut KernelLowerer<'_>, coll: TermId, op_fn: TermId, span: Span) -> TermId {
    kguard_non_atom(ctx, coll, span, |c, cs| {
        kguard_non_atom(c, op_fn, span, |c1, fs| {
            with_kv_bindings(c1, cs, CollKeyKind::Index, span, |c2, _, vs, ls| {
                let z0 = klit_int(c2, 0, span);
                let lv0 = kvar(c2, ls, span);
                let has_any = kprim(c2, Prim::Lt, vec![z0, lv0], span);
                let vv0 = kvar(c2, vs, span);
                let z1 = klit_int(c2, 0, span);
                let first = kprim(c2, Prim::TupleGet, vec![vv0, z1], span);
                let lv1 = kvar(c2, ls, span);
                let one = klit_int(c2, 1, span);
                let rem = kprim(c2, Prim::Sub, vec![lv1, one], span);
                let lp = emit_kcounted_gen(c2, rem, first, span, |c3, i, acc| {
                    let o2 = klit_int(c3, 1, span);
                    let pos = kprim(c3, Prim::Add, vec![i, o2], span);
                    let vv = kvar(c3, vs, span);
                    let el = kprim(c3, Prim::TupleGet, vec![vv, pos], span);
                    let callee = kvar(c3, fs, span);
                    c3.arena.alloc_spanned(
                        Term::App {
                            callee,
                            args: vec![acc, el],
                        },
                        span,
                    )
                });
                let emp = katom(c2, "empty", span);
                kif(c2, has_any, lp, emp, span)
            })
        })
    })
}
