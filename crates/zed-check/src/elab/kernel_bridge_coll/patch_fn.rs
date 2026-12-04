//! Exact `zed-kernel` lowering for dynamic `xs.patch(delta)` (`ArrayPatch`) and
//! `f.patch(delta)` (`FnPatch`) (`design/03-04 §4.5`, `R5-03/ddg-static-gen-b`, `F-12`).

use zed_intern::SymId;
use zed_kernel::{MatchArm, Pattern, Prim, Term, TermId};
use zed_span::Span;

use super::patch::{
    KPatchAtoms, emit_kcounted_gen, kapp1, klet, klit_atom, klit_bool, klit_int,
    kmatch_patch_failure, kprim, kprim1, kprim2_vars, kprim3_vv, kvar,
};
use crate::elab::kernel_bridge::KernelLowerer;

/// Emits kernel term for dynamic rank-level array `xs.patch(delta)` (`ArrayPatch`).
pub(super) fn emit_karray_patch(
    ctx: &mut KernelLowerer<'_>,
    arr_t: TermId,
    delta_t: TermId,
    ranked: bool,
    check_oob: bool,
    span: Span,
) -> TermId {
    let atoms = KPatchAtoms::lookup(ctx);
    let (xs_s, d_s, ks_s, len_s) = (
        ctx.fresh_sym(),
        ctx.fresh_sym(),
        ctx.fresh_sym(),
        ctx.fresh_sym(),
    );
    let keys_t = kprim1(ctx, Prim::MapKeys, d_s, span);
    let len_t = kprim1(ctx, Prim::ArrayLen, xs_s, span);
    let patch_body = emit_karray_patch_loop(ctx, xs_s, d_s, ks_s, ranked, atoms, span);
    let core = if check_oob {
        let n_keys = kprim1(ctx, Prim::ArrayLen, ks_s, span);
        let init_ok = klit_bool(ctx, true, span);
        let all_ok = emit_kcounted_gen(ctx, n_keys, init_ok, span, |c, idx, ok| {
            let k_s = c.fresh_sym();
            let ksv = kvar(c, ks_s, span);
            let k = kprim(c, Prim::TupleGet, vec![ksv, idx], span);
            let kv0 = kvar(c, k_s, span);
            let z = klit_int(c, 0, span);
            let ge0 = kprim(c, Prim::Ge, vec![kv0, z], span);
            let ltn = kprim2_vars(c, Prim::Lt, k_s, len_s, span);
            let in_b = kprim(c, Prim::And, vec![ge0, ltn], span);
            let res = kprim(c, Prim::And, vec![ok, in_b], span);
            klet(c, k_s, k, res, span)
        });
        let oob = klit_atom(ctx, atoms.oob, span);
        ctx.arena.alloc_spanned(
            Term::If {
                cond: all_ok,
                then_br: patch_body,
                else_br: oob,
            },
            span,
        )
    } else {
        patch_body
    };
    let b0 = klet(ctx, len_s, len_t, core, span);
    let b1 = klet(ctx, ks_s, keys_t, b0, span);
    let b2 = klet(ctx, d_s, delta_t, b1, span);
    klet(ctx, xs_s, arr_t, b2, span)
}

fn emit_karray_patch_loop(
    ctx: &mut KernelLowerer<'_>,
    xs_s: SymId,
    d_s: SymId,
    ks_s: SymId,
    ranked: bool,
    atoms: KPatchAtoms,
    span: Span,
) -> TermId {
    let n_keys = kprim1(ctx, Prim::ArrayLen, ks_s, span);
    let init = kvar(ctx, xs_s, span);
    emit_kcounted_gen(ctx, n_keys, init, span, |c, idx, acc| {
        let k_s = c.fresh_sym();
        let ksv = kvar(c, ks_s, span);
        let k_t = kprim(c, Prim::TupleGet, vec![ksv, idx], span);
        let raw_e = kprim2_vars(c, Prim::MapGet, d_s, k_s, span);
        let body = if ranked {
            let es_s = c.fresh_sym();
            let edits_t = kprim(c, Prim::MapValues, vec![raw_e], span);
            let n_ed = kprim1(c, Prim::ArrayLen, es_s, span);
            let inner = emit_kcounted_gen(c, n_ed, acc, span, |c2, eidx, acc2| {
                let esv = kvar(c2, es_s, span);
                let ed = kprim(c2, Prim::TupleGet, vec![esv, eidx], span);
                let kv = kvar(c2, k_s, span);
                emit_karray_edit(c2, acc2, kv, ed, atoms, span)
            });
            klet(c, es_s, edits_t, inner, span)
        } else {
            let kv = kvar(c, k_s, span);
            emit_karray_edit(c, acc, kv, raw_e, atoms, span)
        };
        klet(c, k_s, k_t, body, span)
    })
}

fn emit_karray_edit(
    ctx: &mut KernelLowerer<'_>,
    acc: TermId,
    key: TermId,
    edit: TermId,
    atoms: KPatchAtoms,
    span: Span,
) -> TermId {
    let (a_s, k_s, v_s, f_s, old_s) = (
        ctx.fresh_sym(),
        ctx.fresh_sym(),
        ctx.fresh_sym(),
        ctx.fresh_sym(),
        ctx.fresh_sym(),
    );
    let vv = kvar(ctx, v_s, span);
    let set_body = kprim3_vv(ctx, Prim::ArraySet, a_s, k_s, vv, span);
    let old = kprim2_vars(ctx, Prim::TupleGet, a_s, k_s, span);
    let call = kapp1(ctx, f_s, old_s, span);
    let set_u = kprim3_vv(ctx, Prim::ArraySet, a_s, k_s, call, span);
    let upd_body = klet(ctx, old_s, old, set_u, span);
    let keep_m = kvar(ctx, a_s, span);
    let m = ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: edit,
            arms: vec![
                MatchArm {
                    pattern: Pattern::Atom {
                        name: atoms.set,
                        payload: vec![Pattern::Bind(v_s)],
                    },
                    body: set_body,
                },
                MatchArm {
                    pattern: Pattern::Atom {
                        name: atoms.update,
                        payload: vec![Pattern::Bind(f_s)],
                    },
                    body: upd_body,
                },
                MatchArm {
                    pattern: Pattern::Wildcard,
                    body: keep_m,
                },
            ],
        },
        span,
    );
    let inner = klet(ctx, k_s, key, m, span);
    klet(ctx, a_s, acc, inner, span)
}

/// Emits kernel closure for `f.patch(delta)` (`FnPatch`).
pub(super) fn emit_kfn_patch(
    ctx: &mut KernelLowerer<'_>,
    fn_t: TermId,
    delta_t: TermId,
    ranked: bool,
    span: Span,
) -> TermId {
    let atoms = KPatchAtoms::lookup(ctx);
    let (f_s, d_s, x_s) = (ctx.fresh_sym(), ctx.fresh_sym(), ctx.fresh_sym());
    let has_k = kprim2_vars(ctx, Prim::ContainsKey, x_s, d_s, span);
    let base_miss = kapp1(ctx, f_s, x_s, span);
    let raw_e = kprim2_vars(ctx, Prim::MapGet, d_s, x_s, span);
    let hit = if ranked {
        emit_kranked_fn_hit(ctx, f_s, x_s, raw_e, atoms, span)
    } else {
        emit_kunranked_fn_hit(ctx, f_s, x_s, raw_e, atoms, span)
    };
    let lam_body = ctx.arena.alloc_spanned(
        Term::If {
            cond: has_k,
            then_br: hit,
            else_br: base_miss,
        },
        span,
    );
    let lam = ctx.arena.alloc_spanned(
        Term::Lambda {
            params: vec![x_s],
            body: lam_body,
        },
        span,
    );
    let b1 = klet(ctx, d_s, delta_t, lam, span);
    klet(ctx, f_s, fn_t, b1, span)
}

fn emit_kunranked_fn_hit(
    ctx: &mut KernelLowerer<'_>,
    f_s: SymId,
    x_s: SymId,
    raw_e: TermId,
    atoms: KPatchAtoms,
    span: Span,
) -> TermId {
    let (e_s, v_s) = (ctx.fresh_sym(), ctx.fresh_sym());
    let set_v = kvar(ctx, v_s, span);
    let init_v = kapp1(ctx, f_s, x_s, span);
    let ev = kvar(ctx, e_s, span);
    let other_v = emit_kfn_edit(ctx, init_v, ev, atoms, span);
    let scr = kvar(ctx, e_s, span);
    let m = ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: scr,
            arms: vec![
                MatchArm {
                    pattern: Pattern::Atom {
                        name: atoms.set,
                        payload: vec![Pattern::Bind(v_s)],
                    },
                    body: set_v,
                },
                MatchArm {
                    pattern: Pattern::Wildcard,
                    body: other_v,
                },
            ],
        },
        span,
    );
    klet(ctx, e_s, raw_e, m, span)
}

fn emit_kranked_fn_hit(
    ctx: &mut KernelLowerer<'_>,
    f_s: SymId,
    x_s: SymId,
    raw_e: TermId,
    atoms: KPatchAtoms,
    span: Span,
) -> TermId {
    let (es_s, n_s, v_s) = (ctx.fresh_sym(), ctx.fresh_sym(), ctx.fresh_sym());
    let edits_t = kprim(ctx, Prim::MapValues, vec![raw_e], span);
    let n_ed = kprim1(ctx, Prim::ArrayLen, es_s, span);
    let z0 = klit_int(ctx, 0, span);
    let nv = kvar(ctx, n_s, span);
    let has_ed = kprim(ctx, Prim::Lt, vec![z0, nv], span);

    let empty_br = kapp1(ctx, f_s, x_s, span);
    let esv0 = kvar(ctx, es_s, span);
    let idx0 = klit_int(ctx, 0, span);
    let first = kprim(ctx, Prim::TupleGet, vec![esv0, idx0], span);

    let nv1 = kvar(ctx, n_s, span);
    let one1 = klit_int(ctx, 1, span);
    let rem = kprim(ctx, Prim::Sub, vec![nv1, one1], span);
    let init_set = kvar(ctx, v_s, span);
    let lazy_br = emit_kcounted_gen(ctx, rem, init_set, span, |c, k, cur| {
        let one_t = klit_int(c, 1, span);
        let eidx = kprim(c, Prim::Add, vec![k, one_t], span);
        let esv = kvar(c, es_s, span);
        let ed = kprim(c, Prim::TupleGet, vec![esv, eidx], span);
        emit_kfn_edit(c, cur, ed, atoms, span)
    });

    let nv2 = kvar(ctx, n_s, span);
    let init_v = kapp1(ctx, f_s, x_s, span);
    let eager_br = emit_kcounted_gen(ctx, nv2, init_v, span, |c, eidx, cur| {
        let esv = kvar(c, es_s, span);
        let ed = kprim(c, Prim::TupleGet, vec![esv, eidx], span);
        emit_kfn_edit(c, cur, ed, atoms, span)
    });

    let non_empty = ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: first,
            arms: vec![
                MatchArm {
                    pattern: Pattern::Atom {
                        name: atoms.set,
                        payload: vec![Pattern::Bind(v_s)],
                    },
                    body: lazy_br,
                },
                MatchArm {
                    pattern: Pattern::Wildcard,
                    body: eager_br,
                },
            ],
        },
        span,
    );
    let branched = ctx.arena.alloc_spanned(
        Term::If {
            cond: has_ed,
            then_br: non_empty,
            else_br: empty_br,
        },
        span,
    );
    let b1 = klet(ctx, n_s, n_ed, branched, span);
    klet(ctx, es_s, edits_t, b1, span)
}

fn kguard_sticky_fn(
    ctx: &mut KernelLowerer<'_>,
    c_s: SymId,
    normal: TermId,
    atoms: KPatchAtoms,
    span: Span,
) -> TermId {
    let scr = kvar(ctx, c_s, span);
    let keep = kvar(ctx, c_s, span);
    kmatch_patch_failure(ctx, scr, keep, Pattern::Wildcard, normal, atoms, span)
}

fn emit_kfn_edit(
    ctx: &mut KernelLowerer<'_>,
    cur: TermId,
    edit: TermId,
    atoms: KPatchAtoms,
    span: Span,
) -> TermId {
    let (c_s, v_s, f_s, iv_s) = (
        ctx.fresh_sym(),
        ctx.fresh_sym(),
        ctx.fresh_sym(),
        ctx.fresh_sym(),
    );
    let upd_call = kapp1(ctx, f_s, c_s, span);
    let upd_body = kguard_sticky_fn(ctx, c_s, upd_call, atoms, span);
    let ex = klit_atom(ctx, atoms.exists, span);
    let ins_body = kguard_sticky_fn(ctx, c_s, ex, atoms, span);
    let ms = klit_atom(ctx, atoms.missing, span);
    let del_body = kguard_sticky_fn(ctx, c_s, ms, atoms, span);
    let set_body = kvar(ctx, v_s, span);
    let keep_m = kvar(ctx, c_s, span);
    let m = ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: edit,
            arms: vec![
                MatchArm {
                    pattern: Pattern::Atom {
                        name: atoms.set,
                        payload: vec![Pattern::Bind(v_s)],
                    },
                    body: set_body,
                },
                MatchArm {
                    pattern: Pattern::Atom {
                        name: atoms.update,
                        payload: vec![Pattern::Bind(f_s)],
                    },
                    body: upd_body,
                },
                MatchArm {
                    pattern: Pattern::Atom {
                        name: atoms.insert,
                        payload: vec![Pattern::Bind(iv_s)],
                    },
                    body: ins_body,
                },
                MatchArm {
                    pattern: Pattern::Atom {
                        name: atoms.delete,
                        payload: Vec::new(),
                    },
                    body: del_body,
                },
                MatchArm {
                    pattern: Pattern::Wildcard,
                    body: keep_m,
                },
            ],
        },
        span,
    );
    klet(ctx, c_s, cur, m, span)
}
