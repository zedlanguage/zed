//! Exact `zed-kernel` lowering for dynamic positional `xs.splice(delta)`
//! (`design/03-04 §4.5`, `R5-03/ddg-static-gen-b`, `F-12`), matching the ZIR
//! gap-before-entry and `#outOfBounds` lowering bit-for-bit.

use zed_intern::SymId;
use zed_kernel::{MatchArm, Pattern, Prim, Term, TermId};
use zed_span::Span;

use super::patch::{
    KPatchAtoms, emit_kcounted_gen, kapp1, klet, klit_atom, klit_bool, klit_int, kprim, kprim1,
    kprim2_vars, ktuple2, kvar,
};
use crate::elab::kernel_bridge::KernelLowerer;

/// Emits kernel term for dynamic `xs.splice(delta)` (`ArraySplice`).
pub(super) fn emit_karray_splice(
    ctx: &mut KernelLowerer<'_>,
    arr_t: TermId,
    delta_t: TermId,
    ranked: bool,
    array_edits: bool,
    check_oob: bool,
    span: Span,
) -> TermId {
    let atoms = KPatchAtoms::lookup(ctx);
    let (xs_s, d_s, len_s) = (ctx.fresh_sym(), ctx.fresh_sym(), ctx.fresh_sym());
    let len_t = kprim1(ctx, Prim::ArrayLen, xs_s, span);
    let build = emit_ksplice_build(ctx, xs_s, d_s, len_s, ranked, array_edits, atoms, span);
    let core = if check_oob {
        let all_ok = emit_ksplice_oob_check(ctx, d_s, len_s, ranked, array_edits, atoms, span);
        let oob = klit_atom(ctx, atoms.oob, span);
        ctx.arena.alloc_spanned(
            Term::If {
                cond: all_ok,
                then_br: build,
                else_br: oob,
            },
            span,
        )
    } else {
        build
    };
    let b0 = klet(ctx, len_s, len_t, core, span);
    let b1 = klet(ctx, d_s, delta_t, b0, span);
    klet(ctx, xs_s, arr_t, b1, span)
}

fn emit_ksplice_oob_check(
    ctx: &mut KernelLowerer<'_>,
    d_s: SymId,
    len_s: SymId,
    ranked: bool,
    array_edits: bool,
    atoms: KPatchAtoms,
    span: Span,
) -> TermId {
    let ks_s = ctx.fresh_sym();
    let keys_t = kprim1(ctx, Prim::MapKeys, d_s, span);
    let n_keys = kprim1(ctx, Prim::ArrayLen, ks_s, span);
    let init_ok = klit_bool(ctx, true, span);
    let check_loop = emit_kcounted_gen(ctx, n_keys, init_ok, span, |c, idx, ok| {
        let k_s = c.fresh_sym();
        let ksv = kvar(c, ks_s, span);
        let k_t = kprim(c, Prim::TupleGet, vec![ksv, idx], span);
        let kv0 = kvar(c, k_s, span);
        let z0 = klit_int(c, 0, span);
        let ge0 = kprim(c, Prim::Ge, vec![kv0, z0], span);
        let len_le = kprim2_vars(c, Prim::Le, k_s, len_s, span);
        let in_b = kprim(c, Prim::And, vec![ge0, len_le], span);
        let is_end = kprim2_vars(c, Prim::Eq, k_s, len_s, span);

        let es_s = c.fresh_sym();
        let raw_e = kprim2_vars(c, Prim::MapGet, d_s, k_s, span);
        let edits_t = kmaterialize_edits(c, raw_e, ranked, array_edits, span);
        let n_ed = kprim1(c, Prim::ArrayLen, es_s, span);
        let end_ok = emit_kcounted_gen(c, n_ed, in_b, span, |c2, eidx, a| {
            let esv = kvar(c2, es_s, span);
            let ed = kprim(c2, Prim::TupleGet, vec![esv, eidx], span);
            let t_b = klit_bool(c2, true, span);
            let f_b = klit_bool(c2, false, span);
            let is_ins = c2.arena.alloc_spanned(
                Term::Match {
                    scrutinee: ed,
                    arms: vec![
                        MatchArm {
                            pattern: Pattern::Atom {
                                name: atoms.insert,
                                payload: vec![Pattern::Wildcard],
                            },
                            body: t_b,
                        },
                        MatchArm {
                            pattern: Pattern::Wildcard,
                            body: f_b,
                        },
                    ],
                },
                span,
            );
            kprim(c2, Prim::And, vec![a, is_ins], span)
        });
        let end_br = klet(c, es_s, edits_t, end_ok, span);
        let kv_e = kvar(c, k_s, span);
        let z_e = klit_int(c, 0, span);
        let ge0_e = kprim(c, Prim::Ge, vec![kv_e, z_e], span);
        let le_e = kprim2_vars(c, Prim::Le, k_s, len_s, span);
        let in_b_else = kprim(c, Prim::And, vec![ge0_e, le_e], span);
        let step_ok = c.arena.alloc_spanned(
            Term::If {
                cond: is_end,
                then_br: end_br,
                else_br: in_b_else,
            },
            span,
        );
        let next_ok = kprim(c, Prim::And, vec![ok, step_ok], span);
        klet(c, k_s, k_t, next_ok, span)
    });
    klet(ctx, ks_s, keys_t, check_loop, span)
}

#[expect(
    clippy::too_many_arguments,
    reason = "kernel splice builder threads lowerer, array/delta/len syms, mode flags, atoms, and span"
)]
fn emit_ksplice_build(
    ctx: &mut KernelLowerer<'_>,
    xs_s: SymId,
    d_s: SymId,
    len_s: SymId,
    ranked: bool,
    array_edits: bool,
    atoms: KPatchAtoms,
    span: Span,
) -> TermId {
    let lv = kvar(ctx, len_s, span);
    let one = klit_int(ctx, 1, span);
    let limit = kprim(ctx, Prim::Add, vec![lv, one], span);
    let init_out = kprim(ctx, Prim::SeqMake, Vec::new(), span);
    emit_kcounted_gen(ctx, limit, init_out, span, |c, idx, out| {
        let (i_s, o_s) = (c.fresh_sym(), c.fresh_sym());
        let has_d = kprim2_vars(c, Prim::ContainsKey, i_s, d_s, span);
        let in_len_p = kprim2_vars(c, Prim::Lt, i_s, len_s, span);
        let copy_elem = kprim2_vars(c, Prim::TupleGet, xs_s, i_s, span);
        let ov_p = kvar(c, o_s, span);
        let pushed_plain = kprim(c, Prim::ArrayPush, vec![ov_p, copy_elem], span);
        let ov_else = kvar(c, o_s, span);
        let plain_br = c.arena.alloc_spanned(
            Term::If {
                cond: in_len_p,
                then_br: pushed_plain,
                else_br: ov_else,
            },
            span,
        );

        let es_s = c.fresh_sym();
        let raw_e = kprim2_vars(c, Prim::MapGet, d_s, i_s, span);
        let edits_t = kmaterialize_edits(c, raw_e, ranked, array_edits, span);
        let after_ins_s = c.fresh_sym();
        let ov_ins = kvar(c, o_s, span);
        let after_ins = emit_ksplice_gap_inserts(c, ov_ins, es_s, atoms, span);
        let in_len_e = kprim2_vars(c, Prim::Lt, i_s, len_s, span);
        let entry_br = emit_ksplice_entry_phase(c, xs_s, i_s, after_ins_s, es_s, atoms, span);
        let av_else = kvar(c, after_ins_s, span);
        let edit_inner = c.arena.alloc_spanned(
            Term::If {
                cond: in_len_e,
                then_br: entry_br,
                else_br: av_else,
            },
            span,
        );
        let edit_b1 = klet(c, after_ins_s, after_ins, edit_inner, span);
        let edit_br = klet(c, es_s, edits_t, edit_b1, span);

        let body = c.arena.alloc_spanned(
            Term::If {
                cond: has_d,
                then_br: edit_br,
                else_br: plain_br,
            },
            span,
        );
        let step1 = klet(c, o_s, out, body, span);
        klet(c, i_s, idx, step1, span)
    })
}

fn kmaterialize_edits(
    ctx: &mut KernelLowerer<'_>,
    raw_e: TermId,
    ranked: bool,
    array_edits: bool,
    span: Span,
) -> TermId {
    if ranked {
        kprim(ctx, Prim::MapValues, vec![raw_e], span)
    } else if array_edits {
        raw_e
    } else {
        kprim(ctx, Prim::SeqMake, vec![raw_e], span)
    }
}

fn emit_ksplice_gap_inserts(
    ctx: &mut KernelLowerer<'_>,
    init_out: TermId,
    es_s: SymId,
    atoms: KPatchAtoms,
    span: Span,
) -> TermId {
    let n_ed = kprim1(ctx, Prim::ArrayLen, es_s, span);
    emit_kcounted_gen(ctx, n_ed, init_out, span, |c, eidx, acc| {
        let (a_s, iv_s) = (c.fresh_sym(), c.fresh_sym());
        let esv = kvar(c, es_s, span);
        let ed = kprim(c, Prim::TupleGet, vec![esv, eidx], span);
        let pushed = kprim2_vars(c, Prim::ArrayPush, a_s, iv_s, span);
        let keep = kvar(c, a_s, span);
        let m = c.arena.alloc_spanned(
            Term::Match {
                scrutinee: ed,
                arms: vec![
                    MatchArm {
                        pattern: Pattern::Atom {
                            name: atoms.insert,
                            payload: vec![Pattern::Bind(iv_s)],
                        },
                        body: pushed,
                    },
                    MatchArm {
                        pattern: Pattern::Wildcard,
                        body: keep,
                    },
                ],
            },
            span,
        );
        klet(c, a_s, acc, m, span)
    })
}

fn emit_ksplice_entry_phase(
    ctx: &mut KernelLowerer<'_>,
    xs_s: SymId,
    i_s: SymId,
    out_s: SymId,
    es_s: SymId,
    atoms: KPatchAtoms,
    span: Span,
) -> TermId {
    let orig = kprim2_vars(ctx, Prim::TupleGet, xs_s, i_s, span);
    let t_init = klit_bool(ctx, true, span);
    let init_pair = ktuple2(ctx, t_init, orig, span);
    let n_ed = kprim1(ctx, Prim::ArrayLen, es_s, span);
    let fin_pair = emit_kcounted_gen(ctx, n_ed, init_pair, span, |c, eidx, pair| {
        emit_ksplice_entry_step(c, es_s, eidx, pair, atoms, span)
    });
    let fp_s = ctx.fresh_sym();
    let fp0 = kvar(ctx, fp_s, span);
    let i0 = klit_int(ctx, 0, span);
    let fin_al = kprim(ctx, Prim::TupleGet, vec![fp0, i0], span);
    let fp1 = kvar(ctx, fp_s, span);
    let i1 = klit_int(ctx, 1, span);
    let fin_v = kprim(ctx, Prim::TupleGet, vec![fp1, i1], span);
    let ov_p = kvar(ctx, out_s, span);
    let pushed = kprim(ctx, Prim::ArrayPush, vec![ov_p, fin_v], span);
    let ov_e = kvar(ctx, out_s, span);
    let cond_push = ctx.arena.alloc_spanned(
        Term::If {
            cond: fin_al,
            then_br: pushed,
            else_br: ov_e,
        },
        span,
    );
    klet(ctx, fp_s, fin_pair, cond_push, span)
}

fn emit_ksplice_entry_step(
    c: &mut KernelLowerer<'_>,
    es_s: SymId,
    eidx: TermId,
    pair: TermId,
    atoms: KPatchAtoms,
    span: Span,
) -> TermId {
    let (p_s, al_s, cu_s) = (c.fresh_sym(), c.fresh_sym(), c.fresh_sym());
    let esv = kvar(c, es_s, span);
    let ed = kprim(c, Prim::TupleGet, vec![esv, eidx], span);
    let pv0 = kvar(c, p_s, span);
    let i0 = klit_int(c, 0, span);
    let alive = kprim(c, Prim::TupleGet, vec![pv0, i0], span);
    let pv1 = kvar(c, p_s, span);
    let i1 = klit_int(c, 1, span);
    let cur = kprim(c, Prim::TupleGet, vec![pv1, i1], span);
    let m = emit_ksplice_edit_match(c, ed, p_s, al_s, cu_s, atoms, span);
    let b1 = klet(c, cu_s, cur, m, span);
    let b2 = klet(c, al_s, alive, b1, span);
    klet(c, p_s, pair, b2, span)
}

fn emit_ksplice_edit_match(
    c: &mut KernelLowerer<'_>,
    ed: TermId,
    p_s: SymId,
    al_s: SymId,
    cu_s: SymId,
    atoms: KPatchAtoms,
    span: Span,
) -> TermId {
    let (v_s, f_s) = (c.fresh_sym(), c.fresh_sym());
    let t_set = klit_bool(c, true, span);
    let vv = kvar(c, v_s, span);
    let set_pair = ktuple2(c, t_set, vv, span);
    let f_del = klit_bool(c, false, span);
    let cuv_d = kvar(c, cu_s, span);
    let del_pair = ktuple2(c, f_del, cuv_d, span);

    let call = kapp1(c, f_s, cu_s, span);
    let t_upd = klit_bool(c, true, span);
    let upd_ok = ktuple2(c, t_upd, call, span);
    let cond_u = kvar(c, al_s, span);
    let keep_u = kvar(c, p_s, span);
    let upd_body = c.arena.alloc_spanned(
        Term::If {
            cond: cond_u,
            then_br: upd_ok,
            else_br: keep_u,
        },
        span,
    );
    let keep_m = kvar(c, p_s, span);
    c.arena.alloc_spanned(
        Term::Match {
            scrutinee: ed,
            arms: vec![
                MatchArm {
                    pattern: Pattern::Atom {
                        name: atoms.set,
                        payload: vec![Pattern::Bind(v_s)],
                    },
                    body: set_pair,
                },
                MatchArm {
                    pattern: Pattern::Atom {
                        name: atoms.delete,
                        payload: Vec::new(),
                    },
                    body: del_pair,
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
    )
}
