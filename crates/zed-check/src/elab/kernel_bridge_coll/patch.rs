//! Exact `zed-kernel` lowering helpers and dynamic `m.patch(delta)` (`MapPatch`)
//! (`design/03-04 §4.5`, `R5-03/ddg-static-gen-b`, `F-12`).

use zed_intern::SymId;
use zed_kernel::{GuardPos, MatchArm, Pattern, Prim, Term, TermId, Value};
use zed_num::Int;
use zed_span::Span;

pub(super) use super::patch_fn::{emit_karray_patch, emit_kfn_patch};
use crate::elab::kernel_bridge::KernelLowerer;

/// Pre-interned edit & failure atom symbols for kernel lowering.
#[derive(Clone, Copy)]
pub(super) struct KPatchAtoms {
    pub(super) set: SymId,
    pub(super) insert: SymId,
    pub(super) delete: SymId,
    pub(super) update: SymId,
    pub(super) exists: SymId,
    pub(super) missing: SymId,
    pub(super) oob: SymId,
}

impl KPatchAtoms {
    pub(super) fn lookup(ctx: &KernelLowerer<'_>) -> Self {
        let g = |s| ctx.interner.get(s).unwrap_or(SymId(u32::MAX));
        Self {
            set: g("set"),
            insert: g("insert"),
            delete: g("delete"),
            update: g("update"),
            exists: g("exists"),
            missing: g("missing"),
            oob: g("outOfBounds"),
        }
    }
}

pub(super) fn kmatch_patch_failure(
    ctx: &mut KernelLowerer<'_>,
    scrutinee: TermId,
    keep: TermId,
    normal_pat: Pattern,
    normal_body: TermId,
    atoms: KPatchAtoms,
    span: Span,
) -> TermId {
    ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee,
            arms: vec![
                MatchArm {
                    pattern: Pattern::Atom {
                        name: atoms.exists,
                        payload: Vec::new(),
                    },
                    body: keep,
                },
                MatchArm {
                    pattern: Pattern::Atom {
                        name: atoms.missing,
                        payload: Vec::new(),
                    },
                    body: keep,
                },
                MatchArm {
                    pattern: normal_pat,
                    body: normal_body,
                },
            ],
        },
        span,
    )
}

pub(super) fn klit_int(ctx: &mut KernelLowerer<'_>, n: i64, span: Span) -> TermId {
    ctx.arena
        .alloc_spanned(Term::Lit(Value::Int(Int::from(n))), span)
}

pub(super) fn klit_bool(ctx: &mut KernelLowerer<'_>, b: bool, span: Span) -> TermId {
    ctx.arena.alloc_spanned(Term::Lit(Value::Bool(b)), span)
}

pub(super) fn klit_atom(ctx: &mut KernelLowerer<'_>, sym: SymId, span: Span) -> TermId {
    ctx.arena.alloc_spanned(Term::Lit(Value::atom(sym)), span)
}

pub(super) fn kvar(ctx: &mut KernelLowerer<'_>, sym: SymId, span: Span) -> TermId {
    ctx.arena.alloc_spanned(Term::Var(sym), span)
}

pub(super) fn kprim(
    ctx: &mut KernelLowerer<'_>,
    prim: Prim,
    args: Vec<TermId>,
    span: Span,
) -> TermId {
    ctx.arena.alloc_spanned(Term::Prim { prim, args }, span)
}

pub(super) fn klet(
    ctx: &mut KernelLowerer<'_>,
    name: SymId,
    value: TermId,
    body: TermId,
    span: Span,
) -> TermId {
    ctx.arena
        .alloc_spanned(Term::Let { name, value, body }, span)
}

pub(super) fn kapp1(ctx: &mut KernelLowerer<'_>, f_s: SymId, arg_s: SymId, span: Span) -> TermId {
    let callee = kvar(ctx, f_s, span);
    let arg = kvar(ctx, arg_s, span);
    ctx.arena.alloc_spanned(
        Term::App {
            callee,
            args: vec![arg],
        },
        span,
    )
}

pub(super) fn ktuple2(ctx: &mut KernelLowerer<'_>, a: TermId, b: TermId, span: Span) -> TermId {
    ctx.arena.alloc_spanned(Term::Tuple(vec![a, b]), span)
}

pub(super) fn kprim1(ctx: &mut KernelLowerer<'_>, prim: Prim, a: SymId, span: Span) -> TermId {
    let av = kvar(ctx, a, span);
    kprim(ctx, prim, vec![av], span)
}

pub(super) fn kprim2_vars(
    ctx: &mut KernelLowerer<'_>,
    prim: Prim,
    a: SymId,
    b: SymId,
    span: Span,
) -> TermId {
    let av = kvar(ctx, a, span);
    let bv = kvar(ctx, b, span);
    kprim(ctx, prim, vec![av, bv], span)
}

pub(super) fn kprim3_vv(
    ctx: &mut KernelLowerer<'_>,
    prim: Prim,
    a: SymId,
    b: SymId,
    c: TermId,
    span: Span,
) -> TermId {
    let av = kvar(ctx, a, span);
    let bv = kvar(ctx, b, span);
    kprim(ctx, prim, vec![av, bv, c], span)
}

/// Emits a `for idx in 0..limit` loop over `Term::Gen` with state `(idx, acc)`.
pub(crate) fn emit_kcounted_gen<F>(
    ctx: &mut KernelLowerer<'_>,
    limit: TermId,
    init_acc: TermId,
    span: Span,
    mut step_fn: F,
) -> TermId
where
    F: FnMut(&mut KernelLowerer<'_>, TermId, TermId) -> TermId,
{
    let lim_s = ctx.fresh_sym();
    let st_s = ctx.fresh_sym();
    let z = klit_int(ctx, 0, span);
    let init = ktuple2(ctx, z, init_acc, span);
    let st_g = kvar(ctx, st_s, span);
    let i0_g = klit_int(ctx, 0, span);
    let idx_g = kprim(ctx, Prim::TupleGet, vec![st_g, i0_g], span);
    let lim_g = kvar(ctx, lim_s, span);
    let guard = kprim(ctx, Prim::Lt, vec![idx_g, lim_g], span);

    let st_b = kvar(ctx, st_s, span);
    let i0_b = klit_int(ctx, 0, span);
    let idx_b = kprim(ctx, Prim::TupleGet, vec![st_b, i0_b], span);
    let st_b2 = kvar(ctx, st_s, span);
    let i1_b = klit_int(ctx, 1, span);
    let acc_b = kprim(ctx, Prim::TupleGet, vec![st_b2, i1_b], span);
    let (idx_s, acc_s) = (ctx.fresh_sym(), ctx.fresh_sym());
    let iv = kvar(ctx, idx_s, span);
    let av = kvar(ctx, acc_s, span);
    let next_acc = step_fn(ctx, iv, av);
    let one = klit_int(ctx, 1, span);
    let iv2 = kvar(ctx, idx_s, span);
    let next_idx = kprim(ctx, Prim::Add, vec![iv2, one], span);
    let next_tup = ktuple2(ctx, next_idx, next_acc, span);
    let step_inner = klet(ctx, acc_s, acc_b, next_tup, span);
    let step = klet(ctx, idx_s, idx_b, step_inner, span);

    let gen_t = ctx.arena.alloc_spanned(
        Term::Gen {
            state_var: st_s,
            step_var: None,
            init,
            step,
            guard,
            guard_pos: GuardPos::Before,
        },
        span,
    );
    let lim_out = kvar(ctx, lim_s, span);
    let one_out = klit_int(ctx, 1, span);
    let last_key = kprim(ctx, Prim::Sub, vec![lim_out, one_out], span);
    let final_frame = kprim(ctx, Prim::At, vec![gen_t, last_key], span);
    let i1_out = klit_int(ctx, 1, span);
    let final_acc = kprim(ctx, Prim::TupleGet, vec![final_frame, i1_out], span);
    klet(ctx, lim_s, limit, final_acc, span)
}

/// Emits kernel term for dynamic `m.patch(delta)` (`MapPatch`).
pub(super) fn emit_kmap_patch(
    ctx: &mut KernelLowerer<'_>,
    map_t: TermId,
    delta_t: TermId,
    ranked: bool,
    span: Span,
) -> TermId {
    let atoms = KPatchAtoms::lookup(ctx);
    let (m_s, d_s, ks_s) = (ctx.fresh_sym(), ctx.fresh_sym(), ctx.fresh_sym());
    let keys_t = kprim1(ctx, Prim::MapKeys, d_s, span);
    let n_keys = kprim1(ctx, Prim::ArrayLen, ks_s, span);
    let mv = kvar(ctx, m_s, span);
    let loop_t = emit_kcounted_gen(ctx, n_keys, mv, span, |c, idx, acc| {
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
                emit_kmap_edit(c2, acc2, kv, ed, atoms, span)
            });
            klet(c, es_s, edits_t, inner, span)
        } else {
            let kv = kvar(c, k_s, span);
            emit_kmap_edit(c, acc, kv, raw_e, atoms, span)
        };
        klet(c, k_s, k_t, body, span)
    });
    let b1 = klet(ctx, ks_s, keys_t, loop_t, span);
    let b2 = klet(ctx, d_s, delta_t, b1, span);
    klet(ctx, m_s, map_t, b2, span)
}

fn emit_kmap_edit(
    ctx: &mut KernelLowerer<'_>,
    acc: TermId,
    key: TermId,
    edit: TermId,
    atoms: KPatchAtoms,
    span: Span,
) -> TermId {
    let (a_s, k_s, v_s, iv_s, f_s) = (
        ctx.fresh_sym(),
        ctx.fresh_sym(),
        ctx.fresh_sym(),
        ctx.fresh_sym(),
        ctx.fresh_sym(),
    );
    let vv = kvar(ctx, v_s, span);
    let set_body = kprim3_vv(ctx, Prim::MapSet, a_s, k_s, vv, span);
    let ins_body = emit_kmap_sticky_insert(ctx, a_s, k_s, iv_s, atoms, span);
    let del_body = emit_kmap_sticky_delete(ctx, a_s, k_s, atoms, span);
    let upd_body = emit_kmap_sticky_update(ctx, a_s, k_s, f_s, atoms, span);
    let fallback = kvar(ctx, a_s, span);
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
                    pattern: Pattern::Atom {
                        name: atoms.update,
                        payload: vec![Pattern::Bind(f_s)],
                    },
                    body: upd_body,
                },
                MatchArm {
                    pattern: Pattern::Wildcard,
                    body: fallback,
                },
            ],
        },
        span,
    );
    let inner = klet(ctx, k_s, key, m, span);
    klet(ctx, a_s, acc, inner, span)
}

fn emit_kmap_sticky_insert(
    ctx: &mut KernelLowerer<'_>,
    a_s: SymId,
    k_s: SymId,
    iv_s: SymId,
    atoms: KPatchAtoms,
    span: Span,
) -> TermId {
    let cond = kprim2_vars(ctx, Prim::ContainsKey, k_s, a_s, span);
    let old = kprim2_vars(ctx, Prim::MapGet, a_s, k_s, span);
    let keep = kvar(ctx, a_s, span);
    let ex = klit_atom(ctx, atoms.exists, span);
    let fail = kprim3_vv(ctx, Prim::MapSet, a_s, k_s, ex, span);
    let then_br = kmatch_patch_failure(ctx, old, keep, Pattern::Wildcard, fail, atoms, span);
    let iv = kvar(ctx, iv_s, span);
    let else_br = kprim3_vv(ctx, Prim::MapSet, a_s, k_s, iv, span);
    ctx.arena.alloc_spanned(
        Term::If {
            cond,
            then_br,
            else_br,
        },
        span,
    )
}

fn emit_kmap_sticky_delete(
    ctx: &mut KernelLowerer<'_>,
    a_s: SymId,
    k_s: SymId,
    atoms: KPatchAtoms,
    span: Span,
) -> TermId {
    let cond = kprim2_vars(ctx, Prim::ContainsKey, k_s, a_s, span);
    let old = kprim2_vars(ctx, Prim::MapGet, a_s, k_s, span);
    let keep = kvar(ctx, a_s, span);
    let rm = kprim2_vars(ctx, Prim::MapRemove, a_s, k_s, span);
    let then_br = kmatch_patch_failure(ctx, old, keep, Pattern::Wildcard, rm, atoms, span);
    let miss = klit_atom(ctx, atoms.missing, span);
    let else_br = kprim3_vv(ctx, Prim::MapSet, a_s, k_s, miss, span);
    ctx.arena.alloc_spanned(
        Term::If {
            cond,
            then_br,
            else_br,
        },
        span,
    )
}

fn emit_kmap_sticky_update(
    ctx: &mut KernelLowerer<'_>,
    a_s: SymId,
    k_s: SymId,
    f_s: SymId,
    atoms: KPatchAtoms,
    span: Span,
) -> TermId {
    let cond = kprim2_vars(ctx, Prim::ContainsKey, k_s, a_s, span);
    let old_s = ctx.fresh_sym();
    let old = kprim2_vars(ctx, Prim::MapGet, a_s, k_s, span);
    let keep = kvar(ctx, a_s, span);
    let call = kapp1(ctx, f_s, old_s, span);
    let set = kprim3_vv(ctx, Prim::MapSet, a_s, k_s, call, span);
    let then_br = kmatch_patch_failure(ctx, old, keep, Pattern::Bind(old_s), set, atoms, span);
    let miss = klit_atom(ctx, atoms.missing, span);
    let else_br = kprim3_vv(ctx, Prim::MapSet, a_s, k_s, miss, span);
    ctx.arena.alloc_spanned(
        Term::If {
            cond,
            then_br,
            else_br,
        },
        span,
    )
}
