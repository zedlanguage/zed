//! Iterative segment folding, guarded binding/discard wrappers, and outer
//! Z-combinator packaging backing [`super::kfor`].

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_kernel::{MatchArm as KMatchArm, Pattern as KPattern, Prim, Term, TermId, Value};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, ExprId};
use zed_zir::ZirType;

use super::kfor_ops::bind_kfor_name;
use crate::elab::block_plan::{expr_has_loose_atoms, wild_tuple_atom_slots};
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_flow::gen_loop::{kint, klet, kprim, ktuple_get, kvar};
use crate::elab::kernel_bridge_rec::wrap_z_combinator;
use crate::elab::kernel_bridge_step::KBlockItem;
use crate::elab::lower_local_decl::wrap_kdef_let;
use crate::elab::lower_ty::lower_type_to_edge_fact;

/// One lowered statement item inside a [`KForSegment`].
pub(super) enum KForItem {
    Let {
        sym: SymId,
        val: TermId,
    },
    DefLet {
        sym: SymId,
        val: TermId,
        span: Span,
    },
    DiscardGuard {
        val: TermId,
        span: Span,
    },
    TupleBind {
        named: Vec<(usize, SymId)>,
        wild_slots: Vec<usize>,
        val: TermId,
        span: Span,
    },
}

/// One straight-line statement segment ending at an optional `BreakExpr`
/// condition, folded strictly iteratively from back to front.
pub(super) struct KForSegment {
    pub(super) items: Vec<KForItem>,
    pub(super) break_cond: Option<TermId>,
}

/// Captures resolved bindings and loose-atom discard guards for `Stmt::Bind`
/// right after its RHS finishes evaluating.
pub(super) fn capture_kfor_bind(
    ctx: &mut KernelLowerer<'_>,
    targets: &[BindTarget],
    value_expr: ExprId,
    val: TermId,
    span: Span,
) -> KForItem {
    let single_wild_guard = targets.len() == 1
        && matches!(targets[0], BindTarget::Wild)
        && expr_has_loose_atoms(ctx.typed, value_expr);
    let wild_slots = wild_tuple_atom_slots(ctx.typed, targets, value_expr);
    capture_kfor_targets(
        ctx,
        targets,
        wild_slots,
        single_wild_guard,
        val,
        span,
        false,
    )
}

/// Converts [`KBlockItem`]s produced by `enter_kernel_local_decl` into
/// [`KForItem`]s (capturing already-bound symbols before later shadowing).
pub(super) fn capture_kfor_decl_items(
    ctx: &mut KernelLowerer<'_>,
    decl_items: Vec<KBlockItem>,
    terms: Vec<TermId>,
    out: &mut Vec<KForItem>,
) {
    for (item, val) in decl_items.into_iter().zip(terms) {
        match item {
            KBlockItem::BindDef { sym, span } => out.push(KForItem::DefLet { sym, val, span }),
            KBlockItem::Discard => out.push(KForItem::Let {
                sym: ctx.fresh_sym(),
                val,
            }),
            KBlockItem::DiscardGuard { span } => out.push(KForItem::DiscardGuard { val, span }),
            KBlockItem::Bind { targets, span } => {
                out.push(capture_kfor_targets(
                    ctx,
                    &targets,
                    Vec::new(),
                    false,
                    val,
                    span,
                    true,
                ));
            }
            KBlockItem::BindGuard {
                targets,
                wild_slots,
                span,
            } => {
                out.push(capture_kfor_targets(
                    ctx, &targets, wild_slots, false, val, span, true,
                ));
            }
            KBlockItem::Return { .. } => {}
        }
    }
}

fn capture_kfor_targets(
    ctx: &mut KernelLowerer<'_>,
    targets: &[BindTarget],
    wild_slots: Vec<usize>,
    single_wild_guard: bool,
    val: TermId,
    span: Span,
    prebound: bool,
) -> KForItem {
    let resolve_sym = |ctx: &mut KernelLowerer<'_>, sym: SymId| {
        if prebound {
            let synth = if let Some(&s) = ctx.scope_syms.get(&sym) {
                s
            } else {
                ctx.binder_or_fresh(sym, span)
            };
            if let Some(&def_id) = ctx.binder_defs.get(&(sym, span)) {
                ctx.gen_state.rebind_def(def_id, synth);
            }
            synth
        } else {
            bind_kfor_name(ctx, sym, span)
        }
    };
    if targets.len() == 1 {
        return match targets[0] {
            BindTarget::Name(sym) => KForItem::Let {
                sym: resolve_sym(ctx, sym),
                val,
            },
            BindTarget::Wild if single_wild_guard => KForItem::DiscardGuard { val, span },
            BindTarget::Wild => KForItem::Let {
                sym: ctx.fresh_sym(),
                val,
            },
        };
    }
    let mut named = Vec::new();
    for (idx, t) in targets.iter().enumerate() {
        if let BindTarget::Name(sym) = *t {
            named.push((idx, resolve_sym(ctx, sym)));
        }
    }
    KForItem::TupleBind {
        named,
        wild_slots,
        val,
        span,
    }
}

/// Iteratively folds `seg_stack` from back to front around `tail_term`.
pub(super) fn fold_kfor_segments(
    ctx: &mut KernelLowerer<'_>,
    seg_stack: Vec<KForSegment>,
    acc_sym: SymId,
    stop_tup: TermId,
    mut cur: TermId,
    span: Span,
) -> TermId {
    for seg in seg_stack.into_iter().rev() {
        if let Some(brk_cond) = seg.break_cond {
            cur = ctx.arena.alloc_spanned(
                Term::If {
                    cond: brk_cond,
                    then_br: stop_tup,
                    else_br: cur,
                },
                span,
            );
        }
        for item in seg.items.into_iter().rev() {
            cur = wrap_kfor_item(ctx, item, acc_sym, cur, span);
        }
    }
    cur
}

fn wrap_kfor_item(
    ctx: &mut KernelLowerer<'_>,
    item: KForItem,
    acc_sym: SymId,
    mut body: TermId,
    span: Span,
) -> TermId {
    match item {
        KForItem::Let { sym, val } => klet(sym, val, body, span, ctx),
        KForItem::DefLet {
            sym,
            val,
            span: dspan,
        } => wrap_kdef_let(ctx, sym, val, body, dspan),
        KForItem::DiscardGuard { val, span: gspan } => {
            let tmp = ctx.fresh_sym();
            let guarded = wrap_kfor_atom_guard(ctx, tmp, acc_sym, body, gspan);
            klet(tmp, val, guarded, gspan, ctx)
        }
        KForItem::TupleBind {
            named,
            wild_slots,
            val,
            span: bspan,
        } => {
            let tmp = ctx.fresh_sym();
            for (idx, synth) in named.into_iter().rev() {
                let tv = kvar(tmp, bspan, ctx);
                let elem = ktuple_get(tv, idx, bspan, ctx);
                body = klet(synth, elem, body, bspan, ctx);
            }
            for slot in wild_slots.into_iter().rev() {
                let w = ctx.fresh_sym();
                let tv = kvar(tmp, bspan, ctx);
                let elem = ktuple_get(tv, slot, bspan, ctx);
                let guarded = wrap_kfor_atom_guard(ctx, w, acc_sym, body, bspan);
                body = klet(w, elem, guarded, bspan, ctx);
            }
            klet(tmp, val, body, bspan, ctx)
        }
    }
}

pub(super) fn wrap_kfor_atom_guard(
    ctx: &mut KernelLowerer<'_>,
    val_sym: SymId,
    acc_sym: SymId,
    ok_body: TermId,
    span: Span,
) -> TermId {
    let av = kvar(acc_sym, span, ctx);
    let ev = kvar(val_sym, span, ctx);
    let err_tup = kfor_triple(av, true, ev, span, ctx);
    let scrut = kvar(val_sym, span, ctx);
    ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: scrut,
            arms: vec![
                KMatchArm {
                    pattern: KPattern::AnyAtom(None),
                    body: err_tup,
                },
                KMatchArm {
                    pattern: KPattern::Wildcard,
                    body: ok_body,
                },
            ],
        },
        span,
    )
}

pub(super) fn wrap_kfor_cond_terms(
    ctx: &mut KernelLowerer<'_>,
    conds: &[(ExprId, TermId)],
    stop_on_true: bool,
    acc_sym: SymId,
    cont_term: TermId,
    stop_term: TermId,
    span: Span,
) -> TermId {
    let mut cur = cont_term;
    for &(c_expr, c_term) in conds.iter().rev() {
        let cs = ctx.fresh_sym();
        let is_pure_bool = ctx
            .typed
            .expr_type(c_expr)
            .is_some_and(|t| lower_type_to_edge_fact(&ctx.typed.arena, t).ty == ZirType::Bool);
        let cond_v = kvar(cs, span, ctx);
        let bool_if = ctx.arena.alloc_spanned(
            Term::If {
                cond: cond_v,
                then_br: if stop_on_true { stop_term } else { cur },
                else_br: if stop_on_true { cur } else { stop_term },
            },
            span,
        );
        let body = if is_pure_bool {
            bool_if
        } else {
            wrap_kfor_atom_guard(ctx, cs, acc_sym, bool_if, span)
        };
        cur = klet(cs, c_term, body, span, ctx);
    }
    cur
}

/// Packages a completed step body into its bounds-checked Z-combinator loop,
/// top-level error unwrapping, iterator lets, and optional iterator atom guard.
pub(super) fn finalize_kfor_outer(
    ctx: &mut KernelLowerer<'_>,
    syms: (SymId, TermId, SymId, SymId, SymId, SymId),
    flags: (Option<SymId>, bool, bool),
    mut iter_lets: Vec<(SymId, TermId)>,
    elem_lets: Vec<(SymId, TermId)>,
    body_term: TermId,
    span: Span,
) -> TermId {
    let (raw_sym, raw_term, step_sym, i_sym, len_sym, acc_sym) = syms;
    let (inherited_acc, is_empty_body, iter_can_atom) = flags;
    let iv = kvar(i_sym, span, ctx);
    let lv = kvar(len_sym, span, ctx);
    let in_bounds = kprim(Prim::Lt, vec![iv, lv], span, ctx);
    let acc_v = kvar(acc_sym, span, ctx);
    let unit_v = ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span);
    let done_tup = kfor_triple(acc_v, false, unit_v, span, ctx);
    let iter_body = wrap_kfor_lets(ctx, elem_lets, body_term, span);
    let step_body = ctx.arena.alloc_spanned(
        Term::If {
            cond: in_bounds,
            then_br: iter_body,
            else_br: done_tup,
        },
        span,
    );
    let step_lam = ctx.arena.alloc_spanned(
        Term::Lambda {
            params: vec![i_sym, acc_sym],
            body: step_body,
        },
        span,
    );
    let step_rec = wrap_z_combinator(ctx, step_sym, step_lam, 2, span);
    iter_lets.push((step_sym, step_rec));

    let init_acc = match inherited_acc {
        Some(sym) => kvar(sym, span, ctx),
        None if is_empty_body => ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span),
        None => kprim(Prim::SeqMake, Vec::new(), span, ctx),
    };
    let callee = kvar(step_sym, span, ctx);
    let z0 = kint(0, span, ctx);
    let start_call = ctx.arena.alloc_spanned(
        Term::App {
            callee,
            args: vec![z0, init_acc],
        },
        span,
    );
    let out = if inherited_acc.is_some() {
        start_call
    } else {
        unwrap_kfor_top_result(ctx, start_call, span)
    };
    let core = wrap_kfor_lets(ctx, iter_lets, out, span);
    let guarded = if iter_can_atom {
        wrap_kfor_iter_atom_guard(ctx, raw_sym, inherited_acc, core, span)
    } else {
        core
    };
    klet(raw_sym, raw_term, guarded, span, ctx)
}

fn wrap_kfor_iter_atom_guard(
    ctx: &mut KernelLowerer<'_>,
    raw_sym: SymId,
    inherited_acc: Option<SymId>,
    ok_body: TermId,
    span: Span,
) -> TermId {
    let err_out = match inherited_acc {
        Some(acc_sym) => {
            let av = kvar(acc_sym, span, ctx);
            let rv = kvar(raw_sym, span, ctx);
            kfor_triple(av, true, rv, span, ctx)
        }
        None => kvar(raw_sym, span, ctx),
    };
    let scrut = kvar(raw_sym, span, ctx);
    ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: scrut,
            arms: vec![
                KMatchArm {
                    pattern: KPattern::AnyAtom(None),
                    body: err_out,
                },
                KMatchArm {
                    pattern: KPattern::Wildcard,
                    body: ok_body,
                },
            ],
        },
        span,
    )
}

fn unwrap_kfor_top_result(ctx: &mut KernelLowerer<'_>, call: TermId, span: Span) -> TermId {
    let res_sym = ctx.fresh_sym();
    let err_sym = ctx.fresh_sym();
    let r0 = kvar(res_sym, span, ctx);
    let acc_v = ktuple_get(r0, 0, span, ctx);
    let r2 = kvar(res_sym, span, ctx);
    let err_v = ktuple_get(r2, 2, span, ctx);
    let scrut = kvar(err_sym, span, ctx);
    let err_ret = kvar(err_sym, span, ctx);
    let pick = ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: scrut,
            arms: vec![
                KMatchArm {
                    pattern: KPattern::AnyAtom(None),
                    body: err_ret,
                },
                KMatchArm {
                    pattern: KPattern::Wildcard,
                    body: acc_v,
                },
            ],
        },
        span,
    );
    let inner = klet(err_sym, err_v, pick, span, ctx);
    klet(res_sym, call, inner, span, ctx)
}

pub(super) fn kfor_triple(
    acc: TermId,
    stopped: bool,
    err: TermId,
    span: Span,
    ctx: &mut KernelLowerer<'_>,
) -> TermId {
    let st = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::Bool(stopped)), span);
    ctx.arena
        .alloc_spanned(Term::Tuple(vec![acc, st, err]), span)
}

fn wrap_kfor_lets(
    ctx: &mut KernelLowerer<'_>,
    lets: Vec<(SymId, TermId)>,
    mut body: TermId,
    span: Span,
) -> TermId {
    for (s, vt) in lets.into_iter().rev() {
        body = klet(s, vt, body, span, ctx);
    }
    body
}

pub(super) fn kfor_syms(
    st: &super::kfor_ops::KForState,
) -> (SymId, TermId, SymId, SymId, SymId, SymId) {
    (
        st.raw_sym,
        st.raw_term,
        st.step_sym,
        st.i_sym,
        st.len_sym,
        st.acc_sym,
    )
}
