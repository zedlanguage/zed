//! Two-phase call argument lowering for dependent sibling parameter defaults
//! (`R9-04c/A8`, Option 2) for `zed-kernel` oracle elaboration.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_kernel::{Term, TermId, Value};
use zed_span::Span;
use zed_syntax::ast::{CallArg, ExprId, Param};

use crate::atom_bubble::AtomBubblePolicy;
use crate::elab::ElabError;
use crate::elab::kernel_bridge::{KernelLowerer, THIS_SYM};
use crate::elab::kernel_bridge_record::wrap_kcall_atom_bubbles;
use crate::elab::kernel_bridge_step::{KCallKind, KStep, drain_terms, emit_kprelude, pop_term};
use crate::elab::lower_call_args::{collect_default_dep_slots, plan_two_phase_call_args};

/// Iterative `zed-kernel` worklist state for Option 2 two-phase call-argument lowering.
pub(crate) struct KCallArgsState {
    call_id: ExprId,
    kind: KCallKind,
    params: Vec<Param>,
    is_method: bool,
    param_offset: usize,
    explicit_slot_ids: Vec<usize>,
    default_slots: Vec<(usize, usize, ExprId)>,
    needs_reorder: bool,
    slots: Vec<Option<TermId>>,
    slot_syms: Vec<Option<SymId>>,
    phase1_lets: Vec<(SymId, TermId)>,
    phase2_lets: Vec<(SymId, TermId)>,
    phase1_done: bool,
    awaiting_default: bool,
    next_default: usize,
    sym_mark: Option<usize>,
    rebind_mark: Option<usize>,
    span: Span,
}

/// Schedules Option 2 two-phase call lowering onto the `zed-kernel` worklist.
#[expect(
    clippy::too_many_arguments,
    reason = "two-phase kernel call entry threads call site, callee kind, formal params, receiver, args, span, and worklist"
)]
pub(crate) fn enter_kernel_two_phase_call(
    call_id: ExprId,
    kind: KCallKind,
    params: Vec<Param>,
    is_method: bool,
    arg_offset: usize,
    receiver: Option<crate::elab::ArgSource>,
    args: &[CallArg],
    span: Span,
    work: &mut Vec<KStep>,
) {
    let plan = plan_two_phase_call_args(call_id, arg_offset, &params, is_method, receiver, args);
    let explicit_slot_ids: Vec<usize> = plan.explicit_slots.iter().map(|(s, _)| *s).collect();
    let explicit_sources: Vec<_> = plan.explicit_slots.into_iter().map(|(_, a)| a).collect();
    let st = KCallArgsState {
        call_id,
        kind,
        params,
        is_method,
        param_offset: plan.param_offset,
        explicit_slot_ids,
        default_slots: plan.default_slots,
        needs_reorder: plan.needs_reorder,
        slots: vec![None; plan.total_slots],
        slot_syms: vec![None; plan.total_slots],
        phase1_lets: Vec::new(),
        phase2_lets: Vec::new(),
        phase1_done: false,
        awaiting_default: false,
        next_default: 0,
        sym_mark: None,
        rebind_mark: None,
        span,
    };
    work.push(KStep::CallArgs(Box::new(st)));
    work.push(KStep::PopNonTail);
    for src in explicit_sources.into_iter().rev() {
        work.push(KStep::EvalArg(src));
    }
    work.push(KStep::PushNonTail);
}

/// Advances a [`KCallArgsState`] through Phase 1 `let`-binding, Phase 2 defaults,
/// and final guarded `Term::App`.
pub(crate) fn step_kernel_call_args(
    ctx: &mut KernelLowerer<'_>,
    mut st: KCallArgsState,
    work: &mut Vec<KStep>,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    if !st.phase1_done {
        st.phase1_done = true;
        let phase1_terms = drain_terms(vals, st.explicit_slot_ids.len());
        if st.default_slots.is_empty() && !st.needs_reorder {
            return finish_kcall_with_args(
                ctx,
                st.call_id,
                st.kind,
                phase1_terms,
                None,
                st.span,
                vals,
            );
        }
        for (&slot, term) in st.explicit_slot_ids.iter().zip(phase1_terms) {
            let fresh = ctx.fresh_sym();
            st.phase1_lets.push((fresh, term));
            st.slot_syms[slot] = Some(fresh);
            st.slots[slot] = Some(ctx.arena.alloc_spanned(Term::Var(fresh), st.span));
        }
        if !st.default_slots.is_empty() {
            st.sym_mark = Some(ctx.sym_undo.len());
            st.rebind_mark = Some(ctx.gen_state.rebind_undo.len());
            for (p_idx, p) in st.params.iter().enumerate() {
                if let Some(sym) = st.slot_syms.get(p_idx + st.param_offset).copied().flatten() {
                    bind_kernel_param_sym(ctx, p, sym);
                }
            }
        }
    } else if st.awaiting_default {
        st.awaiting_default = false;
        let def_term = pop_term(vals);
        let (slot, p_idx, _) = st.default_slots[st.next_default];
        let fresh = ctx.fresh_sym();
        st.phase2_lets.push((fresh, def_term));
        st.slot_syms[slot] = Some(fresh);
        st.slots[slot] = Some(ctx.arena.alloc_spanned(Term::Var(fresh), st.span));
        bind_kernel_param_sym(ctx, &st.params[p_idx], fresh);
        st.next_default += 1;
    }

    if st.next_default < st.default_slots.len() {
        let (_, _, def_expr) = st.default_slots[st.next_default];
        st.awaiting_default = true;
        work.push(KStep::CallArgs(Box::new(st)));
        work.push(KStep::PopNonTail);
        work.push(KStep::EnterExpr(def_expr));
        work.push(KStep::PushNonTail);
        return Ok(());
    }

    if let Some(rm) = st.rebind_mark {
        ctx.gen_state.rollback_rebinds(rm);
    }
    if let Some(sm) = st.sym_mark {
        ctx.rollback_scope(sm);
    }
    finish_kernel_two_phase_term(ctx, st, vals)
}

fn bind_kernel_param_sym(ctx: &mut KernelLowerer<'_>, p: &Param, sym: SymId) {
    ctx.bind_scope(p.name, sym);
    if let Some(&pdef) = ctx.binder_defs.get(&(p.name, p.span)) {
        ctx.gen_state.rebind_def(pdef, sym);
    }
}

fn finish_kernel_two_phase_term(
    ctx: &mut KernelLowerer<'_>,
    st: KCallArgsState,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let ordered: Vec<TermId> = st.slots.iter().copied().flatten().collect();
    let has_defaults = !st.default_slots.is_empty();
    let orig_bubbles = ctx.typed.call_arg_bubbles(st.call_id);
    let (pre_args, pre_policies, post_policies) = if has_defaults {
        let dep_slots = collect_default_dep_slots(
            ctx.ast,
            ctx.resolved,
            &ctx.binder_defs,
            &st.params,
            st.param_offset,
            st.is_method,
            &st.default_slots,
        );
        split_kernel_phase_bubbles(&st.slots, &st.explicit_slot_ids, &dep_slots, orig_bubbles)
    } else {
        (Vec::new(), Vec::new(), None)
    };

    finish_kcall_with_args(
        ctx,
        st.call_id,
        st.kind,
        ordered,
        post_policies.as_deref(),
        st.span,
        vals,
    )?;
    let mut body = pop_term(vals);
    for (name, value) in st.phase2_lets.into_iter().rev() {
        body = ctx
            .arena
            .alloc_spanned(Term::Let { name, value, body }, st.span);
    }
    if has_defaults
        && st.is_method
        && let Some(recv_term) = st.slots.first().copied().flatten()
    {
        body = ctx.arena.alloc_spanned(
            Term::Let {
                name: THIS_SYM,
                value: recv_term,
                body,
            },
            st.span,
        );
    }
    if !pre_args.is_empty() {
        body =
            wrap_kcall_atom_bubbles(ctx, pre_args, Some(&pre_policies), st.span, |_, _| Ok(body))?;
    }
    for (name, value) in st.phase1_lets.into_iter().rev() {
        body = ctx
            .arena
            .alloc_spanned(Term::Let { name, value, body }, st.span);
    }
    vals.push(body);
    Ok(())
}

fn split_kernel_phase_bubbles(
    slots: &[Option<TermId>],
    explicit_slot_ids: &[usize],
    dep_slots: &zed_hash::FastHashSet<usize>,
    orig: Option<&[AtomBubblePolicy]>,
) -> (
    Vec<TermId>,
    Vec<AtomBubblePolicy>,
    Option<Vec<AtomBubblePolicy>>,
) {
    let Some(policies) = orig else {
        return (Vec::new(), Vec::new(), None);
    };
    if dep_slots.is_empty() {
        return (Vec::new(), Vec::new(), None);
    }
    let mut pre_args = Vec::new();
    let mut pre_pols = Vec::new();
    let mut post_pols = policies.to_vec();
    let mut is_explicit = vec![false; slots.len()];
    for &slot in explicit_slot_ids {
        if let Some(flag) = is_explicit.get_mut(slot) {
            *flag = true;
        }
    }
    // Pre-guard ALL Phase-1 explicit bubbling slots in formal slot order so
    // formal-slot bubbling priority matches direct calls without defaults.
    for (slot, maybe_term) in slots.iter().enumerate() {
        if !is_explicit.get(slot).copied().unwrap_or(false) {
            continue;
        }
        if let (Some(&term), Some(pol)) = (maybe_term.as_ref(), policies.get(slot))
            && !pol.is_none()
        {
            pre_args.push(term);
            pre_pols.push(pol.clone());
            if let Some(dst) = post_pols.get_mut(slot) {
                *dst = AtomBubblePolicy::None;
            }
        }
    }
    if pre_args.is_empty() {
        (Vec::new(), Vec::new(), None)
    } else {
        (pre_args, pre_pols, Some(post_pols))
    }
}

pub(crate) fn finish_kcall(
    ctx: &mut KernelLowerer<'_>,
    call_id: ExprId,
    kind: KCallKind,
    arg_count: usize,
    span: Span,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let args = drain_terms(vals, arg_count);
    finish_kcall_with_args(ctx, call_id, kind, args, None, span, vals)
}

pub(crate) fn finish_kcall_with_args(
    ctx: &mut KernelLowerer<'_>,
    call_id: ExprId,
    kind: KCallKind,
    args: Vec<TermId>,
    bubbles_override: Option<&[AtomBubblePolicy]>,
    span: Span,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let bubbles = bubbles_override.or_else(|| ctx.typed.call_arg_bubbles(call_id));
    let term = match kind {
        KCallKind::Direct(sym) => {
            let callee = ctx.arena.alloc_spanned(Term::Var(sym), span);
            wrap_kcall_atom_bubbles(ctx, args, bubbles, span, |c, call_args| {
                Ok(c.arena.alloc_spanned(
                    Term::App {
                        callee,
                        args: call_args,
                    },
                    span,
                ))
            })?
        }
        KCallKind::Indirect => {
            let callee = pop_term(vals);
            if let Some(perm) = ctx.typed.indirect_call_arg_order(call_id)
                && perm.len() == args.len()
            {
                emit_reordered_kindirect_call(ctx, callee, args, perm, bubbles, span)?
            } else {
                wrap_kcall_atom_bubbles(ctx, args, bubbles, span, |c, call_args| {
                    Ok(c.arena.alloc_spanned(
                        Term::App {
                            callee,
                            args: call_args,
                        },
                        span,
                    ))
                })?
            }
        }
        KCallKind::TargetHasIntrinsic => {
            ctx.arena.alloc_spanned(Term::Lit(Value::Bool(false)), span)
        }
        KCallKind::ErasedLemma => ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span),
        KCallKind::Atom(name) => {
            crate::elab::corpus_khelpers::emit_kernel_atom_wrap(ctx, call_id, name, args, span)
        }
        KCallKind::Prelude {
            name,
            arg_is_str,
            cast_kind,
            arg_ty,
        } => wrap_kcall_atom_bubbles(ctx, args, bubbles, span, |c, call_args| {
            emit_kprelude(c, name, arg_is_str, cast_kind, arg_ty, &call_args, span)
        })?,
    };
    vals.push(term);
    Ok(())
}

fn emit_reordered_kindirect_call(
    ctx: &mut KernelLowerer<'_>,
    callee: TermId,
    args: Vec<TermId>,
    arg_to_slot: &[usize],
    bubbles: Option<&[AtomBubblePolicy]>,
    span: Span,
) -> Result<TermId, ElabError> {
    let mut lets = Vec::with_capacity(args.len());
    let mut written_vars = Vec::with_capacity(args.len());
    for term in args {
        let fresh = ctx.fresh_sym();
        lets.push((fresh, term));
        written_vars.push(ctx.arena.alloc_spanned(Term::Var(fresh), span));
    }
    let written_b =
        crate::elab::call_reorder::reorder_bubbles_to_written(Some(arg_to_slot), bubbles);
    let b_slice = written_b.as_deref().or(bubbles);
    let mut body = wrap_kcall_atom_bubbles(ctx, written_vars, b_slice, span, |c, call_args| {
        let ordered = crate::elab::call_reorder::reorder_kernel_terms(arg_to_slot, call_args);
        Ok(c.arena.alloc_spanned(
            Term::App {
                callee,
                args: ordered,
            },
            span,
        ))
    })?;
    for (name, value) in lets.into_iter().rev() {
        body = ctx
            .arena
            .alloc_spanned(Term::Let { name, value, body }, span);
    }
    Ok(body)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::elaborate_module_source;
    use zed_intern::Interner;
    use zed_span::FileId;
    use zed_syntax::ast::{CallArg, ExprId, Param};

    #[test]
    fn two_phase_call_args_cover_puns_early_atoms_unreferenced_defaults_and_plan_edges() {
        let src = r#"
struct Boxed { base: int }
Boxed.calc(scale: int = this.base, off: int = scale + this.base) -> int = scale * 10 + off;
g(a: int = 1, b: int = a + 10, d: int) -> int = a * 100 + b * 10 + d;
dep_bub(a: int, b: int = a + 1) -> int = a + b;
dep_mix(a: int | #ok, b: int, c: int = a else #ok -> 5) -> int = b + c;
indep(a: int, b: int = 7) -> int = a + b;
may_err(flag: bool) -> int | #err = if flag { #err } else { 3 };
main() -> (int, int, int, int, int) = {
    d = 5;
    a = 2;
    bx = Boxed(base: 3);
    e_const = dep_bub(#err) else #err -> -1;
    e_mix = dep_mix(#ok, may_err(true)) else #err -> -2;
    e_indep = indep(may_err(true)) else #err -> -3;
    (g(d:, a:), bx.calc(), e_const, e_mix, e_indep)
};
"#;
        let mut interner = Interner::new();
        let elab = elaborate_module_source(FileId(0), src, &mut interner);
        assert!(elab.is_ok(), "elaboration failed: {elab:?}");
        if let Ok((_, _, _, unit)) = elab {
            let main_sym = interner.intern("main");
            let val = unit.kernel.eval_call(main_sym, &[], &mut interner);
            assert!(
                matches!(
                    val,
                    Ok(Value::Tuple(ref xs))
                        if xs.len() == 5
                            && xs[0] == Value::Int(zed_num::Int::from(325))
                            && xs[1] == Value::Int(zed_num::Int::from(36))
                            && xs[2] == Value::Int(zed_num::Int::from(-1))
                            && xs[3] == Value::Int(zed_num::Int::from(-2))
                            && xs[4] == Value::Int(zed_num::Int::from(-3))
                ),
                "unexpected kernel result: {val:?}"
            );
        }

        // Exercise `plan_two_phase_call_args` empty/overflow CallArg slots directly.
        let p0 = Param {
            name: interner.intern("x"),
            ty: None,
            default: None,
            span: Span::synthetic(),
        };
        let extra_args = [
            CallArg {
                label: None,
                value: None,
                span: Span::synthetic(),
            },
            CallArg {
                label: None,
                value: Some(ExprId(1)),
                span: Span::synthetic(),
            },
            CallArg {
                label: None,
                value: Some(ExprId(2)),
                span: Span::synthetic(),
            },
        ];
        let plan = plan_two_phase_call_args(ExprId(0), 0, &[p0], false, None, &extra_args);
        assert_eq!(plan.explicit_slots.len(), 1);
        assert!(plan.default_slots.is_empty());

        // Exercise `split_kernel_phase_bubbles` when dependent slots have `None` policy.
        let mut deps = zed_hash::FastHashSet::default();
        deps.insert(0usize);
        let (pa, pp, post) = split_kernel_phase_bubbles(
            &[Some(TermId(0))],
            &[0],
            &deps,
            Some(&[AtomBubblePolicy::None]),
        );
        assert!(pa.is_empty() && pp.is_empty() && post.is_none());
    }
}
