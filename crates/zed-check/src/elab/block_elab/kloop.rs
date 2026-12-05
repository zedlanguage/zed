//! Uniform four-form `Expr::Loop` helpers for [`KernelLowerer`].
//!
//! Unifies Form 0 (empty effect-only `Unit`), Form 1/3 (bare-expression step
//! values with `#outOfBounds` zero-step and `#skippedByBreak` break fallbacks),
//! and Form 2 (exposed `gen_vars` + exposed non-`local` `step_locals` closed
//! records matching ZIR's `build_frame_record` layout).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_kernel::{Term, TermId, Value};
use zed_span::Span;

use crate::elab::ElabError;
use crate::elab::block_elab::LoopBodyMode;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_flow::gen_loop::kvar;
use crate::elab::lower_gen_parse::ParsedLoopBody;
use crate::gen_check::GenLoopPlan;

/// Source of step-local values when synthesizing a `zed-kernel` loop record.
#[derive(Clone, Copy)]
pub(crate) enum KStepLocalsSource<'a> {
    /// Zero-step `while` exit: every exposed step-local holds `#outOfBounds`.
    ZeroSteps,
    /// Normal completed step: every exposed step-local holds its computed `SymId`.
    AllComputed(&'a [SymId]),
    /// Broken step at a checkpoint barrier: computed slots hold their `SymId`
    /// and uncomputed slots hold `#skippedByBreak`.
    Partial {
        sl_syms: &'a [SymId],
        computed: &'a [bool],
    },
}

/// Builds the step frame or final exported loop value in `zed-kernel` across
/// all four block forms (`Form 0` unit, `Form 1/3` bare value, `Form 2` record).
#[expect(
    clippy::too_many_arguments,
    reason = "loop value builder takes ctx, plan, body mode, gen vars, step locals, bare value, atoms, and span"
)]
#[must_use]
pub(crate) fn build_kloop_value(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    body_mode: LoopBodyMode,
    gv_syms: &[SymId],
    locals_src: KStepLocalsSource<'_>,
    bare_sym: Option<SymId>,
    oob_atom: SymId,
    skipped_atom: SymId,
    span: Span,
) -> TermId {
    match body_mode {
        LoopBodyMode::Empty => ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span),
        LoopBodyMode::BareExpr(_) => match bare_sym {
            Some(s) => kvar(s, span, ctx),
            None => {
                let fallback = if matches!(locals_src, KStepLocalsSource::Partial { .. }) {
                    skipped_atom
                } else {
                    oob_atom
                };
                ctx.arena
                    .alloc_spanned(Term::Lit(Value::atom(fallback)), span)
            }
        },
        LoopBodyMode::Record => {
            build_kloop_record(ctx, plan, gv_syms, locals_src, oob_atom, skipped_atom, span)
        }
    }
}

fn build_kloop_record(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    gv_syms: &[SymId],
    locals_src: KStepLocalsSource<'_>,
    oob_atom: SymId,
    skipped_atom: SymId,
    span: Span,
) -> TermId {
    let mut fields: Vec<(SymId, TermId)> =
        Vec::with_capacity(plan.gen_vars.len() + plan.step_locals.len());
    for (i, gv) in plan.gen_vars.iter().enumerate() {
        if !gv.local {
            fields.push((gv.name, kvar(gv_syms[i], span, ctx)));
        }
    }
    for (slot, sl) in plan.step_locals.iter().enumerate() {
        if sl.local {
            continue;
        }
        let val = match locals_src {
            KStepLocalsSource::ZeroSteps => ctx
                .arena
                .alloc_spanned(Term::Lit(Value::atom(oob_atom)), span),
            KStepLocalsSource::AllComputed(sl_syms) => kvar(sl_syms[slot], span, ctx),
            KStepLocalsSource::Partial { sl_syms, computed } => {
                if computed.get(slot).copied().unwrap_or(false) {
                    kvar(sl_syms[slot], span, ctx)
                } else {
                    ctx.arena
                        .alloc_spanned(Term::Lit(Value::atom(skipped_atom)), span)
                }
            }
        };
        fields.push((sl.name, val));
    }
    fields.sort_by_key(|(s, _)| s.0);
    ctx.arena.alloc_spanned(Term::Record(fields), span)
}

/// Evaluates step-body effect statements (`print(...)`, port pushes, one-armed
/// `if`s) and any Form 1/3 bare expression in scope, appending their `Let`
/// bindings to `let_binds` and returning the bound bare-value symbol (if any).
pub(crate) fn eval_kloop_effects_and_bare(
    ctx: &mut KernelLowerer<'_>,
    parsed: &ParsedLoopBody,
    body_mode: LoopBodyMode,
    next_gv_syms: &[SymId],
    let_binds: &mut Vec<(SymId, TermId)>,
) -> Result<Option<SymId>, ElabError> {
    let pmark = ctx.sym_undo.len();
    let prmark = ctx.gen_state.rebind_undo.len();
    for (upd, &ngs) in parsed
        .primed_updates
        .iter()
        .filter_map(|u| next_gv_syms.get(u.gv_idx).map(|s| (u, s)))
    {
        ctx.bind_scope(upd.primed_sym, ngs);
        if let Some(&pdef) = ctx.binder_defs.get(&(upd.primed_sym, upd.span)) {
            ctx.gen_state.rebind_def(pdef, ngs);
        }
    }
    let res = eval_kloop_effects_and_bare_inner(ctx, parsed, body_mode, let_binds);
    ctx.gen_state.rollback_rebinds(prmark);
    ctx.rollback_scope(pmark);
    res
}

fn eval_kloop_effects_and_bare_inner(
    ctx: &mut KernelLowerer<'_>,
    parsed: &ParsedLoopBody,
    body_mode: LoopBodyMode,
    let_binds: &mut Vec<(SymId, TermId)>,
) -> Result<Option<SymId>, ElabError> {
    for &expr in &parsed.effect_exprs {
        let term = ctx.lower_expr_iter(expr)?;
        let tmp = ctx.fresh_sym();
        let_binds.push((tmp, term));
    }
    match body_mode {
        LoopBodyMode::BareExpr(expr) => {
            let term = ctx.lower_expr_iter(expr)?;
            let bs = ctx.fresh_sym();
            let_binds.push((bs, term));
            Ok(Some(bs))
        }
        LoopBodyMode::Record | LoopBodyMode::Empty => Ok(None),
    }
}
