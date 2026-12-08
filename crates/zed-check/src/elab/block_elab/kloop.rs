//! Uniform four-form `Expr::Loop` helpers for [`KernelLowerer`].
//!
//! Unifies Form 0 (empty effect-only `Unit`), Form 1/3 (post-`Theta` pure
//! state-only bare expressions via a shared exit lambda, and post-commit
//! per-step bare expressions with `#outOfBounds` zero-step and
//! `#skippedByBreak` break outcomes), and Form 2 (exposed `gen_vars` +
//! exposed non-`local` `step_locals` closed records matching ZIR's
//! `build_frame_record` layout).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_kernel::{Term, TermId, Value};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId, RecordField, primed_base_name};

use crate::elab::ElabError;
use crate::elab::block_elab::{LoopBodyMode, attach_loop_body_mode, classify_loop_body_mode};
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_flow::gen_loop::{kint, kprim, kvar};
use crate::elab::kernel_bridge_flow::gen_loop_step_ops::{LoopDefs, bind_kloop_gen_vars};
use crate::elab::lower_gen::finish_ops::BareEvalSite;
use crate::elab::lower_gen_parse::ParsedLoopBody;
use crate::gen_check::GenLoopPlan;

/// Kernel-lowering bundle pairing a loop's [`LoopBodyMode`] with the optional
/// shared post-`Theta` bare-expression closure (`BareEvalSite::PostTheta`).
#[derive(Clone, Copy)]
pub(crate) struct KLoopMode {
    pub(crate) mode: LoopBodyMode,
    pub(crate) exit_bare_fn: Option<SymId>,
}

/// Classifies `loop_eid`'s uniform body mode, attaches any bare expression
/// onto `parsed`, and emits a single shared `Let`-bound closure for
/// [`BareEvalSite::PostTheta`] loops so 0-step, completed-step, and broken-step
/// exits evaluate the pure bare expression identically against committed state.
pub(crate) fn build_kloop_mode(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    parsed: &mut ParsedLoopBody,
    loop_defs: &LoopDefs,
    loop_info: (ExprId, ExprId, Span, Span),
    let_wraps: &mut Vec<(SymId, TermId)>,
) -> Result<KLoopMode, ElabError> {
    let (loop_eid, body, loop_span, span) = loop_info;
    let mode = classify_loop_body_mode(
        ctx.ast,
        ctx.resolved,
        ctx.typed,
        ctx.interner,
        &ctx.binder_defs,
        plan,
        parsed,
        loop_eid,
        body,
        loop_span,
    );
    attach_loop_body_mode(parsed, mode);
    let LoopBodyMode::BareExpr {
        expr: bare_eid,
        site: BareEvalSite::PostTheta,
    } = mode
    else {
        return Ok(KLoopMode {
            mode,
            exit_bare_fn: None,
        });
    };
    let params: Vec<SymId> = if plan.gen_vars.is_empty() {
        vec![ctx.fresh_sym()]
    } else {
        plan.gen_vars.iter().map(|_| ctx.fresh_sym()).collect()
    };
    let mark = ctx.sym_undo.len();
    let rmark = ctx.gen_state.rebind_undo.len();
    bind_kloop_gen_vars(ctx, plan, loop_defs, &params);
    let body = ctx.lower_expr_iter(bare_eid);
    ctx.gen_state.rollback_rebinds(rmark);
    ctx.rollback_scope(mark);
    let body = body?;
    let fn_sym = ctx.fresh_sym();
    let lam = ctx.arena.alloc_spanned(Term::Lambda { params, body }, span);
    let_wraps.push((fn_sym, lam));
    Ok(KLoopMode {
        mode,
        exit_bare_fn: Some(fn_sym),
    })
}

/// Applies a [`BareEvalSite::PostTheta`] exit closure to committed `gv_syms`.
#[must_use]
pub(crate) fn call_kexit_bare(
    ctx: &mut KernelLowerer<'_>,
    fn_sym: SymId,
    gv_syms: &[SymId],
    span: Span,
) -> TermId {
    let args: Vec<TermId> = if gv_syms.is_empty() {
        vec![ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span)]
    } else {
        gv_syms.iter().map(|&s| kvar(s, span, ctx)).collect()
    };
    let callee = kvar(fn_sym, span, ctx);
    ctx.arena.alloc_spanned(Term::App { callee, args }, span)
}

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
    reason = "loop value builder takes ctx, plan, kernel loop mode, gen vars, step locals, bare value, atoms, and span"
)]
#[must_use]
pub(crate) fn build_kloop_value(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    kmode: KLoopMode,
    gv_syms: &[SymId],
    locals_src: KStepLocalsSource<'_>,
    bare_sym: Option<SymId>,
    oob_atom: SymId,
    skipped_atom: SymId,
    span: Span,
) -> TermId {
    match kmode.mode {
        LoopBodyMode::Empty => ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span),
        LoopBodyMode::BareExpr { site, .. } => match bare_sym {
            Some(s) => kvar(s, span, ctx),
            None => {
                if matches!(site, BareEvalSite::PostTheta)
                    && let Some(fn_sym) = kmode.exit_bare_fn
                {
                    return call_kexit_bare(ctx, fn_sym, gv_syms, span);
                }
                let atom = if matches!(locals_src, KStepLocalsSource::Partial { .. }) {
                    skipped_atom
                } else {
                    oob_atom
                };
                ctx.arena.alloc_spanned(Term::Lit(Value::atom(atom)), span)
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
/// `if`s) against pre-step state and any Form 1/3 bare expression against
/// committed post-step `next_gv_syms`, appending their `Let` bindings to
/// `let_binds` and returning the bound bare-value symbol (if any).
#[expect(
    clippy::too_many_arguments,
    reason = "loop effect and bare-value evaluator threads ctx, plan, parsed body, kernel loop mode, defs, next gen syms, binds, and span"
)]
pub(crate) fn eval_kloop_effects_and_bare(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    parsed: &ParsedLoopBody,
    kmode: KLoopMode,
    loop_defs: &LoopDefs,
    next_gv_syms: &[SymId],
    let_binds: &mut Vec<(SymId, TermId)>,
    span: Span,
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
    let res = eval_kloop_effects_and_bare_inner(
        ctx,
        plan,
        parsed,
        kmode,
        loop_defs,
        next_gv_syms,
        let_binds,
        span,
    );
    ctx.gen_state.rollback_rebinds(prmark);
    ctx.rollback_scope(pmark);
    res
}

#[expect(
    clippy::too_many_arguments,
    reason = "inner loop effect and bare-value helper shares arguments with eval_kloop_effects_and_bare"
)]
fn eval_kloop_effects_and_bare_inner(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    parsed: &ParsedLoopBody,
    kmode: KLoopMode,
    loop_defs: &LoopDefs,
    next_gv_syms: &[SymId],
    let_binds: &mut Vec<(SymId, TermId)>,
    span: Span,
) -> Result<Option<SymId>, ElabError> {
    for &expr in &parsed.effect_exprs {
        let mut term = ctx.lower_expr_iter(expr)?;
        if let Some(&(port, pspan, qual)) = parsed.effect_ports.get(&expr)
            && crate::elab::block_elab::stdio_push::is_live_stdio_push(ctx.typed, expr, qual)
        {
            let mut pv = vec![term];
            crate::elab::block_elab::stdio_push::finish_kport_push(ctx, port, pspan, &mut pv);
            if let Some(pt) = pv.pop() {
                term = pt;
            }
        }
        let tmp = ctx.fresh_sym();
        let_binds.push((tmp, term));
    }
    match kmode.mode {
        LoopBodyMode::BareExpr {
            expr,
            site: BareEvalSite::PerStepPostCommit,
        } => {
            bind_kloop_gen_vars(ctx, plan, loop_defs, next_gv_syms);
            let term = ctx.lower_expr_iter(expr)?;
            let bs = ctx.fresh_sym();
            let_binds.push((bs, term));
            Ok(Some(bs))
        }
        LoopBodyMode::BareExpr {
            site: BareEvalSite::PostTheta,
            ..
        } => {
            let Some(fn_sym) = kmode.exit_bare_fn else {
                return Ok(None);
            };
            let term = call_kexit_bare(ctx, fn_sym, next_gv_syms, span);
            let bs = ctx.fresh_sym();
            let_binds.push((bs, term));
            Ok(Some(bs))
        }
        LoopBodyMode::Record | LoopBodyMode::Empty => Ok(None),
    }
}

/// Appends `next_t = t + 1` and `next_frames = frames.set(t, frame_rec)` onto
/// `let_binds` and returns `(next_t_sym, next_fr_sym, done_rec)`.
#[expect(
    clippy::too_many_arguments,
    reason = "step frame binder threads ctx, plan, kmode, step/state syms, bare sym, atoms, binds, and span"
)]
pub(crate) fn append_kloop_step_frame(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    kmode: KLoopMode,
    step_syms: (SymId, SymId, &[SymId], &[SymId]),
    bare_sym: Option<SymId>,
    atoms: (SymId, SymId),
    let_binds: &mut Vec<(SymId, TermId)>,
    span: Span,
) -> (SymId, SymId, TermId) {
    let (t_sym, fr_sym, next_gv_syms, sl_syms) = step_syms;
    let (oob_atom, skipped_atom) = atoms;
    let next_t_sym = ctx.fresh_sym();
    let t_plus_1 = kprim(
        zed_kernel::Prim::Add,
        vec![kvar(t_sym, span, ctx), kint(1, span, ctx)],
        span,
        ctx,
    );
    let_binds.push((next_t_sym, t_plus_1));
    let src = KStepLocalsSource::AllComputed(sl_syms);
    let frame_rec = build_kloop_value(
        ctx,
        plan,
        kmode,
        next_gv_syms,
        src,
        bare_sym,
        oob_atom,
        skipped_atom,
        span,
    );
    let next_fr_sym = ctx.fresh_sym();
    let fr_ins = kprim(
        zed_kernel::Prim::MapSet,
        vec![kvar(fr_sym, span, ctx), kvar(t_sym, span, ctx), frame_rec],
        span,
        ctx,
    );
    let_binds.push((next_fr_sym, fr_ins));
    let done_rec = build_kloop_value(
        ctx,
        plan,
        kmode,
        next_gv_syms,
        src,
        bare_sym,
        oob_atom,
        skipped_atom,
        span,
    );
    (next_t_sym, next_fr_sym, done_rec)
}

/// Depth-aware taint context used by
/// [`crate::elab::lower_gen::finish_ops::classify_bare_eval_site`] to decide
/// whether a Form 1/3 bare expression depends on per-step loop state.
pub(crate) struct BareSiteCtx<'a> {
    ast: &'a AstArena,
    resolved: &'a ResolvedUnit,
    interner: &'a Interner,
    plan: &'a GenLoopPlan,
    loop_span: Span,
    step_defs: FastHashSet<DefId>,
    step_names: FastHashSet<SymId>,
}

impl<'a> BareSiteCtx<'a> {
    pub(crate) fn new(
        ast: &'a AstArena,
        resolved: &'a ResolvedUnit,
        interner: &'a Interner,
        binder_defs: &FastHashMap<(SymId, Span), DefId>,
        plan: &'a GenLoopPlan,
        parsed: &ParsedLoopBody,
        loop_span: Span,
    ) -> Self {
        let mut step_defs: FastHashSet<DefId> = FastHashSet::default();
        let mut step_names: FastHashSet<SymId> = FastHashSet::default();
        if let Some(sv) = plan.step_var {
            step_names.insert(sv);
            if let Some(&d) = binder_defs.get(&(sv, loop_span)) {
                step_defs.insert(d);
            }
        }
        for sl in &plan.step_locals {
            step_names.insert(sl.name);
        }
        for stmt in &parsed.step_local_stmts {
            if let Some(&d) = binder_defs.get(&(stmt.name, stmt.span)) {
                step_defs.insert(d);
            }
        }
        Self {
            ast,
            resolved,
            interner,
            plan,
            loop_span,
            step_defs,
            step_names,
        }
    }

    fn res_taints(&self, res: Option<&Resolution>) -> bool {
        let Some(Resolution::Single(d)) = res else {
            return false;
        };
        if self.step_defs.contains(d) {
            return true;
        }
        self.plan.loop_name.is_some_and(|lname| {
            self.resolved.def(*d).is_some_and(|info| {
                info.name == lname
                    && info.span.file == self.loop_span.file
                    && info.span.start <= self.loop_span.start
                    && info.span.end >= self.loop_span.end
            })
        })
    }

    fn sym_taints(&self, sym: SymId, res: Option<&Resolution>, loop_d: u32) -> bool {
        if self.res_taints(res) {
            return true;
        }
        loop_d == 0
            && (primed_base_name(self.interner, sym).is_some()
                || (res.is_none()
                    && (Some(sym) == self.plan.loop_name || self.step_names.contains(&sym))))
    }

    fn call_puns_taint(&self, eid: ExprId, args: &[CallArg], loop_d: u32) -> bool {
        args.iter().enumerate().any(|(idx, a)| {
            a.value.is_none()
                && a.label.is_some_and(|lbl| {
                    self.sym_taints(lbl, self.resolved.call_arg_pun_resolution(eid, idx), loop_d)
                })
        })
    }

    fn record_puns_taint(&self, eid: ExprId, fields: &[RecordField], loop_d: u32) -> bool {
        fields.iter().enumerate().any(|(idx, rf)| {
            rf.value.is_none()
                && self.sym_taints(
                    rf.name,
                    self.resolved.record_field_pun_resolution(eid, idx),
                    loop_d,
                )
        })
    }

    pub(crate) fn node_taints(&self, eid: ExprId, loop_d: u32) -> bool {
        let res = self.resolved.expr_resolution(eid);
        if self.res_taints(res) {
            return true;
        }
        match self.ast.expr(eid) {
            Some(Expr::Name(sym)) => self.sym_taints(*sym, res, loop_d),
            Some(Expr::MutMethodCall { args, .. }) => {
                loop_d == 0 || self.call_puns_taint(eid, args, loop_d)
            }
            Some(
                Expr::Call { args, .. }
                | Expr::MethodCall { args, .. }
                | Expr::WithFacet { args, .. },
            ) => self.call_puns_taint(eid, args, loop_d),
            Some(Expr::Record(fields)) => self.record_puns_taint(eid, fields, loop_d),
            _ => false,
        }
    }
}
