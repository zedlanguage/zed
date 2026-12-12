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
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId, RecordField};

use crate::elab::ElabError;
use crate::elab::block_elab::{LoopBodyMode, attach_loop_body_mode, classify_loop_body_mode};
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_flow::gen_loop::kvar;
use crate::elab::kernel_bridge_flow::gen_loop_step_ops::{
    LoopDefs, bind_kloop_gen_vars, bind_kloop_primed_vars,
};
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
        site: site @ (BareEvalSite::PostTheta | BareEvalSite::PerStepStateOnly),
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
    bind_kloop_primed_vars(ctx, loop_defs, &params);
    if matches!(site, BareEvalSite::PerStepStateOnly) {
        bind_kloop_gen_vars(ctx, plan, loop_defs, &params);
    }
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
                if matches!(
                    site,
                    BareEvalSite::PostTheta | BareEvalSite::PerStepStateOnly
                ) && let Some(fn_sym) = kmode.exit_bare_fn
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
        if gv.expose_base {
            fields.push((gv.name, kvar(gv_syms[i], span, ctx)));
        }
        if let Some(psym) = gv.expose_primed {
            fields.push((psym, kvar(gv_syms[i], span, ctx)));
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
    bind_kloop_primed_vars(ctx, loop_defs, next_gv_syms);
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
            site: BareEvalSite::PerStepInStep | BareEvalSite::PerStepStateOnly,
        } => {
            let _ = (plan, loop_defs);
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

/// Depth-aware taint context used by
/// [`crate::elab::lower_gen::finish_ops::classify_bare_eval_site`] to decide
/// whether a Form 1/3 bare expression depends on per-step loop state.
pub(crate) struct BareSiteCtx<'a> {
    ast: &'a AstArena,
    resolved: &'a ResolvedUnit,
    plan: &'a GenLoopPlan,
    loop_span: Span,
    step_defs: FastHashSet<DefId>,
    step_names: FastHashSet<SymId>,
    gen_defs: FastHashSet<DefId>,
    gen_names: FastHashSet<SymId>,
}

impl<'a> BareSiteCtx<'a> {
    pub(crate) fn new(
        ast: &'a AstArena,
        resolved: &'a ResolvedUnit,
        _interner: &'a Interner,
        binder_defs: &FastHashMap<(SymId, Span), DefId>,
        plan: &'a GenLoopPlan,
        parsed: &ParsedLoopBody,
        loop_span: Span,
    ) -> Self {
        let mut step_defs: FastHashSet<DefId> = FastHashSet::default();
        let mut step_names: FastHashSet<SymId> = FastHashSet::default();
        let mut gen_defs: FastHashSet<DefId> = FastHashSet::default();
        let mut gen_names: FastHashSet<SymId> = FastHashSet::default();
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
        for (idx, gv) in plan.gen_vars.iter().enumerate() {
            gen_names.insert(gv.name);
            if let Some(span) = parsed.init_span_by_gv.get(idx).copied().flatten()
                && let Some(&d) = binder_defs.get(&(gv.name, span))
            {
                gen_defs.insert(d);
            }
        }
        Self {
            ast,
            resolved,
            plan,
            loop_span,
            step_defs,
            step_names,
            gen_defs,
            gen_names,
        }
    }

    fn res_taints(&self, res: Option<&Resolution>) -> (bool, bool) {
        let Some(Resolution::Single(d)) = res else {
            return (false, false);
        };
        if self.step_defs.contains(d) {
            return (true, false);
        }
        if self.gen_defs.contains(d) {
            return (false, true);
        }
        let is_loop_self = self.plan.loop_name.is_some_and(|lname| {
            self.resolved.def(*d).is_some_and(|info| {
                info.name == lname
                    && info.span.file == self.loop_span.file
                    && info.span.start <= self.loop_span.start
                    && info.span.end >= self.loop_span.end
            })
        });
        (is_loop_self, false)
    }

    fn sym_taints(&self, sym: SymId, res: Option<&Resolution>, loop_d: u32) -> (bool, bool) {
        let (st, ug) = self.res_taints(res);
        if st || ug {
            return (st, ug);
        }
        if loop_d == 0 && res.is_none() {
            let step = Some(sym) == self.plan.loop_name || self.step_names.contains(&sym);
            let is_gen = self.gen_names.contains(&sym);
            return (step, is_gen);
        }
        (false, false)
    }

    fn call_puns_taint(&self, eid: ExprId, args: &[CallArg], loop_d: u32) -> (bool, bool) {
        let mut acc = (false, false);
        for (idx, a) in args.iter().enumerate() {
            if a.value.is_none()
                && let Some(lbl) = a.label
            {
                let t =
                    self.sym_taints(lbl, self.resolved.call_arg_pun_resolution(eid, idx), loop_d);
                acc = (acc.0 || t.0, acc.1 || t.1);
            }
        }
        acc
    }

    fn record_puns_taint(&self, eid: ExprId, fields: &[RecordField], loop_d: u32) -> (bool, bool) {
        let mut acc = (false, false);
        for (idx, rf) in fields.iter().enumerate() {
            if rf.value.is_none() {
                let t = self.sym_taints(
                    rf.name,
                    self.resolved.record_field_pun_resolution(eid, idx),
                    loop_d,
                );
                acc = (acc.0 || t.0, acc.1 || t.1);
            }
        }
        acc
    }

    pub(crate) fn node_taints_split(&self, eid: ExprId, loop_d: u32) -> (bool, bool) {
        let res = self.resolved.expr_resolution(eid);
        let base = self.res_taints(res);
        if base.0 {
            return base;
        }
        let extra = match self.ast.expr(eid) {
            Some(Expr::Name(sym)) => self.sym_taints(*sym, res, loop_d),
            Some(Expr::MutMethodCall { args, .. }) => {
                let p = self.call_puns_taint(eid, args, loop_d);
                (loop_d == 0 || p.0, p.1)
            }
            Some(
                Expr::Call { args, .. }
                | Expr::MethodCall { args, .. }
                | Expr::WithFacet { args, .. },
            ) => self.call_puns_taint(eid, args, loop_d),
            Some(Expr::Record(fields)) => self.record_puns_taint(eid, fields, loop_d),
            _ => (false, false),
        };
        (base.0 || extra.0, base.1 || extra.1)
    }
}
