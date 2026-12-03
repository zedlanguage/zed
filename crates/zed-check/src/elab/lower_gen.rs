//! Strictly iterative `zed-check` -> `zed-zir` RVSDG `NodeKind::Theta`
//! lowering bridge for checked generation `loop`s and `for`-with-stops
//! (`R4-01a/gen-zir`).

use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolveError, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, DeclId, Expr, ExprId};
use zed_zir::{
    EdgeFact, FuncId, ModuleRcPlan, PrimOp, ThetaLoopPlan, ValueId, ZirModule, ZirType,
    apply_alias_facts, plan_module_rc, validate_module, verify_rc_balance,
};

use crate::elab::lower_expr::lower_unit_to_zir;
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, pop_val};
use crate::elab::lower_gen_body::{LoopLowerState, advance_loop_theta};
use crate::elab::lower_gen_break::{FramesDemandMode, emit_slice_last_k};
use crate::elab::lower_gen_for::{ForLowerState, advance_for_theta, enter_for_zir};
use crate::elab::lower_gen_loop_ops::{
    after_loop_initials, after_loop_pre_while, new_loop_lower_state,
};
use crate::elab::lower_gen_parse::{
    collect_exported_loop_binders, facet_bundle_sym, parse_loop_body,
};
use crate::elab::lower_gen_plan::extract_unit_theta_plans;
use crate::elab::{ElabError, collect_top_decls};
use crate::env::TypedUnit;
use crate::gen_check::GenLoopPlan;

/// End-to-end verified elaboration output for a checked unit containing
/// generation `loop` / `for`-with-stops expressions.
#[derive(Clone, Debug)]
pub struct LoweredGenUnit {
    /// Structurally validated, RC-verified RVSDG [`ZirModule`].
    pub module: ZirModule,
    /// Verified static Perceus RC plan (`verify_rc_balance == Ok(())`).
    pub rc_plan: ModuleRcPlan,
    /// Mapping from resolved callable [`DefId`]s to emitted ZIR [`FuncId`]s.
    pub func_ids: DenseMap<DefId, FuncId>,
    /// Validated canonical [`ThetaLoopPlan`]s for every checked `loop`/`for`.
    pub theta_plans: Vec<(ExprId, ThetaLoopPlan)>,
}

/// Elaborates a checked unit into a structurally validated, Perceus-RC-verified
/// RVSDG [`ZirModule`] with `NodeKind::Theta` regions and validated [`ThetaLoopPlan`]s.
///
/// Refuses immediately with [`ElabError::UntypecheckedInput`] if resolution or
/// type checking reported any errors.
pub fn lower_gen_unit_to_zir(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> Result<LoweredGenUnit, ElabError> {
    let type_errors = typed.diags.error_count();
    let exported_loop_binders = resolved
        .errors
        .iter()
        .any(|err| matches!(err, ResolveError::UnusedBinding { .. }))
        .then(|| collect_exported_loop_binders(ast, typed, interner));
    let resolve_errors = resolved
        .errors
        .iter()
        .filter(|err| match err {
            ResolveError::UnresolvedName { span, .. }
                if typed.resolved_builtin_spans.contains(span) =>
            {
                false
            }
            ResolveError::UnusedBinding { name, span }
                if exported_loop_binders
                    .as_ref()
                    .is_some_and(|set| set.contains(&(*name, *span))) =>
            {
                false
            }
            _ => true,
        })
        .count();
    if type_errors > 0 || resolve_errors > 0 {
        return Err(ElabError::UntypecheckedInput {
            error_count: type_errors.saturating_add(resolve_errors),
        });
    }

    let theta_plans = extract_unit_theta_plans(ast, typed, interner)?;
    let (mut module, func_ids) = lower_unit_to_zir(ast, top_decls, resolved, typed, interner)?;
    validate_module(&module)?;
    let rc_plan = plan_module_rc(&module)?;
    apply_alias_facts(&mut module, &rc_plan);
    verify_rc_balance(&module, &rc_plan)?;

    Ok(LoweredGenUnit {
        module,
        rc_plan,
        func_ids,
        theta_plans,
    })
}

/// Convenience wrapper collecting `top_decls` from `ast` before calling [`lower_gen_unit_to_zir`].
pub fn lower_gen_checked(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> Result<LoweredGenUnit, ElabError> {
    let top_decls = collect_top_decls(ast);
    lower_gen_unit_to_zir(ast, &top_decls, resolved, typed, interner)
}

/// Per-function generation lowering state held by `lower_expr_iter`.
pub(crate) struct GenLowerState {
    pub(crate) frames: Vec<GenLowerFrame>,
    pub(crate) frames_mode: FramesDemandMode,
    /// Fallback `(steps, frames_buf)` table used only if a user loop exports a
    /// field colliding with the internal facet-bundle symbol.
    pub(crate) facet_slots: FastHashMap<ValueId, (ValueId, ValueId)>,
}

impl GenLowerState {
    pub(crate) fn new(frames_mode: FramesDemandMode) -> Self {
        Self {
            frames: Vec::new(),
            frames_mode,
            facet_slots: FastHashMap::default(),
        }
    }
}

/// Strictly iterative worklist continuation frame for lowering `Expr::Loop`,
/// `Expr::For`, and loop facet reads (`::len`, `::frames`, `with bound(n)`).
pub(crate) struct GenLowerFrame {
    pub(crate) resume_at: usize,
    pub(crate) kind: GenFrameKind,
}

pub(crate) enum GenFrameKind {
    AfterLoopInitials(Box<LoopLowerState>),
    AfterLoopPreWhile(Box<LoopLowerState>),
    AdvanceLoopTheta(Box<LoopLowerState>),
    AdvanceFor(Box<ForLowerState>),
    FinishReadFacet {
        facet: SymId,
        fact: Box<EdgeFact>,
        span: Span,
    },
    FinishWithBound {
        fact: Box<EdgeFact>,
        span: Span,
    },
}

/// Drains all completed [`GenLowerFrame`] entries whose `resume_at == work.len()`.
pub(crate) fn drain_gen_frames(
    ctx: &mut ZirLowerer<'_>,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
    gen_state: &mut GenLowerState,
) {
    while gen_state
        .frames
        .last()
        .is_some_and(|f| f.resume_at == work.len())
    {
        if let Some(frame) = gen_state.frames.pop() {
            resume_gen_frame(ctx, frame, work, vals, gen_state);
        }
    }
}

/// Intercepts generation expressions (`Expr::Loop`, `Expr::For`, `Expr::ReadFacet`,
/// `Expr::WithFacet`) inside [`crate::elab::lower_expr::lower_expr_iter`].
pub(crate) fn try_enter_gen_expr(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    work: &mut Vec<LowerStep>,
    gen_state: &mut GenLowerState,
) -> bool {
    if ctx.typed.has_errors() {
        return false;
    }
    let Some(expr) = ctx.ast.expr(eid).cloned() else {
        return false;
    };
    let span = ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
    let fact = ctx.expr_fact(eid);
    match expr {
        Expr::Loop { body, .. } => {
            let Some(plan) = ctx.typed.gen_loop_plan(eid).cloned() else {
                return false;
            };
            enter_loop_zir(ctx, plan, body, fact, span, work, gen_state);
            true
        }
        Expr::For { gens, guard, body } => {
            if ctx.typed.gen_loop_plan(eid).is_none() || gens.is_empty() {
                return false;
            }
            enter_for_zir(
                ctx,
                gens,
                guard,
                body,
                None,
                fact,
                span,
                work,
                &mut gen_state.frames,
            );
            true
        }
        Expr::ReadFacet { receiver, facet } => {
            let resume_at = work.len();
            gen_state.frames.push(GenLowerFrame {
                resume_at,
                kind: GenFrameKind::FinishReadFacet {
                    facet,
                    fact: Box::new(fact),
                    span,
                },
            });
            work.push(LowerStep::PopNonTail);
            ctx.non_tail_depth += 1;
            work.push(LowerStep::EnterExpr(receiver));
            true
        }
        Expr::WithFacet { base, facet, args } => {
            enter_with_facet(ctx, base, facet, &args, fact, span, work, gen_state);
            true
        }
        _ => false,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "with-facet entry takes base, facet, args, fact, span, and lowering worklists"
)]
fn enter_with_facet(
    ctx: &mut ZirLowerer<'_>,
    base: ExprId,
    facet: SymId,
    args: &[CallArg],
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    gen_state: &mut GenLowerState,
) {
    if ctx.interner.resolve(facet) == Some("bound")
        && let Some(k_expr) = args.first().and_then(|a| a.value)
    {
        let resume_at = work.len();
        gen_state.frames.push(GenLowerFrame {
            resume_at,
            kind: GenFrameKind::FinishWithBound {
                fact: Box::new(fact),
                span,
            },
        });
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        work.push(LowerStep::EnterExpr(k_expr));
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        work.push(LowerStep::EnterExpr(base));
    } else {
        work.push(LowerStep::EnterExpr(base));
    }
}

fn resume_gen_frame(
    ctx: &mut ZirLowerer<'_>,
    frame: GenLowerFrame,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
    gen_state: &mut GenLowerState,
) {
    match frame.kind {
        GenFrameKind::AfterLoopInitials(st) => {
            after_loop_initials(ctx, *st, work, vals, gen_state);
        }
        GenFrameKind::AfterLoopPreWhile(st) => {
            after_loop_pre_while(ctx, *st, work, vals, gen_state);
        }
        GenFrameKind::AdvanceLoopTheta(st) => {
            advance_loop_theta(ctx, *st, work, vals, gen_state);
        }
        GenFrameKind::AdvanceFor(st) => {
            advance_for_theta(ctx, *st, work, vals, &mut gen_state.frames);
        }
        GenFrameKind::FinishReadFacet { facet, fact, span } => {
            let recv = pop_val(vals);
            let out = emit_read_facet(ctx, recv, facet, *fact, span, &gen_state.facet_slots);
            vals.push(out);
        }
        GenFrameKind::FinishWithBound { fact, span } => {
            let k_val = pop_val(vals);
            let base_val = pop_val(vals);
            let out = emit_slice_last_k(ctx, ctx.cur_region, base_val, k_val, &fact, span);
            vals.push(out);
        }
    }
}

fn emit_read_facet(
    ctx: &mut ZirLowerer<'_>,
    recv: ValueId,
    facet: SymId,
    fact: EdgeFact,
    span: Span,
    facet_slots: &FastHashMap<ValueId, (ValueId, ValueId)>,
) -> ValueId {
    let facet_name = ctx.interner.resolve(facet).unwrap_or("");
    let bundle_slot = match facet_name {
        "len" => Some(0u32),
        "frames" => Some(1u32),
        _ => None,
    };
    let Some(idx) = bundle_slot else {
        return ctx.emit_prim(
            ctx.cur_region,
            PrimOp::RecordGet(facet),
            &[recv],
            fact,
            span,
        );
    };
    if let Some(&(steps_v, frames_v)) = facet_slots.get(&recv) {
        return if idx == 0 { steps_v } else { frames_v };
    }
    let bundle_sym = facet_bundle_sym(ctx.interner);
    let bundle_fact = EdgeFact::typed(ZirType::Tuple(vec![
        ZirType::Int,
        ZirType::Array(Box::new(ZirType::Unknown)),
    ]));
    let bundle = ctx.emit_prim(
        ctx.cur_region,
        PrimOp::RecordGet(bundle_sym),
        &[recv],
        bundle_fact,
        span,
    );
    ctx.emit_prim(ctx.cur_region, PrimOp::TupleGet(idx), &[bundle], fact, span)
}

fn enter_loop_zir(
    ctx: &mut ZirLowerer<'_>,
    plan: GenLoopPlan,
    body: ExprId,
    out_fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    gen_state: &mut GenLowerState,
) {
    let parsed = parse_loop_body(ctx, &plan, body);
    let init_exprs: Vec<ExprId> = parsed.init_stmts.iter().map(|i| i.value).collect();
    let st = new_loop_lower_state(ctx, plan, parsed, gen_state.frames_mode, out_fact, span);
    let resume_at = work.len();
    gen_state.frames.push(GenLowerFrame {
        resume_at,
        kind: GenFrameKind::AfterLoopInitials(Box::new(st)),
    });
    for rhs in init_exprs.into_iter().rev() {
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        work.push(LowerStep::EnterExpr(rhs));
    }
}
