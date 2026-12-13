//! Strictly iterative `zed-check` -> `zed-zir` RVSDG `NodeKind::Theta`
//! lowering bridge for checked generation `loop`s, `for` comprehensions,
//! in-place lookback rings, and out-of-band `::len`/`::frames` facets.

#![forbid(unsafe_code)]

pub(crate) mod finish_ops;
pub(crate) mod for_theta;
pub(crate) mod frames_demand;
mod lookback;
mod lookback_inline;
pub(crate) mod loop_guards;
pub(crate) mod loop_init_helpers;
mod rec_zir;
mod rec_zir_euler;
mod rec_zir_work;
mod rec_zir_work_enter;
mod rec_zir_work_ops;
mod resume;
pub(crate) mod unpacked;

use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, DeclId, Expr, ExprId};
use zed_zir::{
    EdgeFact, FuncId, ModuleRcPlan, RegionId, ThetaLoopPlan, ValueId, ZirModule, apply_alias_facts,
    plan_module_rc, validate_module, verify_rc_balance,
};

use self::lookback::{ActiveLoopCtx, try_enter_lookback_or_inline_call};
use self::resume::resume_gen_frame;
use crate::elab::block_elab::count_blocking_resolve_errors;
use crate::elab::lower_expr_step::{LowerStep, ScopeMark, ZirLowerer};
use crate::elab::lower_expr_with::lower_unit_to_zir;
use crate::elab::lower_gen_body::LoopLowerState;
use crate::elab::lower_gen_break::{
    ExternalFramesDemand, FramesDemandMode, UnitFramesDemand, analyze_unit_frames_demand,
};
use crate::elab::lower_gen_for::{ForLowerState, enter_for_zir};
use crate::elab::lower_gen_loop_ops::{new_loop_lower_state, step_loop_init_eval};
use crate::elab::lower_gen_parse::parse_loop_body;
use crate::elab::lower_gen_plan::{attach_loop_plans_to_builder, extract_unit_theta_plans};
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
    let error_count =
        typed.diags.error_count() + count_blocking_resolve_errors(ast, resolved, typed, interner);
    if error_count > 0 {
        return Err(ElabError::UntypecheckedInput { error_count });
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
    pub(crate) demand_ready: bool,
    pub(crate) demand: UnitFramesDemand,
    /// Out-of-band `(steps, optional_frames_map)` table keyed by loop result `ValueId`
    /// so public `RecordMake` values carry zero internal metadata fields and loops with
    /// `track_frames == false` never materialize a dummy `Unit` as a `Map`.
    pub(crate) facet_slots: FastHashMap<ValueId, (ValueId, Option<ValueId>)>,
    pub(crate) active_loops: Vec<ActiveLoopCtx>,
}

impl GenLowerState {
    pub(crate) fn new(frames_mode: FramesDemandMode) -> Self {
        Self {
            frames: Vec::new(),
            frames_mode,
            demand_ready: false,
            demand: UnitFramesDemand::default(),
            facet_slots: FastHashMap::default(),
            active_loops: Vec::new(),
        }
    }

    pub(crate) fn ensure_demand(&mut self, ctx: &ZirLowerer<'_>) {
        if !self.demand_ready {
            self.demand_ready = true;
            self.demand = analyze_unit_frames_demand(ctx, self.frames_mode.root);
        }
    }

    pub(crate) fn push_active_loop(&mut self, st: &LoopLowerState) {
        if let Some(loop_name) = st.plan.loop_name {
            self.active_loops
                .push(ActiveLoopCtx::from_loop_state(loop_name, st));
        }
    }

    pub(crate) fn sync_active_loop(&mut self, st: &LoopLowerState) {
        if let Some(loop_name) = st.plan.loop_name
            && let Some(top) = self
                .active_loops
                .iter_mut()
                .rev()
                .find(|a| a.loop_name == loop_name)
        {
            top.cur_t = st.cur_t;
            top.cur_frames_map = st.cur_frames_map;
            top.cur_hist_state = st.cur_hist_state;
        }
    }

    pub(crate) fn pop_active_loop(&mut self, st: &LoopLowerState) {
        if let Some(loop_name) = st.plan.loop_name
            && self
                .active_loops
                .last()
                .is_some_and(|a| a.loop_name == loop_name)
        {
            let _ = self.active_loops.pop();
        }
    }
}

/// Strictly iterative worklist continuation frame for lowering `Expr::Loop`,
/// `Expr::For`, lookback rings, `.fold`/`.map`, and loop facet reads.
pub(crate) struct GenLowerFrame {
    pub(crate) resume_at: usize,
    pub(crate) kind: GenFrameKind,
}

pub(crate) enum GenFrameKind {
    StepLoopInit(Box<LoopLowerState>),
    AfterLoopPreWhile(Box<LoopLowerState>),
    AdvanceLoopTheta(Box<LoopLowerState>),
    FinishPostThetaBareExpr(Box<finish_ops::PostThetaBareFrame>),
    AdvanceFor(Box<ForLowerState>),
    FinishReadFacet {
        facet: SymId,
        fact: Box<EdgeFact>,
        span: Span,
    },
    FinishWithBound {
        span: Span,
    },
    FinishSelfLookbackField {
        loop_name: SymId,
        gv_idx: usize,
        field: SymId,
        fact: Box<EdgeFact>,
        span: Span,
    },
    FinishSelfLookbackFrame {
        loop_name: SymId,
        fact: Box<EdgeFact>,
        span: Span,
    },
    FinishOobMapIndex {
        fact: Box<EdgeFact>,
        span: Span,
    },
    AfterInlineLoopCallArgs {
        call_id: ExprId,
        callee_def: DefId,
        loop_eid: ExprId,
        arg_count: usize,
        ret_fact: Box<EdgeFact>,
        span: Span,
    },
    FinishInlineLoopCall {
        parent_reg: RegionId,
        ok_br: Option<RegionId>,
        guard_frames: Vec<(RegionId, ValueId, RegionId, RegionId)>,
        mark: ScopeMark,
        saved_this: Option<ValueId>,
        ret_fact: Box<EdgeFact>,
        span: Span,
    },
    FinishRecFoldOrMap {
        call_id: ExprId,
        method: SymId,
        arg_count: usize,
        ret_fact: Box<EdgeFact>,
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

/// Intercepts generation expressions, active self-lookbacks, `#outOfBounds`
/// frame-map indexing, cross-fn faceted loop calls, and recursive `.fold`/`.map`
/// inside [`crate::elab::lower_expr::lower_expr_iter`].
pub(crate) fn try_enter_gen_expr(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    work: &mut Vec<LowerStep>,
    gen_state: &mut GenLowerState,
) -> bool {
    if ctx.typed.has_errors() {
        return false;
    }
    gen_state.ensure_demand(ctx);
    let Some(expr) = ctx.ast.expr(eid).cloned() else {
        return false;
    };
    let span = ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
    let fact = ctx.expr_fact(eid);
    if self::rec_zir::try_enter_zir_rec_fold_or_map(
        ctx,
        eid,
        &expr,
        &fact,
        span,
        work,
        &mut gen_state.frames,
    ) {
        return true;
    }
    if try_enter_lookback_or_inline_call(ctx, eid, &expr, &fact, span, work, gen_state) {
        return true;
    }
    match expr {
        Expr::Loop { body, .. } => {
            let Some(plan) = ctx.typed.gen_loop_plan(eid).cloned() else {
                return false;
            };
            attach_loop_plans_to_builder(ctx, eid);
            enter_loop_zir(ctx, eid, plan, body, fact, span, work, gen_state);
            true
        }
        Expr::For { gens, guard, body } => {
            if ctx.typed.gen_loop_plan(eid).is_none() || gens.is_empty() {
                return false;
            }
            attach_loop_plans_to_builder(ctx, eid);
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
        Expr::ReadFacet { receiver, facet }
            if ctx.typed.coll_op(eid).is_none()
                && !ctx.typed.remap_wire.keypath_queries.contains_key(&eid)
                && (matches!(ctx.interner.resolve(facet), Some("len" | "frames"))
                    || is_known_loop_receiver(ctx, receiver)) =>
        {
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
        Expr::WithFacet { base, facet, args } if ctx.interner.resolve(facet) == Some("bound") => {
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
            kind: GenFrameKind::FinishWithBound { span },
        });
        let _ = fact;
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

#[expect(
    clippy::too_many_arguments,
    reason = "loop entry resolves per-loop external demand and schedules sequential initializers"
)]
fn enter_loop_zir(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    plan: GenLoopPlan,
    body: ExprId,
    out_fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    gen_state: &mut GenLowerState,
) {
    let mut parsed = parse_loop_body(ctx, &plan, body);
    let body_mode = crate::elab::block_elab::classify_loop_body_mode(
        ctx.ast,
        ctx.resolved,
        ctx.typed,
        ctx.interner,
        &ctx.binder_defs,
        &plan,
        &parsed,
        eid,
        body,
        span,
    );
    crate::elab::block_elab::attach_loop_body_mode(&mut parsed, body_mode);
    let ext_demand = gen_state
        .demand
        .per_loop
        .get(&eid)
        .copied()
        .unwrap_or(ExternalFramesDemand::None);
    let st = new_loop_lower_state(ctx, plan, parsed, body_mode, ext_demand, out_fact, span);
    step_loop_init_eval(ctx, st, work, &mut Vec::new(), gen_state);
}

fn is_known_loop_receiver(ctx: &ZirLowerer<'_>, receiver: ExprId) -> bool {
    ctx.typed.gen_table().loops.contains_key(&receiver)
        || matches!(
            ctx.resolved.expr_resolution(receiver),
            Some(zed_resolve::Resolution::Single(d)) if ctx.typed.gen_table().loop_def_plans.contains_key(d)
        )
}

#[cfg(test)]
mod tests {
    use zed_hash::FastHashMap;
    use zed_intern::Interner;
    use zed_span::{FileId, Span};
    use zed_syntax::ast::Expr;

    use crate::elab::lower_gen::finish_ops::{BareEvalSite, classify_bare_eval_site};
    use crate::elab::lower_gen_parse::parse_loop_body_ast;
    use crate::{CheckConfig, check_module_source_with_config};

    fn outer_bare_site(src: &str) -> Option<BareEvalSite> {
        let mut interner = Interner::new();
        let (p, r, t) =
            check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
        let binder_defs: FastHashMap<_, _> = r
            .defs
            .iter_enumerated()
            .map(|(id, d)| ((d.name, d.span), id))
            .collect();
        let (&loop_eid, plan) = t
            .gen_table()
            .loops
            .iter()
            .min_by_key(|(e, _)| p.arena.expr_span(**e).map_or(u32::MAX, |s| s.start.0))?;
        if let Some(Expr::Loop { body, .. }) = p.arena.expr(loop_eid)
            && let Some(Expr::Block {
                tail: Some(bare), ..
            }) = p.arena.expr(*body)
        {
            let parsed = parse_loop_body_ast(&p.arena, &interner, plan, *body);
            let span = p.arena.expr_span(loop_eid).unwrap_or(Span::synthetic());
            return Some(classify_bare_eval_site(
                &p.arena,
                &r,
                &t,
                &interner,
                &binder_defs,
                plan,
                &parsed,
                span,
                *bare,
            ));
        }
        None
    }

    #[test]
    fn classify_bare_eval_site_parsed_break_and_self_lookback_cases() {
        let cases = [
            ("f() -> int = 0;\n", None),
            ("f() = loop i { while i < 1; };\n", None),
            (
                "f() -> int { w = loop i { initial acc = 0; while i < 2; acc' = acc + 1; loop j { initial s = acc; while j < 2; s' = s + 1; w::frames[0] else #outOfBounds -> s' } }; w }\n",
                Some(BareEvalSite::PerStepInStep),
            ),
            (
                "f() -> int = loop i { initial acc = 0; while i < 3; acc' = acc + 1; { k = if acc == 2 { break; 0 } else { 1 }; acc + k } };\n",
                Some(BareEvalSite::PerStepInStep),
            ),
            (
                "f() -> int = loop i { initial acc = 0; while i < 3; acc' = acc + 1; acc + if acc == 2 { break; 0 } else { 1 } };\n",
                Some(BareEvalSite::PerStepInStep),
            ),
            (
                "f() -> int = loop i { initial acc = 10; while i < 0; acc' = acc + 1; loop j { initial s = acc'; while j < 2; s' = s + 1; until s' >= 12; s' } };\n",
                Some(BareEvalSite::PostTheta),
            ),
            (
                "f() -> int = loop i { initial acc = 4; while i < 2; acc' = acc + 1; { h(x: int) -> int { return x + acc'; } lam = (y: int) -> { return y + acc'; }; h(1) + lam(2) } };\n",
                Some(BareEvalSite::PostTheta),
            ),
            (
                "f() -> int = loop i { initial acc = 4; while i < 2; acc' = acc + 1; acc };\n",
                Some(BareEvalSite::PerStepStateOnly),
            ),
        ];
        for (src, want) in cases {
            assert_eq!(outer_bare_site(src), want);
        }
    }
}
