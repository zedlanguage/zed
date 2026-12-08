//! Uniform four-form `Expr::Loop` and `Expr::For` body classification and
//! ZIR lowering helpers (`design/03-04 §4.4`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, Expr, ExprId, PushTarget, Stmt, StmtId, primed_base_name,
};
use zed_zir::{ConstVal, EdgeFact, PrimOp, ValueId, ZirType};

use crate::block_check::BlockForm;
use crate::elab::block_elab::{emit_zir_form2_record, is_stmt_only_expr};
use crate::elab::block_plan::{expr_has_loose_atoms, wild_tuple_atom_slots};
use crate::elab::lower_expr_call::bind_targets;
use crate::elab::lower_expr_step::{ZirLowerer, pop_val};
use crate::elab::lower_gen::finish_ops::{
    BareEvalSite, bind_loop_gen_vars_only, classify_bare_eval_site,
};
use crate::elab::lower_gen_body::{LoopAdvance, LoopLowerState, LoopStage};
use crate::elab::lower_gen_break::subtree_has_break;
use crate::elab::lower_gen_finish::finish_all_primed_updates;
use crate::elab::lower_gen_for::ForLowerState;
use crate::elab::lower_gen_for_ops::{ForBodyItem, open_for_gamma};
use crate::elab::lower_gen_loop_ops::{emit_array_set, schedule_next_while_or_finish};
use crate::elab::lower_gen_parse::ParsedLoopBody;
use crate::elab::unwrap_annotated;
use crate::env::TypedUnit;
use crate::gen_check::GenLoopPlan;

/// Elaboration mode for an `Expr::Loop` body under the uniform four-form rule.
#[derive(Clone, Copy)]
pub(crate) enum LoopBodyMode {
    /// Form 2 (or legacy): exposed `gen_vars` and non-`local` step bindings
    /// materialize as a closed structural record.
    Record,
    /// Form 0: functionally empty effect-only loop returning `()`.
    Empty,
    /// Form 1 / Form 3: single bare expression value evaluated either once
    /// post-`Theta` on the final committed generation state (`PostTheta`) or
    /// per completed step after primed updates commit (`PerStepPostCommit`).
    BareExpr { expr: ExprId, site: BareEvalSite },
}

/// Split representation of an `Expr::For` body shared by ZIR and `zed-kernel`.
pub(crate) struct UniformForBodySplit {
    pub(crate) while_conds: Vec<ExprId>,
    pub(crate) body_items: Vec<ForBodyItem>,
    pub(crate) post_items: Vec<ForBodyItem>,
    pub(crate) until_conds: Vec<ExprId>,
    pub(crate) body_tail: Option<ExprId>,
    pub(crate) post_effect: Option<ExprId>,
}

/// Discard-guard plan for a fallible statement inside an `Expr::For` body.
pub(crate) enum ForDiscardPlan {
    /// Single discarded value (`Stmt::Expr`, `_ = e;`, or `post_effect`) that
    /// may evaluate to a loose failure atom.
    Single { expr: ExprId, span: Span },
    /// Tuple destructuring bind (`a, _ = e;`) whose discarded wildcard slots
    /// may carry loose failure atoms before named targets bind.
    TupleBind {
        targets: Vec<BindTarget>,
        value: ExprId,
        wild_slots: Vec<usize>,
        span: Span,
    },
}

/// Classifies an `Expr::Loop` body under Forms 0–3 for both ZIR and `zed-kernel`.
#[expect(
    clippy::too_many_arguments,
    reason = "loop body mode classifier inspects ast, resolution, types, interner, binder defs, loop plan, parsed body, and loop spans"
)]
#[must_use]
pub(crate) fn classify_loop_body_mode(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    binder_defs: &FastHashMap<(SymId, Span), DefId>,
    plan: &GenLoopPlan,
    parsed: &ParsedLoopBody,
    loop_eid: ExprId,
    body_eid: ExprId,
    loop_span: Span,
) -> LoopBodyMode {
    match typed.block_form(loop_eid) {
        Some(BlockForm::Empty) => LoopBodyMode::Empty,
        Some(BlockForm::BareExpr | BlockForm::MaskedBareExpr) => find_bare_value_expr(
            ast, resolved, typed, interner, body_eid,
        )
        .map_or(LoopBodyMode::Record, |expr| {
            let site = classify_bare_eval_site(
                ast,
                resolved,
                typed,
                interner,
                binder_defs,
                plan,
                parsed,
                loop_span,
                expr,
            );
            LoopBodyMode::BareExpr { expr, site }
        }),
        _ => LoopBodyMode::Record,
    }
}

/// Finds the unique bare value expression inside a Form 1/3 block or loop body
/// (handling both unsemicoloned `tail` and semicoloned `Stmt::Expr`).
#[must_use]
pub(crate) fn find_bare_value_expr(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    block_eid: ExprId,
) -> Option<ExprId> {
    let Some(Expr::Block { stmts, tail }) = ast.expr(block_eid) else {
        return Some(block_eid);
    };
    if let Some(t) = *tail
        && !is_stmt_only_expr(ast, resolved, typed, interner, t)
    {
        return Some(t);
    }
    stmts.iter().rev().find_map(|&sid| match ast.stmt(sid) {
        Some(Stmt::Expr(e)) if !is_stmt_only_expr(ast, resolved, typed, interner, *e) => Some(*e),
        _ => None,
    })
}

/// Returns `true` iff `target` inside a `loop` body is a non-primed port push
/// target that should execute during each loop step.
#[must_use]
pub(crate) fn is_loop_push_target(interner: &Interner, target: &PushTarget) -> bool {
    target
        .path
        .first()
        .is_none_or(|&s| primed_base_name(interner, s).is_none())
}

/// Binds a ZIR `loop`'s step variable and generation variables in scope.
pub(crate) fn bind_loop_scope_vars(
    ctx: &mut ZirLowerer<'_>,
    st: &LoopLowerState,
    t_val: ValueId,
    gen_vals: &[ValueId],
) {
    if let Some(t_sym) = st.plan.step_var
        && let Some(&def_id) = ctx.binder_defs.get(&(t_sym, st.span))
    {
        ctx.bind_local(def_id, Some(t_sym), t_val);
    }
    bind_loop_gen_vars_only(ctx, st, gen_vals);
}

/// Attaches `body_mode`'s bare expression onto `parsed` and removes that
/// expression from `parsed.effect_exprs` so a Form 1/3 bare expression is
/// evaluated once as the loop/step value rather than twice.
pub(crate) fn attach_loop_body_mode(parsed: &mut ParsedLoopBody, body_mode: LoopBodyMode) {
    if let LoopBodyMode::BareExpr { expr: bare_eid, .. } = body_mode {
        parsed.bare_expr = Some(bare_eid);
        parsed.effect_exprs.retain(|&e| e != bare_eid);
    }
}

/// Steps loop-body effect expressions, optional Form 1/3 bare expression
/// (bound to committed post-step `next_gen_vals`), and `until`/`while` guard
/// scheduling after all primed updates have computed.
pub(crate) fn step_zir_loop_post_primed(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
) -> LoopAdvance {
    if let Some(&expr) = st.parsed.effect_exprs.get(st.effect_idx) {
        st.effect_idx += 1;
        st.stage = LoopStage::AfterEffectStmt;
        return LoopAdvance::PushExprs(vec![expr]);
    }
    st.effect_idx = st.parsed.effect_exprs.len();
    let eval_bare = match st.body_mode {
        LoopBodyMode::BareExpr {
            expr,
            site: BareEvalSite::PerStepPostCommit,
        } => Some(expr),
        LoopBodyMode::BareExpr {
            expr,
            site: BareEvalSite::PostTheta,
        } if st.track_frames => Some(expr),
        _ => None,
    };
    if let Some(bare_eid) = eval_bare {
        st.bare_scope_mark = Some(ctx.mark_scope());
        bind_loop_gen_vars_only(ctx, st, &st.next_gen_vals);
        st.stage = LoopStage::AfterBareExpr;
        return LoopAdvance::PushExprs(vec![bare_eid]);
    }
    finish_zir_loop_step_body(ctx, st)
}

/// Stores the evaluated Form 1/3 bare-expression value (rolling back the
/// post-commit `gen_vars` rebind before `until` guards) and proceeds to frame
/// recording and end-of-step guards.
pub(crate) fn finish_zir_loop_bare_expr(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    val: ValueId,
) -> LoopAdvance {
    if let Some(mark) = st.bare_scope_mark.take() {
        ctx.rollback_scope(mark);
    }
    if matches!(
        st.body_mode,
        LoopBodyMode::BareExpr {
            site: BareEvalSite::PostTheta,
            ..
        }
    ) {
        st.step_bare_val = Some(val);
    } else {
        let slot = st.local_facts.len();
        st.cur_locals_buf = emit_array_set(
            ctx,
            st.cur_reg,
            st.cur_locals_buf,
            slot,
            val,
            &st.locals_state_fact,
            st.span,
        );
    }
    finish_zir_loop_step_body(ctx, st)
}

fn finish_zir_loop_step_body(ctx: &mut ZirLowerer<'_>, st: &mut LoopLowerState) -> LoopAdvance {
    finish_all_primed_updates(ctx, st);
    if !st.parsed.until_conds.is_empty() {
        let first = st.parsed.until_conds[0];
        st.guard_chain = Some(crate::elab::lower_gen_body::GuardChainState::new(
            st.cur_reg,
            st.parsed.until_conds.clone(),
            true,
        ));
        st.stage = LoopStage::AfterUntilGuards;
        return LoopAdvance::PushExprs(vec![first]);
    }
    st.after_until = ctx.emit_const(
        st.cur_reg,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        st.span,
    );
    schedule_next_while_or_finish(ctx, st)
}

/// Computes the per-iteration value for a non-empty `Expr::For` body in ZIR
/// (Form 1/3 bare tail expression, Form 2 exposed-bindings record, or `Unit`).
#[must_use]
pub(crate) fn emit_zir_for_body_val(
    ctx: &mut ZirLowerer<'_>,
    st: &ForLowerState,
    vals: &mut Vec<ValueId>,
) -> ValueId {
    if let Some(saved) = st.saved_body_val {
        return saved;
    }
    if st.body_tail.is_some() {
        return pop_val(vals);
    }
    let body_fact = ctx.expr_fact(st.body_expr);
    if let Some(rec) = emit_zir_form2_record(ctx, st.cur_reg, st.body_expr, body_fact, st.span) {
        return rec;
    }
    ctx.emit_const(
        st.cur_reg,
        ConstVal::Unit,
        EdgeFact::typed(ZirType::Unit),
        st.span,
    )
}

/// Splits an `Expr::For` body identically for ZIR and `zed-kernel`, promoting
/// Form 1/3 and collapsed Form 2 bare expressions (even when followed by
/// trailing statement-only effects or `local`s) and routing Form 0 trailing
/// expressions into `post_effect`.
#[must_use]
pub(crate) fn split_for_body_uniform(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    body: ExprId,
) -> UniformForBodySplit {
    let mut out = UniformForBodySplit {
        while_conds: Vec::new(),
        body_items: Vec::new(),
        post_items: Vec::new(),
        until_conds: Vec::new(),
        body_tail: None,
        post_effect: None,
    };
    let Some(Expr::Block { stmts, tail }) = ast.expr(body) else {
        out.body_tail = Some(body);
        return out;
    };
    out.body_tail = *tail;
    if let Some(t) = out.body_tail
        && typed.block_form(body).is_some()
        && is_stmt_only_expr(ast, resolved, typed, interner, t)
    {
        out.post_effect = Some(t);
        out.body_tail = None;
    }
    for &sid in stmts {
        match ast.stmt(sid) {
            Some(Stmt::While(c)) => out.while_conds.push(*c),
            Some(Stmt::Until(c)) => out.until_conds.push(*c),
            Some(Stmt::Break) => out.body_items.push(ForBodyItem::BareBreak),
            Some(Stmt::Expr(e)) if subtree_has_break(ast, *e) => {
                out.body_items.push(ForBodyItem::BreakExpr(*e));
            }
            _ => out.body_items.push(ForBodyItem::Stmt(sid)),
        }
    }
    if out.body_tail.is_none()
        && matches!(
            typed.block_form(body),
            Some(BlockForm::BareExpr | BlockForm::MaskedBareExpr | BlockForm::ExposedRecord(_))
        )
        && let Some((bare_idx, bare_e)) = out.body_items.iter().enumerate().find_map(|(i, item)| {
            let ForBodyItem::Stmt(sid) = *item else {
                return None;
            };
            match ast.stmt(sid) {
                Some(Stmt::Expr(e)) if !is_stmt_only_expr(ast, resolved, typed, interner, *e) => {
                    Some((i, *e))
                }
                _ => None,
            }
        })
    {
        out.post_items = out.body_items.split_off(bare_idx + 1);
        let _ = out.body_items.pop();
        out.body_tail = Some(bare_e);
    }
    out
}

/// Classifies a `ForBodyItem::Stmt` that needs loose-atom discard guarding.
#[must_use]
pub(crate) fn classify_for_stmt_discard(
    ast: &AstArena,
    typed: &TypedUnit,
    sid: StmtId,
) -> Option<ForDiscardPlan> {
    let stmt = ast.stmt(sid)?;
    let span = ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
    match stmt {
        Stmt::Expr(e) if expr_has_loose_atoms(typed, *e) => {
            Some(ForDiscardPlan::Single { expr: *e, span })
        }
        Stmt::Bind { targets, value, .. } => {
            classify_for_bind_discard(typed, targets, *value, span)
        }
        Stmt::Decl(raw_did) => {
            let did = unwrap_annotated(ast, *raw_did);
            let dspan = ast.decl_span(did).unwrap_or(span);
            match ast.decl(did) {
                Some(Decl::Bind { targets, value, .. }) => {
                    classify_for_bind_discard(typed, targets, *value, dspan)
                }
                Some(Decl::Expr(e)) if expr_has_loose_atoms(typed, *e) => {
                    Some(ForDiscardPlan::Single {
                        expr: *e,
                        span: dspan,
                    })
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn classify_for_bind_discard(
    typed: &TypedUnit,
    targets: &[BindTarget],
    value: ExprId,
    span: Span,
) -> Option<ForDiscardPlan> {
    if targets.len() == 1 {
        if matches!(targets[0], BindTarget::Wild) && expr_has_loose_atoms(typed, value) {
            return Some(ForDiscardPlan::Single { expr: value, span });
        }
        return None;
    }
    let wild_slots = wild_tuple_atom_slots(typed, targets, value);
    if wild_slots.is_empty() {
        return None;
    }
    Some(ForDiscardPlan::TupleBind {
        targets: targets.to_vec(),
        value,
        wild_slots,
        span,
    })
}

/// Returns `true` when any discarded statement or `post_effect` inside a `for`
/// body can produce an explicit loose failure atom.
#[must_use]
pub(crate) fn for_body_has_fallible_discard(
    ast: &AstArena,
    typed: &TypedUnit,
    body_items: &[ForBodyItem],
    post_items: &[ForBodyItem],
    post_effect: Option<ExprId>,
) -> bool {
    if post_effect.is_some_and(|e| expr_has_loose_atoms(typed, e)) {
        return true;
    }
    body_items
        .iter()
        .chain(post_items.iter())
        .any(|item| matches!(*item, ForBodyItem::Stmt(sid) if classify_for_stmt_discard(ast, typed, sid).is_some()))
}

/// Applies `IsAnyAtom` short-circuiting `open_for_gamma` guard(s) for a
/// fallible discarded statement or `post_effect` in ZIR `for` lowering.
pub(crate) fn apply_zir_for_discard_guard(
    ctx: &mut ZirLowerer<'_>,
    st: &mut ForLowerState,
    plan: ForDiscardPlan,
    val: ValueId,
) {
    let bool_f = EdgeFact::typed(ZirType::Bool);
    match plan {
        ForDiscardPlan::Single { span, .. } => {
            let is_atom = ctx.emit_prim(st.cur_reg, PrimOp::IsAnyAtom, &[val], bool_f, span);
            open_for_gamma(ctx, st, is_atom, false, true, Some(val));
        }
        ForDiscardPlan::TupleBind {
            targets,
            wild_slots,
            span,
            ..
        } => {
            for slot in wild_slots {
                let elem = ctx.emit_prim(
                    st.cur_reg,
                    PrimOp::TupleGet(slot as u32),
                    &[val],
                    EdgeFact::unknown(),
                    span,
                );
                let is_atom =
                    ctx.emit_prim(st.cur_reg, PrimOp::IsAnyAtom, &[elem], bool_f.clone(), span);
                open_for_gamma(ctx, st, is_atom, false, true, Some(elem));
            }
            bind_targets(ctx, &targets, val, span);
        }
    }
}
