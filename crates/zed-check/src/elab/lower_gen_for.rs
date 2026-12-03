//! Strictly iterative, by-value RVSDG `NodeKind::Theta` lowering for checked
//! `Expr::For` loops (supporting multi-generator comprehensions with inner
//! `while`/`break`/`until` stop propagation, key-value `i -> v` binders,
//! `where` guards, `while` pre-stops, source-ordered statements around
//! bare/conditional/nested/match `break;` stops with branch-local bindings,
//! and `until` post-stops).

use zed_hash::FastHashMap;
use zed_span::Span;
use zed_syntax::ast::{ExprId, ForGen, StmtId};
use zed_zir::{ConstVal, EdgeFact, PrimOp, RegionId, ValueId, ZirType};

use crate::elab::lower_expr_step::{LowerStep, ScopeMark, ZirLowerer, drain_vals, pop_val};
use crate::elab::lower_gen::{GenFrameKind, GenLowerFrame};
use crate::elab::lower_gen_branch::{
    GenTreeState, TreeStep, resume_gen_tree_stmt, resume_gen_tree_val, start_gen_tree,
};
use crate::elab::lower_gen_break::{conjoin_bools, disjoin_bools};
use crate::elab::lower_gen_for_ops::{
    ForBodyItem, emit_for_step_lt, finish_for_theta, handle_after_nested_gen, open_for_gamma,
    setup_for_theta_entry, split_for_body,
};

pub(crate) struct ForGuardGamma {
    pub(crate) parent: RegionId,
    pub(crate) pred: ValueId,
    pub(crate) fwd: [ValueId; 5],
    pub(crate) false_br: RegionId,
    pub(crate) true_br: RegionId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ForStage {
    Iter,
    AfterNestedGen,
    Where,
    While,
    BodyItems,
    EvalBreakVal,
    EvalBreakStmt,
    Body,
    Until,
}

pub(crate) struct ForLowerState {
    pub(crate) parent: RegionId,
    pub(crate) gen_clause: ForGen,
    pub(crate) remaining_gens: Vec<ForGen>,
    pub(crate) guard: Option<ExprId>,
    pub(crate) body_expr: ExprId,
    pub(crate) inherited_acc: Option<ValueId>,
    pub(crate) while_conds: Vec<ExprId>,
    pub(crate) body_items: Vec<ForBodyItem>,
    pub(crate) item_idx: usize,
    pub(crate) until_conds: Vec<ExprId>,
    pub(crate) body_tail: Option<ExprId>,
    pub(crate) is_range: bool,
    pub(crate) elem_fact: EdgeFact,
    pub(crate) iter_fact: EdgeFact,
    pub(crate) out_fact: EdgeFact,
    pub(crate) span: Span,
    pub(crate) br_zero: RegionId,
    pub(crate) br_run: RegionId,
    pub(crate) enter_pred: ValueId,
    pub(crate) theta_body: RegionId,
    pub(crate) cur_reg: RegionId,
    pub(crate) cur_params: [ValueId; 5],
    pub(crate) outer_fwd: [ValueId; 5],
    pub(crate) next_acc: ValueId,
    pub(crate) next_stopped: ValueId,
    pub(crate) scope_mark: ScopeMark,
    pub(crate) active_tree: Option<GenTreeState>,
    pub(crate) gammas: Vec<ForGuardGamma>,
    pub(crate) stage: ForStage,
}

#[expect(
    clippy::too_many_arguments,
    reason = "for-loop lowering entry takes generators, optional where guard, body, inherited accumulator, fact, span, and worklists"
)]
pub(crate) fn enter_for_zir(
    ctx: &mut ZirLowerer<'_>,
    mut gens: Vec<ForGen>,
    guard: Option<ExprId>,
    body: ExprId,
    inherited_acc: Option<ValueId>,
    out_fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    gen_frames: &mut Vec<GenLowerFrame>,
) {
    let gen_clause = gens.remove(0);
    let iter_expr = gen_clause.iter;
    let iter_fact = ctx.expr_fact(iter_expr);
    let is_range = matches!(iter_fact.ty, ZirType::Range(_));
    let elem_ty = match &iter_fact.ty {
        ZirType::Range(inner) | ZirType::Array(inner) => inner.as_ref().clone(),
        _ => ZirType::Int,
    };
    let (while_conds, body_items, until_conds, body_tail) = if gens.is_empty() {
        let parts = split_for_body(ctx, body);
        (
            parts.while_conds,
            parts.body_items,
            parts.until_conds,
            parts.body_tail,
        )
    } else {
        (Vec::new(), Vec::new(), Vec::new(), None)
    };
    let st = ForLowerState {
        parent: ctx.cur_region,
        gen_clause,
        remaining_gens: gens,
        guard,
        body_expr: body,
        inherited_acc,
        while_conds,
        body_items,
        item_idx: 0,
        until_conds,
        body_tail,
        is_range,
        elem_fact: EdgeFact::typed(elem_ty),
        iter_fact,
        out_fact,
        span,
        br_zero: RegionId(0),
        br_run: RegionId(0),
        enter_pred: ValueId(0),
        theta_body: RegionId(0),
        cur_reg: RegionId(0),
        cur_params: [ValueId(0); 5],
        outer_fwd: [ValueId(0); 5],
        next_acc: ValueId(0),
        next_stopped: ValueId(0),
        scope_mark: ctx.mark_scope(),
        active_tree: None,
        gammas: Vec::new(),
        stage: ForStage::Iter,
    };
    let resume_at = work.len();
    gen_frames.push(GenLowerFrame {
        resume_at,
        kind: GenFrameKind::AdvanceFor(Box::new(st)),
    });
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    work.push(LowerStep::EnterExpr(iter_expr));
}

enum ForAdvance {
    Continue,
    PushExprs(Vec<ExprId>),
    ExecStmt(StmtId),
    EnterNested {
        rem: Vec<ForGen>,
        guard: Option<ExprId>,
        body: ExprId,
        acc: ValueId,
        out_fact: Box<EdgeFact>,
        span: Span,
    },
    Return,
}

pub(crate) fn advance_for_theta(
    ctx: &mut ZirLowerer<'_>,
    mut st: ForLowerState,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
    gen_frames: &mut Vec<GenLowerFrame>,
) {
    loop {
        match st.stage {
            ForStage::Body => {
                handle_after_for_body(ctx, st, work, vals, gen_frames);
                return;
            }
            ForStage::Until => {
                handle_after_for_until(ctx, st, vals);
                return;
            }
            ForStage::AfterNestedGen => {
                handle_after_nested_gen(ctx, st, vals);
                return;
            }
            _ => match step_for_stage(ctx, &mut st, vals) {
                ForAdvance::Continue => {}
                ForAdvance::PushExprs(exprs) => {
                    schedule_for_exprs(ctx, st, &exprs, work, gen_frames);
                    return;
                }
                ForAdvance::ExecStmt(sid) => {
                    let resume_at = work.len();
                    gen_frames.push(GenLowerFrame {
                        resume_at,
                        kind: GenFrameKind::AdvanceFor(Box::new(st)),
                    });
                    work.push(LowerStep::ExecStmt(sid));
                    return;
                }
                ForAdvance::EnterNested {
                    rem,
                    guard,
                    body,
                    acc,
                    out_fact,
                    span,
                } => {
                    let resume_at = work.len();
                    gen_frames.push(GenLowerFrame {
                        resume_at,
                        kind: GenFrameKind::AdvanceFor(Box::new(st)),
                    });
                    enter_for_zir(
                        ctx,
                        rem,
                        guard,
                        body,
                        Some(acc),
                        *out_fact,
                        span,
                        work,
                        gen_frames,
                    );
                    return;
                }
                ForAdvance::Return => return,
            },
        }
    }
}

fn step_for_stage(
    ctx: &mut ZirLowerer<'_>,
    st: &mut ForLowerState,
    vals: &mut Vec<ValueId>,
) -> ForAdvance {
    match st.stage {
        ForStage::Iter => step_for_iter(ctx, st, vals),
        ForStage::Where => {
            if st.guard.is_some() {
                let pred = pop_val(vals);
                open_for_gamma(ctx, st, pred, true, false);
            }
            schedule_for_while_or_items(st)
        }
        ForStage::While => {
            let ws = drain_vals(vals, st.while_conds.len());
            let w_ok = conjoin_bools(ctx, st.cur_reg, &ws, st.span);
            open_for_gamma(ctx, st, w_ok, false, false);
            st.stage = ForStage::BodyItems;
            ForAdvance::Continue
        }
        ForStage::BodyItems => step_for_body_items(ctx, st),
        ForStage::EvalBreakVal => {
            let v = pop_val(vals);
            step_for_break_tree(ctx, st, Some(v))
        }
        ForStage::EvalBreakStmt => step_for_break_tree(ctx, st, None),
        ForStage::AfterNestedGen | ForStage::Body | ForStage::Until => ForAdvance::Return,
    }
}

fn step_for_iter(
    ctx: &mut ZirLowerer<'_>,
    st: &mut ForLowerState,
    vals: &mut Vec<ValueId>,
) -> ForAdvance {
    setup_for_theta_entry(ctx, st, pop_val(vals));
    if !st.remaining_gens.is_empty() {
        let rem = std::mem::take(&mut st.remaining_gens);
        let guard = st.guard;
        let body = st.body_expr;
        let acc = st.cur_params[3];
        let out_fact = st.out_fact.clone();
        let span = st.span;
        st.stage = ForStage::AfterNestedGen;
        return ForAdvance::EnterNested {
            rem,
            guard,
            body,
            acc,
            out_fact: Box::new(out_fact),
            span,
        };
    }
    if let Some(g_expr) = st.guard {
        st.stage = ForStage::Where;
        return ForAdvance::PushExprs(vec![g_expr]);
    }
    schedule_for_while_or_items(st)
}

fn schedule_for_while_or_items(st: &mut ForLowerState) -> ForAdvance {
    if !st.while_conds.is_empty() {
        let conds = st.while_conds.clone();
        st.stage = ForStage::While;
        return ForAdvance::PushExprs(conds);
    }
    st.stage = ForStage::BodyItems;
    ForAdvance::Continue
}

fn step_for_body_items(ctx: &mut ZirLowerer<'_>, st: &mut ForLowerState) -> ForAdvance {
    if let Some(&item) = st.body_items.get(st.item_idx) {
        st.item_idx += 1;
        match item {
            ForBodyItem::Stmt(sid) => ForAdvance::ExecStmt(sid),
            ForBodyItem::BareBreak => {
                let tv = ctx.emit_const(
                    st.cur_reg,
                    ConstVal::Bool(true),
                    EdgeFact::typed(ZirType::Bool),
                    st.span,
                );
                open_for_gamma(ctx, st, tv, false, true);
                ForAdvance::Continue
            }
            ForBodyItem::BreakExpr(root) => {
                let mut tree = GenTreeState::new_break(None, FastHashMap::default(), st.span);
                let step = start_gen_tree(ctx, &mut tree, root);
                dispatch_for_break_step(ctx, st, tree, step)
            }
        }
    } else {
        let tail = st.body_tail;
        st.stage = ForStage::Body;
        tail.map_or(ForAdvance::Continue, |t| ForAdvance::PushExprs(vec![t]))
    }
}

fn step_for_break_tree(
    ctx: &mut ZirLowerer<'_>,
    st: &mut ForLowerState,
    val: Option<ValueId>,
) -> ForAdvance {
    if let Some(mut tree) = st.active_tree.take() {
        let step = match val {
            Some(v) => resume_gen_tree_val(ctx, &mut tree, v),
            None => resume_gen_tree_stmt(ctx, &mut tree),
        };
        return dispatch_for_break_step(ctx, st, tree, step);
    }
    st.stage = ForStage::BodyItems;
    ForAdvance::Continue
}

fn dispatch_for_break_step(
    ctx: &mut ZirLowerer<'_>,
    st: &mut ForLowerState,
    tree: GenTreeState,
    step: TreeStep,
) -> ForAdvance {
    match step {
        TreeStep::EvalExpr(e) => {
            st.active_tree = Some(tree);
            st.stage = ForStage::EvalBreakVal;
            ForAdvance::PushExprs(vec![e])
        }
        TreeStep::ExecStmt(sid) => {
            st.active_tree = Some(tree);
            st.stage = ForStage::EvalBreakStmt;
            ForAdvance::ExecStmt(sid)
        }
        TreeStep::Done(brk_hit) => {
            open_for_gamma(ctx, st, brk_hit, false, true);
            st.stage = ForStage::BodyItems;
            ForAdvance::Continue
        }
    }
}

fn handle_after_for_body(
    ctx: &mut ZirLowerer<'_>,
    mut st: ForLowerState,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
    gen_frames: &mut Vec<GenLowerFrame>,
) {
    let body_val = if st.body_tail.is_some() {
        pop_val(vals)
    } else {
        ctx.emit_const(
            st.cur_reg,
            ConstVal::Unit,
            EdgeFact::typed(ZirType::Unit),
            st.span,
        )
    };
    st.next_acc = ctx.emit_prim(
        st.cur_reg,
        PrimOp::ArrayPush,
        &[st.cur_params[3], body_val],
        st.out_fact.clone(),
        st.span,
    );
    if !st.until_conds.is_empty() {
        let conds = st.until_conds.clone();
        st.stage = ForStage::Until;
        schedule_for_exprs(ctx, st, &conds, work, gen_frames);
        return;
    }
    st.next_stopped = ctx.emit_const(
        st.cur_reg,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        st.span,
    );
    let cont = emit_for_step_lt(ctx, st.cur_reg, st.cur_params[0], st.cur_params[1], st.span);
    finish_for_theta(ctx, st, cont, vals);
}

fn handle_after_for_until(
    ctx: &mut ZirLowerer<'_>,
    mut st: ForLowerState,
    vals: &mut Vec<ValueId>,
) {
    let us = drain_vals(vals, st.until_conds.len());
    let any_u = disjoin_bools(ctx, st.cur_reg, &us, st.span);
    st.next_stopped = any_u;
    let not_u = ctx.emit_prim(
        st.cur_reg,
        PrimOp::Not,
        &[any_u],
        EdgeFact::typed(ZirType::Bool),
        st.span,
    );
    let in_len = emit_for_step_lt(ctx, st.cur_reg, st.cur_params[0], st.cur_params[1], st.span);
    let cont = ctx.emit_prim(
        st.cur_reg,
        PrimOp::And,
        &[not_u, in_len],
        EdgeFact::typed(ZirType::Bool),
        st.span,
    );
    finish_for_theta(ctx, st, cont, vals);
}

fn schedule_for_exprs(
    ctx: &mut ZirLowerer<'_>,
    st: ForLowerState,
    exprs: &[ExprId],
    work: &mut Vec<LowerStep>,
    gen_frames: &mut Vec<GenLowerFrame>,
) {
    let resume_at = work.len();
    gen_frames.push(GenLowerFrame {
        resume_at,
        kind: GenFrameKind::AdvanceFor(Box::new(st)),
    });
    for &e in exprs.iter().rev() {
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        work.push(LowerStep::EnterExpr(e));
    }
}
