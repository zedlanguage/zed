//! Strictly iterative, by-value RVSDG `NodeKind::Theta` lowering for checked
//! `Expr::For` loops across `Range`, `Array`, `Set`, and `Map` generators,
//! supporting multi-generator comprehensions with inner `while`/`break`/`until`
//! stop propagation, key-value `k -> v` binders, `where` guards, lazy
//! `while`/`until` stops with failure-atom bubbling, and source-ordered
//! statements around conditional/match `break;` checkpoints.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{ExprId, ForGen, StmtId};
use zed_zir::{ConstVal, EdgeFact, RegionId, ValueId, ZirType};

use crate::elab::block_elab::{
    ForDiscardPlan, apply_zir_for_discard_guard, classify_for_stmt_discard,
};
use crate::elab::block_plan::expr_has_loose_atoms;
use crate::elab::lower_expr_step::{LowerStep, ScopeMark, ZirLowerer, pop_val};
use crate::elab::lower_gen::{GenFrameKind, GenLowerFrame};
use crate::elab::lower_gen_branch::{
    GenTreeState, resume_gen_tree_stmt, resume_gen_tree_val, start_gen_tree,
};
use crate::elab::lower_gen_for_ops::{
    ForBodyItem, ForIterKind, close_for_iter_atom_guard, emit_for_step_lt, finish_for_theta,
    handle_after_nested_gen, open_for_gamma, open_for_guard_step, setup_for_theta_entry,
};
use crate::elab::lower_mut_method::gen_wire::{enter_for_zir_with_wave, schedule_zir_for_exprs};

pub(crate) struct ForGuardGamma {
    pub(crate) parent: RegionId,
    pub(crate) pred: ValueId,
    pub(crate) fwd: Vec<ValueId>,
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
    AfterDiscardStmt,
    SaveBareBody,
    SaveMutWaveVal,
    EvalBreakVal,
    EvalBreakStmt,
    PostEffect,
    Body,
    Until,
}

pub(crate) struct ForLowerState {
    pub(crate) parent: RegionId,
    pub(crate) iter_guard: Option<(RegionId, ValueId, RegionId, RegionId)>,
    pub(crate) gen_clause: ForGen,
    pub(crate) remaining_gens: Vec<ForGen>,
    pub(crate) guard: Option<ExprId>,
    pub(crate) body_expr: ExprId,
    pub(crate) inherited_acc: Option<ValueId>,
    pub(crate) while_conds: Vec<ExprId>,
    pub(crate) guard_idx: usize,
    pub(crate) body_items: Vec<ForBodyItem>,
    pub(crate) post_items: Vec<ForBodyItem>,
    pub(crate) item_idx: usize,
    pub(crate) in_post_items: bool,
    pub(crate) until_conds: Vec<ExprId>,
    pub(crate) body_tail: Option<ExprId>,
    pub(crate) post_effect: Option<ExprId>,
    pub(crate) active_post_eff: Option<ExprId>,
    pub(crate) saved_body_val: Option<ValueId>,
    pub(crate) pending_discard: Option<ForDiscardPlan>,
    pub(crate) mut_wave: Option<(SymId, Option<zed_resolve::DefId>, ExprId)>,
    pub(crate) is_empty_body: bool,
    pub(crate) iter_kind: ForIterKind,
    pub(crate) iter_can_atom: bool,
    pub(crate) any_guard_fallible: bool,
    pub(crate) key_fact: EdgeFact,
    pub(crate) elem_fact: EdgeFact,
    pub(crate) iter_src_fact: EdgeFact,
    pub(crate) out_fact: EdgeFact,
    pub(crate) span: Span,
    pub(crate) br_zero: RegionId,
    pub(crate) br_run: RegionId,
    pub(crate) enter_pred: ValueId,
    pub(crate) theta_body: RegionId,
    pub(crate) cur_reg: RegionId,
    pub(crate) cur_params: [ValueId; 6],
    pub(crate) outer_fwd: Vec<ValueId>,
    pub(crate) port_syms: Vec<SymId>,
    pub(crate) next_acc: ValueId,
    pub(crate) next_stopped: ValueId,
    pub(crate) next_err: ValueId,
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
    gens: Vec<ForGen>,
    guard: Option<ExprId>,
    body: ExprId,
    inherited_acc: Option<ValueId>,
    out_fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    gen_frames: &mut Vec<GenLowerFrame>,
) {
    enter_for_zir_with_wave(
        ctx,
        gens,
        guard,
        body,
        inherited_acc,
        None,
        out_fact,
        span,
        work,
        gen_frames,
    );
}

pub(crate) enum ForAdvance {
    Continue,
    PushExprs(Vec<ExprId>),
    ExecStmt(StmtId),
    MutWaveUpdate(ExprId),
    EnterNested {
        rem: Vec<ForGen>,
        guard: Option<ExprId>,
        body: ExprId,
        acc: ValueId,
        mut_wave: Option<(SymId, Option<zed_resolve::DefId>, ExprId)>,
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
                handle_after_for_until(ctx, st, work, vals, gen_frames);
                return;
            }
            ForStage::AfterNestedGen => {
                handle_after_nested_gen(ctx, st, vals);
                return;
            }
            _ => match step_for_stage(ctx, &mut st, vals) {
                ForAdvance::Continue => {}
                ForAdvance::PushExprs(exprs) => {
                    schedule_zir_for_exprs(ctx, st, &exprs, work, gen_frames);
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
                ForAdvance::MutWaveUpdate(call_eid) => {
                    crate::elab::lower_mut_method::gen_wire::launch_zir_for_mut_update(
                        ctx, st, call_eid, work, gen_frames,
                    );
                    return;
                }
                ForAdvance::EnterNested {
                    rem,
                    guard,
                    body,
                    acc,
                    mut_wave,
                    out_fact,
                    span,
                } => {
                    let resume_at = work.len();
                    gen_frames.push(GenLowerFrame {
                        resume_at,
                        kind: GenFrameKind::AdvanceFor(Box::new(st)),
                    });
                    enter_for_zir_with_wave(
                        ctx,
                        rem,
                        guard,
                        body,
                        Some(acc),
                        mut_wave,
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
            if let Some(g_expr) = st.guard {
                let pred = pop_val(vals);
                open_for_guard_step(ctx, st, g_expr, pred, true, false);
            }
            schedule_for_while_or_items(st)
        }
        ForStage::While => {
            let cond_expr = st.while_conds[st.guard_idx];
            let w_val = pop_val(vals);
            open_for_guard_step(ctx, st, cond_expr, w_val, false, false);
            st.guard_idx += 1;
            if let Some(&next_w) = st.while_conds.get(st.guard_idx) {
                return ForAdvance::PushExprs(vec![next_w]);
            }
            st.stage = ForStage::BodyItems;
            ForAdvance::Continue
        }
        ForStage::BodyItems => step_for_body_items(ctx, st),
        ForStage::AfterDiscardStmt => {
            let v = pop_val(vals);
            if let Some(plan) = st.pending_discard.take() {
                apply_zir_for_discard_guard(ctx, st, plan, v);
            }
            st.stage = ForStage::BodyItems;
            ForAdvance::Continue
        }
        ForStage::SaveBareBody => {
            st.saved_body_val = Some(pop_val(vals));
            st.in_post_items = true;
            st.item_idx = 0;
            st.stage = ForStage::BodyItems;
            ForAdvance::Continue
        }
        ForStage::SaveMutWaveVal => {
            st.saved_body_val = Some(pop_val(vals));
            st.stage = ForStage::BodyItems;
            ForAdvance::Continue
        }
        ForStage::EvalBreakVal => {
            let v = pop_val(vals);
            step_for_break_tree(ctx, st, Some(v))
        }
        ForStage::EvalBreakStmt => step_for_break_tree(ctx, st, None),
        ForStage::PostEffect => {
            let v = pop_val(vals);
            if let Some(eff) = st.active_post_eff.take()
                && expr_has_loose_atoms(ctx.typed, eff)
            {
                let span = ctx.ast.expr_span(eff).unwrap_or(st.span);
                apply_zir_for_discard_guard(ctx, st, ForDiscardPlan::Single { expr: eff, span }, v);
            }
            st.stage = ForStage::Body;
            ForAdvance::Continue
        }
        ForStage::AfterNestedGen | ForStage::Body | ForStage::Until => ForAdvance::Return,
    }
}

fn step_for_iter(
    ctx: &mut ZirLowerer<'_>,
    st: &mut ForLowerState,
    vals: &mut Vec<ValueId>,
) -> ForAdvance {
    let raw_iter = pop_val(vals);
    if !setup_for_theta_entry(ctx, st, raw_iter) {
        close_for_iter_atom_guard(ctx, st, vals);
        return ForAdvance::Return;
    }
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
            mut_wave: st.mut_wave,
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
    if let Some(&first_w) = st.while_conds.first() {
        st.guard_idx = 0;
        st.stage = ForStage::While;
        return ForAdvance::PushExprs(vec![first_w]);
    }
    st.stage = ForStage::BodyItems;
    ForAdvance::Continue
}

fn step_for_body_items(ctx: &mut ZirLowerer<'_>, st: &mut ForLowerState) -> ForAdvance {
    let items = if st.in_post_items {
        &st.post_items
    } else {
        &st.body_items
    };
    if let Some(&item) = items.get(st.item_idx) {
        st.item_idx += 1;
        match item {
            ForBodyItem::Stmt(sid) => {
                if let Some(call_eid) =
                    crate::elab::lower_mut_method::gen_wire::match_zir_for_mut_wave_stmt(
                        ctx, st, sid,
                    )
                {
                    return ForAdvance::MutWaveUpdate(call_eid);
                }
                if let Some(plan) = classify_for_stmt_discard(ctx.ast, ctx.typed, sid) {
                    let expr = match &plan {
                        ForDiscardPlan::Single { expr, .. } => *expr,
                        ForDiscardPlan::TupleBind { value, .. } => *value,
                    };
                    st.pending_discard = Some(plan);
                    st.stage = ForStage::AfterDiscardStmt;
                    return ForAdvance::PushExprs(vec![expr]);
                }
                ForAdvance::ExecStmt(sid)
            }
            ForBodyItem::BareBreak => {
                let tv = ctx.emit_const(
                    st.cur_reg,
                    ConstVal::Bool(true),
                    EdgeFact::typed(ZirType::Bool),
                    st.span,
                );
                open_for_gamma(ctx, st, tv, false, true, None);
                ForAdvance::Continue
            }
            ForBodyItem::BreakExpr(root) => {
                let empty_levels: FastHashMap<StmtId, u32> = FastHashMap::default();
                let mut tree = GenTreeState::new_break(None, st.span);
                let step = start_gen_tree(ctx, &mut tree, root, &empty_levels);
                crate::elab::lower_gen_break::dispatch_for_break_tree(ctx, st, tree, step)
            }
        }
    } else if !st.in_post_items
        && let Some(tail) = st.body_tail
        && (!st.post_items.is_empty() || st.post_effect.is_some())
    {
        st.stage = ForStage::SaveBareBody;
        ForAdvance::PushExprs(vec![tail])
    } else if let Some(eff) = st.post_effect.take() {
        st.active_post_eff = Some(eff);
        st.stage = ForStage::PostEffect;
        ForAdvance::PushExprs(vec![eff])
    } else {
        let tail = if st.saved_body_val.is_some() {
            None
        } else {
            st.body_tail
        };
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
        let empty_levels: FastHashMap<StmtId, u32> = FastHashMap::default();
        let step = match val {
            Some(v) => resume_gen_tree_val(ctx, &mut tree, v, &empty_levels),
            None => resume_gen_tree_stmt(ctx, &mut tree, &empty_levels),
        };
        return crate::elab::lower_gen_break::dispatch_for_break_tree(ctx, st, tree, step);
    }
    st.stage = ForStage::BodyItems;
    ForAdvance::Continue
}

fn handle_after_for_body(
    ctx: &mut ZirLowerer<'_>,
    mut st: ForLowerState,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
    gen_frames: &mut Vec<GenLowerFrame>,
) {
    st.next_acc = if st.mut_wave.is_some() {
        st.saved_body_val.unwrap_or(st.cur_params[3])
    } else if st.is_empty_body {
        st.cur_params[3]
    } else {
        let body_val = crate::elab::block_elab::emit_zir_for_body_val(ctx, &st, vals);
        let acc_arr_f = EdgeFact::typed(ZirType::Array(Box::new(ctx.expr_fact(st.body_expr).ty)));
        crate::elab::lower_coll_part_win::emit_zir_for_push_or_skip(
            ctx,
            st.cur_reg,
            st.body_expr,
            st.cur_params[3],
            body_val,
            acc_arr_f,
            st.span,
        )
    };
    st.next_err = ctx.emit_const(st.cur_reg, ConstVal::Unit, EdgeFact::unknown(), st.span);
    if let Some(&first_u) = st.until_conds.first() {
        st.guard_idx = 0;
        st.stage = ForStage::Until;
        schedule_zir_for_exprs(ctx, st, &[first_u], work, gen_frames);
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
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
    gen_frames: &mut Vec<GenLowerFrame>,
) {
    let cond_expr = st.until_conds[st.guard_idx];
    let u_val = pop_val(vals);
    st.cur_params[3] = st.next_acc;
    open_for_guard_step(ctx, &mut st, cond_expr, u_val, false, true);
    st.guard_idx += 1;
    if let Some(&next_u) = st.until_conds.get(st.guard_idx) {
        schedule_zir_for_exprs(ctx, st, &[next_u], work, gen_frames);
        return;
    }
    st.next_acc = st.cur_params[3];
    st.next_stopped = ctx.emit_const(
        st.cur_reg,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        st.span,
    );
    st.next_err = ctx.emit_const(st.cur_reg, ConstVal::Unit, EdgeFact::unknown(), st.span);
    let cont = emit_for_step_lt(ctx, st.cur_reg, st.cur_params[0], st.cur_params[1], st.span);
    finish_for_theta(ctx, st, cont, vals);
}
