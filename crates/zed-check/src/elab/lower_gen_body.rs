//! Iterative checkpoint-phase, conditional/match break tree, lazy conditional
//! primed-update, and lazy `until`/`while` continuation state machine backing
//! [`crate::elab::lower_gen`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{ExprId, StmtId};
use zed_zir::{ConstVal, EdgeFact, RegionId, ValueId, ZirType};

use crate::elab::block_elab::LoopBodyMode;
use crate::elab::block_elab::zloop::{finish_zir_loop_bare_expr, step_zir_loop_post_primed};
use crate::elab::lower_expr_step::{LowerStep, ScopeMark, ZirLowerer, pop_val};
pub(crate) use crate::elab::lower_gen::loop_guards::{
    BarrierGammaFrame, CheckpointGammaOpen, GuardChainState,
};
use crate::elab::lower_gen::{GenFrameKind, GenLowerFrame, GenLowerState};
use crate::elab::lower_gen_branch::{
    GenTreeState, TreeStep, resume_gen_tree_stmt, resume_gen_tree_val, start_gen_tree,
};
use crate::elab::lower_gen_break::disjoin_bools;
use crate::elab::lower_gen_finish::{
    finish_loop_theta, materialize_level_refs, materialize_post_checkpoint, open_checkpoint_barrier,
};
use crate::elab::lower_gen_loop_ops::{
    push_loop_exprs, schedule_next_while_or_finish, step_after_next_while, step_guard_chain,
};
use crate::elab::lower_gen_parse::{BreakEntry, ParsedLoopBody, PrimedUpdateKind};
use crate::elab::lower_gen_plan::topo_sort_step_local_slots;
use crate::elab::lower_gen_tree::{bind_completed_local, commit_primed_val, peek_next_local_expr};
use crate::gen_check::GenLoopPlan;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LoopStage {
    StartLevel(u32),
    AfterLevelLocals(u32),
    EvalBreakVal(u32),
    EvalBreakStmt(u32),
    StartPostCheckpoint,
    AfterPostLocals,
    StartPrimedUpd,
    AfterPrimedDirect,
    EvalPrimedVal,
    EvalPrimedStmt,
    AfterEffectStmt,
    AfterBareExpr,
    AfterUntilGuards,
    AfterNextWhileGuards,
}

pub(crate) struct LoopLowerState {
    pub(crate) parent: RegionId,
    pub(crate) plan: GenLoopPlan,
    pub(crate) parsed: ParsedLoopBody,
    pub(crate) body_mode: LoopBodyMode,
    pub(crate) bare_fact: EdgeFact,
    pub(crate) bare_slot: Option<usize>,
    pub(crate) bare_scope_mark: Option<ScopeMark>,
    pub(crate) step_bare_val: Option<ValueId>,
    pub(crate) effect_idx: usize,
    pub(crate) gen_var_idx: FastHashMap<SymId, usize>,
    pub(crate) step_local_idx: FastHashMap<SymId, usize>,
    pub(crate) out_fact: EdgeFact,
    pub(crate) span: Span,
    pub(crate) skipped_atom: SymId,
    pub(crate) oob_atom: SymId,
    pub(crate) gen_facts: Vec<EdgeFact>,
    pub(crate) local_facts: Vec<EdgeFact>,
    pub(crate) gen_state_fact: EdgeFact,
    pub(crate) locals_state_fact: EdgeFact,
    pub(crate) frames_state_fact: EdgeFact,
    pub(crate) ring_offset_by_gv: Vec<Option<u32>>,
    pub(crate) hist_state_fact: EdgeFact,
    pub(crate) carried_facts: Vec<EdgeFact>,
    pub(crate) theta_res_facts: Vec<EdgeFact>,
    pub(crate) track_frames: bool,
    pub(crate) frame_bound: Option<u64>,
    pub(crate) has_barriers: bool,
    pub(crate) any_guard_fallible: bool,
    pub(crate) init_idx: usize,
    pub(crate) init_bound_mark: Option<ScopeMark>,
    pub(crate) unkeyed_inits: FastHashMap<SymId, ValueId>,
    pub(crate) neg_inits: FastHashMap<(usize, i64), ValueId>,
    pub(crate) neg_bounds_bufs: Vec<Option<ValueId>>,
    pub(crate) init_gen_vals: Vec<ValueId>,
    pub(crate) init_gen_state: ValueId,
    pub(crate) oob_locals_state: ValueId,
    pub(crate) init_frames_map: ValueId,
    pub(crate) init_hist_state: ValueId,
    pub(crate) pre_while_mark: Option<ScopeMark>,
    pub(crate) guard_chain: Option<GuardChainState>,
    pub(crate) outer_gamma: Option<CheckpointGammaOpen>,
    pub(crate) theta_body: RegionId,
    pub(crate) theta_scope_mark: Option<ScopeMark>,
    pub(crate) cur_reg: RegionId,
    pub(crate) cur_t: ValueId,
    pub(crate) cur_gen_state: ValueId,
    pub(crate) cur_locals_buf: ValueId,
    pub(crate) cur_frames_map: ValueId,
    pub(crate) cur_hist_state: ValueId,
    pub(crate) computed_locals: Vec<bool>,
    pub(crate) old_gen_vals: Vec<ValueId>,
    pub(crate) next_gen_vals: Vec<ValueId>,
    pub(crate) next_gen_state: ValueId,
    pub(crate) next_frames_map: ValueId,
    pub(crate) next_hist_state: ValueId,
    pub(crate) next_t: ValueId,
    pub(crate) after_until: ValueId,
    pub(crate) step_fail_atom: ValueId,
    pub(crate) next_while_gamma: Option<(RegionId, RegionId, RegionId, ScopeMark)>,
    pub(crate) pending_slots: Vec<usize>,
    pub(crate) pending_upd_idx: usize,
    pub(crate) level_breaks: Vec<BreakEntry>,
    pub(crate) level_break_idx: usize,
    pub(crate) level_break_vals: Vec<ValueId>,
    pub(crate) active_tree: Option<GenTreeState>,
    pub(crate) barriers: Vec<BarrierGammaFrame>,
    pub(crate) stage: LoopStage,
}

impl LoopLowerState {
    pub(crate) fn gen_var_fact_by_name(&self, sym: SymId) -> EdgeFact {
        self.gen_var_idx
            .get(&sym)
            .and_then(|&idx| self.gen_facts.get(idx).cloned())
            .unwrap_or_else(EdgeFact::unknown)
    }
}

pub(crate) enum LoopAdvance {
    Continue,
    PushExprs(Vec<ExprId>),
    ExecStmt(StmtId),
    Finished(ValueId),
}

/// Strictly iterative, by-value state machine advancing through checkpoint
/// levels `1..=K`, post-checkpoint locals, lazy primed updates, `until` guards,
/// and lazy next-step `while` guards with zero `LoopLowerState` cloning.
pub(crate) fn advance_loop_theta(
    ctx: &mut ZirLowerer<'_>,
    mut st: LoopLowerState,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
    gen_state: &mut GenLowerState,
) {
    loop {
        gen_state.sync_active_loop(&st);
        match step_loop_stage(ctx, &mut st, vals) {
            LoopAdvance::Continue => {}
            LoopAdvance::PushExprs(exprs) => {
                gen_state.sync_active_loop(&st);
                push_loop_exprs(ctx, st, &exprs, work, &mut gen_state.frames);
                return;
            }
            LoopAdvance::ExecStmt(sid) => {
                gen_state.sync_active_loop(&st);
                let resume_at = work.len();
                gen_state.frames.push(GenLowerFrame {
                    resume_at,
                    kind: GenFrameKind::AdvanceLoopTheta(Box::new(st)),
                });
                work.push(LowerStep::ExecStmt(sid));
                return;
            }
            LoopAdvance::Finished(cont) => {
                gen_state.pop_active_loop(&st);
                finish_loop_theta(ctx, st, cont, work, vals, gen_state);
                return;
            }
        }
    }
}

fn step_loop_stage(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    vals: &mut Vec<ValueId>,
) -> LoopAdvance {
    match st.stage {
        LoopStage::StartLevel(level) => step_start_level(ctx, st, level),
        LoopStage::AfterLevelLocals(level) => step_after_level_locals(ctx, st, level, vals),
        LoopStage::EvalBreakVal(level) => {
            let v = pop_val(vals);
            step_resume_break_tree(ctx, st, level, Some(v))
        }
        LoopStage::EvalBreakStmt(level) => step_resume_break_tree(ctx, st, level, None),
        LoopStage::StartPostCheckpoint => step_start_post_checkpoint(ctx, st),
        LoopStage::AfterPostLocals => step_after_post_locals(ctx, st, vals),
        LoopStage::StartPrimedUpd => step_start_primed_upd(ctx, st),
        LoopStage::AfterPrimedDirect => {
            let raw = pop_val(vals);
            if let Some(upd) = st.parsed.primed_updates.get(st.pending_upd_idx) {
                let proj = match upd.kind {
                    PrimedUpdateKind::Direct { proj, .. } => proj,
                    PrimedUpdateKind::CondTree(_) => {
                        crate::elab::block_elab::destruct::LoopBindProj::Whole
                    }
                };
                let fact = st
                    .gen_facts
                    .get(upd.gv_idx)
                    .cloned()
                    .unwrap_or_else(EdgeFact::unknown);
                let val = crate::elab::block_elab::destruct::project_zir_loop_val(
                    ctx, st.cur_reg, raw, proj, fact, upd.span,
                );
                commit_primed_val(ctx, st, upd.gv_idx, upd.primed_sym, upd.span, val);
            }
            st.pending_upd_idx += 1;
            st.stage = LoopStage::StartPrimedUpd;
            LoopAdvance::Continue
        }
        LoopStage::EvalPrimedVal => {
            let v = pop_val(vals);
            step_resume_primed_tree(ctx, st, Some(v))
        }
        LoopStage::EvalPrimedStmt => step_resume_primed_tree(ctx, st, None),
        LoopStage::AfterEffectStmt => {
            if let Some(&eid) = st.parsed.effect_exprs.get(st.effect_idx.saturating_sub(1))
                && let Some(&(port, pspan, qual)) = st.parsed.effect_ports.get(&eid)
                && crate::elab::block_elab::stdio_push::is_live_stdio_push(ctx.typed, eid, qual)
            {
                crate::elab::block_elab::stdio_push::finish_zir_port_push(ctx, port, pspan, vals);
            } else {
                let _ = vals.pop();
            }
            step_zir_loop_post_primed(ctx, st)
        }
        LoopStage::AfterBareExpr => {
            let v = pop_val(vals);
            finish_zir_loop_bare_expr(ctx, st, v)
        }
        LoopStage::AfterUntilGuards => step_after_until(ctx, st, vals),
        LoopStage::AfterNextWhileGuards => step_after_next_while(ctx, st, vals),
    }
}

fn step_start_level(ctx: &mut ZirLowerer<'_>, st: &mut LoopLowerState, level: u32) -> LoopAdvance {
    if level == 0 || (level as usize) > st.plan.checkpoints.checkpoints.len() {
        st.stage = LoopStage::StartPostCheckpoint;
        return LoopAdvance::Continue;
    }
    let cp_idx = (level - 1) as usize;
    let mut slots: Vec<usize> = st.plan.checkpoints.checkpoints[cp_idx]
        .new_bindings
        .iter()
        .map(|&s| s as usize)
        .filter(|&s| {
            st.parsed
                .step_local_by_slot
                .get(s)
                .copied()
                .flatten()
                .is_some()
        })
        .collect();
    topo_sort_step_local_slots(ctx.ast, &st.step_local_idx, &st.parsed, &mut slots);
    materialize_level_refs(ctx, st, &slots, cp_idx);
    slots.reverse();
    st.pending_slots = slots;
    st.stage = LoopStage::AfterLevelLocals(level);
    peek_next_local_expr(st).map_or(LoopAdvance::Continue, |e| LoopAdvance::PushExprs(vec![e]))
}

fn step_after_level_locals(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    level: u32,
    vals: &mut Vec<ValueId>,
) -> LoopAdvance {
    bind_completed_local(ctx, st, vals);
    if let Some(expr) = peek_next_local_expr(st) {
        return LoopAdvance::PushExprs(vec![expr]);
    }
    let cp_idx = (level - 1) as usize;
    st.level_breaks = st
        .parsed
        .breaks_by_level
        .get(cp_idx)
        .cloned()
        .unwrap_or_default();
    st.level_break_idx = 0;
    st.level_break_vals.clear();
    advance_level_breaks(ctx, st, level)
}

fn advance_level_breaks(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    level: u32,
) -> LoopAdvance {
    while let Some(&entry) = st.level_breaks.get(st.level_break_idx) {
        st.level_break_idx += 1;
        match entry {
            BreakEntry::Bare => {
                let tv = ctx.emit_const(
                    st.cur_reg,
                    ConstVal::Bool(true),
                    EdgeFact::typed(ZirType::Bool),
                    st.span,
                );
                st.level_break_vals.push(tv);
            }
            BreakEntry::Expr(root) => {
                let mut tree = GenTreeState::new_break(Some(level), st.span);
                let step = start_gen_tree(ctx, &mut tree, root, &st.parsed.break_stmt_levels);
                if let Some(adv) = dispatch_break_tree_step(st, level, tree, step) {
                    return adv;
                }
            }
        }
    }
    let brk_pred = disjoin_bools(ctx, st.cur_reg, &st.level_break_vals, st.span);
    open_checkpoint_barrier(ctx, st, brk_pred);
    st.stage = LoopStage::StartLevel(level + 1);
    LoopAdvance::Continue
}

fn step_resume_break_tree(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    level: u32,
    val: Option<ValueId>,
) -> LoopAdvance {
    if let Some(mut tree) = st.active_tree.take() {
        let step = match val {
            Some(v) => resume_gen_tree_val(ctx, &mut tree, v, &st.parsed.break_stmt_levels),
            None => resume_gen_tree_stmt(ctx, &mut tree, &st.parsed.break_stmt_levels),
        };
        if let Some(adv) = dispatch_break_tree_step(st, level, tree, step) {
            return adv;
        }
    }
    advance_level_breaks(ctx, st, level)
}

fn dispatch_break_tree_step(
    st: &mut LoopLowerState,
    level: u32,
    tree: GenTreeState,
    step: TreeStep,
) -> Option<LoopAdvance> {
    match step {
        TreeStep::EvalExpr(e) => {
            st.active_tree = Some(tree);
            st.stage = LoopStage::EvalBreakVal(level);
            Some(LoopAdvance::PushExprs(vec![e]))
        }
        TreeStep::ExecStmt(sid) => {
            st.active_tree = Some(tree);
            st.stage = LoopStage::EvalBreakStmt(level);
            Some(LoopAdvance::ExecStmt(sid))
        }
        TreeStep::Done(v) => {
            st.level_break_vals.push(v);
            None
        }
    }
}

fn step_start_post_checkpoint(ctx: &mut ZirLowerer<'_>, st: &mut LoopLowerState) -> LoopAdvance {
    materialize_post_checkpoint(ctx, st);
    let mut slots: Vec<usize> = st
        .parsed
        .step_local_stmts
        .iter()
        .filter(|stmt| {
            st.plan
                .checkpoints
                .binding_min_level
                .get(stmt.slot)
                .copied()
                .flatten()
                .is_none()
        })
        .map(|stmt| stmt.slot)
        .collect();
    topo_sort_step_local_slots(ctx.ast, &st.step_local_idx, &st.parsed, &mut slots);
    slots.reverse();
    st.pending_slots = slots;
    st.stage = LoopStage::AfterPostLocals;
    peek_next_local_expr(st).map_or(LoopAdvance::Continue, |e| LoopAdvance::PushExprs(vec![e]))
}

fn step_after_post_locals(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    vals: &mut Vec<ValueId>,
) -> LoopAdvance {
    bind_completed_local(ctx, st, vals);
    if let Some(expr) = peek_next_local_expr(st) {
        return LoopAdvance::PushExprs(vec![expr]);
    }
    st.next_gen_vals = st.old_gen_vals.clone();
    st.pending_upd_idx = 0;
    st.stage = LoopStage::StartPrimedUpd;
    LoopAdvance::Continue
}

fn step_start_primed_upd(ctx: &mut ZirLowerer<'_>, st: &mut LoopLowerState) -> LoopAdvance {
    while st.pending_upd_idx < st.parsed.primed_updates.len() {
        let upd = &st.parsed.primed_updates[st.pending_upd_idx];
        match upd.kind {
            PrimedUpdateKind::Direct { expr, .. } => {
                st.stage = LoopStage::AfterPrimedDirect;
                return LoopAdvance::PushExprs(vec![expr]);
            }
            PrimedUpdateKind::CondTree(root) => {
                let gv_idx = upd.gv_idx;
                let primed_sym = upd.primed_sym;
                let span = upd.span;
                let fact = st
                    .gen_facts
                    .get(gv_idx)
                    .cloned()
                    .unwrap_or_else(EdgeFact::unknown);
                let carry = st.next_gen_vals.get(gv_idx).copied().unwrap_or(ValueId(0));
                let mut tree = GenTreeState::new_primed(primed_sym, fact, carry, span);
                let step = start_gen_tree(ctx, &mut tree, root, &st.parsed.break_stmt_levels);
                if let Some(adv) = dispatch_primed_tree_step(ctx, st, tree, step) {
                    return adv;
                }
            }
        }
    }
    step_zir_loop_post_primed(ctx, st)
}

fn step_resume_primed_tree(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    val: Option<ValueId>,
) -> LoopAdvance {
    if let Some(mut tree) = st.active_tree.take() {
        let step = match val {
            Some(v) => resume_gen_tree_val(ctx, &mut tree, v, &st.parsed.break_stmt_levels),
            None => resume_gen_tree_stmt(ctx, &mut tree, &st.parsed.break_stmt_levels),
        };
        if let Some(adv) = dispatch_primed_tree_step(ctx, st, tree, step) {
            return adv;
        }
    }
    st.stage = LoopStage::StartPrimedUpd;
    LoopAdvance::Continue
}

fn dispatch_primed_tree_step(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    tree: GenTreeState,
    step: TreeStep,
) -> Option<LoopAdvance> {
    match step {
        TreeStep::EvalExpr(e) => {
            st.active_tree = Some(tree);
            st.stage = LoopStage::EvalPrimedVal;
            Some(LoopAdvance::PushExprs(vec![e]))
        }
        TreeStep::ExecStmt(sid) => {
            st.active_tree = Some(tree);
            st.stage = LoopStage::EvalPrimedStmt;
            Some(LoopAdvance::ExecStmt(sid))
        }
        TreeStep::Done(final_val) => {
            if let Some(upd) = st.parsed.primed_updates.get(st.pending_upd_idx) {
                commit_primed_val(ctx, st, upd.gv_idx, upd.primed_sym, upd.span, final_val);
            }
            st.pending_upd_idx += 1;
            None
        }
    }
}

fn step_after_until(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    vals: &mut Vec<ValueId>,
) -> LoopAdvance {
    let u_val = pop_val(vals);
    let Some(mut chain) = st.guard_chain.take() else {
        return schedule_next_while_or_finish(ctx, st);
    };
    if let Some(next_cond) = step_guard_chain(ctx, &mut chain, u_val, st.span) {
        st.guard_chain = Some(chain);
        return LoopAdvance::PushExprs(vec![next_cond]);
    }
    let (after_until, u_fail) = chain.finish(ctx, st.span);
    st.cur_reg = ctx.cur_region;
    st.after_until = after_until;
    st.step_fail_atom = u_fail;
    schedule_next_while_or_finish(ctx, st)
}
