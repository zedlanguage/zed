//! Unified strictly iterative conditional/block/match tree lowerer shared by
//! checkpoint `break` evaluation (in both `loop` and `for`) and conditional
//! primed-variable updates (`x' = ...` inside arbitrary nested `if`/`else`,
//! `match`, and `block` statements with branch-local `local` bindings).

pub(crate) mod deps;

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Expr, ExprId, MatchArm, Stmt, StmtId};
use zed_zir::{ConstVal, EdgeFact, RegionId, RegionKind, ValueId, ZirType};

use self::deps::{BlockDepPlan, TreeDepCache, matches_break_stmt};
use crate::elab::block_elab::destruct::{
    LoopBindProj, bind_block_targets, loop_bind_proj, project_zir_loop_val, stmt_bind_parts,
    stmt_expr_part,
};
use crate::elab::lower_expr_step::{ScopeMark, ZirLowerer};
use crate::elab::lower_gen_break::handle_tree_match_guard_val;
use crate::elab::lower_gen_tree::{
    IfFrame, IfPhase, MatchFrame, MatchPhase, MatchStepOut, classify_if_fast, handle_if_cond_val,
    step_if_frame, step_match_frame, step_match_scrutinee,
};

use crate::elab::lower_mut_method::ZirMutMode;
use crate::elab::lower_mut_method::gen_wire::{PrimedTreeTarget, enter_mut_tree_node};

pub(crate) enum TreeMode {
    Break { target_level: Option<u32> },
    Primed { targets: Vec<PrimedTreeTarget> },
}

pub(crate) enum TreeStep {
    EvalExpr(ExprId),
    ExecStmt(StmtId),
    EvalMutUpdate { call_eid: ExprId, mode: ZirMutMode },
    Done(Vec<ValueId>),
}

#[derive(Clone, PartialEq, Eq)]
enum BlockPhase {
    NextStmt,
    AfterPrimedVal {
        sid: StmtId,
        hits: Vec<(usize, LoopBindProj)>,
        bind_targets: bool,
        rhs_sub: Option<(ExprId, usize)>,
    },
    AfterBindThenSubExpr(ExprId, usize),
    AfterSubExpr(usize),
}

pub(crate) struct BlockFrame {
    stmts: Vec<StmtId>,
    tail: Option<ExprId>,
    plan: BlockDepPlan,
    idx: usize,
    mark: ScopeMark,
    short_circuits: Vec<(RegionId, ValueId, RegionId, RegionId)>,
    phase: BlockPhase,
}

pub(crate) enum TreeFrame {
    Block(BlockFrame),
    If(IfFrame),
    Match(Box<MatchFrame>),
    MutSlot(usize),
}

pub(crate) struct GenTreeState {
    pub(crate) mode: TreeMode,
    pub(crate) span: Span,
    pub(crate) cur_vals: Vec<ValueId>,
    pub(crate) batch_upd_idxs: Vec<usize>,
    pub(crate) frames: Vec<TreeFrame>,
    pub(crate) deps: TreeDepCache,
}

impl GenTreeState {
    pub(crate) fn new_break(target_level: Option<u32>, span: Span) -> Self {
        Self {
            mode: TreeMode::Break { target_level },
            span,
            cur_vals: vec![ValueId(0)],
            batch_upd_idxs: Vec::new(),
            frames: Vec::new(),
            deps: TreeDepCache::default(),
        }
    }

    pub(crate) fn new_primed_batch(
        targets: Vec<PrimedTreeTarget>,
        carry_in: Vec<ValueId>,
        batch_upd_idxs: Vec<usize>,
        span: Span,
    ) -> Self {
        Self {
            mode: TreeMode::Primed { targets },
            span,
            cur_vals: carry_in,
            batch_upd_idxs,
            frames: Vec::new(),
            deps: TreeDepCache::default(),
        }
    }

    pub(crate) fn res_facts(&self) -> Vec<EdgeFact> {
        match &self.mode {
            TreeMode::Break { .. } => vec![EdgeFact::typed(ZirType::Bool)],
            TreeMode::Primed { targets } => targets.iter().map(|t| t.fact.clone()).collect(),
        }
    }

    pub(crate) fn default_vals(
        &self,
        ctx: &mut ZirLowerer<'_>,
        reg: RegionId,
        entry_vals: &[ValueId],
    ) -> Vec<ValueId> {
        match &self.mode {
            TreeMode::Break { .. } => vec![ctx.emit_const(
                reg,
                ConstVal::Bool(false),
                EdgeFact::typed(ZirType::Bool),
                self.span,
            )],
            TreeMode::Primed { .. } => entry_vals.to_vec(),
        }
    }

    pub(crate) fn subtree_active(
        &mut self,
        ast: &AstArena,
        interner: &Interner,
        break_levels: &FastHashMap<StmtId, u32>,
        eid: ExprId,
    ) -> bool {
        self.deps
            .is_active(ast, interner, &self.mode, break_levels, eid)
    }
}

pub(crate) fn start_gen_tree(
    ctx: &mut ZirLowerer<'_>,
    st: &mut GenTreeState,
    root: ExprId,
    break_levels: &FastHashMap<StmtId, u32>,
) -> TreeStep {
    enter_tree_node(ctx, st, root, break_levels)
        .unwrap_or_else(|| advance_gen_tree(ctx, st, break_levels))
}

pub(crate) fn resume_gen_tree_stmt(
    ctx: &mut ZirLowerer<'_>,
    st: &mut GenTreeState,
    break_levels: &FastHashMap<StmtId, u32>,
) -> TreeStep {
    advance_gen_tree(ctx, st, break_levels)
}

pub(crate) fn resume_gen_tree_val(
    ctx: &mut ZirLowerer<'_>,
    st: &mut GenTreeState,
    val: ValueId,
    break_levels: &FastHashMap<StmtId, u32>,
) -> TreeStep {
    match st.frames.last_mut() {
        Some(TreeFrame::Block(bf)) => {
            if let BlockPhase::AfterPrimedVal {
                sid,
                hits,
                bind_targets,
                rhs_sub,
            } = std::mem::replace(&mut bf.phase, BlockPhase::NextStmt)
            {
                if bind_targets && let Some((targets, _, _, bspan)) = stmt_bind_parts(ctx.ast, sid)
                {
                    bind_block_targets(ctx, targets, val, bspan);
                }
                if let TreeMode::Primed { targets } = &st.mode {
                    for (slot, proj) in hits {
                        let fact = targets[slot].fact.clone();
                        st.cur_vals[slot] =
                            project_zir_loop_val(ctx, ctx.cur_region, val, proj, fact, st.span);
                    }
                }
                if let Some((rhs, sub_idx)) = rhs_sub {
                    bf.phase = BlockPhase::AfterBindThenSubExpr(rhs, sub_idx);
                }
            }
        }
        Some(TreeFrame::MutSlot(slot)) => {
            let slot = *slot;
            let _ = st.frames.pop();
            if slot < st.cur_vals.len() {
                st.cur_vals[slot] = val;
            }
        }
        Some(TreeFrame::If(_)) => {
            if let Some(step) = handle_if_cond_val(ctx, st, val, break_levels) {
                return step;
            }
        }
        Some(TreeFrame::Match(mf)) if mf.phase == MatchPhase::Scrut => {
            step_match_scrutinee(mf, val, ctx.mark_scope());
        }
        Some(TreeFrame::Match(_)) => {
            if let Some(step) = handle_tree_match_guard_val(ctx, st, val, break_levels) {
                return step;
            }
        }
        _ => {}
    }
    advance_gen_tree(ctx, st, break_levels)
}

fn advance_gen_tree(
    ctx: &mut ZirLowerer<'_>,
    st: &mut GenTreeState,
    break_levels: &FastHashMap<StmtId, u32>,
) -> TreeStep {
    while let Some(top) = st.frames.pop() {
        match top {
            TreeFrame::Block(bf) => {
                if let Some(step) = step_block_frame(ctx, st, bf, break_levels) {
                    return step;
                }
            }
            TreeFrame::If(iff) => {
                if let Some(step) = step_if_frame(ctx, st, iff, break_levels) {
                    return step;
                }
            }
            TreeFrame::Match(mf) => match step_match_frame(ctx, st, mf, break_levels) {
                MatchStepOut::Popped => {}
                MatchStepOut::Yield(step) => return step,
                MatchStepOut::EnterChild(child) => {
                    if let Some(step) = enter_tree_node(ctx, st, child, break_levels) {
                        return step;
                    }
                }
            },
            TreeFrame::MutSlot(_) => {}
        }
    }
    TreeStep::Done(std::mem::take(&mut st.cur_vals))
}

pub(crate) fn enter_tree_node(
    ctx: &mut ZirLowerer<'_>,
    st: &mut GenTreeState,
    mut eid: ExprId,
    break_levels: &FastHashMap<StmtId, u32>,
) -> Option<TreeStep> {
    while let Some(Expr::Annotated { expr, .. }) = ctx.ast.expr(eid) {
        eid = *expr;
    }
    let expr = ctx.ast.expr(eid)?.clone();
    match expr {
        Expr::Block { stmts, tail } => {
            let plan = st
                .deps
                .block_plan(ctx.ast, ctx.interner, &st.mode, break_levels, eid);
            st.frames.push(TreeFrame::Block(BlockFrame {
                stmts,
                tail,
                plan,
                idx: 0,
                mark: ctx.mark_scope(),
                short_circuits: Vec::new(),
                phase: BlockPhase::NextStmt,
            }));
            None
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let fast = classify_if_fast(
                ctx.ast,
                ctx.interner,
                st,
                break_levels,
                then_branch,
                else_branch,
            );
            st.frames.push(TreeFrame::If(IfFrame {
                parent: ctx.cur_region,
                entry_vals: st.cur_vals.clone(),
                then_branch,
                else_branch,
                cond_val: ValueId(0),
                br_false: RegionId(0),
                br_true: RegionId(0),
                branch_mark: ctx.mark_scope(),
                fast,
                phase: IfPhase::Cond,
            }));
            Some(TreeStep::EvalExpr(cond))
        }
        Expr::Match { scrutinee, arms } => {
            push_match_frame(ctx, st, scrutinee, arms);
            Some(TreeStep::EvalExpr(scrutinee))
        }
        Expr::MutMethodCall { .. } => enter_mut_tree_node(ctx, st, eid),
        _ => {
            st.cur_vals = st.default_vals(ctx, ctx.cur_region, &st.cur_vals);
            None
        }
    }
}

fn push_match_frame(
    ctx: &ZirLowerer<'_>,
    st: &mut GenTreeState,
    scrutinee: ExprId,
    arms: Vec<MatchArm>,
) {
    let scrut_ty = ctx
        .typed
        .expr_type(scrutinee)
        .unwrap_or(ctx.typed.arena.any);
    st.frames.push(TreeFrame::Match(Box::new(MatchFrame {
        parent: ctx.cur_region,
        entry_vals: st.cur_vals.clone(),
        scrut: ValueId(0),
        scrut_ty,
        arms,
        idx: 0,
        cur_owner: RegionId(0),
        cur_pat_pred: ValueId(0),
        cur_guard_rid: RegionId(0),
        entry_mark: ctx.mark_scope(),
        cur_mark: ctx.mark_scope(),
        pending_gammas: Vec::new(),
        phase: MatchPhase::Scrut,
    })));
}

fn step_block_frame(
    ctx: &mut ZirLowerer<'_>,
    st: &mut GenTreeState,
    mut bf: BlockFrame,
    break_levels: &FastHashMap<StmtId, u32>,
) -> Option<TreeStep> {
    if let BlockPhase::AfterBindThenSubExpr(rhs, sub_idx) = bf.phase {
        bf.phase = BlockPhase::AfterSubExpr(sub_idx);
        st.frames.push(TreeFrame::Block(bf));
        return enter_tree_node(ctx, st, rhs, break_levels);
    }
    if let BlockPhase::AfterSubExpr(sub_idx) = bf.phase {
        bf.phase = BlockPhase::NextStmt;
        if matches!(st.mode, TreeMode::Break { .. }) {
            let more_active = bf.plan.suffix_active.get(sub_idx).copied().unwrap_or(false);
            if !more_active {
                st.cur_vals =
                    finish_block_frame(ctx, bf, std::mem::take(&mut st.cur_vals), st.span);
                return None;
            }
            open_block_short_circuit(ctx, &mut bf, st.cur_vals[0], st.span);
        }
    }
    while bf.idx < bf.stmts.len() {
        let cur_idx = bf.idx;
        let sid = bf.stmts[cur_idx];
        bf.idx += 1;
        if !bf.plan.needed_stmt.get(cur_idx).copied().unwrap_or(false) {
            continue;
        }
        if matches!(ctx.ast.stmt(sid), Some(Stmt::Break))
            && matches_break_stmt(&st.mode, break_levels, sid)
        {
            let tv = ctx.emit_const(
                ctx.cur_region,
                ConstVal::Bool(true),
                EdgeFact::typed(ZirType::Bool),
                st.span,
            );
            st.cur_vals = finish_block_frame(ctx, bf, vec![tv], st.span);
            return None;
        }
        if let Some(parts) = stmt_bind_parts(ctx.ast, sid) {
            return step_block_bind_stmt(ctx, st, bf, sid, parts, cur_idx, break_levels);
        }
        if let Some(expr_id) = stmt_expr_part(ctx.ast, sid) {
            bf.phase = BlockPhase::AfterSubExpr(cur_idx);
            st.frames.push(TreeFrame::Block(bf));
            return enter_tree_node(ctx, st, expr_id, break_levels);
        }
        st.frames.push(TreeFrame::Block(bf));
        return Some(TreeStep::ExecStmt(sid));
    }
    if let Some(t) = bf.tail.take()
        && bf.plan.tail_active
    {
        let end_idx = bf.stmts.len();
        bf.phase = BlockPhase::AfterSubExpr(end_idx);
        st.frames.push(TreeFrame::Block(bf));
        return enter_tree_node(ctx, st, t, break_levels);
    }
    let final_v = st.default_vals(ctx, ctx.cur_region, &st.cur_vals);
    st.cur_vals = finish_block_frame(ctx, bf, final_v, st.span);
    None
}

type ZBindParts<'a> = (
    &'a [BindTarget],
    ExprId,
    Option<&'a zed_syntax::ast::DotBindMeta>,
    Span,
);

fn step_block_bind_stmt(
    ctx: &mut ZirLowerer<'_>,
    st: &mut GenTreeState,
    mut bf: BlockFrame,
    sid: StmtId,
    (targets, val_expr, meta, _): ZBindParts<'_>,
    cur_idx: usize,
    break_levels: &FastHashMap<StmtId, u32>,
) -> Option<TreeStep> {
    let bneed = bf.plan.bind_needed.get(cur_idx).copied().unwrap_or(false);
    let ract = bf.plan.rhs_active.get(cur_idx).copied().unwrap_or(false);
    if let TreeMode::Primed { targets: ptargets } = &st.mode {
        let hits: Vec<(usize, LoopBindProj)> = targets
            .iter()
            .enumerate()
            .filter_map(|(pidx, t)| match t {
                BindTarget::Name(s) => ptargets
                    .iter()
                    .position(|pt| pt.primed_sym == Some(*s))
                    .map(|slot| (slot, loop_bind_proj(targets, meta, pidx))),
                _ => None,
            })
            .collect();
        if !hits.is_empty() {
            bf.phase = BlockPhase::AfterPrimedVal {
                sid,
                hits,
                bind_targets: bneed,
                rhs_sub: ract.then_some((val_expr, cur_idx)),
            };
            st.frames.push(TreeFrame::Block(bf));
            return Some(TreeStep::EvalExpr(val_expr));
        }
    }
    if bneed && ract {
        bf.phase = BlockPhase::AfterBindThenSubExpr(val_expr, cur_idx);
        st.frames.push(TreeFrame::Block(bf));
        return Some(TreeStep::ExecStmt(sid));
    }
    if ract {
        bf.phase = BlockPhase::AfterSubExpr(cur_idx);
        st.frames.push(TreeFrame::Block(bf));
        return enter_tree_node(ctx, st, val_expr, break_levels);
    }
    st.frames.push(TreeFrame::Block(bf));
    Some(TreeStep::ExecStmt(sid))
}

fn open_block_short_circuit(
    ctx: &mut ZirLowerer<'_>,
    bf: &mut BlockFrame,
    pred: ValueId,
    span: Span,
) {
    let parent = ctx.cur_region;
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (br_true, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let tv = ctx.emit_const(br_true, ConstVal::Bool(true), bool_f, span);
    ctx.set_region_results(br_true, &[tv]);
    let (br_false, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    bf.short_circuits.push((parent, pred, br_false, br_true));
    ctx.cur_region = br_false;
}

fn finish_block_frame(
    ctx: &mut ZirLowerer<'_>,
    mut bf: BlockFrame,
    mut cur: Vec<ValueId>,
    span: Span,
) -> Vec<ValueId> {
    if !bf.short_circuits.is_empty() {
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let mut scalar = cur[0];
        while let Some((parent, pred, br_false, br_true)) = bf.short_circuits.pop() {
            ctx.set_region_results(br_false, &[scalar]);
            ctx.cur_region = parent;
            scalar = ctx.emit_gamma(parent, pred, &[], &[br_false, br_true], &bool_f, span);
        }
        cur[0] = scalar;
    }
    ctx.rollback_scope(bf.mark);
    cur
}
