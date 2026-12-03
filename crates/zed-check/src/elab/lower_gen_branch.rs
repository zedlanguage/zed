//! Unified strictly iterative conditional/block/match tree lowerer shared by
//! checkpoint `break` evaluation (in both `loop` and `for`) and conditional
//! primed-variable updates (`x' = ...` inside arbitrary nested `if`/`else`,
//! `match`, and `block` statements with branch-local `local` bindings).

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, Expr, ExprId, MatchArm, Stmt, StmtId, primed_base_name,
};
use zed_zir::{ConstVal, EdgeFact, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::lower_expr_step::{ScopeMark, ZirLowerer};
use crate::elab::lower_gen_break::{subtree_has_break, subtree_updates_gv};
use crate::elab::lower_gen_tree::{
    IfFrame, IfPhase, MatchFrame, MatchPhase, MatchStepOut, classify_if_fast, handle_if_cond_val,
    step_if_frame, step_match_frame, step_match_guard, step_match_scrutinee,
};

pub(crate) enum TreeMode {
    Break {
        target_level: Option<u32>,
        break_levels: FastHashMap<StmtId, u32>,
    },
    Primed {
        primed_sym: SymId,
        fact: EdgeFact,
    },
}

pub(crate) enum TreeStep {
    EvalExpr(ExprId),
    ExecStmt(StmtId),
    Done(ValueId),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BlockPhase {
    NextStmt,
    AfterPrimedVal,
    AfterSubExpr,
}

pub(crate) struct BlockFrame {
    stmts: Vec<StmtId>,
    tail: Option<ExprId>,
    idx: usize,
    mark: ScopeMark,
    short_circuits: Vec<(RegionId, ValueId, RegionId, RegionId)>,
    phase: BlockPhase,
}

pub(crate) enum TreeFrame {
    Block(BlockFrame),
    If(IfFrame),
    Match(Box<MatchFrame>),
}

pub(crate) struct GenTreeState {
    pub(crate) mode: TreeMode,
    pub(crate) span: Span,
    pub(crate) cur_val: ValueId,
    pub(crate) frames: Vec<TreeFrame>,
}

impl GenTreeState {
    pub(crate) fn new_break(
        target_level: Option<u32>,
        break_levels: FastHashMap<StmtId, u32>,
        span: Span,
    ) -> Self {
        Self {
            mode: TreeMode::Break {
                target_level,
                break_levels,
            },
            span,
            cur_val: ValueId(0),
            frames: Vec::new(),
        }
    }

    pub(crate) fn new_primed(
        primed_sym: SymId,
        fact: EdgeFact,
        carry_in: ValueId,
        span: Span,
    ) -> Self {
        Self {
            mode: TreeMode::Primed { primed_sym, fact },
            span,
            cur_val: carry_in,
            frames: Vec::new(),
        }
    }

    pub(crate) fn res_fact(&self) -> EdgeFact {
        match &self.mode {
            TreeMode::Break { .. } => EdgeFact::typed(ZirType::Bool),
            TreeMode::Primed { fact, .. } => fact.clone(),
        }
    }

    pub(crate) fn default_val(
        &self,
        ctx: &mut ZirLowerer<'_>,
        reg: RegionId,
        entry_val: ValueId,
    ) -> ValueId {
        match &self.mode {
            TreeMode::Break { .. } => ctx.emit_const(
                reg,
                ConstVal::Bool(false),
                EdgeFact::typed(ZirType::Bool),
                self.span,
            ),
            TreeMode::Primed { .. } => entry_val,
        }
    }

    pub(crate) fn subtree_active(&self, ast: &AstArena, eid: ExprId) -> bool {
        match &self.mode {
            TreeMode::Break {
                target_level,
                break_levels,
            } => subtree_has_break(ast, eid, *target_level, break_levels),
            TreeMode::Primed { primed_sym, .. } => subtree_updates_gv(ast, eid, *primed_sym),
        }
    }
}

pub(crate) fn start_gen_tree(
    ctx: &mut ZirLowerer<'_>,
    st: &mut GenTreeState,
    root: ExprId,
) -> TreeStep {
    if let Some(step) = enter_tree_node(ctx, st, root) {
        return step;
    }
    advance_gen_tree(ctx, st)
}

pub(crate) fn resume_gen_tree_stmt(ctx: &mut ZirLowerer<'_>, st: &mut GenTreeState) -> TreeStep {
    advance_gen_tree(ctx, st)
}

pub(crate) fn resume_gen_tree_val(
    ctx: &mut ZirLowerer<'_>,
    st: &mut GenTreeState,
    val: ValueId,
) -> TreeStep {
    match st.frames.last_mut() {
        Some(TreeFrame::Block(bf)) if bf.phase == BlockPhase::AfterPrimedVal => {
            st.cur_val = val;
            bf.phase = BlockPhase::NextStmt;
        }
        Some(TreeFrame::If(_)) => {
            if let Some(step) = handle_if_cond_val(ctx, st, val) {
                return step;
            }
        }
        Some(TreeFrame::Match(mf)) if mf.phase == MatchPhase::Scrut => {
            step_match_scrutinee(mf, val);
        }
        Some(TreeFrame::Match(_)) => {
            if let Some(step) = handle_match_guard_val(ctx, st, val) {
                return step;
            }
        }
        _ => {}
    }
    advance_gen_tree(ctx, st)
}

fn advance_gen_tree(ctx: &mut ZirLowerer<'_>, st: &mut GenTreeState) -> TreeStep {
    while let Some(top) = st.frames.pop() {
        match top {
            TreeFrame::Block(bf) => {
                if let Some(step) = step_block_frame(ctx, st, bf) {
                    return step;
                }
            }
            TreeFrame::If(iff) => {
                if let Some(step) = step_if_frame(ctx, st, iff) {
                    return step;
                }
            }
            TreeFrame::Match(mf) => match step_match_frame(ctx, st, mf) {
                MatchStepOut::Popped => {}
                MatchStepOut::Yield(step) => return step,
                MatchStepOut::EnterChild(child) => {
                    if let Some(step) = enter_tree_node(ctx, st, child) {
                        return step;
                    }
                }
            },
        }
    }
    TreeStep::Done(st.cur_val)
}

pub(crate) fn enter_tree_node(
    ctx: &mut ZirLowerer<'_>,
    st: &mut GenTreeState,
    eid: ExprId,
) -> Option<TreeStep> {
    let expr = ctx.ast.expr(eid)?.clone();
    match expr {
        Expr::Block { stmts, tail } => {
            st.frames.push(TreeFrame::Block(BlockFrame {
                stmts,
                tail,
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
            let fast = classify_if_fast(ctx.ast, &st.mode, then_branch, else_branch);
            st.frames.push(TreeFrame::If(IfFrame {
                parent: ctx.cur_region,
                entry_val: st.cur_val,
                then_branch,
                else_branch,
                cond_val: ValueId(0),
                br_false: RegionId(0),
                br_true: RegionId(0),
                fast,
                phase: IfPhase::Cond,
            }));
            Some(TreeStep::EvalExpr(cond))
        }
        Expr::Match { scrutinee, arms } => {
            push_match_frame(ctx, st, scrutinee, arms);
            Some(TreeStep::EvalExpr(scrutinee))
        }
        _ => {
            st.cur_val = st.default_val(ctx, ctx.cur_region, st.cur_val);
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
        entry_val: st.cur_val,
        scrut: ValueId(0),
        scrut_ty,
        arms,
        idx: 0,
        cur_owner: RegionId(0),
        cur_pat_pred: ValueId(0),
        cur_guard_rid: RegionId(0),
        cur_mark: ctx.mark_scope(),
        pending_gammas: Vec::new(),
        phase: MatchPhase::Scrut,
    })));
}

fn step_block_frame(
    ctx: &mut ZirLowerer<'_>,
    st: &mut GenTreeState,
    mut bf: BlockFrame,
) -> Option<TreeStep> {
    if bf.phase == BlockPhase::AfterSubExpr {
        bf.phase = BlockPhase::NextStmt;
        if matches!(st.mode, TreeMode::Break { .. }) {
            if !block_tail_active(ctx.ast, &st.mode, &bf.stmts[bf.idx..], bf.tail) {
                st.cur_val = finish_block_frame(ctx, bf, st.cur_val, st.span);
                return None;
            }
            open_block_short_circuit(ctx, &mut bf, st.cur_val, st.span);
        }
    }
    while bf.idx < bf.stmts.len() {
        let sid = bf.stmts[bf.idx];
        bf.idx += 1;
        match ctx.ast.stmt(sid) {
            Some(Stmt::Break) if matches_break_mode(&st.mode, sid) => {
                let tv = ctx.emit_const(
                    ctx.cur_region,
                    ConstVal::Bool(true),
                    EdgeFact::typed(ZirType::Bool),
                    st.span,
                );
                st.cur_val = finish_block_frame(ctx, bf, tv, st.span);
                return None;
            }
            Some(Stmt::Bind { targets, value, .. }) => {
                let val_expr = *value;
                if let [BindTarget::Name(sym)] = targets.as_slice()
                    && primed_base_name(ctx.interner, *sym).is_some()
                {
                    if let TreeMode::Primed { primed_sym, .. } = st.mode
                        && *sym == primed_sym
                    {
                        bf.phase = BlockPhase::AfterPrimedVal;
                        st.frames.push(TreeFrame::Block(bf));
                        return Some(TreeStep::EvalExpr(val_expr));
                    }
                    continue;
                }
                if block_tail_active(ctx.ast, &st.mode, &bf.stmts[bf.idx..], bf.tail) {
                    st.frames.push(TreeFrame::Block(bf));
                    return Some(TreeStep::ExecStmt(sid));
                }
            }
            Some(Stmt::Decl(_)) => {
                if block_tail_active(ctx.ast, &st.mode, &bf.stmts[bf.idx..], bf.tail) {
                    st.frames.push(TreeFrame::Block(bf));
                    return Some(TreeStep::ExecStmt(sid));
                }
            }
            Some(Stmt::Expr(e)) => {
                let expr_id = *e;
                if st.subtree_active(ctx.ast, expr_id) {
                    bf.phase = BlockPhase::AfterSubExpr;
                    st.frames.push(TreeFrame::Block(bf));
                    return enter_tree_node(ctx, st, expr_id);
                }
            }
            _ => {}
        }
    }
    if let Some(t) = bf.tail.take()
        && st.subtree_active(ctx.ast, t)
    {
        bf.phase = BlockPhase::AfterSubExpr;
        st.frames.push(TreeFrame::Block(bf));
        return enter_tree_node(ctx, st, t);
    }
    let final_v = st.default_val(ctx, ctx.cur_region, st.cur_val);
    st.cur_val = finish_block_frame(ctx, bf, final_v, st.span);
    None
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
    mut cur: ValueId,
    span: Span,
) -> ValueId {
    let bool_f = EdgeFact::typed(ZirType::Bool);
    while let Some((parent, pred, br_false, br_true)) = bf.short_circuits.pop() {
        ctx.set_region_results(br_false, &[cur]);
        ctx.cur_region = parent;
        cur = ctx.emit_gamma(parent, pred, &[], &[br_false, br_true], &bool_f, span);
    }
    ctx.rollback_scope(bf.mark);
    cur
}

fn matches_break_mode(mode: &TreeMode, sid: StmtId) -> bool {
    let TreeMode::Break {
        target_level,
        break_levels,
    } = mode
    else {
        return false;
    };
    target_level.is_none_or(|l| break_levels.get(&sid) == Some(&l))
}

fn mode_subtree_active(ast: &AstArena, mode: &TreeMode, eid: ExprId) -> bool {
    match mode {
        TreeMode::Break {
            target_level,
            break_levels,
        } => subtree_has_break(ast, eid, *target_level, break_levels),
        TreeMode::Primed { primed_sym, .. } => subtree_updates_gv(ast, eid, *primed_sym),
    }
}

fn block_tail_active(
    ast: &AstArena,
    mode: &TreeMode,
    rem: &[StmtId],
    tail: Option<ExprId>,
) -> bool {
    for &sid in rem {
        match ast.stmt(sid) {
            Some(Stmt::Break) if matches_break_mode(mode, sid) => return true,
            Some(Stmt::Bind { targets, .. })
                if matches!(
                    (mode, targets.as_slice()),
                    (TreeMode::Primed { primed_sym, .. }, [BindTarget::Name(s)])
                        if s == primed_sym
                ) =>
            {
                return true;
            }
            Some(Stmt::Expr(e)) if mode_subtree_active(ast, mode, *e) => return true,
            _ => {}
        }
    }
    match tail {
        Some(t) => mode_subtree_active(ast, mode, t),
        None => false,
    }
}

fn handle_match_guard_val(
    ctx: &mut ZirLowerer<'_>,
    st: &mut GenTreeState,
    guard_val: ValueId,
) -> Option<TreeStep> {
    let Some(TreeFrame::Match(mf)) = st.frames.pop() else {
        return None;
    };
    match step_match_guard(ctx, st, mf, guard_val) {
        MatchStepOut::Popped => None,
        MatchStepOut::Yield(step) => Some(step),
        MatchStepOut::EnterChild(child) => enter_tree_node(ctx, st, child),
    }
}
