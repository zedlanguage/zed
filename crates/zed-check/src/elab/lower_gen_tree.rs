//! `If` and `Match` arm stepping for [`crate::elab::lower_gen_branch::GenTreeState`]
//! (fast-path break `if`s, pattern predicates, pattern bindings, and lazy `where`
//! guard `Gamma`s) together with loop state-fact and local-slot helpers.

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, ExprId, MatchArm, StmtId};
use zed_types::TypeId;
use zed_zir::{ConstVal, EdgeFact, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::block_elab::destruct::emit_gamma_multi;
use crate::elab::block_elab::destruct::{LoopBindProj, project_zir_loop_val};
use crate::elab::lower_expr_pat::emit_pat_predicate;
use crate::elab::lower_expr_pat_bind::bind_pat_value;
use crate::elab::lower_expr_step::{ScopeMark, ZirLowerer, pop_val};
use crate::elab::lower_gen_body::LoopLowerState;
use crate::elab::lower_gen_branch::{GenTreeState, TreeFrame, TreeMode, TreeStep, enter_tree_node};
use crate::elab::lower_gen_break::is_direct_break_block;
use crate::elab::lower_gen_loop_ops::emit_array_set;
use crate::elab::lower_gen_parse::{StepLocalKind, dedup_array_fact};
use crate::elab::lower_ty::lower_type_to_edge_fact;
use crate::gen_check::GenLoopPlan;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum IfFast {
    DirectThen,
    DirectElse,
    Full,
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum IfPhase {
    Cond,
    Then,
    Else,
}

pub(crate) struct IfFrame {
    pub(crate) parent: RegionId,
    pub(crate) entry_vals: Vec<ValueId>,
    pub(crate) then_branch: ExprId,
    pub(crate) else_branch: Option<ExprId>,
    pub(crate) cond_val: ValueId,
    pub(crate) br_false: RegionId,
    pub(crate) br_true: RegionId,
    pub(crate) branch_mark: ScopeMark,
    pub(crate) fast: IfFast,
    pub(crate) phase: IfPhase,
}

pub(crate) fn classify_if_fast(
    ast: &AstArena,
    interner: &Interner,
    st: &mut GenTreeState,
    break_levels: &FastHashMap<StmtId, u32>,
    then_branch: ExprId,
    else_branch: Option<ExprId>,
) -> IfFast {
    let TreeMode::Break { target_level } = st.mode else {
        return IfFast::Full;
    };
    let else_has = else_branch.is_some_and(|eb| st.subtree_active(ast, interner, break_levels, eb));
    if is_direct_break_block(ast, then_branch, target_level, break_levels) && !else_has {
        return IfFast::DirectThen;
    }
    let then_has = st.subtree_active(ast, interner, break_levels, then_branch);
    if !then_has
        && else_branch.is_some_and(|eb| is_direct_break_block(ast, eb, target_level, break_levels))
    {
        return IfFast::DirectElse;
    }
    IfFast::Full
}

pub(crate) fn handle_if_cond_val(
    ctx: &mut ZirLowerer<'_>,
    st: &mut GenTreeState,
    cond_val: ValueId,
    break_levels: &FastHashMap<StmtId, u32>,
) -> Option<TreeStep> {
    let Some(TreeFrame::If(mut iff)) = st.frames.pop() else {
        return None;
    };
    match iff.fast {
        IfFast::DirectThen => {
            st.cur_vals = vec![cond_val];
            return None;
        }
        IfFast::DirectElse => {
            st.cur_vals = vec![ctx.emit_prim(
                ctx.cur_region,
                PrimOp::Not,
                &[cond_val],
                EdgeFact::typed(ZirType::Bool),
                st.span,
            )];
            return None;
        }
        IfFast::Full => {}
    }
    let (br_false, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (br_true, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    iff.cond_val = cond_val;
    iff.br_false = br_false;
    iff.br_true = br_true;
    if st.subtree_active(ctx.ast, ctx.interner, break_levels, iff.then_branch) {
        let then_e = iff.then_branch;
        iff.branch_mark = ctx.mark_scope();
        ctx.cur_region = br_true;
        st.cur_vals = iff.entry_vals.clone();
        iff.phase = IfPhase::Then;
        st.frames.push(TreeFrame::If(iff));
        return enter_tree_node(ctx, st, then_e, break_levels);
    }
    let dv = st.default_vals(ctx, br_true, &iff.entry_vals);
    ctx.set_region_results(br_true, &dv);
    enter_if_else(ctx, st, iff, break_levels)
}

pub(crate) fn step_if_frame(
    ctx: &mut ZirLowerer<'_>,
    st: &mut GenTreeState,
    iff: IfFrame,
    break_levels: &FastHashMap<StmtId, u32>,
) -> Option<TreeStep> {
    match iff.phase {
        IfPhase::Then => {
            ctx.set_region_results(iff.br_true, &st.cur_vals);
            ctx.rollback_scope(iff.branch_mark);
            enter_if_else(ctx, st, iff, break_levels)
        }
        IfPhase::Else => {
            ctx.set_region_results(iff.br_false, &st.cur_vals);
            ctx.rollback_scope(iff.branch_mark);
            close_if_frame(ctx, st, iff);
            None
        }
        IfPhase::Cond => None,
    }
}

fn enter_if_else(
    ctx: &mut ZirLowerer<'_>,
    st: &mut GenTreeState,
    mut iff: IfFrame,
    break_levels: &FastHashMap<StmtId, u32>,
) -> Option<TreeStep> {
    if let Some(eb) = iff.else_branch
        && st.subtree_active(ctx.ast, ctx.interner, break_levels, eb)
    {
        iff.branch_mark = ctx.mark_scope();
        ctx.cur_region = iff.br_false;
        st.cur_vals = iff.entry_vals.clone();
        iff.phase = IfPhase::Else;
        st.frames.push(TreeFrame::If(iff));
        return enter_tree_node(ctx, st, eb, break_levels);
    }
    let dv = st.default_vals(ctx, iff.br_false, &iff.entry_vals);
    ctx.set_region_results(iff.br_false, &dv);
    close_if_frame(ctx, st, iff);
    None
}

fn close_if_frame(ctx: &mut ZirLowerer<'_>, st: &mut GenTreeState, iff: IfFrame) {
    ctx.cur_region = iff.parent;
    let facts = st.res_facts();
    st.cur_vals = emit_gamma_multi(
        ctx,
        iff.parent,
        iff.cond_val,
        &[iff.br_false, iff.br_true],
        &facts,
        st.span,
    );
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum MatchPhase {
    Scrut,
    Guard,
    ArmBody,
}

pub(crate) struct MatchFrame {
    pub(crate) parent: RegionId,
    pub(crate) entry_vals: Vec<ValueId>,
    pub(crate) scrut: ValueId,
    pub(crate) scrut_ty: TypeId,
    pub(crate) arms: Vec<MatchArm>,
    pub(crate) idx: usize,
    pub(crate) cur_owner: RegionId,
    pub(crate) cur_pat_pred: ValueId,
    pub(crate) cur_guard_rid: RegionId,
    pub(crate) entry_mark: ScopeMark,
    pub(crate) cur_mark: ScopeMark,
    pub(crate) pending_gammas: Vec<(RegionId, ValueId, RegionId, RegionId)>,
    pub(crate) phase: MatchPhase,
}

pub(crate) enum MatchStepOut {
    Popped,
    Yield(TreeStep),
    EnterChild(ExprId),
}

pub(crate) fn step_match_scrutinee(mf: &mut MatchFrame, scrut: ValueId, entry_mark: ScopeMark) {
    mf.scrut = scrut;
    mf.entry_mark = entry_mark;
}

pub(crate) fn step_match_frame(
    ctx: &mut ZirLowerer<'_>,
    st: &mut GenTreeState,
    mf: Box<MatchFrame>,
    break_levels: &FastHashMap<StmtId, u32>,
) -> MatchStepOut {
    if mf.phase == MatchPhase::ArmBody {
        ctx.rollback_scope(mf.cur_mark);
        if let Some(&(_, _, else_rid, then_rid)) = mf.pending_gammas.last() {
            ctx.set_region_results(then_rid, &st.cur_vals);
            ctx.cur_region = else_rid;
        }
    }
    advance_match_arms(ctx, st, mf, break_levels)
}

pub(crate) fn step_match_guard(
    ctx: &mut ZirLowerer<'_>,
    st: &mut GenTreeState,
    mf: Box<MatchFrame>,
    guard_val: ValueId,
    break_levels: &FastHashMap<StmtId, u32>,
) -> MatchStepOut {
    let arm = mf.arms[mf.idx];
    ctx.set_region_results(mf.cur_guard_rid, &[guard_val]);
    ctx.rollback_scope(mf.cur_mark);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (false_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let fv = ctx.emit_const(false_rid, ConstVal::Bool(false), bool_f.clone(), arm.span);
    ctx.set_region_results(false_rid, &[fv]);
    ctx.cur_region = mf.cur_owner;
    let eff_pred = ctx.emit_gamma(
        mf.cur_owner,
        mf.cur_pat_pred,
        &[],
        &[false_rid, mf.cur_guard_rid],
        &bool_f,
        arm.span,
    );
    launch_match_arm(ctx, st, mf, eff_pred, arm, break_levels)
}

fn advance_match_arms(
    ctx: &mut ZirLowerer<'_>,
    st: &mut GenTreeState,
    mut mf: Box<MatchFrame>,
    break_levels: &FastHashMap<StmtId, u32>,
) -> MatchStepOut {
    while mf.idx < mf.arms.len() {
        let arm = mf.arms[mf.idx];
        let owner = ctx.cur_region;
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let pat_pred = match emit_pat_predicate(ctx, arm.pat, mf.scrut, mf.scrut_ty, arm.span) {
            Ok(v) => v,
            Err(e) => {
                let _ = ctx.first_err.get_or_insert(e);
                ctx.emit_const(owner, ConstVal::Bool(false), bool_f, arm.span)
            }
        };
        if let Some(guard_expr) = arm.guard {
            let (guard_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
            ctx.cur_region = guard_rid;
            let mark = ctx.mark_scope();
            bind_arm_pat(ctx, &mf, arm);
            mf.cur_owner = owner;
            mf.cur_pat_pred = pat_pred;
            mf.cur_guard_rid = guard_rid;
            mf.cur_mark = mark;
            mf.phase = MatchPhase::Guard;
            st.frames.push(TreeFrame::Match(mf));
            return MatchStepOut::Yield(TreeStep::EvalExpr(guard_expr));
        }
        mf.cur_owner = owner;
        match launch_match_arm_step(ctx, st, &mut mf, pat_pred, arm, break_levels) {
            Some(child) => {
                st.frames.push(TreeFrame::Match(mf));
                return MatchStepOut::EnterChild(child);
            }
            None => continue,
        }
    }
    close_match_frame(ctx, st, *mf);
    MatchStepOut::Popped
}

fn launch_match_arm(
    ctx: &mut ZirLowerer<'_>,
    st: &mut GenTreeState,
    mut mf: Box<MatchFrame>,
    pred: ValueId,
    arm: MatchArm,
    break_levels: &FastHashMap<StmtId, u32>,
) -> MatchStepOut {
    if let Some(child) = launch_match_arm_step(ctx, st, &mut mf, pred, arm, break_levels) {
        st.frames.push(TreeFrame::Match(mf));
        return MatchStepOut::EnterChild(child);
    }
    advance_match_arms(ctx, st, mf, break_levels)
}

fn launch_match_arm_step(
    ctx: &mut ZirLowerer<'_>,
    st: &mut GenTreeState,
    mf: &mut MatchFrame,
    pred: ValueId,
    arm: MatchArm,
    break_levels: &FastHashMap<StmtId, u32>,
) -> Option<ExprId> {
    let (then_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (else_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    mf.pending_gammas
        .push((mf.cur_owner, pred, else_rid, then_rid));
    mf.idx += 1;
    if !st.subtree_active(ctx.ast, ctx.interner, break_levels, arm.body) {
        let dv = st.default_vals(ctx, then_rid, &mf.entry_vals);
        ctx.set_region_results(then_rid, &dv);
        ctx.cur_region = else_rid;
        return None;
    }
    ctx.cur_region = then_rid;
    mf.cur_mark = ctx.mark_scope();
    bind_arm_pat(ctx, mf, arm);
    st.cur_vals = mf.entry_vals.clone();
    mf.phase = MatchPhase::ArmBody;
    Some(arm.body)
}

fn bind_arm_pat(ctx: &mut ZirLowerer<'_>, mf: &MatchFrame, arm: MatchArm) {
    if let Err(e) = bind_pat_value(ctx, arm.pat, mf.scrut, mf.scrut_ty, arm.span) {
        let _ = ctx.first_err.get_or_insert(e);
    }
}

fn close_match_frame(ctx: &mut ZirLowerer<'_>, st: &mut GenTreeState, mut mf: MatchFrame) {
    let mut cur = st.default_vals(ctx, ctx.cur_region, &mf.entry_vals);
    let facts = st.res_facts();
    while let Some((owner, pred, else_rid, then_rid)) = mf.pending_gammas.pop() {
        ctx.set_region_results(else_rid, &cur);
        ctx.cur_region = owner;
        cur = emit_gamma_multi(ctx, owner, pred, &[else_rid, then_rid], &facts, st.span);
    }
    ctx.rollback_scope(mf.entry_mark);
    ctx.cur_region = mf.parent;
    st.cur_vals = cur;
}

pub(crate) fn commit_primed_val(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    gv_idx: usize,
    primed_sym: Option<SymId>,
    span: Span,
    val: ValueId,
) {
    if gv_idx < st.next_gen_vals.len() {
        st.next_gen_vals[gv_idx] = val;
    }
    if gv_idx < st.computed_primed.len() {
        st.computed_primed[gv_idx] = true;
    }
    if let Some(ps) = primed_sym {
        if let Some(&def_id) = ctx.binder_defs.get(&(ps, st.span)) {
            ctx.bind_local(def_id, Some(ps), val);
        }
        if span != st.span
            && let Some(&def_id) = ctx.binder_defs.get(&(ps, span))
        {
            ctx.bind_local(def_id, Some(ps), val);
        }
    }
    if let Some(base) = st.primed_buf_base {
        st.cur_locals_buf = emit_array_set(
            ctx,
            st.cur_reg,
            st.cur_locals_buf,
            base + gv_idx,
            val,
            &st.locals_state_fact,
            st.span,
        );
    }
}

pub(crate) fn build_loop_state_facts(
    ctx: &ZirLowerer<'_>,
    plan: &GenLoopPlan,
    skipped_atom: SymId,
    oob_atom: SymId,
    need_local_slots: bool,
    bare_fact: Option<&EdgeFact>,
    include_primed_slots: bool,
) -> (Vec<EdgeFact>, Vec<EdgeFact>, EdgeFact, EdgeFact) {
    let gen_facts: Vec<EdgeFact> = plan
        .gen_vars
        .iter()
        .map(|gv| lower_type_to_edge_fact(&ctx.typed.arena, gv.ty))
        .collect();
    let local_facts: Vec<EdgeFact> = plan
        .step_locals
        .iter()
        .map(|sl| lower_type_to_edge_fact(&ctx.typed.arena, sl.result_ty))
        .collect();
    let gen_state_fact = dedup_array_fact(gen_facts.iter().map(|f| f.ty.clone()));
    let has_local_slots = need_local_slots && !local_facts.is_empty();
    let locals_state_fact = if !has_local_slots && bare_fact.is_none() && !include_primed_slots {
        EdgeFact::typed(ZirType::Unit)
    } else {
        let extra = [
            ZirType::Atom(Some(skipped_atom)),
            ZirType::Atom(Some(oob_atom)),
        ];
        dedup_array_fact(
            has_local_slots
                .then(|| local_facts.iter().map(|f| f.ty.clone()))
                .into_iter()
                .flatten()
                .chain(bare_fact.map(|f| f.ty.clone()))
                .chain(
                    include_primed_slots
                        .then(|| gen_facts.iter().map(|f| f.ty.clone()))
                        .into_iter()
                        .flatten(),
                )
                .chain(extra),
        )
    };
    (gen_facts, local_facts, gen_state_fact, locals_state_fact)
}

pub(crate) fn bind_completed_local_slot(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    slot: usize,
    vals: &mut Vec<ValueId>,
) {
    let raw = pop_val(vals);
    if let Some(pos) = st.parsed.step_local_by_slot.get(slot).copied().flatten() {
        let stmt = &st.parsed.step_local_stmts[pos];
        if let StepLocalKind::Bind { value, proj } = stmt.kind
            && !matches!(proj, LoopBindProj::Whole)
        {
            st.shared_rhs_cache.insert((st.cur_reg, value), raw);
        }
    }
    bind_completed_local_val(ctx, st, slot, raw);
}

pub(crate) fn bind_completed_local_val(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    slot: usize,
    raw: ValueId,
) {
    let val = if let Some(pos) = st.parsed.step_local_by_slot.get(slot).copied().flatten() {
        let stmt = &st.parsed.step_local_stmts[pos];
        let proj = match stmt.kind {
            StepLocalKind::Bind { proj, .. } => proj,
            StepLocalKind::Indexed { .. } => LoopBindProj::Whole,
        };
        let fact = st
            .plan
            .step_locals
            .get(slot)
            .map_or_else(EdgeFact::unknown, |sl| {
                lower_type_to_edge_fact(&ctx.typed.arena, sl.base_ty)
            });
        let projected = project_zir_loop_val(ctx, st.cur_reg, raw, proj, fact, stmt.span);
        if let Some(&def_id) = ctx.binder_defs.get(&(stmt.name, stmt.span)) {
            ctx.bind_local(def_id, Some(stmt.name), projected);
        }
        projected
    } else {
        raw
    };
    if st.has_barriers || st.plan.step_locals.get(slot).is_some_and(|sl| !sl.local) {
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
    if slot < st.computed_locals.len() {
        st.computed_locals[slot] = true;
    }
}
