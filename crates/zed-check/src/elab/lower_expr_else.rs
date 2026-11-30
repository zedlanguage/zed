//! Failure-atom `ElseHandle` and pattern `Match` lowering helpers for [`ZirLowerer`].

use std::collections::BTreeSet;

use zed_intern::SymId;
use zed_resolve::Resolution;
use zed_span::Span;
use zed_syntax::ast::{ElseArm as AstElseArm, ExprId, MatchArm as AstMatchArm, PatId};
use zed_types::{TypeArena, TypeId, TypeNode};
use zed_zir::{
    ConstVal, EdgeFact, ElseArm as ZirElseArm, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirType,
};

use crate::elab::ElabError;
use crate::elab::lower_expr_call::collect_pat_atoms;
use crate::elab::lower_expr_pat::emit_pat_predicate;
use crate::elab::lower_expr_pat_bind::bind_pat_value;
use crate::elab::lower_expr_step::{
    ElseBuildState, LowerStep, MatchBuildState, MatchGuardState, PendingElseTag, ScopeMark,
    ZirLowerer, pop_val,
};
use crate::failure::{ElsePatKind, classify_else_pat};

pub(crate) fn step_else_or_match(
    ctx: &mut ZirLowerer<'_>,
    step: LowerStep,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    match step {
        LowerStep::EnterElse {
            base,
            arms,
            out_fact,
            span,
        } => enter_else(ctx, base, arms, out_fact, span, work),
        LowerStep::StepElse(st) => step_else(ctx, st, work, vals),
        LowerStep::EnterMatch {
            scrutinee,
            arms,
            out_fact,
            span,
        } => enter_match(ctx, scrutinee, arms, out_fact, span, work),
        LowerStep::StepMatch(st) => step_match(ctx, st, work, vals),
        LowerStep::AfterMatchGuard(gs) => after_match_guard(ctx, *gs, work, vals),
        _ => Ok(()),
    }
}

fn enter_else(
    ctx: &mut ZirLowerer<'_>,
    base: ExprId,
    arms: Vec<AstElseArm>,
    out_fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let parent = ctx.cur_region;
    let body_mark = ctx.mark_scope();
    let base_ty = ctx.typed.expr_type(base).unwrap_or(ctx.typed.arena.any);
    let (body_rid, _) = ctx.create_region(RegionKind::ElseBody, &[]);
    ctx.cur_region = body_rid;
    let st = ElseBuildState {
        parent,
        body_rid,
        body_mark,
        base_ty,
        base_done: false,
        arms,
        pending_tags: Vec::new(),
        arm_idx: 0,
        seen_atoms: BTreeSet::new(),
        zir_arms: Vec::new(),
        default_arm: None,
        active_handler: None,
        out_fact,
        span,
    };
    work.push(LowerStep::StepElse(st));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    work.push(LowerStep::EnterExpr(base));
    Ok(())
}

fn step_else(
    ctx: &mut ZirLowerer<'_>,
    mut st: ElseBuildState,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    finish_active_else_part(ctx, &mut st, vals);
    if let Some(pending) = st.pending_tags.pop() {
        launch_tag_handler(
            ctx,
            st,
            pending.tag,
            &pending.payload_binders,
            pending.body,
            work,
        );
        return Ok(());
    }
    while st.arm_idx < st.arms.len() {
        let arm = st.arms[st.arm_idx];
        st.arm_idx += 1;
        match classify_else_pat(ctx.ast, arm.pat) {
            ElsePatKind::Tags {
                tags,
                payload_binders,
            } => {
                let fresh = collect_pat_atoms(&mut st.seen_atoms, &tags);
                for tag in fresh.into_iter().rev() {
                    st.pending_tags.push(PendingElseTag {
                        tag,
                        payload_binders: payload_binders.clone(),
                        body: arm.body,
                    });
                }
                if let Some(pending) = st.pending_tags.pop() {
                    launch_tag_handler(
                        ctx,
                        st,
                        pending.tag,
                        &pending.payload_binders,
                        pending.body,
                        work,
                    );
                    return Ok(());
                }
            }
            ElsePatKind::CatchAll { binder } if st.default_arm.is_none() => {
                launch_default_handler(ctx, st, binder, arm.body, work);
                return Ok(());
            }
            ElsePatKind::CatchAll { .. } | ElsePatKind::Invalid { .. } => {}
        }
    }
    ctx.cur_region = st.parent;
    let out = ctx.emit_else_handle(
        st.parent,
        st.body_rid,
        &st.zir_arms,
        st.default_arm,
        &[],
        &st.out_fact,
        st.span,
    );
    vals.push(out);
    Ok(())
}

fn finish_active_else_part(
    ctx: &mut ZirLowerer<'_>,
    st: &mut ElseBuildState,
    vals: &mut Vec<ValueId>,
) {
    if let Some((h_rid, tag_opt, mark)) = st.active_handler.take() {
        let h_val = pop_val(vals);
        ctx.set_region_results(h_rid, &[h_val]);
        ctx.rollback_scope(mark);
        match tag_opt {
            Some(atom) => st.zir_arms.push(ZirElseArm {
                atom,
                handler: h_rid,
            }),
            None => st.default_arm = Some(h_rid),
        }
    } else if !st.base_done {
        let base_val = pop_val(vals);
        ctx.set_region_results(st.body_rid, &[base_val]);
        ctx.rollback_scope(st.body_mark);
        st.base_done = true;
    }
}

fn launch_tag_handler(
    ctx: &mut ZirLowerer<'_>,
    mut st: ElseBuildState,
    tag: SymId,
    payload_binders: &[(PatId, SymId)],
    body_expr: ExprId,
    work: &mut Vec<LowerStep>,
) {
    let has_payload = payload_binders.iter().any(|&(_, t)| t == tag);
    let payloadless =
        !has_payload && tag_is_statically_payloadless(&ctx.typed.arena, st.base_ty, tag);
    let atom_fact = EdgeFact::typed(if payloadless {
        ZirType::Atom(Some(tag))
    } else {
        ZirType::Atom(None)
    });
    let (h_rid, h_params) =
        ctx.create_region(RegionKind::ElseHandler, &[ParamSpec::new(atom_fact)]);
    ctx.cur_region = h_rid;
    let mark = ctx.mark_scope();
    let matching: Vec<PatId> = payload_binders
        .iter()
        .filter_map(|&(pid, t)| (t == tag).then_some(pid))
        .collect();
    bind_else_payloads(ctx, h_params[0], &matching, st.span);
    st.active_handler = Some((h_rid, Some(tag), mark));
    work.push(LowerStep::StepElse(st));
    work.push(LowerStep::EnterExpr(body_expr));
}

fn tag_is_statically_payloadless(arena: &TypeArena, root: TypeId, target: SymId) -> bool {
    let mut stack = vec![root];
    let mut seen_bare = false;
    while let Some(id) = stack.pop() {
        match arena.get(id) {
            Some(TypeNode::Atom(tag)) if *tag == target => seen_bare = true,
            Some(TypeNode::AtomPayload { tag, .. }) if *tag == target => return false,
            Some(TypeNode::AnyAtom | TypeNode::Any | TypeNode::Neg(_)) => return false,
            Some(TypeNode::Union(items) | TypeNode::Inter(items)) => {
                stack.extend(items.iter().copied());
            }
            Some(TypeNode::Diff(lhs, _)) => stack.push(*lhs),
            _ => {}
        }
    }
    seen_bare
}

fn launch_default_handler(
    ctx: &mut ZirLowerer<'_>,
    mut st: ElseBuildState,
    binder: Option<(PatId, SymId)>,
    body_expr: ExprId,
    work: &mut Vec<LowerStep>,
) {
    let atom_fact = EdgeFact::typed(ZirType::Atom(None));
    let (def_rid, d_params) =
        ctx.create_region(RegionKind::ElseHandler, &[ParamSpec::new(atom_fact)]);
    ctx.cur_region = def_rid;
    let mark = ctx.mark_scope();
    if let Some((pid, sym)) = binder
        && let Some(Resolution::Single(def_id)) = ctx.resolved.pat_resolution(pid)
    {
        ctx.bind_local(*def_id, Some(sym), d_params[0]);
    }
    st.active_handler = Some((def_rid, None, mark));
    work.push(LowerStep::StepElse(st));
    work.push(LowerStep::EnterExpr(body_expr));
}

fn bind_else_payloads(
    ctx: &mut ZirLowerer<'_>,
    atom_param: ValueId,
    matching: &[PatId],
    span: Span,
) {
    if matching.is_empty() {
        return;
    }
    let payload = ctx.emit_prim(
        ctx.cur_region,
        PrimOp::AtomPayload,
        &[atom_param],
        EdgeFact::unknown(),
        span,
    );
    let any_ty = ctx.typed.arena.any;
    if matching.len() == 1 {
        let _ = bind_pat_value(ctx, matching[0], payload, any_ty, span);
    } else {
        for (i, &pid) in matching.iter().enumerate() {
            let idx = u32::try_from(i).unwrap_or(u32::MAX);
            let elem = ctx.emit_prim(
                ctx.cur_region,
                PrimOp::TupleGet(idx),
                &[payload],
                EdgeFact::unknown(),
                span,
            );
            let _ = bind_pat_value(ctx, pid, elem, any_ty, span);
        }
    }
}

fn enter_match(
    ctx: &mut ZirLowerer<'_>,
    scrutinee: ExprId,
    arms: Vec<AstMatchArm>,
    out_fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let scrutinee_ty = ctx
        .typed
        .expr_type(scrutinee)
        .unwrap_or(ctx.typed.arena.any);
    let st = MatchBuildState {
        parent: ctx.cur_region,
        scrutinee: ValueId(0),
        scrutinee_ty,
        arms,
        idx: 0,
        pending_gammas: Vec::new(),
        active_then: None,
        out_fact,
        span,
    };
    work.push(LowerStep::StepMatch(st));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    work.push(LowerStep::EnterExpr(scrutinee));
    Ok(())
}

fn finish_active_match_arm(
    ctx: &mut ZirLowerer<'_>,
    st: &mut MatchBuildState,
    then_rid: RegionId,
    mark: ScopeMark,
    vals: &mut Vec<ValueId>,
) -> bool {
    let arm_val = pop_val(vals);
    ctx.rollback_scope(mark);
    if st.idx >= st.arms.len() {
        let mut cur_val = arm_val;
        while let Some((owner_rid, pred, else_rid, t_rid)) = st.pending_gammas.pop() {
            ctx.set_region_results(else_rid, &[cur_val]);
            ctx.cur_region = owner_rid;
            cur_val = ctx.emit_gamma(
                owner_rid,
                pred,
                &[],
                &[else_rid, t_rid],
                &st.out_fact,
                st.span,
            );
        }
        ctx.cur_region = st.parent;
        vals.push(cur_val);
        return true;
    }
    ctx.set_region_results(then_rid, &[arm_val]);
    if let Some(&(_, _, else_rid, _)) = st.pending_gammas.last() {
        ctx.cur_region = else_rid;
    }
    false
}

fn step_match(
    ctx: &mut ZirLowerer<'_>,
    mut st: MatchBuildState,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    if let Some((then_rid, mark)) = st.active_then.take() {
        if finish_active_match_arm(ctx, &mut st, then_rid, mark, vals) {
            return Ok(());
        }
    } else if st.idx == 0 {
        st.scrutinee = pop_val(vals);
        if st.arms.is_empty() {
            let u = ctx.emit_const(
                ctx.cur_region,
                ConstVal::Unit,
                EdgeFact::typed(ZirType::Unit),
                st.span,
            );
            vals.push(u);
            return Ok(());
        }
    }

    let arm = st.arms[st.idx];
    let is_last = st.idx + 1 >= st.arms.len();
    st.idx += 1;

    if is_last && arm.guard.is_none() {
        let _ = emit_pat_predicate(ctx, arm.pat, st.scrutinee, st.scrutinee_ty, arm.span)?;
        let mark = ctx.mark_scope();
        bind_pat_value(ctx, arm.pat, st.scrutinee, st.scrutinee_ty, arm.span)?;
        st.active_then = Some((ctx.cur_region, mark));
        work.push(LowerStep::StepMatch(st));
        work.push(LowerStep::EnterExpr(arm.body));
        return Ok(());
    }

    let owner = ctx.cur_region;
    let pat_pred = emit_pat_predicate(ctx, arm.pat, st.scrutinee, st.scrutinee_ty, arm.span)?;
    if let Some(guard_expr) = arm.guard {
        let (guard_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        ctx.cur_region = guard_rid;
        let mark = ctx.mark_scope();
        bind_pat_value(ctx, arm.pat, st.scrutinee, st.scrutinee_ty, arm.span)?;
        work.push(LowerStep::AfterMatchGuard(Box::new(MatchGuardState {
            owner,
            pat_pred,
            guard_rid,
            mark,
            arm,
            st,
        })));
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        work.push(LowerStep::EnterExpr(guard_expr));
        return Ok(());
    }
    launch_match_arm_branch(ctx, st, owner, pat_pred, arm, work)?;
    Ok(())
}

fn after_match_guard(
    ctx: &mut ZirLowerer<'_>,
    gs: MatchGuardState,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let guard_val = pop_val(vals);
    ctx.set_region_results(gs.guard_rid, &[guard_val]);
    ctx.rollback_scope(gs.mark);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (false_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let fv = ctx.emit_const(
        false_rid,
        ConstVal::Bool(false),
        bool_f.clone(),
        gs.arm.span,
    );
    ctx.set_region_results(false_rid, &[fv]);
    ctx.cur_region = gs.owner;
    let eff_pred = ctx.emit_gamma(
        gs.owner,
        gs.pat_pred,
        &[],
        &[false_rid, gs.guard_rid],
        &bool_f,
        gs.arm.span,
    );
    launch_match_arm_branch(ctx, gs.st, gs.owner, eff_pred, gs.arm, work)?;
    Ok(())
}

fn launch_match_arm_branch(
    ctx: &mut ZirLowerer<'_>,
    mut st: MatchBuildState,
    owner: RegionId,
    pred: ValueId,
    arm: AstMatchArm,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let (then_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (else_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    st.pending_gammas.push((owner, pred, else_rid, then_rid));

    ctx.cur_region = then_rid;
    let mark = ctx.mark_scope();
    bind_pat_value(ctx, arm.pat, st.scrutinee, st.scrutinee_ty, arm.span)?;
    st.active_then = Some((then_rid, mark));
    work.push(LowerStep::StepMatch(st));
    work.push(LowerStep::EnterExpr(arm.body));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;

    #[test]
    fn tag_is_statically_payloadless_handles_neg_and_inter_conservatively() {
        let mut interner = Interner::new();
        let mut arena = TypeArena::new();
        let err = interner.intern("err");
        let bare = arena.atom(err);
        let pay = arena.atom_payload(err, arena.str_ty);
        let int_ty = arena.int_ty;
        let pure_u = arena.union([int_ty, bare]);
        assert!(tag_is_statically_payloadless(&arena, pure_u, err));
        let neg_int = arena.neg(int_ty);
        let neg_u = arena.union([bare, neg_int]);
        assert!(!tag_is_statically_payloadless(&arena, neg_u, err));
        let inter_p = arena.inter([pay, arena.any_atom]);
        let inter_u = arena.union([bare, inter_p]);
        assert!(!tag_is_statically_payloadless(&arena, inter_u, err));
    }
}
