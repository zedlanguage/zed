//! Iterative zero-recursion `Expr::For`-with-stops checking, non-key-dependent
//! `*.` mutation rejection, and `U_k` checkpoint computation (`design/03-04 §4.1, §4.4`).

use zed_domains::Interval;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Expr, ExprId, ForGen, StmtId};
use zed_types::{TypeId, TypeNode, unfold_head, without_atoms};

use crate::env::TypeEnv;
use crate::gen_check::boundary_expr::extract_const_range_interval;
use crate::gen_check::checkpoint::{check_break_checkpoint_acyclicity, compute_break_checkpoints};
use crate::gen_check::disjoint_ast::{
    E_GEN_NON_INJECTIVE_MUT_KEY, MASKED_KEY_DEF, MASKED_KEY_SYM, find_non_injective_mut_calls,
};
use crate::gen_check::flow::analyze_loop_flow;
use crate::gen_check::loop_check::{check_loop_guards, validate_guard_bool};
use crate::gen_check::presburger::{ClosedFormLen, StepCountKind, StepCountPlan};
use crate::gen_check::state::{ActiveLoopCtx, ForBodyState, ForInitState, GenFrame};
use crate::gen_check::{
    E_GEN_NON_DISJOINT_MUT, GenLoopPlan, emit_gen_error, emit_gen_error_with_note,
};
use crate::infer::{CallableFrame, CheckInputs, CheckMode, Step, record};

/// Phase 1 of `Expr::For`: schedules all generator iterator expressions.
#[expect(
    clippy::too_many_arguments,
    reason = "for-loop entry threads generator clauses, optional where guard, body, and worklist"
)]
pub(crate) fn enter_for_expr(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    gens: &[ForGen],
    guard: Option<ExprId>,
    body: ExprId,
    span: Span,
    work: &mut Vec<Step>,
) {
    let summary = super::dot_loop::loop_summary(inputs.ast, inputs.interner, id);
    let resume_at = work.len();
    env.gen_plans.frames.push(GenFrame::AfterForIters {
        resume_at,
        state: Box::new(ForInitState {
            id,
            gens: gens.to_vec(),
            guard,
            body,
            span,
            summary,
        }),
    });
    for g in gens.iter().rev() {
        work.push(Step::EnterExpr {
            id: g.iter,
            mode: CheckMode::Synth,
        });
    }
}

/// Phase 2 of `Expr::For`: binds loop keys, opens `For` loop context, and
/// schedules `where` guard, `while` guards, body, and `until` guards.
pub(crate) fn finish_for_iters(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &[CallableFrame],
    state: ForInitState,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    let start = vals.len().saturating_sub(state.gens.len());
    let iter_tys: Vec<TypeId> = vals.drain(start..).collect();
    let for_mark = env.begin_tx();
    let (bound_keys, domain_may_exceed_one) =
        bind_for_gen_vars(env, inputs, &state.gens, &iter_tys);

    env.gen_plans.active_loops.push(ActiveLoopCtx {
        is_loop: false,
        loop_name: None,
        callable_depth: callables.len(),
        frame_ty: env.arena.any_struct,
    });

    let (while_stops, until_stops) = collect_stop_lists(&state.summary);
    let single_gen_iter = (state.gens.len() == 1).then(|| state.gens[0].iter);
    let body = state.body;
    let guard = state.guard;
    let resume_at = work.len();
    env.gen_plans.frames.push(GenFrame::AfterForBody {
        resume_at,
        state: Box::new(ForBodyState {
            id: state.id,
            single_gen_iter,
            bound_keys,
            domain_may_exceed_one,
            guard,
            body,
            span: state.span,
            summary: state.summary,
            while_stops: while_stops.clone(),
            until_stops: until_stops.clone(),
            for_mark,
        }),
    });
    schedule_loop_body_steps(&while_stops, body, &until_stops, work);
    if let Some(gd) = guard {
        work.push(Step::EnterExpr {
            id: gd,
            mode: CheckMode::Synth,
        });
    }
}

fn bind_for_gen_vars(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    gens: &[ForGen],
    iter_tys: &[TypeId],
) -> (Vec<(SymId, Option<DefId>, TypeId)>, bool) {
    let mut bound_keys = Vec::new();
    let mut domain_may_exceed_one = false;
    for (g, &ity) in gens.iter().zip(iter_tys) {
        if domain_expr_may_exceed_one(inputs.ast, inputs.interner, g.iter) {
            domain_may_exceed_one = true;
        }
        let slot_tys = for_binder_types(env, ity, g.binders.len());
        let const_range_ty = (g.binders.len() == 1)
            .then(|| extract_const_range_interval(inputs.ast, inputs.interner, g.iter))
            .flatten()
            .filter(|&(lo, hi)| lo <= hi)
            .map(|(lo, hi)| env.arena.int_interval(Interval::from_i64(lo, hi)));
        for (b, &bty) in g.binders.iter().zip(&slot_tys) {
            let eff_ty = const_range_ty.unwrap_or(bty);
            match *b {
                BindTarget::Name(sym) => {
                    let def_id = env.binder_def(sym, g.span);
                    bound_keys.push((sym, def_id, eff_ty));
                    if let Some(d) = def_id {
                        env.set_def_type(d, bty);
                        env.bind_scope_sym(sym, d);
                    }
                }
                BindTarget::Wild => {
                    bound_keys.push((MASKED_KEY_SYM, Some(MASKED_KEY_DEF), eff_ty));
                }
            }
        }
    }
    (bound_keys, domain_may_exceed_one)
}

pub(crate) type StopList = Vec<(StmtId, ExprId, Span)>;

pub(crate) fn collect_stop_lists(
    summary: &zed_syntax::ast::LoopSyntaxSummary,
) -> (StopList, StopList) {
    let while_stops = summary
        .while_stops()
        .filter_map(|s| s.cond.map(|c| (s.stmt, c, s.span)))
        .collect();
    let until_stops = summary
        .until_stops()
        .filter_map(|s| s.cond.map(|c| (s.stmt, c, s.span)))
        .collect();
    (while_stops, until_stops)
}

pub(crate) fn schedule_loop_body_steps(
    while_stops: &[(StmtId, ExprId, Span)],
    body: ExprId,
    until_stops: &[(StmtId, ExprId, Span)],
    work: &mut Vec<Step>,
) {
    for &(_, cond, _) in until_stops.iter().rev() {
        work.push(Step::EnterExpr {
            id: cond,
            mode: CheckMode::Synth,
        });
    }
    work.push(Step::EnterExpr {
        id: body,
        mode: CheckMode::Synth,
    });
    for &(_, cond, _) in while_stops.iter().rev() {
        work.push(Step::EnterExpr {
            id: cond,
            mode: CheckMode::Synth,
        });
    }
}

/// Phase 3 of `Expr::For`: checks stops/checkpoints, rejects non-key-dependent
/// `*.` calls over domains of size `> 1`, and synthesizes `[body_ty] | guard_atoms`.
pub(crate) fn finish_for_body(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    state: ForBodyState,
    vals: &mut Vec<TypeId>,
) {
    let u_start = vals.len().saturating_sub(state.until_stops.len());
    let until_tys: Vec<TypeId> = vals.drain(u_start..).collect();
    let mut body_ty = vals.pop().unwrap_or(env.arena.unit);
    if let Some((_, _, user_arms)) =
        zed_syntax::split_where_match_body(inputs.ast, inputs.interner, state.body)
    {
        body_ty =
            crate::coll_part_win::strip_where_match_skip(&mut env.arena, inputs.interner, body_ty);
        if user_arms.is_empty() || body_ty == env.arena.never {
            env.diags.push(zed_diag::DiagDoc::warning(
                "W_WHERE_MATCH_EMPTY",
                state.span,
                "`for ... where match` has no matching arms and always yields `[]`",
            ));
        }
    }
    let w_start = vals.len().saturating_sub(state.while_stops.len());
    let while_tys: Vec<TypeId> = vals.drain(w_start..).collect();
    let where_ty = state.guard.and_then(|_| vals.pop());

    let (guards, mut guard_atoms) = check_loop_guards(
        env,
        &state.while_stops,
        &while_tys,
        &state.until_stops,
        &until_tys,
    );
    if let Some(wt) = where_ty {
        let w_span = state
            .guard
            .and_then(|g| inputs.ast.expr_span(g))
            .unwrap_or(state.span);
        let w_atoms = validate_guard_bool(env, wt, w_span, "`for` `where` guard must be `bool`");
        if w_atoms != env.arena.never {
            guard_atoms = env.arena.union([guard_atoms, w_atoms]);
        }
    }

    if state.domain_may_exceed_one {
        report_for_non_injective_muts(env, inputs, state.body, &state.bound_keys);
    }

    let flow = analyze_loop_flow(
        inputs.ast,
        inputs.interner,
        &state.summary,
        state.body,
        None,
        false,
    );
    let checkpoints = compute_break_checkpoints(&flow.break_dag);
    check_break_checkpoint_acyclicity(env, &checkpoints, &flow.break_dag, state.span);
    let _ = env.gen_plans.active_loops.pop();
    env.rollback_branch_narrowings(state.for_mark);

    let result_ty = record_for_plan(
        env,
        inputs,
        &state,
        body_ty,
        guards,
        checkpoints,
        guard_atoms,
    );
    record(env, state.id, result_ty, vals);
}

fn report_for_non_injective_muts(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    body: ExprId,
    bound_keys: &[(SymId, Option<DefId>, TypeId)],
) {
    for v in find_non_injective_mut_calls(env, inputs, body, bound_keys) {
        if v.unindexed {
            emit_gen_error(
                env,
                E_GEN_NON_DISJOINT_MUT,
                v.span,
                "mutating `*.` call inside `for` does not depend on the loop key (concurrent write collision)".to_owned(),
            );
        } else {
            emit_gen_error_with_note(
                env,
                E_GEN_NON_INJECTIVE_MUT_KEY,
                v.span,
                format!("mutating `*.` call inside `for` has non-injective key map: {}", v.reason),
                "use an injective key map (identity, affine `a*i + b`, monotone, bit-swizzle, or `@injective`) or declare `with reducer(...)`".to_owned(),
            );
        }
    }
}

fn record_for_plan(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    state: &ForBodyState,
    body_ty: TypeId,
    guards: Vec<crate::gen_check::GuardPlan>,
    checkpoints: crate::gen_check::BreakCheckpointPlan,
    guard_atoms: TypeId,
) -> TypeId {
    let arr_ty = env.arena.array(body_ty);
    let mut result_ty = if guard_atoms != env.arena.never {
        env.arena.union([arr_ty, guard_atoms])
    } else {
        arr_ty
    };
    let step_count = build_for_step_count(inputs, state);
    env.gen_plans.loops.insert(
        state.id,
        GenLoopPlan {
            expr: state.id,
            is_loop: false,
            step_var: None,
            loop_name: None,
            gen_vars: Vec::new(),
            step_locals: Vec::new(),
            guards,
            checkpoints,
            step_count,
            frame_ty: body_ty,
            result_ty,
            demanded_bound: None,
            guard_atoms,
        },
    );
    if env.config.enforce_uniform_blocks {
        crate::block_check::finish_for_uniform(env, state.id, state.body, &mut result_ty);
    }
    result_ty
}

fn build_for_step_count(inputs: &CheckInputs<'_>, state: &ForBodyState) -> StepCountPlan {
    if !state.summary.has_stops()
        && state.guard.is_none()
        && let Some(iter) = state.single_gen_iter
    {
        if let Some((lo, hi)) = extract_const_range_interval(inputs.ast, inputs.interner, iter) {
            if hi < lo {
                return StepCountPlan {
                    kind: StepCountKind::Presburger(ClosedFormLen::ExactConst(0)),
                    has_upper_bound: true,
                    may_be_zero: true,
                    exact_const: Some(0),
                };
            }
            if let Ok(len) = u64::try_from(i128::from(hi) - i128::from(lo) + 1) {
                return StepCountPlan {
                    kind: StepCountKind::Presburger(ClosedFormLen::ExactConst(len)),
                    has_upper_bound: true,
                    may_be_zero: len == 0,
                    exact_const: Some(len),
                };
            }
            return StepCountPlan {
                kind: StepCountKind::Presburger(ClosedFormLen::DomainLen(iter)),
                has_upper_bound: true,
                may_be_zero: false,
                exact_const: None,
            };
        }
        if let Some(Expr::Array(items)) = inputs.ast.expr(iter) {
            let len = items.len() as u64;
            return StepCountPlan {
                kind: StepCountKind::Presburger(ClosedFormLen::ExactConst(len)),
                has_upper_bound: true,
                may_be_zero: len == 0,
                exact_const: Some(len),
            };
        }
        return StepCountPlan {
            kind: StepCountKind::Presburger(ClosedFormLen::DomainLen(iter)),
            has_upper_bound: true,
            may_be_zero: true,
            exact_const: None,
        };
    }
    StepCountPlan {
        kind: StepCountKind::RuntimeTested,
        has_upper_bound: true,
        may_be_zero: true,
        exact_const: None,
    }
}

fn domain_expr_may_exceed_one(arena: &AstArena, interner: &Interner, iter: ExprId) -> bool {
    if let Some((lo, hi)) = extract_const_range_interval(arena, interner, iter) {
        return hi.saturating_sub(lo) >= 1;
    }
    if let Some(Expr::Array(items)) = arena.expr(iter) {
        return items.len() > 1;
    }
    true
}

fn for_binder_types(env: &mut TypeEnv, iter_ty: TypeId, binder_count: usize) -> Vec<TypeId> {
    if binder_count == 0 {
        return Vec::new();
    }
    let raw_pure = without_atoms(&mut env.arena, iter_ty);
    if binder_count == 1 {
        return vec![iter_value_type(env, raw_pure)];
    }
    let mut out = Vec::with_capacity(binder_count);
    let mut cur = raw_pure;
    for _ in 0..(binder_count - 1) {
        let (k_ty, next_ty) = peel_iter_key_value(env, cur);
        out.push(k_ty);
        cur = next_ty;
    }
    out.push(cur);
    out
}

fn normalize_iter_head(env: &mut TypeEnv, ty: TypeId) -> TypeId {
    let unfolded = unfold_head(&mut env.arena, ty).unwrap_or(ty);
    crate::remap::join_morphism_union(&mut env.arena, unfolded).unwrap_or(unfolded)
}

fn iter_value_type(env: &mut TypeEnv, raw_ty: TypeId) -> TypeId {
    let mut stack = vec![normalize_iter_head(env, raw_ty)];
    let mut parts = Vec::new();
    while let Some(cur) = stack.pop() {
        let norm = normalize_iter_head(env, cur);
        match env.arena.get(norm).cloned() {
            Some(
                TypeNode::Array { elem, .. } | TypeNode::Set(elem) | TypeNode::Range { elem, .. },
            ) => parts.push(elem),
            Some(TypeNode::Morphism { val, .. }) => parts.push(val),
            Some(TypeNode::Bytes) => parts.push(env.arena.int_interval(Interval::from_i64(0, 255))),
            Some(TypeNode::Union(members)) => stack.extend(members.iter().copied()),
            Some(TypeNode::Any) => return env.arena.any,
            Some(TypeNode::Never) => {}
            _ => parts.push(env.arena.int_ty),
        }
    }
    if parts.is_empty() {
        env.arena.never
    } else {
        env.arena.union(parts)
    }
}

fn peel_iter_key_value(env: &mut TypeEnv, raw_ty: TypeId) -> (TypeId, TypeId) {
    let non_neg = env.arena.int_interval(Interval::at_least(Int::zero()));
    let mut stack = vec![normalize_iter_head(env, raw_ty)];
    let mut keys = Vec::new();
    let mut vals = Vec::new();
    while let Some(cur) = stack.pop() {
        let norm = normalize_iter_head(env, cur);
        match env.arena.get(norm).cloned() {
            Some(TypeNode::Morphism {
                permission, val, ..
            }) => {
                keys.push(permission);
                vals.push(val);
            }
            Some(TypeNode::Array { elem, .. } | TypeNode::Range { elem, .. }) => {
                keys.push(non_neg);
                vals.push(elem);
            }
            Some(TypeNode::Set(elem)) => {
                keys.push(elem);
                vals.push(elem);
            }
            Some(TypeNode::Bytes) => {
                keys.push(non_neg);
                vals.push(env.arena.int_interval(Interval::from_i64(0, 255)));
            }
            Some(TypeNode::Union(members)) => stack.extend(members.iter().copied()),
            Some(TypeNode::Any) => return (env.arena.any, env.arena.any),
            Some(TypeNode::Never) => {}
            _ => {
                keys.push(env.arena.int_ty);
                vals.push(env.arena.int_ty);
            }
        }
    }
    let key_ty = if keys.is_empty() {
        env.arena.never
    } else {
        env.arena.union(keys)
    };
    let val_ty = if vals.is_empty() {
        env.arena.never
    } else {
        env.arena.union(vals)
    };
    (key_ty, val_ty)
}
