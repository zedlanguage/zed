//! Exhaustiveness, unreachable-arm, guard checking, and occurrence-narrowing
//! driver for `match` expressions (`R2-02` `exhaust`).

#![forbid(unsafe_code)]

use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{ExprId, MatchArm};
use zed_types::{
    ArmCheckOutcome, Carrier, MatchTracker, PatArena, TypeArena, TypeId, extract_atoms,
    format_witness, is_subtype, without_atoms,
};

use crate::diag::{
    match_guard_not_bool_diag, non_exhaustive_match_diag, refusal_diag, unreachable_match_arm_diag,
};
use crate::effects::DeadBranchReason;
use crate::env::TypeEnv;
use crate::infer::{CheckInputs, CheckMode};
use crate::infer_step::Step;
use crate::match_bind::bind_and_collect_or_sites;
use crate::match_or::check_arm_or_sites;
use crate::match_pat::lower_ast_pat;
use crate::match_repairs::{synthesize_non_exhaustive_repairs, synthesize_unreachable_arm_repairs};
use crate::match_sound::check_arm_pat_soundness;
use crate::narrow::{narrow_condition, resolve_single_var};
use crate::tx::TxMark;

/// Persistent iterative state for checking a single `Expr::Match`.
pub(crate) struct MatchCheckState {
    pub(crate) id: ExprId,
    pub(crate) scrutinee_expr: ExprId,
    pub(crate) scrutinee_ty: TypeId,
    pub(crate) scrutinee_var: Option<DefId>,
    pub(crate) arms: Vec<MatchArm>,
    pub(crate) idx: usize,
    pub(crate) arm_tys: Vec<TypeId>,
    pub(crate) reachable_arms: Vec<ExprId>,
    pub(crate) mode: CheckMode,
    pub(crate) pats: PatArena,
    pub(crate) tracker: MatchTracker,
    pub(crate) current_arm_reachable: bool,
}

/// Initializes [`MatchCheckState`] after the scrutinee expression has been typed.
#[expect(
    clippy::too_many_arguments,
    reason = "match initialization unpacks the scrutinee expr/type, arms, mode, and worklist"
)]
pub(crate) fn start_match(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    scrutinee_expr: ExprId,
    scrutinee_ty: TypeId,
    arms: Vec<MatchArm>,
    mode: CheckMode,
    work: &mut Vec<Step>,
) {
    let span = inputs.ast.expr_span(id).unwrap_or_else(Span::synthetic);
    let _ =
        crate::keypath_check::check_origin_not_matched(env, inputs.interner, scrutinee_ty, span);
    let tracker = match MatchTracker::new(&mut env.arena, scrutinee_ty) {
        Ok(t) => t,
        Err(refusal) => {
            env.push_diag(refusal_diag(span, &refusal));
            MatchTracker::empty(&env.arena)
        }
    };
    let scrutinee_var = resolve_single_var(inputs.ast, inputs.resolved, scrutinee_expr);
    work.push(Step::NextMatchArm(Box::new(MatchCheckState {
        id,
        scrutinee_expr,
        scrutinee_ty,
        scrutinee_var,
        arms,
        idx: 0,
        arm_tys: Vec::new(),
        reachable_arms: Vec::new(),
        mode,
        pats: PatArena::new(),
        tracker,
        current_arm_reachable: true,
    })));
}

/// Checks one `match` arm (pattern lowering, reachability, narrowing, `L2.7b`
/// or-pattern checks, guard & body scheduling) or finalizes exhaustiveness.
pub(crate) fn step_next_match_arm(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    mut st: MatchCheckState,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    if st.idx >= st.arms.len() {
        finish_match(env, inputs, st, vals);
        return;
    }
    let arm = st.arms[st.idx];
    let snap = if pat_has_or(inputs.ast, arm.pat) {
        Some(st.tracker.snapshot(&mut env.arena))
    } else {
        None
    };
    let lowered = lower_ast_pat(env, inputs, &mut st.pats, arm.pat, st.scrutinee_ty);
    check_arm_pat_soundness(env, inputs, &st.tracker, &st.pats, &lowered, arm.pat);
    let outcome = match st.tracker.check_arm(
        &mut env.arena,
        &st.pats,
        st.idx,
        lowered.root,
        arm.guard.is_some(),
    ) {
        Ok(o) => o,
        Err(refusal) => {
            env.push_diag(refusal_diag(arm.span, &refusal));
            ArmCheckOutcome {
                matched_ty: st.scrutinee_ty,
                reachable: true,
                covering_arms: Vec::new(),
            }
        }
    };

    sync_arm_dead_state(env, inputs, &st, arm, &outcome);

    let mark = env.begin_tx();
    if !outcome.reachable {
        env.mark_unreachable();
    }
    let bind_ty = if outcome.reachable {
        outcome.matched_ty
    } else {
        st.scrutinee_ty
    };
    if outcome.reachable
        && let Some(var_def) = st.scrutinee_var
    {
        env.set_narrowed(var_def, outcome.matched_ty);
    }
    let or_sites = bind_and_collect_or_sites(env, inputs, &st.pats, &lowered, arm.pat, bind_ty);
    crate::member_res::record_match_pat_origin(env, inputs, arm.pat, st.scrutinee_expr);
    if outcome.reachable
        && let Some(ref s) = snap
    {
        check_arm_or_sites(env, inputs, &st.pats, s, &lowered, arm, &or_sites);
    }

    st.current_arm_reachable = outcome.reachable;
    crate::arrow_names::expr_shapes::forward_expected_shape(env, st.id, arm.body);
    schedule_arm_eval(st, arm, mark, work);
}

fn sync_arm_dead_state(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    st: &MatchCheckState,
    arm: MatchArm,
    outcome: &ArmCheckOutcome,
) {
    if !outcome.reachable {
        report_unreachable_arm(env, inputs, &st.arms, arm, &outcome.covering_arms);
        let guard = Some(st.scrutinee_expr);
        env.record_dead_branch(arm.body, DeadBranchReason::MatchArmUnreachable, guard);
        if let Some(g) = arm.guard {
            env.record_dead_branch(g, DeadBranchReason::MatchArmUnreachable, guard);
        }
    } else if !env.unreachable {
        env.clear_dead_branch(arm.body);
        if let Some(g) = arm.guard {
            env.clear_dead_branch(g);
        }
    }
}

fn report_unreachable_arm(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    arms: &[MatchArm],
    arm: MatchArm,
    covering_arms: &[usize],
) {
    let covering: Vec<(Span, String)> = covering_arms
        .iter()
        .filter_map(|&ci| arms.get(ci).map(|ca| (ca.span, format!("arm #{}", ci + 1))))
        .collect();
    let repairs = synthesize_unreachable_arm_repairs(inputs.source, arm.span);
    env.push_diag(unreachable_match_arm_diag(
        arm.span,
        "match arm",
        &covering,
        repairs,
    ));
}

fn schedule_arm_eval(st: MatchCheckState, arm: MatchArm, mark: TxMark, work: &mut Vec<Step>) {
    let mode = st.mode;
    work.push(Step::AfterMatchArm {
        state: Box::new(st),
        mark,
    });
    if let Some(guard_expr) = arm.guard {
        work.push(Step::AfterMatchGuard {
            guard_expr,
            arm_body: arm.body,
            mode,
        });
        work.push(Step::EnterExpr {
            id: guard_expr,
            mode: CheckMode::Synth,
        });
    } else {
        work.push(Step::EnterExpr { id: arm.body, mode });
    }
}

/// Validates that a `where` guard has type `bool`, narrows bindings using the
/// guard condition, and schedules the arm body.
pub(crate) fn step_after_match_guard(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    guard_expr: ExprId,
    arm_body: ExprId,
    mode: CheckMode,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    let guard_ty = vals.pop().unwrap_or(env.arena.never);
    let span = inputs
        .ast
        .expr_span(guard_expr)
        .unwrap_or_else(Span::synthetic);
    let is_bool = is_subtype(&env.arena, guard_ty, env.arena.bool_ty).unwrap_or(false);
    if !is_bool {
        env.push_diag(match_guard_not_bool_diag(
            &env.arena,
            inputs.interner,
            span,
            guard_ty,
        ));
    } else {
        let prev_unreach = env.unreachable;
        narrow_condition(
            env,
            inputs.ast,
            inputs.resolved,
            inputs.interner,
            guard_expr,
            true,
        );
        let pure_guard = without_atoms(&mut env.arena, guard_ty);
        let guard_atoms = extract_atoms(&mut env.arena, guard_ty);
        let guard_dead = (env.unreachable && !prev_unreach)
            || pure_guard == env.arena.bool_false
            || (pure_guard == env.arena.never
                && guard_ty != env.arena.never
                && guard_atoms != env.arena.never);
        if guard_dead {
            env.mark_unreachable();
            env.record_dead_branch(
                arm_body,
                DeadBranchReason::MatchArmUnreachable,
                Some(guard_expr),
            );
        } else if !env.unreachable {
            env.clear_dead_branch(arm_body);
        }
    }
    work.push(Step::EnterExpr { id: arm_body, mode });
}

/// Completes one arm, rolls back branch narrowings, and queues the next arm.
pub(crate) fn step_after_match_arm(
    env: &mut TypeEnv,
    mut st: MatchCheckState,
    mark: TxMark,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    let ty = vals.pop().unwrap_or(env.arena.never);
    env.rollback_branch_narrowings(mark);
    let body_dead = st
        .arms
        .get(st.idx)
        .is_some_and(|a| env.effects.dead_branches.is_dead_branch_root(a.body));
    if st.current_arm_reachable && !body_dead {
        st.arm_tys.push(ty);
        if let Some(arm) = st.arms.get(st.idx) {
            st.reachable_arms.push(arm.body);
        }
    }
    st.idx += 1;
    work.push(Step::NextMatchArm(Box::new(st)));
}

fn finish_match(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    st: MatchCheckState,
    vals: &mut Vec<TypeId>,
) {
    let span = inputs.ast.expr_span(st.id).unwrap_or_else(Span::synthetic);
    match st.tracker.is_exhaustive(&mut env.arena) {
        Ok(true) => {}
        Ok(false) => {
            let rem_ty = st.tracker.remaining_type(&mut env.arena);
            let max_w = if is_finite_small_union(&env.arena, rem_ty) {
                3
            } else {
                1
            };
            match st
                .tracker
                .missing_witnesses(&mut env.arena, inputs.interner, max_w)
            {
                Ok(wits) => {
                    let wit_strs: Vec<String> = wits
                        .iter()
                        .map(|w| format_witness(&env.arena, inputs.interner, w))
                        .collect();
                    let expected_ty = match st.mode {
                        CheckMode::Check(exp) => exp,
                        CheckMode::Synth => env.arena.union(st.arm_tys.clone()),
                    };
                    let repairs = synthesize_non_exhaustive_repairs(
                        &env.arena,
                        inputs.source,
                        span,
                        &st.arms,
                        &wit_strs,
                        expected_ty,
                    );
                    let diag = non_exhaustive_match_diag(
                        &env.arena,
                        inputs.interner,
                        span,
                        rem_ty,
                        &wit_strs,
                        repairs,
                    );
                    crate::diag_constraints::push_constrained_diag(env, inputs.interner, diag);
                }
                Err(refusal) => crate::diag_constraints::push_constrained_diag(
                    env,
                    inputs.interner,
                    refusal_diag(span, &refusal),
                ),
            }
        }
        Err(refusal) => crate::diag_constraints::push_constrained_diag(
            env,
            inputs.interner,
            refusal_diag(span, &refusal),
        ),
    }
    if env.config.enforce_uniform_blocks {
        crate::block_check::check_match_uniform_branches(env, inputs, st.id, &st.reachable_arms);
    }
    let res = env.arena.union(st.arm_tys);
    crate::arrow_names::expr_shapes::propagate_match_shape(env, inputs, st.id, &st.reachable_arms);
    env.set_expr_type(st.id, res);
    vals.push(res);
}

fn is_finite_small_union(arena: &TypeArena, ty: TypeId) -> bool {
    let carriers = arena.carriers(ty);
    carriers == Carrier::Atom.mask() || carriers == Carrier::Bool.mask()
}

fn pat_has_or(ast: &zed_syntax::ast::AstArena, root: zed_syntax::ast::PatId) -> bool {
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        let Some(pat) = ast.pat(pid) else {
            continue;
        };
        match pat {
            zed_syntax::ast::Pat::Or(_) => return true,
            zed_syntax::ast::Pat::Tuple(items) | zed_syntax::ast::Pat::List { items, .. } => {
                stack.extend(items.iter().copied());
            }
            zed_syntax::ast::Pat::Atom {
                fields, positional, ..
            } => {
                for f in fields {
                    if let Some(sub) = f.pat {
                        stack.push(sub);
                    }
                }
                stack.extend(positional.iter().copied());
            }
            zed_syntax::ast::Pat::Record(fields) | zed_syntax::ast::Pat::Ctor { fields, .. } => {
                for f in fields {
                    if let Some(sub) = f.pat {
                        stack.push(sub);
                    }
                }
            }
            _ => {}
        }
    }
    false
}
