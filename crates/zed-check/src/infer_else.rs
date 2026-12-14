//! Iterative failure-atom `else` chains, `match` arm checking, and short-circuit
//! `&&`/`||` narrowing steps for [`crate::infer::check_expr_iter`].

#![forbid(unsafe_code)]

use zed_syntax::ast::{BinOp, ElseArm, Expr, ExprId};
use zed_types::{Carrier, TypeArena, TypeId, TypeNode, extract_atoms, is_subtype, without_atoms};

use crate::effects::{DeadBranchReason, is_else_arm_dead};

use crate::env::TypeEnv;
use crate::failure::{ElsePatKind, apply_else_arm_pat, classify_else_pat};
use crate::infer::{CheckInputs, CheckMode, Step, record};
use crate::match_check::{
    start_match, step_after_match_arm, step_after_match_guard, step_next_match_arm,
};
use crate::narrow::narrow_condition;
use crate::narrow_union::check_wildcard_else_union_shadow;
use crate::ops::synth_logical;

pub(crate) fn step_else_and_match(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    step: Step,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    match step {
        Step::FinishStringInterp { id, holes, span } => {
            crate::interp::finish_string_interp(env, inputs, id, &holes, span, vals);
        }
        Step::AfterShortCircuitLhs { .. } | Step::FinishShortCircuit { .. } => {
            step_short_circuit(env, inputs, step, work, vals);
        }
        Step::FinishParBool {
            id,
            op,
            operands,
            span,
        } => crate::effects::finish_par_bool(env, inputs, id, op, &operands, span, vals),
        Step::FinishAnnotated { id } => {
            let ty = vals.pop().unwrap_or(env.arena.never);
            crate::elab::reduce_plan::validate_annotated_fold_policy(env, inputs, id);
            record(env, id, ty, vals);
        }
        Step::EnterElse { .. }
        | Step::AfterElseBase { .. }
        | Step::NextElseArm { .. }
        | Step::AfterElseArm { .. } => step_else(env, inputs, step, work, vals),
        _ => step_match(env, inputs, step, work, vals),
    }
}

fn step_short_circuit(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    step: Step,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    match step {
        Step::AfterShortCircuitLhs {
            id,
            op,
            lhs,
            rhs,
            span,
        } => after_short_circuit_lhs(env, inputs, (id, op, lhs, rhs, span), work, vals),
        Step::FinishShortCircuit {
            id,
            op,
            mark,
            rhs_unreachable,
            span,
        } => finish_short_circuit(env, inputs, (id, op, mark, rhs_unreachable, span), vals),
        _ => {}
    }
}

fn after_short_circuit_lhs(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    info: (ExprId, BinOp, ExprId, ExprId, zed_span::Span),
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    let (id, op, lhs, rhs, span) = info;
    let lhs_ty = vals.pop().unwrap_or(env.arena.never);
    let lhs_atoms = extract_atoms(&mut env.arena, lhs_ty);
    let pure_lhs = without_atoms(&mut env.arena, lhs_ty);
    vals.push(lhs_atoms);
    vals.push(pure_lhs);

    let mark = env.begin_tx();
    let prev_unreach = env.unreachable;
    let truth = op == BinOp::And;
    narrow_condition(
        env,
        inputs.ast,
        inputs.resolved,
        inputs.interner,
        lhs,
        truth,
    );
    let short_circuited = (op == BinOp::And && pure_lhs == env.arena.bool_false)
        || (op == BinOp::Or && pure_lhs == env.arena.bool_true)
        || (pure_lhs == env.arena.never && lhs_atoms != env.arena.never);
    let rhs_unreachable = (env.unreachable && !prev_unreach) || short_circuited;
    if rhs_unreachable {
        env.mark_unreachable();
        env.record_dead_branch(rhs, DeadBranchReason::ShortCircuitPruned, Some(lhs));
    } else if !env.unreachable {
        env.clear_dead_branch(rhs);
    }
    work.push(Step::FinishShortCircuit {
        id,
        op,
        mark,
        rhs_unreachable,
        span,
    });
    work.push(Step::EnterExpr {
        id: rhs,
        mode: CheckMode::Synth,
    });
}

fn finish_short_circuit(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    info: (ExprId, BinOp, crate::tx::TxMark, bool, zed_span::Span),
    vals: &mut Vec<TypeId>,
) {
    let (id, op, mark, rhs_unreachable, span) = info;
    let rhs_ty = vals.pop().unwrap_or(env.arena.never);
    let pure_lhs = vals.pop().unwrap_or(env.arena.never);
    let lhs_atoms = vals.pop().unwrap_or(env.arena.never);
    env.rollback_branch_narrowings(mark);

    let rhs_atoms = if rhs_unreachable {
        env.arena.never
    } else {
        extract_atoms(&mut env.arena, rhs_ty)
    };
    let pure_rhs = without_atoms(&mut env.arena, rhs_ty);
    let bubbled = env.arena.union([lhs_atoms, rhs_atoms]);
    if pure_lhs == env.arena.never {
        record(env, id, lhs_atoms, vals);
        return;
    }
    let rhs_never = !rhs_unreachable && pure_rhs == env.arena.never;
    let eff_rhs = if rhs_unreachable || rhs_never {
        env.arena.bool_ty
    } else {
        pure_rhs
    };
    let mut core = synth_logical(env, inputs.interner, op, pure_lhs, eff_rhs, span);
    if is_subtype(&env.arena, pure_lhs, env.arena.bool_ty).unwrap_or(false)
        && is_subtype(&env.arena, eff_rhs, env.arena.bool_ty).unwrap_or(false)
    {
        core = if rhs_never {
            short_circuit_only_ty(&env.arena, op, pure_lhs)
        } else {
            refine_logical_singleton(&env.arena, op, pure_lhs, pure_rhs, rhs_unreachable, core)
        };
    }
    let res = if bubbled == env.arena.never {
        core
    } else {
        env.arena.union([core, bubbled])
    };
    record(env, id, res, vals);
}

fn short_circuit_only_ty(arena: &TypeArena, op: BinOp, pure_lhs: TypeId) -> TypeId {
    match op {
        BinOp::And => {
            if is_subtype(arena, pure_lhs, arena.bool_true).unwrap_or(false) {
                arena.never
            } else {
                arena.bool_false
            }
        }
        BinOp::Or => {
            if is_subtype(arena, pure_lhs, arena.bool_false).unwrap_or(false) {
                arena.never
            } else {
                arena.bool_true
            }
        }
        _ => arena.never,
    }
}

fn step_else(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    step: Step,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    match step {
        Step::EnterElse {
            id,
            base,
            arms,
            mode,
        } => {
            work.push(Step::AfterElseBase { id, arms, mode });
            work.push(Step::EnterExpr {
                id: base,
                mode: CheckMode::Synth,
            });
        }
        Step::AfterElseBase { id, arms, mode } => {
            let base_ty = vals.pop().unwrap_or(env.arena.never);
            let (non_atom, remaining_atoms) = split_top_level_atoms(&mut env.arena, base_ty);
            work.push(Step::NextElseArm {
                id,
                arms,
                idx: 0,
                non_atom,
                remaining_atoms,
                arm_tys: Vec::new(),
                mode,
            });
        }
        Step::NextElseArm {
            id,
            arms,
            idx,
            non_atom,
            remaining_atoms,
            arm_tys,
            mode,
        } => {
            let st = ElseState {
                id,
                arms,
                idx,
                non_atom,
                remaining_atoms,
                arm_tys,
                mode,
            };
            next_else_arm(env, inputs, st, work, vals);
        }
        Step::AfterElseArm {
            id,
            arms,
            idx,
            non_atom,
            remaining_atoms,
            arm_tys,
            mode,
            mark,
        } => {
            let st = ElseState {
                id,
                arms,
                idx,
                non_atom,
                remaining_atoms,
                arm_tys,
                mode,
            };
            finish_else_arm(env, st, mark, work, vals);
        }
        _ => {}
    }
}

fn finish_else_arm(
    env: &mut TypeEnv,
    mut st: ElseState,
    mark: crate::tx::TxMark,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    let arm_ty = vals.pop().unwrap_or(env.arena.never);
    let arm_dead = st
        .arms
        .get(st.idx)
        .is_some_and(|a| env.effects.dead_branches.is_dead_branch_root(a.body));
    if !arm_dead {
        st.arm_tys.push(arm_ty);
    }
    env.rollback_branch_narrowings(mark);
    work.push(Step::NextElseArm {
        id: st.id,
        arms: st.arms,
        idx: st.idx + 1,
        non_atom: st.non_atom,
        remaining_atoms: st.remaining_atoms,
        arm_tys: st.arm_tys,
        mode: st.mode,
    });
}

struct ElseState {
    id: ExprId,
    arms: Vec<ElseArm>,
    idx: usize,
    non_atom: TypeId,
    remaining_atoms: TypeId,
    arm_tys: Vec<TypeId>,
    mode: CheckMode,
}

fn split_top_level_atoms(arena: &mut TypeArena, ty: TypeId) -> (TypeId, TypeId) {
    let carriers = arena.carriers(ty);
    if !carriers.contains(Carrier::Atom) {
        return (ty, arena.never);
    }
    if carriers == Carrier::Atom.mask() {
        return (arena.never, ty);
    }
    if let Some(TypeNode::Union(items)) = arena.get(ty).cloned()
        && items.iter().all(|&m| {
            let c = arena.carriers(m);
            !c.contains(Carrier::Atom) || c == Carrier::Atom.mask()
        })
    {
        let mut pure = Vec::with_capacity(items.len());
        let mut atoms = Vec::with_capacity(items.len());
        for m in items {
            if arena.carriers(m) == Carrier::Atom.mask() {
                atoms.push(m);
            } else {
                pure.push(m);
            }
        }
        return (arena.union(pure), arena.union(atoms));
    }
    (without_atoms(arena, ty), extract_atoms(arena, ty))
}

fn next_else_arm(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    mut st: ElseState,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    if st.idx >= st.arms.len() {
        st.arm_tys.push(st.non_atom);
        st.arm_tys.push(st.remaining_atoms);
        let res = env.arena.union(st.arm_tys);
        record(env, st.id, res, vals);
        return;
    }
    let arm = st.arms[st.idx];
    let mark = env.begin_tx();
    let handler_dead = is_else_arm_dead(env, inputs.ast, st.remaining_atoms, arm.pat);
    let base_expr = match inputs.ast.expr(st.id) {
        Some(Expr::Else { expr, .. }) => Some(*expr),
        _ => None,
    };
    if handler_dead {
        env.mark_unreachable();
        env.record_dead_branch(arm.body, DeadBranchReason::ElseHandlerDisjoint, base_expr);
    } else if !env.unreachable {
        env.clear_dead_branch(arm.body);
    }
    if !handler_dead
        && matches!(
            classify_else_pat(inputs.ast, arm.pat),
            ElsePatKind::CatchAll { binder: None }
        )
    {
        check_wildcard_else_union_shadow(
            env,
            inputs.ast,
            inputs.interner,
            base_expr,
            st.idx,
            st.non_atom,
            st.remaining_atoms,
            arm.pat,
            arm.span,
        );
    }
    let next_remaining = apply_else_arm_pat(
        env,
        inputs.ast,
        inputs.resolved,
        inputs.interner,
        st.remaining_atoms,
        arm.pat,
        arm.span,
    );
    work.push(Step::AfterElseArm {
        id: st.id,
        arms: st.arms,
        idx: st.idx,
        non_atom: st.non_atom,
        remaining_atoms: next_remaining,
        arm_tys: st.arm_tys,
        mode: st.mode,
        mark,
    });
    work.push(Step::EnterExpr {
        id: arm.body,
        mode: st.mode,
    });
}

fn step_match(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    step: Step,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    match step {
        Step::EnterMatch {
            id,
            scrutinee,
            arms,
            mode,
        } => {
            work.push(Step::AfterMatchScrutinee {
                id,
                scrutinee,
                arms,
                mode,
            });
            work.push(Step::EnterExpr {
                id: scrutinee,
                mode: CheckMode::Synth,
            });
        }
        Step::AfterMatchScrutinee {
            id,
            scrutinee,
            arms,
            mode,
        } => {
            let scrutinee_ty = vals.pop().unwrap_or(env.arena.never);
            start_match(env, inputs, id, scrutinee, scrutinee_ty, arms, mode, work);
        }
        Step::NextMatchArm(st) => step_next_match_arm(env, inputs, *st, work, vals),
        Step::AfterMatchGuard {
            guard_expr,
            arm_body,
            mode,
        } => step_after_match_guard(env, inputs, guard_expr, arm_body, mode, work, vals),
        Step::AfterMatchArm { state, mark } => step_after_match_arm(env, *state, mark, work, vals),
        _ => {}
    }
}

fn refine_logical_singleton(
    arena: &TypeArena,
    op: BinOp,
    pure_lhs: TypeId,
    pure_rhs: TypeId,
    rhs_unreachable: bool,
    fallback: TypeId,
) -> TypeId {
    match op {
        BinOp::And => {
            if pure_lhs == arena.bool_false || (!rhs_unreachable && pure_rhs == arena.bool_false) {
                arena.bool_false
            } else if pure_lhs == arena.bool_true && pure_rhs == arena.bool_true {
                arena.bool_true
            } else {
                fallback
            }
        }
        BinOp::Or => {
            if pure_lhs == arena.bool_true || (!rhs_unreachable && pure_rhs == arena.bool_true) {
                arena.bool_true
            } else if pure_lhs == arena.bool_false && pure_rhs == arena.bool_false {
                arena.bool_false
            } else {
                fallback
            }
        }
        _ => fallback,
    }
}
