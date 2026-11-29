//! Iterative failure-atom `else` chains, `match` arm checking, and short-circuit
//! `&&`/`||` narrowing steps for [`crate::infer::check_expr_iter`].

use zed_syntax::ast::{BinOp, ElseArm, ExprId, MatchArm};
use zed_types::{TypeId, extract_atoms, without_atoms};

use crate::env::TypeEnv;
use crate::failure::{apply_else_arm_pat, bind_pat_type};
use crate::infer::{CheckInputs, CheckMode, Step, record};
use crate::narrow::narrow_condition;
use crate::ops::synth_logical;

pub(crate) fn step_else_and_match(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    step: Step,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    match step {
        Step::AfterShortCircuitLhs { .. } | Step::FinishShortCircuit { .. } => {
            step_short_circuit(env, inputs, step, work, vals);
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
        || (op == BinOp::Or && pure_lhs == env.arena.bool_true);
    let rhs_unreachable = (env.unreachable && !prev_unreach) || short_circuited;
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
    if pure_lhs == env.arena.never || (!rhs_unreachable && pure_rhs == env.arena.never) {
        record(env, id, bubbled, vals);
        return;
    }
    let eff_rhs = if rhs_unreachable {
        env.arena.bool_ty
    } else {
        pure_rhs
    };
    let core = synth_logical(env, inputs.interner, op, pure_lhs, eff_rhs, span);
    let res = if bubbled == env.arena.never {
        core
    } else {
        env.arena.union([core, bubbled])
    };
    record(env, id, res, vals);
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
            let non_atom = without_atoms(&mut env.arena, base_ty);
            let remaining_atoms = extract_atoms(&mut env.arena, base_ty);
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
            mut arm_tys,
            mode,
            mark,
        } => {
            arm_tys.push(vals.pop().unwrap_or(env.arena.never));
            env.rollback_branch_narrowings(mark);
            work.push(Step::NextElseArm {
                id,
                arms,
                idx: idx + 1,
                non_atom,
                remaining_atoms,
                arm_tys,
                mode,
            });
        }
        _ => {}
    }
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
            work.push(Step::AfterMatchScrutinee { id, arms, mode });
            work.push(Step::EnterExpr {
                id: scrutinee,
                mode: CheckMode::Synth,
            });
        }
        Step::AfterMatchScrutinee { id, arms, mode } => {
            let scrutinee_ty = vals.pop().unwrap_or(env.arena.never);
            work.push(Step::NextMatchArm {
                id,
                scrutinee_ty,
                arms,
                idx: 0,
                arm_tys: Vec::new(),
                mode,
            });
        }
        Step::NextMatchArm {
            id,
            scrutinee_ty,
            arms,
            idx,
            arm_tys,
            mode,
        } => next_match_arm(
            env,
            inputs,
            MatchState {
                id,
                scrutinee_ty,
                arms,
                idx,
                arm_tys,
                mode,
            },
            work,
            vals,
        ),
        Step::AfterMatchArm {
            id,
            scrutinee_ty,
            arms,
            idx,
            mut arm_tys,
            mode,
            mark,
        } => {
            let ty = vals.pop().unwrap_or(env.arena.never);
            env.rollback_branch_narrowings(mark);
            arm_tys.push(ty);
            work.push(Step::NextMatchArm {
                id,
                scrutinee_ty,
                arms,
                idx: idx + 1,
                arm_tys,
                mode,
            });
        }
        _ => {}
    }
}

struct MatchState {
    id: ExprId,
    scrutinee_ty: TypeId,
    arms: Vec<MatchArm>,
    idx: usize,
    arm_tys: Vec<TypeId>,
    mode: CheckMode,
}

fn next_match_arm(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    st: MatchState,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    if st.idx >= st.arms.len() {
        let res = env.arena.union(st.arm_tys);
        record(env, st.id, res, vals);
        return;
    }
    let arm = st.arms[st.idx];
    let mark = env.begin_tx();
    bind_pat_type(env, inputs.ast, inputs.resolved, arm.pat, st.scrutinee_ty);
    work.push(Step::AfterMatchArm {
        id: st.id,
        scrutinee_ty: st.scrutinee_ty,
        arms: st.arms,
        idx: st.idx,
        arm_tys: st.arm_tys,
        mode: st.mode,
        mark,
    });
    work.push(Step::EnterExpr {
        id: arm.body,
        mode: st.mode,
    });
    if let Some(g) = arm.guard {
        work.push(Step::PopDiscard);
        work.push(Step::EnterExpr {
            id: g,
            mode: CheckMode::Synth,
        });
    }
}
