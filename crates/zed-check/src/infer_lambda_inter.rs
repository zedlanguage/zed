//! Bidirectional lambda checking against intersection-of-arrows types
//! (`(A1 -> R1) & (A2 -> R2)`).

#![forbid(unsafe_code)]

use zed_syntax::ast::{ExprId, Param};
use zed_types::{TypeArena, TypeId, TypeNode};

use crate::env::TypeEnv;
use crate::infer::{CheckInputs, CheckMode};
use crate::infer_step::{CallableFrame, Step};
use crate::rec::peel_mu_head;
use crate::ty_lower::lower_type;
use crate::{FnContext, TxMark};

/// Iterative worklist frame for checking a lambda against each arrow branch
/// of an intersection-of-arrows expected type.
#[derive(Debug)]
pub(crate) struct LambdaInterFrame {
    pub(crate) id: ExprId,
    pub(crate) params: Vec<Param>,
    pub(crate) body: ExprId,
    pub(crate) branches: Vec<(Vec<TypeId>, TypeId)>,
    pub(crate) next_idx: usize,
    pub(crate) cur_param_tys: Vec<TypeId>,
    pub(crate) all_param_tys: Vec<Vec<TypeId>>,
    pub(crate) branch_fn_tys: Vec<TypeId>,
    pub(crate) mark: TxMark,
}

fn collect_inter_arrow_branches(
    arena: &TypeArena,
    exp: TypeId,
    arity: usize,
) -> Option<Vec<(Vec<TypeId>, TypeId)>> {
    let head = peel_mu_head(arena, exp);
    if !matches!(arena.get(head), Some(TypeNode::Inter(_))) {
        return None;
    }
    let mut stack = vec![head];
    let mut out = Vec::new();
    while let Some(cur) = stack.pop() {
        match arena.get(peel_mu_head(arena, cur)) {
            Some(TypeNode::Inter(arms)) => {
                for &arm in arms.iter().rev() {
                    stack.push(arm);
                }
            }
            Some(TypeNode::Fn { params, ret }) if params.len() == arity => {
                out.push((params.to_vec(), *ret));
            }
            _ => return None,
        }
    }
    (out.len() >= 2).then_some(out)
}

#[expect(
    clippy::too_many_arguments,
    reason = "lambda entry binds parameters for each intersection branch and schedules body check"
)]
pub(crate) fn try_enter_lambda_inter(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &mut Vec<CallableFrame>,
    id: ExprId,
    params: &[Param],
    body: ExprId,
    mode: CheckMode,
    work: &mut Vec<Step>,
) -> bool {
    let CheckMode::Check(exp) = mode else {
        return false;
    };
    let Some(branches) = collect_inter_arrow_branches(&env.arena, exp, params.len()) else {
        return false;
    };
    crate::arrow_names::expr_shapes::enter_lambda_shapes(env, id, params, body);
    let n = branches.len();
    let frame = LambdaInterFrame {
        id,
        params: params.to_vec(),
        body,
        branches,
        next_idx: 0,
        cur_param_tys: Vec::new(),
        all_param_tys: Vec::with_capacity(n),
        branch_fn_tys: Vec::with_capacity(n),
        mark: env.begin_tx(),
    };
    schedule_branch(env, inputs, callables, frame, work);
    true
}

fn schedule_branch(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &mut Vec<CallableFrame>,
    mut frame: LambdaInterFrame,
    work: &mut Vec<Step>,
) {
    let idx = frame.next_idx;
    let (exp_params, exp_ret) = frame.branches[idx].clone();
    let mut param_tys = Vec::with_capacity(frame.params.len());
    for (i, p) in frame.params.iter().enumerate() {
        let pty = match p.ty {
            Some(tid) => lower_type(env, inputs.ast, inputs.resolved, inputs.interner, tid),
            None => exp_params.get(i).copied().unwrap_or(env.arena.any),
        };
        crate::prelude_corpus::bind_lambda_param(env, inputs, frame.id, i, p, pty);
        param_tys.push(pty);
    }
    frame.cur_param_tys = param_tys;
    let this_ty = callables.last().and_then(|cf| cf.ctx.this_ty);
    callables.push(CallableFrame::new(FnContext {
        ret_ty: Some(exp_ret),
        ret_span: None,
        this_ty,
    }));
    let body = frame.body;
    work.push(Step::FinishLambdaInterBranch(Box::new(frame)));
    work.push(Step::EnterExpr {
        id: body,
        mode: CheckMode::Check(exp_ret),
    });
}

pub(crate) fn finish_lambda_inter_branch(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &mut Vec<CallableFrame>,
    mut frame: LambdaInterFrame,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    let body_ty = vals.pop().unwrap_or(env.arena.never);
    let actual_ret = match callables.pop() {
        Some(mut cf) if !cf.return_tys.is_empty() => {
            cf.return_tys.push(body_ty);
            env.arena.union(cf.return_tys)
        }
        _ => body_ty,
    };
    env.rollback_branch_narrowings(frame.mark);
    let branch_params = std::mem::take(&mut frame.cur_param_tys);
    frame.all_param_tys.push(branch_params.clone());
    let branch_fn = env.arena.func(branch_params, actual_ret);
    frame.branch_fn_tys.push(branch_fn);
    frame.next_idx += 1;

    if frame.next_idx < frame.branches.len() {
        frame.mark = env.begin_tx();
        schedule_branch(env, inputs, callables, frame, work);
        return;
    }

    for (i, p) in frame.params.iter().enumerate() {
        let union_parts: Vec<TypeId> = frame
            .all_param_tys
            .iter()
            .filter_map(|ps| ps.get(i).copied())
            .collect();
        let pty = env.arena.union(union_parts);
        crate::prelude_corpus::bind_lambda_param(env, inputs, frame.id, i, p, pty);
    }
    crate::arrow_names::expr_shapes::finish_lambda_shape(env, inputs, frame.id);
    let inter_ty = env.arena.inter(frame.branch_fn_tys);
    env.set_expr_type(frame.id, inter_ty);
    vals.push(inter_ty);
}

pub(crate) fn finish_lambda(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &mut Vec<CallableFrame>,
    id: ExprId,
    param_tys: Vec<TypeId>,
    mark: TxMark,
    vals: &mut Vec<TypeId>,
) {
    let body_ty = vals.pop().unwrap_or(env.arena.never);
    let actual_ret = match callables.pop() {
        Some(mut frame) if !frame.return_tys.is_empty() => {
            frame.return_tys.push(body_ty);
            env.arena.union(frame.return_tys)
        }
        _ => body_ty,
    };
    crate::arrow_names::expr_shapes::finish_lambda_shape(env, inputs, id);
    env.rollback_branch_narrowings(mark);
    let fn_ty = env.arena.func(param_tys, actual_ret);
    env.set_expr_type(id, fn_ty);
    vals.push(fn_ty);
}
