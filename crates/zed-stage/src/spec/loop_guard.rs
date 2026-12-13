//! Loop-preserving specialization guard for AST-level call-site specialization.
//!
//! When a non-trivial self-recursive function (`>= 4` params and `>= 40` AST
//! expressions, or `>= 6` params) is called with any dynamic argument, specializing
//! on parameters that vary across its own recursive calls splits a single
//! self-tail-recursive loop into a multi-function mutual-recursion cycle,
//! defeating backend self-tail-loop lowering. Widening self-varying parameters at
//! the entry specialization boundary preserves the single-function loop while
//! still allowing specialization on loop-invariant static parameters.

#![forbid(unsafe_code)]

use zed_resolve::{DefId, Resolution};
use zed_syntax::ast::{Expr, ExprId};

use crate::ast_walk::push_expr_children;
use crate::spec::SpecArg;
use crate::spec::eval::EvalEnv;
use crate::spec::mask::{match_arg_param_slot, resolve_direct_fn};

/// Returns per-parameter self-variation flags for a non-trivial self-recursive
/// function, or `None` when the function is small, low-arity, or non-self-recursive.
pub(super) fn spec_self_varying_loop_params(
    env: &EvalEnv<'_>,
    callee_def: DefId,
) -> Option<Vec<bool>> {
    let &fi = env.fn_by_def.get(&callee_def)?;
    let info = &env.fns[fi];
    let arity = info.param_defs.len();
    if arity < 4 {
        return None;
    }
    let mut varying = vec![false; arity];
    let mut has_self_call = false;
    let mut expr_count = 0usize;
    let mut stack: Vec<ExprId> = vec![info.body];
    while let Some(eid) = stack.pop() {
        expr_count += 1;
        let Some(expr) = env.ast.expr(eid) else {
            continue;
        };
        if let Expr::Call { callee, args } = expr {
            let target = env
                .typed
                .selected_call(eid)
                .or_else(|| resolve_direct_fn(env.resolved, eid, Some(*callee)));
            if target == Some(callee_def) {
                has_self_call = true;
                mark_self_call_varying(env, info, eid, args, &mut varying);
            }
        }
        push_expr_children(env.ast, eid, &mut stack);
    }
    if has_self_call && (arity >= 6 || expr_count >= 40) {
        Some(varying)
    } else {
        None
    }
}

/// Marks any parameter slot `i` as varying if the self-call argument for slot `i`
/// is not a direct pass-through reference to parameter `i` itself.
fn mark_self_call_varying(
    env: &EvalEnv<'_>,
    info: &crate::spec::mask::FnParamInfo,
    call_eid: ExprId,
    args: &[zed_syntax::ast::CallArg],
    varying: &mut [bool],
) {
    let mut seen = vec![false; varying.len()];
    for (idx, arg) in args.iter().enumerate() {
        let Some(slot) = match_arg_param_slot(info, arg, idx) else {
            continue;
        };
        if slot >= varying.len() {
            continue;
        }
        seen[slot] = true;
        let expected_def = info.param_defs[slot];
        let actual_def = if let Some(val_eid) = arg.value {
            match env.ast.expr(val_eid) {
                Some(Expr::Name(_)) => match env.resolved.expr_resolution(val_eid) {
                    Some(Resolution::Single(d)) => Some(*d),
                    _ => None,
                },
                _ => None,
            }
        } else {
            match env.resolved.call_arg_pun_resolution(call_eid, idx) {
                Some(Resolution::Single(d)) => Some(*d),
                _ => None,
            }
        };
        if expected_def.is_none() || actual_def != expected_def {
            varying[slot] = true;
        }
    }
    for (slot, was_seen) in seen.into_iter().enumerate() {
        if !was_seen {
            varying[slot] = true;
        }
    }
}

/// Widens self-varying loop parameters to `Dynamic` on dynamic calls to prevent
/// mutual-recursion clone explosion while preserving small-loop specialization.
pub(crate) fn widen_self_varying_loop_args(
    env: &EvalEnv<'_>,
    callee_def: DefId,
    raw_args: &[SpecArg],
    proj: &mut [SpecArg],
) {
    if raw_args.iter().any(SpecArg::is_dynamic)
        && let Some(varying) = spec_self_varying_loop_params(env, callee_def)
    {
        for (slot, is_var) in proj.iter_mut().zip(varying) {
            if is_var {
                *slot = SpecArg::Dynamic;
            }
        }
    }
}
