//! Sound call, infix, user-method, UFCS, and collection-callback cost resolution
//! (`R6-03/cost-plan`).
//!
//! Enforces closed-world parameter-slot binding (positional, labeled, and punned
//! arguments), fail-closed handling of indirect/closure/unknown callees and
//! callbacks, and explicit closed allowlists for pure `O(1)` prelude builtins.

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, DefKind, Resolution};
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId};

use crate::lit::eval_const_int;

use super::annot::SizeScope;
use super::derive::{CalleeSummary, Frame, WalkState};
use super::derive_coll::combine_collection_method;
use super::derive_finish::pop_val;
use super::derive_size::{DerivedCost, size_expr_of, size_of_name};
use super::expr::{CostExpr, SizeVar};

/// Bound argument assigned to a callee parameter slot.
#[derive(Clone, Copy, Debug)]
pub(super) enum BoundArg {
    Expr(ExprId),
    Pun(SymId),
}

/// Callback dispatch mode computed at `expand_method` and consumed in `finish_method`.
#[derive(Clone, Copy, Debug)]
pub(super) enum MethodDispatch {
    UserOrUfcs,
    BuiltinNoCallback,
    BuiltinLambda,
    BuiltinNonLambdaCallback(ExprId),
    UnknownFailClosed,
}

/// Binds positional, labeled, and punned call arguments into exact parameter slots.
/// Returns `None` on arity overflow, duplicate slot, unknown label, or malformed arg.
pub(super) fn bind_call_args_to_slots(
    recv_prefix: Option<ExprId>,
    args: &[CallArg],
    param_names: &[SymId],
) -> Option<Vec<Option<BoundArg>>> {
    let mut slots: Vec<Option<BoundArg>> = vec![None; param_names.len()];
    let mut pos = 0usize;
    if let Some(r) = recv_prefix {
        if slots.is_empty() {
            return None;
        }
        slots[0] = Some(BoundArg::Expr(r));
        pos = 1;
    }
    let param_idx: Option<zed_hash::FastHashMap<SymId, usize>> =
        (param_names.len() > 8).then(|| {
            param_names
                .iter()
                .enumerate()
                .map(|(i, &p)| (p, i))
                .collect()
        });
    for arg in args {
        if let Some(lbl) = arg.label {
            let slot = match &param_idx {
                Some(map) => *map.get(&lbl)?,
                None => param_names.iter().position(|&p| p == lbl)?,
            };
            if slots[slot].is_some() {
                return None;
            }
            slots[slot] = Some(match arg.value {
                Some(e) => BoundArg::Expr(e),
                None => BoundArg::Pun(lbl),
            });
        } else {
            if pos >= slots.len() || slots[pos].is_some() {
                return None;
            }
            let e = arg.value?;
            slots[pos] = Some(BoundArg::Expr(e));
            pos += 1;
        }
    }
    Some(slots)
}

/// Reduces `Expr::Call { callee, args }` after evaluating `callee` and all argument exprs.
pub(super) fn finish_call(ws: &mut WalkState<'_>, call_eid: ExprId) {
    let Some(Expr::Call { callee, args }) = ws.ast.expr(call_eid) else {
        ws.vals.push(DerivedCost::unbounded());
        return;
    };
    let arg_eval_count = args.iter().filter(|a| a.value.is_some()).count();
    let start = ws.vals.len().saturating_sub(arg_eval_count);
    let mut args_acc = DerivedCost::zero_cost();
    for c in ws.vals.drain(start..) {
        args_acc = args_acc.seq(&c);
    }
    let callee_eval = pop_val(&mut ws.vals);
    let prefix = callee_eval.seq(&args_acc);
    let call_cost = resolve_direct_call(ws, *callee, args);
    ws.vals.push(prefix.seq(&call_cost));
}

/// Reduces `Expr::InfixCall { op, lhs, rhs }` after evaluating `lhs` and `rhs`.
pub(super) fn finish_infix(ws: &mut WalkState<'_>, call_eid: ExprId, lhs: ExprId, rhs: ExprId) {
    let r = pop_val(&mut ws.vals);
    let l = pop_val(&mut ws.vals);
    let prefix = l.seq(&r);
    let span = ws
        .ast
        .expr_span(call_eid)
        .unwrap_or_else(zed_span::Span::synthetic);
    let fake_args = [
        CallArg {
            label: None,
            value: Some(lhs),
            span,
        },
        CallArg {
            label: None,
            value: Some(rhs),
            span,
        },
    ];
    let call_cost = match ws.resolved.expr_resolution(call_eid) {
        Some(Resolution::Single(did)) => eval_callee_def(ws, *did, None, &fake_args),
        Some(Resolution::Overload(set_id)) => eval_overload_defs(ws, *set_id, None, &fake_args),
        _ => DerivedCost::unbounded(),
    };
    ws.vals.push(prefix.seq(&call_cost));
}

/// Expands `Expr::MethodCall` / `Expr::MutMethodCall` onto the iterative stack.
pub(super) fn expand_method(
    ws: &mut WalkState<'_>,
    call_eid: ExprId,
    receiver: ExprId,
    method: SymId,
    args: &[CallArg],
) {
    let recv_size = size_expr_of(ws.ast, ws.interner, receiver, ws.scope);
    let recv_mat_local = matches!(
        ws.ast.expr(receiver),
        Some(Expr::Name(s)) if ws.mat_locals.get(s).copied().unwrap_or(false)
    );
    let arg_eids: Vec<ExprId> = args.iter().filter_map(|a| a.value).collect();
    let (dispatch, lam_body_and_params) = classify_method_dispatch(ws, call_eid, method, args);
    ws.stack.push(Frame::FinishMethod {
        call_eid,
        recv_size,
        recv_mat_local,
        arg_count: arg_eids.len(),
        dispatch,
    });
    if let Some((lam_params, lb)) = lam_body_and_params {
        let saved = ws.alias_undo.len();
        ws.stack.push(Frame::RestoreAliases {
            saved_aliases: saved,
        });
        ws.stack.push(Frame::Eval(lb));
        ws.stack
            .push(Frame::ShadowLambdaParams { params: lam_params });
    }
    for &ae in arg_eids.iter().rev() {
        ws.stack.push(Frame::Eval(ae));
    }
    ws.stack.push(Frame::Eval(receiver));
}

/// Reduces `Expr::MethodCall` / `Expr::MutMethodCall` after evaluating receiver, args, and callback.
pub(super) fn finish_method(
    ws: &mut WalkState<'_>,
    call_eid: ExprId,
    recv_size: CostExpr,
    recv_mat_local: bool,
    arg_count: usize,
    dispatch: MethodDispatch,
) {
    let lam_eval = matches!(dispatch, MethodDispatch::BuiltinLambda).then(|| pop_val(&mut ws.vals));
    let start = ws.vals.len().saturating_sub(arg_count);
    let mut args_cost = DerivedCost::zero_cost();
    for c in ws.vals.drain(start..) {
        args_cost = args_cost.seq(&c);
    }
    let mut recv = pop_val(&mut ws.vals);
    if recv_mat_local {
        recv.materialized = true;
    }
    let Some(
        Expr::MethodCall {
            receiver,
            method,
            args,
        }
        | Expr::MutMethodCall {
            receiver,
            method,
            args,
        },
    ) = ws.ast.expr(call_eid)
    else {
        ws.vals
            .push(recv.seq(&args_cost).seq(&DerivedCost::unbounded()));
        return;
    };
    let result = match dispatch {
        MethodDispatch::UserOrUfcs => {
            let call_cost = eval_user_method_or_ufcs(ws, call_eid, *receiver, args);
            recv.seq(&args_cost).seq(&call_cost)
        }
        MethodDispatch::UnknownFailClosed => recv.seq(&args_cost).seq(&DerivedCost::unbounded()),
        MethodDispatch::BuiltinNoCallback
        | MethodDispatch::BuiltinLambda
        | MethodDispatch::BuiltinNonLambdaCallback(_) => {
            let cb = match dispatch {
                MethodDispatch::BuiltinLambda => lam_eval,
                MethodDispatch::BuiltinNonLambdaCallback(cb_eid) => {
                    Some(resolve_callback_cost(ws, cb_eid))
                }
                _ => None,
            };
            let mname = ws.interner.resolve(*method).unwrap_or("");
            let actual_size = recv.stream_size.clone().unwrap_or(recv_size);
            combine_collection_method(mname, recv, actual_size, args_cost, cb)
        }
    };
    ws.vals.push(result);
}

fn classify_method_dispatch(
    ws: &WalkState<'_>,
    call_eid: ExprId,
    method: SymId,
    args: &[CallArg],
) -> (MethodDispatch, Option<(Vec<SymId>, ExprId)>) {
    if has_user_method_candidate(ws, call_eid) {
        return (MethodDispatch::UserOrUfcs, None);
    }
    let mname = ws.interner.resolve(method).unwrap_or("");
    let cb_slot: Option<usize> = match mname {
        "map" | "filter" | "reduce" | "sortBy" => {
            if args.len() != 1 {
                return (MethodDispatch::UnknownFailClosed, None);
            }
            Some(0)
        }
        "fold" => {
            if args.len() != 2 {
                return (MethodDispatch::UnknownFailClosed, None);
            }
            Some(1)
        }
        "all" | "any" | "count" => match args.len() {
            0 => None,
            1 => Some(0),
            _ => return (MethodDispatch::UnknownFailClosed, None),
        },
        "sum" | "min" | "max" | "collect" | "toArray" | "sort" | "rev" if args.is_empty() => None,
        "push" | "append" if args.len() == 1 => None,
        _ => return (MethodDispatch::UnknownFailClosed, None),
    };
    let Some(idx) = cb_slot else {
        return (MethodDispatch::BuiltinNoCallback, None);
    };
    let Some(cb_eid) = args[idx].value else {
        return (MethodDispatch::UnknownFailClosed, None);
    };
    if let Some(Expr::Lambda { params, body }) = ws.ast.expr(cb_eid) {
        let pnames: Vec<SymId> = params.iter().map(|p| p.name).collect();
        (MethodDispatch::BuiltinLambda, Some((pnames, *body)))
    } else {
        (MethodDispatch::BuiltinNonLambdaCallback(cb_eid), None)
    }
}

/// Reduces a zero-arg UFCS `Expr::Field` / `Expr::SafeField` call after evaluating `receiver`.
pub(super) fn finish_field_call(ws: &mut WalkState<'_>, call_eid: ExprId, receiver: ExprId) {
    let recv = pop_val(&mut ws.vals);
    let call_cost = eval_user_method_or_ufcs(ws, call_eid, receiver, &[]);
    ws.vals.push(recv.seq(&call_cost));
}

pub(super) fn has_user_method_candidate(ws: &WalkState<'_>, call_eid: ExprId) -> bool {
    match ws.resolved.expr_resolution(call_eid) {
        Some(Resolution::Single(did)) => ws.self_def == Some(*did) || ws.callees.contains_key(did),
        Some(
            Resolution::Overload(set_id)
            | Resolution::Ufcs {
                candidates: set_id, ..
            },
        ) => ws
            .resolved
            .overload_candidates(*set_id)
            .into_iter()
            .any(|&did| ws.self_def == Some(did) || ws.callees.contains_key(&did)),
        _ => false,
    }
}

fn resolve_direct_call(ws: &mut WalkState<'_>, callee: ExprId, args: &[CallArg]) -> DerivedCost {
    match ws.resolved.expr_resolution(callee) {
        Some(Resolution::Single(did)) => eval_callee_def(ws, *did, None, args),
        Some(Resolution::Overload(set_id)) => eval_overload_defs(ws, *set_id, None, args),
        _ => {
            if let Some(Expr::Name(sym)) = ws.ast.expr(callee)
                && matches!(ws.interner.resolve(*sym), Some("shr" | "shl"))
            {
                DerivedCost::unit()
            } else {
                DerivedCost::unbounded()
            }
        }
    }
}

fn eval_user_method_or_ufcs(
    ws: &mut WalkState<'_>,
    call_eid: ExprId,
    receiver: ExprId,
    args: &[CallArg],
) -> DerivedCost {
    match ws.resolved.expr_resolution(call_eid) {
        Some(Resolution::Single(did)) => eval_callee_def(ws, *did, Some(receiver), args),
        Some(
            Resolution::Overload(set_id)
            | Resolution::Ufcs {
                candidates: set_id, ..
            },
        ) => eval_overload_defs(ws, *set_id, Some(receiver), args),
        _ => DerivedCost::unbounded(),
    }
}

fn eval_overload_defs(
    ws: &mut WalkState<'_>,
    set_id: zed_resolve::OverloadSetId,
    ufcs_receiver: Option<ExprId>,
    args: &[CallArg],
) -> DerivedCost {
    let mut joined: Option<DerivedCost> = None;
    for &did in ws.resolved.overload_candidates(set_id) {
        let one = eval_callee_def(ws, did, ufcs_receiver, args);
        joined = Some(match joined {
            None => one,
            Some(prev) => prev.branch_join(&one),
        });
    }
    joined.unwrap_or_else(DerivedCost::unbounded)
}

fn eval_callee_def(
    ws: &mut WalkState<'_>,
    did: DefId,
    ufcs_receiver: Option<ExprId>,
    args: &[CallArg],
) -> DerivedCost {
    if ws.self_def == Some(did) {
        return DerivedCost::unit();
    }
    if let Some(sum) = ws.callees.get(&did) {
        let is_method = ws
            .resolved
            .def(did)
            .is_some_and(|info| matches!(info.kind, DefKind::Method { .. }));
        let recv_prefix = if is_method { None } else { ufcs_receiver };
        return substitute_callee_summary(ws.ast, ws.interner, ws.scope, sum, recv_prefix, args);
    }
    eval_prelude_builtin(ws, did)
}

fn resolve_callback_cost(ws: &WalkState<'_>, cb_eid: ExprId) -> DerivedCost {
    match ws.resolved.expr_resolution(cb_eid) {
        Some(Resolution::Single(did)) => eval_callback_def(ws, *did),
        Some(Resolution::Overload(set_id)) => {
            let mut joined: Option<DerivedCost> = None;
            for &did in ws.resolved.overload_candidates(*set_id) {
                let one = eval_callback_def(ws, did);
                joined = Some(match joined {
                    None => one,
                    Some(prev) => prev.branch_join(&one),
                });
            }
            joined.unwrap_or_else(DerivedCost::unbounded)
        }
        _ => DerivedCost::unbounded(),
    }
}

fn eval_callback_def(ws: &WalkState<'_>, did: DefId) -> DerivedCost {
    if ws.self_def == Some(did) {
        return DerivedCost::unbounded();
    }
    if let Some(sum) = ws.callees.get(&did) {
        return DerivedCost {
            work_lb: sum.work_lb.substitute_lower(&[]),
            work_ub: sum.work_ub.substitute(&[]),
            depth_ub: sum.depth_ub.substitute(&[]),
            alloc_bytes_ub: sum.alloc_bytes_ub.substitute(&[]),
            stack_bytes_ub: sum.stack_bytes_ub.saturating_add(16),
            fused: sum.fused,
            is_lazy_stream: false,
            materialized: false,
            stream_size: None,
        };
    }
    eval_prelude_builtin(ws, did)
}

fn eval_prelude_builtin(ws: &WalkState<'_>, did: DefId) -> DerivedCost {
    let Some(info) = ws.resolved.def(did) else {
        return DerivedCost::unbounded();
    };
    if !matches!(info.kind, DefKind::Prelude { is_func: true }) {
        return DerivedCost::unbounded();
    }
    match ws.interner.resolve(info.name).unwrap_or("") {
        "abs" | "min" | "max" | "len" | "round" | "floor" | "ceil" | "trunc" | "int" | "f64"
        | "f32" | "shr" | "shl" => DerivedCost::unit(),
        "show" | "Utf8String" | "Bytes" => {
            let mut step = DerivedCost::unit();
            step.alloc_bytes_ub = CostExpr::constant(32);
            step
        }
        _ => DerivedCost::unbounded(),
    }
}

fn substitute_callee_summary(
    ast: &AstArena,
    interner: &Interner,
    scope: &mut SizeScope,
    sum: &CalleeSummary,
    recv_prefix: Option<ExprId>,
    args: &[CallArg],
) -> DerivedCost {
    let Some(slots) = bind_call_args_to_slots(recv_prefix, args, &sum.param_names) else {
        return DerivedCost::unbounded();
    };
    let mut sub_ub: Vec<(SizeVar, CostExpr)> = Vec::with_capacity(slots.len() * 3);
    let mut sub_lb: Vec<(SizeVar, CostExpr)> = Vec::new();
    for (i, slot) in slots.into_iter().enumerate() {
        let Some(bound_arg) = slot else {
            continue;
        };
        let idx = u16::try_from(i).unwrap_or(u16::MAX);
        let sz = match bound_arg {
            BoundArg::Expr(ae) => {
                if let Some(c) = eval_const_int(ast, interner, ae)
                    && let Some(u) = c.to_u64()
                {
                    let ce = CostExpr::constant(u);
                    sub_lb.push((SizeVar::Param(idx), ce.clone()));
                    sub_lb.push((SizeVar::Len(idx), ce.clone()));
                    sub_lb.push((SizeVar::Card(idx), ce));
                }
                size_expr_of(ast, interner, ae, scope)
            }
            BoundArg::Pun(sym) => size_of_name(sym, scope),
        };
        sub_ub.push((SizeVar::Param(idx), sz.clone()));
        sub_ub.push((SizeVar::Len(idx), sz.clone()));
        sub_ub.push((SizeVar::Card(idx), sz));
    }
    DerivedCost {
        work_lb: sum.work_lb.substitute_lower(&sub_lb),
        work_ub: sum.work_ub.substitute(&sub_ub),
        depth_ub: sum.depth_ub.substitute(&sub_ub),
        alloc_bytes_ub: sum.alloc_bytes_ub.substitute(&sub_ub),
        stack_bytes_ub: sum.stack_bytes_ub.saturating_add(16),
        fused: sum.fused,
        is_lazy_stream: false,
        materialized: false,
        stream_size: None,
    }
}
