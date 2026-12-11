//! Iterative lambda, direct call, UFCS method call, and payload atom constructor steps.

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId, Param};
use zed_types::{TypeId, TypeNode};

use crate::calls::{CallSite, ResolvedCallArg, resolve_call_with_source, resolve_struct_ctor_def};
use crate::env::TypeEnv;
use crate::infer::{CallableFrame, CheckInputs, CheckMode, FnContext, Step, record};
use crate::infer_step::{PunSite, unrouted_step};
use crate::rec::peel_mu_head;
use crate::ty_lower::lower_type;
use crate::ufcs_buckets::check_infix_precedence;
use crate::ufcs_buckets::overload_defaults::expected_method_arg_types;

pub(crate) fn enter_infix_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    op: SymId,
    operands: (ExprId, ExprId),
    span: Span,
    work: &mut Vec<Step>,
) {
    let (lhs, rhs) = operands;
    check_infix_precedence(env, inputs, span, op, lhs, rhs);
    let lspan = inputs.ast.expr_span(lhs).unwrap_or(span);
    let rspan = inputs.ast.expr_span(rhs).unwrap_or(span);
    work.push(Step::FinishCall {
        id,
        callee: None,
        callee_name: op,
        arg_meta: vec![(None, lspan), (None, rspan)],
        has_callee_ty: false,
        span,
    });
    work.push(Step::EnterExpr {
        id: rhs,
        mode: CheckMode::Synth,
    });
    work.push(Step::EnterExpr {
        id: lhs,
        mode: CheckMode::Synth,
    });
}

pub(crate) fn step_lambda_and_calls(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &mut Vec<CallableFrame>,
    step: Step,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    match step {
        Step::EnterLambda {
            id,
            params,
            body,
            mode,
        } => enter_lambda(env, inputs, callables, id, &params, body, mode, work),
        Step::FinishLambda {
            id,
            param_tys,
            mark,
        } => finish_lambda(env, inputs, callables, id, param_tys, mark, vals),
        Step::EnterCall {
            id,
            callee,
            args,
            span,
        } => enter_call(env, inputs, (id, callee, span), args, work, vals),
        Step::AfterCallCallee {
            id,
            callee,
            args,
            span,
        } => {
            let ct = vals.last().copied();
            after_call_callee(env, inputs, (id, callee, span), &args, ct, work);
        }
        Step::EnterMethodCall {
            id,
            receiver,
            method,
            args,
            span,
        } => enter_method_call(env, inputs, (id, span), receiver, method, args, work),
        Step::AfterMethodRecv {
            id,
            method,
            args,
            recv_span,
            span,
        } => {
            if crate::infer_unit_to::try_type_unit_to(env, inputs, id, method, &args, vals) {
                return;
            }
            let rt = vals.last().copied();
            after_method_recv(env, inputs, (id, method, recv_span, span), rt, &args, work);
        }
        Step::FinishCall {
            id,
            callee,
            callee_name,
            arg_meta,
            has_callee_ty,
            span,
        } => finish_call(
            env,
            inputs,
            FinishCallState {
                id,
                callee,
                callee_name,
                arg_meta,
                has_callee_ty,
                span,
            },
            vals,
        ),
        other => unrouted_step("step_lambda_and_calls", &other),
    }
}

fn finish_lambda(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &mut Vec<CallableFrame>,
    id: ExprId,
    param_tys: Vec<TypeId>,
    mark: crate::TxMark,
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
    record(env, id, fn_ty, vals);
}

#[expect(
    clippy::too_many_arguments,
    reason = "lambda entry binds parameters, pushes a callable frame, and schedules the body step"
)]
fn enter_lambda(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &mut Vec<CallableFrame>,
    id: ExprId,
    params: &[Param],
    body: ExprId,
    mode: CheckMode,
    work: &mut Vec<Step>,
) {
    let mark = env.begin_tx();
    let (exp_params, exp_ret) = match mode {
        CheckMode::Check(exp) => match env.arena.get(peel_mu_head(&env.arena, exp)).cloned() {
            Some(TypeNode::Fn { params: ep, ret }) => (Some(ep.to_vec()), Some(ret)),
            _ => (None, None),
        },
        CheckMode::Synth => (None, None),
    };
    let mut param_tys = Vec::with_capacity(params.len());
    for (i, p) in params.iter().enumerate() {
        let pty = match p.ty {
            Some(tid) => lower_type(env, inputs.ast, inputs.resolved, inputs.interner, tid),
            None => exp_params
                .as_ref()
                .and_then(|v| v.get(i).copied())
                .unwrap_or(env.arena.any),
        };
        crate::prelude_corpus::bind_lambda_param(env, inputs, id, i, p, pty);
        param_tys.push(pty);
    }
    let this_ty = callables.last().and_then(|frame| frame.ctx.this_ty);
    callables.push(CallableFrame::new(FnContext {
        ret_ty: exp_ret,
        ret_span: None,
        this_ty,
    }));
    let body_mode = exp_ret.map_or(CheckMode::Synth, CheckMode::Check);
    crate::arrow_names::expr_shapes::enter_lambda_shapes(env, id, params, body);
    work.push(Step::FinishLambda {
        id,
        param_tys,
        mark,
    });
    work.push(Step::EnterExpr {
        id: body,
        mode: body_mode,
    });
}

fn enter_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: (ExprId, ExprId, Span),
    args: Vec<CallArg>,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    let (id, callee, span) = site;
    if crate::intrinsics::is_target_has_intrinsic_callee(inputs.ast, inputs.interner, callee) {
        record(env, id, env.arena.bool_ty, vals);
        return;
    }
    if let Some(Expr::Atom(tag)) = inputs.ast.expr(callee) {
        push_direct_call_steps(id, callee, *tag, &args, None, span, work);
    } else if let Some(struct_def) = resolve_struct_ctor_def(env, inputs, Some(callee)) {
        let callee_name = env
            .struct_defs
            .get(&struct_def)
            .map_or(SymId(0), |s| s.name);
        let expected = crate::arrow_names::expr_shapes::expected_ctor_arg_types_and_shapes(
            env, struct_def, &args,
        );
        push_direct_call_steps(
            id,
            callee,
            callee_name,
            &args,
            expected.as_deref(),
            span,
            work,
        );
    } else if let Some(ctor_sym) = resolve_builtin_coll_ctor(inputs, callee) {
        let exp = crate::join::expected_join_method_param_types(env, inputs, ctor_sym, None, &args);
        push_direct_call_steps(id, callee, ctor_sym, &args, exp.as_deref(), span, work);
    } else if let Some((remap_sym, name)) = resolve_builtin_remap_fn(inputs, callee) {
        if name != "classes"
            && let Some(recv) = args.first().and_then(|a| a.value)
        {
            let recv_span = inputs.ast.expr_span(recv).unwrap_or(span);
            work.push(Step::AfterMethodRecv {
                id,
                method: remap_sym,
                args: args[1..].to_vec(),
                recv_span,
                span,
            });
            work.push(Step::EnterExpr {
                id: recv,
                mode: CheckMode::Synth,
            });
        } else {
            push_direct_call_steps(id, callee, remap_sym, &args, None, span, work);
        }
    } else {
        work.push(Step::AfterCallCallee {
            id,
            callee,
            args,
            span,
        });
        work.push(Step::EnterExpr {
            id: callee,
            mode: CheckMode::Synth,
        });
    }
}

fn push_direct_call_steps(
    id: ExprId,
    callee: ExprId,
    callee_name: SymId,
    args: &[CallArg],
    expected: Option<&[TypeId]>,
    span: Span,
    work: &mut Vec<Step>,
) {
    work.push(Step::FinishCall {
        id,
        callee: Some(callee),
        callee_name,
        arg_meta: collect_arg_meta(args),
        has_callee_ty: false,
        span,
    });
    push_call_arg_steps(id, args, 0, expected, work);
}

fn resolve_builtin_coll_ctor(inputs: &CheckInputs<'_>, callee: ExprId) -> Option<SymId> {
    let (sym, name) = unshadowed_builtin_callee(inputs, callee)?;
    (crate::coll_ops::is_builtin_coll_ctor_name(name)
        || crate::join::is_builtin_join_fn_name(name)
        || crate::stream_ops::is_builtin_stream_fn_name(name)
        || name == "compile"
        || crate::persist_store_wire::StoreOpKind::from_builtin_name(name).is_some())
    .then_some(sym)
}

fn resolve_builtin_remap_fn<'a>(
    inputs: &'a CheckInputs<'_>,
    callee: ExprId,
) -> Option<(SymId, &'a str)> {
    let (sym, name) = unshadowed_builtin_callee(inputs, callee)?;
    crate::remap::is_builtin_remap_fn_name(name).then_some((sym, name))
}
fn unshadowed_builtin_callee<'a>(
    inputs: &'a CheckInputs<'_>,
    callee: ExprId,
) -> Option<(SymId, &'a str)> {
    let Expr::Name(sym) = inputs.ast.expr(callee)? else {
        return None;
    };
    let name = inputs.interner.resolve(*sym)?;
    let is_user_def = matches!(
        inputs.resolved.expr_resolution(callee),
        Some(zed_resolve::Resolution::Single(def_id))
            if inputs
                .resolved
                .def(*def_id)
                .is_some_and(|d| !matches!(d.kind, zed_resolve::DefKind::Prelude { .. }))
    ) || matches!(
        inputs.resolved.expr_resolution(callee),
        Some(zed_resolve::Resolution::Overload(_))
    );
    (!is_user_def).then_some((*sym, name))
}

fn after_call_callee(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call: (ExprId, ExprId, Span),
    args: &[CallArg],
    callee_ty: Option<TypeId>,
    work: &mut Vec<Step>,
) {
    let (id, callee, span) = call;
    let callee_name = match inputs.ast.expr(callee) {
        Some(Expr::Name(sym)) => *sym,
        _ => SymId(0),
    };
    let expected_params = crate::arrow_names::expr_shapes::prepare_call_arg_expectations(
        env, inputs, id, callee, callee_ty, args,
    );
    let arg_meta = collect_arg_meta(args);
    work.push(Step::FinishCall {
        id,
        callee: Some(callee),
        callee_name,
        arg_meta,
        has_callee_ty: true,
        span,
    });
    push_call_arg_steps(id, args, 0, expected_params.as_deref(), work);
}

struct FinishCallState {
    id: ExprId,
    callee: Option<ExprId>,
    callee_name: SymId,
    arg_meta: Vec<(Option<SymId>, Span)>,
    has_callee_ty: bool,
    span: Span,
}

fn finish_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    st: FinishCallState,
    vals: &mut Vec<TypeId>,
) {
    let start = vals.len().saturating_sub(st.arg_meta.len());
    let arg_tys: Vec<TypeId> = vals.drain(start..).collect();
    let callee_ty = if st.has_callee_ty { vals.pop() } else { None };
    let resolved_args: Vec<ResolvedCallArg> = st
        .arg_meta
        .into_iter()
        .zip(arg_tys)
        .map(|((label, sp), ty)| ResolvedCallArg {
            label,
            ty,
            span: sp,
        })
        .collect();
    let res = resolve_call_with_source(
        env,
        inputs,
        CallSite {
            call_id: st.id,
            callee_expr: st.callee,
            callee_ty,
            callee_name: st.callee_name,
            span: st.span,
        },
        &resolved_args,
    );
    let arg_tys_ref: Vec<TypeId> = resolved_args.iter().map(|a| a.ty).collect();
    crate::where_refine::check_call_and_ctor_refinements(env, inputs, st.id, &arg_tys_ref);
    crate::arrow_names::expr_shapes::check_selected_call_arrow_shapes(
        env,
        inputs,
        st.id,
        &resolved_args,
    );
    let res =
        crate::codec::surface::check_call(env, inputs, st.id, &resolved_args, res).unwrap_or(res);
    record(env, st.id, res, vals);
}

fn enter_method_call(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    site: (ExprId, Span),
    receiver: ExprId,
    method: SymId,
    args: Vec<CallArg>,
    work: &mut Vec<Step>,
) {
    let (id, span) = site;
    if unshadowed_builtin_callee(inputs, receiver).is_some_and(|(_, n)| n == "IntervalSet")
        || crate::user_grammar_wire::is_grammar_static_method(env, inputs, receiver, method)
    {
        return push_direct_call_steps(id, receiver, method, &args, None, span, work);
    }
    let recv_span = inputs.ast.expr_span(receiver).unwrap_or(span);
    work.push(Step::AfterMethodRecv {
        id,
        method,
        args,
        recv_span,
        span,
    });
    work.push(Step::EnterExpr {
        id: receiver,
        mode: CheckMode::Synth,
    });
}

fn after_method_recv(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call: (ExprId, SymId, Span, Span),
    recv_ty: Option<TypeId>,
    args: &[CallArg],
    work: &mut Vec<Step>,
) {
    let (id, method, recv_span, span) = call;
    let expected_params = expected_method_arg_types(env, inputs.resolved, id, recv_ty, args)
        .or_else(|| {
            crate::order::expected_builtin_method_param_types(env, inputs, method, recv_ty, args)
        });
    crate::arrow_names::expr_shapes::set_expected_method_arg_shapes(env, inputs, id, args);
    let mut arg_meta = Vec::with_capacity(args.len() + 1);
    arg_meta.push((None, recv_span));
    arg_meta.extend(collect_arg_meta(args));
    work.push(Step::FinishCall {
        id,
        callee: None,
        callee_name: method,
        arg_meta,
        has_callee_ty: false,
        span,
    });
    let arg_offset = usize::from(matches!(inputs.ast.expr(id), Some(Expr::Call { .. })));
    push_call_arg_steps(id, args, arg_offset, expected_params.as_deref(), work);
}
fn collect_arg_meta(args: &[CallArg]) -> Vec<(Option<SymId>, Span)> {
    args.iter()
        .filter(|a| a.value.is_some() || a.label.is_some())
        .map(|a| (a.label, a.span))
        .collect()
}

fn push_call_arg_steps(
    call_id: ExprId,
    args: &[CallArg],
    arg_offset: usize,
    expected: Option<&[TypeId]>,
    work: &mut Vec<Step>,
) {
    for (idx, arg) in args.iter().enumerate().rev() {
        let mode = expected
            .and_then(|v| v.get(idx).copied())
            .map_or(CheckMode::Synth, CheckMode::Check);
        if let Some(e) = arg.value {
            work.push(Step::EnterExpr { id: e, mode });
        } else if let Some(name) = arg.label {
            let pun_idx = u32::try_from(idx + arg_offset).unwrap_or(u32::MAX);
            work.push(Step::EvalPunArg {
                name,
                span: arg.span,
                site: PunSite::CallArg(call_id, pun_idx),
                mode,
            });
        }
    }
}
