//! Call, immediately-invoked lambda, method-call, and first-class name-use
//! purity transitions for [`super::WalkState`].

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, BindTarget, CallArg, Decl, DeclId, Expr, ExprId, Param, RecordField, TypeId,
};

use super::super::arrow::{
    first_omitted_record_impure_default, first_unsupplied_impure_default,
    record_target_default_origin, type_contains_arrow,
};
use super::super::model::{ErasedRefusal, SpecContext};
use super::super::recv::merge_bind_recv_kind;
use super::super::struct_coerce::{
    check_ctor_arg_coercions, check_param_arg_coercions, check_record_field_coercions,
    check_struct_to_record_coercion,
};
use super::super::type_scope::resolve_type_kind_in;
use super::arguments::{push_call_arg, push_params};
use super::origin::{CallableOrigin, expr_callable_origin, param_origin};
use super::{
    RecvKind, WalkState, WalkTask, check_item_read, infer_receiver_kind, infer_receiver_struct,
    sym_str,
};

/// Checks a non-callee `Expr::Name(sym)` reference for impure callable escape.
pub(in super::super) fn check_impure_name_use(
    state: &mut WalkState<'_>,
    sym: SymId,
    span: Span,
    ctx: SpecContext,
) {
    if ctx.requires_pure_expr() && state.callable_origin_of_name(sym) == CallableOrigin::Impure {
        state.refusals.push(ErasedRefusal::ImpureExpr {
            span,
            construct: format!(
                "reference to impure callable `{}`",
                sym_str(state.interner, sym)
            ),
        });
    }
}

pub(in super::super) fn step_call(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    callee: ExprId,
    args: &[CallArg],
    span: Span,
    ctx: SpecContext,
) {
    match state.ast.expr(callee) {
        Some(Expr::Lambda { params, body }) => {
            step_iife_call(state, stack, params, *body, args, ctx);
        }
        Some(Expr::Name(sym)) => {
            check_item_read(state, *sym, span, ctx);
            if ctx.requires_pure_expr() {
                let origin = state.callable_origin_of_name(*sym);
                if origin != CallableOrigin::KnownPure {
                    state.refusals.push(ErasedRefusal::ImpureExpr {
                        span,
                        construct: format!("call `{}`", sym_str(state.interner, *sym)),
                    });
                }
            }
            let ctor_decl = (!state.var_structs.contains_key(sym))
                .then(|| state.struct_scope.get(*sym))
                .flatten();
            if let Some(d) = ctor_decl {
                check_ctor_arg_coercions(state, d, args, ctx);
                if ctx.requires_pure_expr()
                    && let Some(fname) = first_unsupplied_impure_default(state, d, args)
                {
                    state.refusals.push(ErasedRefusal::ImpureExpr {
                        span,
                        construct: format!(
                            "struct `{}` impure default for `{}`",
                            sym_str(state.interner, *sym),
                            sym_str(state.interner, fname)
                        ),
                    });
                }
            } else if let Some((fn_decl, is_local)) = state.resolve_callee_fn_decl(*sym)
                && let Some(Decl::Function { params, .. }) = state.ast.decl(fn_decl)
            {
                check_param_arg_coercions(state, params, args, is_local, false, ctx);
                push_params(state, stack, params, args, ctx);
                return;
            }
            for arg in args {
                let arg_ctx = match (ctor_decl, arg.label) {
                    (Some(d), Some(field)) if state.index.erased_fields.contains(&(d, field)) => {
                        SpecContext::ErasedExpr
                    }
                    _ => ctx,
                };
                push_call_arg(state, stack, arg, arg_ctx, false);
            }
        }
        _ => {
            if ctx.requires_pure_expr()
                && matches!(
                    expr_callable_origin(state, callee),
                    CallableOrigin::UnknownFn | CallableOrigin::UnknownParam
                )
            {
                state.refusals.push(ErasedRefusal::ImpureExpr {
                    span,
                    construct: "indirect call with unknown effect".to_owned(),
                });
            }
            for arg in args {
                push_call_arg(state, stack, arg, ctx, false);
            }
            stack.push(WalkTask::Expr(callee, ctx));
        }
    }
}

fn map_iife_arg_slots(
    params: &[Param],
    args: &[CallArg],
) -> (Vec<Option<usize>>, Vec<Option<usize>>) {
    let mut param_to_arg = vec![None; params.len()];
    let mut arg_to_param = vec![None; args.len()];
    for (ai, arg) in args.iter().enumerate() {
        if let Some(lbl) = arg.label
            && let Some(pi) = params.iter().position(|p| p.name == lbl)
            && param_to_arg[pi].is_none()
        {
            param_to_arg[pi] = Some(ai);
            arg_to_param[ai] = Some(pi);
        }
    }
    let mut next_p = 0usize;
    for (ai, arg) in args.iter().enumerate() {
        if arg.label.is_some() {
            continue;
        }
        while next_p < params.len() && param_to_arg[next_p].is_some() {
            next_p += 1;
        }
        if next_p < params.len() {
            param_to_arg[next_p] = Some(ai);
            arg_to_param[ai] = Some(next_p);
            next_p += 1;
        }
    }
    (param_to_arg, arg_to_param)
}

fn step_iife_call(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    params: &[Param],
    body: ExprId,
    args: &[CallArg],
    ctx: SpecContext,
) {
    // Under A7 universal calls, lambda invocations accept named arguments in any
    // order alongside positional prefixes, evaluating omitted defaults left-to-right.
    check_param_arg_coercions(state, params, args, true, false, ctx);
    let (param_to_arg, arg_to_param) = map_iife_arg_slots(params, args);
    let arg_origins: Vec<CallableOrigin> = args
        .iter()
        .map(|arg| {
            if let Some(v) = arg.value {
                expr_callable_origin(state, v)
            } else if let Some(lbl) = arg.label {
                state.callable_origin_of_name(lbl)
            } else {
                CallableOrigin::UnknownFn
            }
        })
        .collect();
    stack.push(WalkTask::SetFnCtx(
        state.fn_ctx,
        state.fn_ret_struct,
        state.fn_ret_ty,
    ));
    stack.push(WalkTask::PopScope);
    stack.push(WalkTask::Expr(body, ctx));
    for (idx, p) in params.iter().enumerate().rev() {
        let p_kind = p.ty.and_then(|t| {
            resolve_type_kind_in(state.ast, state.index, Some(&state.type_scope), None, t)
        });
        let erased = state.ast.is_erased_param(p);
        if let Some(ai) = param_to_arg[idx] {
            stack.push(WalkTask::BindLocal(p.name, p_kind, erased, arg_origins[ai]));
        } else if let Some(def) = p.default {
            let p_struct = match p_kind {
                Some(RecvKind::Struct(d)) => Some(d),
                _ => None,
            };
            stack.push(WalkTask::BindLocalFromExpr(p.name, p_kind, erased, def));
            if let Some(t) = p.ty {
                stack.push(WalkTask::CheckCoercion(def, t, ctx));
            }
            push_expr_with_target(stack, def, ctx, p_struct);
        } else {
            let orig = param_origin(state.ast, state.index, &state.type_scope, p, true);
            stack.push(WalkTask::BindLocal(p.name, p_kind, erased, orig));
        }
    }
    stack.push(WalkTask::EnterScope);
    stack.push(WalkTask::SetFnCtx(ctx, None, None));
    for (i, arg) in args.iter().enumerate().rev() {
        let arg_ctx = if arg_to_param[i]
            .and_then(|pi| params.get(pi))
            .is_some_and(|p| state.ast.is_erased_param(p))
        {
            SpecContext::ErasedExpr
        } else {
            ctx
        };
        push_call_arg(state, stack, arg, arg_ctx, true);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "single method/mut-method walker keeps pure-check and argument dispatch unified"
)]
pub(in super::super) fn step_method_call(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    receiver: ExprId,
    method: SymId,
    args: &[CallArg],
    span: Span,
    ctx: SpecContext,
    is_mut: bool,
) {
    if is_mut {
        if ctx.requires_pure_expr() {
            state.refusals.push(ErasedRefusal::ImpureExpr {
                span,
                construct: format!("mutating call `*.{}`", sym_str(state.interner, method)),
            });
        }
    } else {
        check_item_read(state, method, span, ctx);
        if ctx.requires_pure_expr() && state.is_impure_method_call(method) {
            state.refusals.push(ErasedRefusal::ImpureExpr {
                span,
                construct: format!("method `{}`", sym_str(state.interner, method)),
            });
        }
    }
    if !args.is_empty()
        && let Some(recv_decl) = infer_receiver_struct(state, receiver)
        && let Some(Some(mdecl)) = state.index.top_method_decls.get(&(recv_decl, method))
        && let Some(Decl::Method { params, .. }) = state.ast.decl(*mdecl)
    {
        check_param_arg_coercions(state, params, args, false, false, ctx);
        push_params(state, stack, params, args, ctx);
    } else {
        for arg in args {
            push_call_arg(state, stack, arg, ctx, false);
        }
    }
    if ctx.requires_pure_expr()
        && expr_callable_origin(state, receiver) == CallableOrigin::UnknownFn
    {
        let rspan = state.ast.expr_span(receiver).unwrap_or(span);
        state.refusals.push(ErasedRefusal::ImpureExpr {
            span: rspan,
            construct: "function-valued receiver with unknown effect".to_owned(),
        });
    }
    stack.push(WalkTask::Expr(receiver, ctx));
}

/// Returns a specification context ONLY for bare specification-body annotations
/// (`@erased`, bare `@law`, bare `@proof`).
///
/// `@ensure`, `@invariant`, and argument-bearing `@law(...)` / `@proof(...)`
/// validate their own arguments in specification context via [`push_annot_tasks`]
/// while keeping the annotated runtime body in its enclosing context (`design/04-06 §5`).
pub(in super::super) fn body_spec_context(
    annots: &[Annot],
    interner: &Interner,
) -> Option<SpecContext> {
    for a in annots {
        match interner.resolve(a.name).unwrap_or("") {
            "erased" => return Some(SpecContext::ErasedExpr),
            "law" if a.args.is_empty() && !a.has_parens => return Some(SpecContext::Law),
            "proof" if a.args.is_empty() && !a.has_parens => return Some(SpecContext::Proof),
            _ => {}
        }
    }
    None
}

fn single_annot_arg_context(a: &Annot, interner: &Interner) -> Option<SpecContext> {
    match interner.resolve(a.name).unwrap_or("") {
        "ensure" => Some(SpecContext::Ensure),
        "invariant" => Some(SpecContext::Invariant),
        "law" => Some(SpecContext::Law),
        "proof" => Some(SpecContext::Proof),
        _ => None,
    }
}

pub(in super::super) fn push_annot_tasks(
    stack: &mut Vec<WalkTask>,
    annots: &[Annot],
    interner: &Interner,
    fallback: SpecContext,
) {
    for a in annots {
        let name = interner.resolve(a.name).unwrap_or("");
        if name == "erased" {
            continue;
        }
        let ctx = single_annot_arg_context(a, interner).unwrap_or(fallback);
        for arg in &a.args {
            if let Some(v) = arg.value {
                stack.push(WalkTask::Expr(v, ctx));
            }
        }
    }
}

pub(in super::super) fn step_record_fields(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    fields: &[RecordField],
    span: Span,
    ctx: SpecContext,
    target_struct: Option<DeclId>,
) {
    if let Some(d) = target_struct {
        check_record_field_coercions(state, d, fields, ctx);
        if ctx.requires_pure_expr()
            && let Some(fname) = first_omitted_record_impure_default(state, d, fields)
        {
            state.refusals.push(ErasedRefusal::ImpureExpr {
                span,
                construct: format!(
                    "struct `{}` impure default for `{}`",
                    sym_str(state.interner, state.index.struct_name(d)),
                    sym_str(state.interner, fname)
                ),
            });
        }
    }
    for f in fields {
        let fctx = if state.index.is_erased_record_field(target_struct, f.name) {
            SpecContext::ErasedExpr
        } else {
            ctx
        };
        if let Some(v) = f.value {
            stack.push(WalkTask::Expr(v, fctx));
        } else {
            check_item_read(state, f.name, f.span, fctx);
            check_impure_name_use(state, f.name, f.span, fctx);
        }
    }
}

pub(in super::super) fn push_expr_with_target(
    stack: &mut Vec<WalkTask>,
    value: ExprId,
    ctx: SpecContext,
    target_struct: Option<DeclId>,
) {
    match target_struct {
        Some(d) => stack.push(WalkTask::TargetExpr(value, ctx, d)),
        None => stack.push(WalkTask::Expr(value, ctx)),
    }
}

pub(in super::super) fn check_empty_struct_default(
    state: &mut WalkState<'_>,
    span: Span,
    ctx: SpecContext,
    target_struct: Option<DeclId>,
) {
    if ctx.requires_pure_expr()
        && let Some(d) = target_struct
        && let Some(fname) = first_omitted_record_impure_default(state, d, &[])
    {
        state.refusals.push(ErasedRefusal::ImpureExpr {
            span,
            construct: format!(
                "struct `{}` impure default for `{}`",
                sym_str(state.interner, state.index.struct_name(d)),
                sym_str(state.interner, fname)
            ),
        });
    }
}

pub(in super::super) fn step_bind_targets(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    targets: &[BindTarget],
    ty: Option<TypeId>,
    value: ExprId,
    ctx: SpecContext,
    is_erased: bool,
) {
    let explicit_kind = ty.and_then(|t| {
        resolve_type_kind_in(state.ast, state.index, Some(&state.type_scope), None, t)
    });
    let explicit_struct = match explicit_kind {
        Some(RecvKind::Struct(d)) => Some(d),
        _ => None,
    };
    let inferred_kind = infer_receiver_kind(state, value);
    if let Some(t) = ty {
        let vspan = state.ast.expr_span(value).unwrap_or_else(Span::synthetic);
        check_struct_to_record_coercion(state, t, true, None, inferred_kind, vspan, ctx);
    }
    let single_kind = merge_bind_recv_kind(explicit_kind, inferred_kind);
    let raw_origin = record_target_default_origin(state, explicit_struct, value)
        .join(expr_callable_origin(state, value));
    let rhs_origin = if raw_origin == CallableOrigin::UnknownParam
        && ty.is_some_and(|t| {
            type_contains_arrow(state.ast, state.index, Some(&state.type_scope), t)
        }) {
        CallableOrigin::UnknownFn
    } else {
        raw_origin
    };
    let is_single = targets.len() == 1;
    for target in targets {
        if let BindTarget::Name(sym) = target {
            let bound = if is_single { single_kind } else { None };
            stack.push(WalkTask::BindLocal(*sym, bound, is_erased, rhs_origin));
        }
    }
    push_expr_with_target(stack, value, ctx, explicit_struct);
}

#[expect(
    clippy::too_many_arguments,
    reason = "LIFO param binder threads scope, return struct/type coercion target, and lambda flag"
)]
pub(in super::super) fn push_scoped_params(
    state: &WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    params: &[Param],
    body: ExprId,
    ctx: SpecContext,
    ret_struct: Option<DeclId>,
    ret_ty: Option<TypeId>,
    is_lambda: bool,
) {
    // Push in LIFO order so execution runs: SetFnCtx -> EnterScope ->
    // (p_0.default, BindLocal p_0) -> (p_1.default, BindLocal p_1) -> body -> PopScope (`R6-R7-U3`).
    stack.push(WalkTask::SetFnCtx(
        state.fn_ctx,
        state.fn_ret_struct,
        state.fn_ret_ty,
    ));
    stack.push(WalkTask::PopScope);
    if let Some(rt) = ret_ty {
        stack.push(WalkTask::CheckCoercion(body, rt, ctx));
    }
    push_expr_with_target(stack, body, ctx, ret_struct);
    for p in params.iter().rev() {
        let p_kind = p.ty.and_then(|t| {
            resolve_type_kind_in(state.ast, state.index, Some(&state.type_scope), None, t)
        });
        let p_orig = param_origin(state.ast, state.index, &state.type_scope, p, is_lambda);
        stack.push(WalkTask::BindLocal(
            p.name,
            p_kind,
            state.ast.is_erased_param(p),
            p_orig,
        ));
        if let Some(def) = p.default {
            let p_struct = match p_kind {
                Some(RecvKind::Struct(d)) => Some(d),
                _ => None,
            };
            if let Some(t) = p.ty {
                stack.push(WalkTask::CheckCoercion(def, t, ctx));
            }
            push_expr_with_target(stack, def, ctx, p_struct);
        }
    }
    stack.push(WalkTask::EnterScope);
    stack.push(WalkTask::SetFnCtx(ctx, ret_struct, ret_ty));
}
