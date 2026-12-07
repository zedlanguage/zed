//! Call, immediately-invoked lambda, method-call, and first-class name-use
//! purity transitions for [`super::WalkState`].

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, BindTarget, CallArg, Expr, ExprId, Param, RecordField, StructField, TypeId,
};

use super::super::model::{ErasedRefusal, SpecContext};
use super::origin::{
    CallableOrigin, expr_callable_origin, param_origin, record_target_has_impure_default,
    type_contains_arrow,
};
use super::{
    RecvKind, WalkState, WalkTask, check_item_read, infer_receiver_kind, resolve_type_kind,
    sym_str, walk_expr_with_target,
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
            let ctor_struct = (!state.var_structs.contains_key(sym)
                && state.index.struct_names.contains(sym))
            .then_some(*sym);
            if ctx.requires_pure_expr()
                && let Some(s) = ctor_struct
                && let Some(fname) = state.index.first_unsupplied_impure_default(s, args)
            {
                state.refusals.push(ErasedRefusal::ImpureExpr {
                    span,
                    construct: format!(
                        "struct `{}` impure default for `{}`",
                        sym_str(state.interner, s),
                        sym_str(state.interner, fname)
                    ),
                });
            }
            for arg in args {
                let arg_ctx = match (ctor_struct, arg.label) {
                    (Some(s), Some(field)) if state.index.erased_fields.contains(&(s, field)) => {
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

fn step_iife_call(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    params: &[Param],
    body: ExprId,
    args: &[CallArg],
    ctx: SpecContext,
) {
    stack.push(WalkTask::SetFnCtx(state.fn_ctx, state.fn_ret_struct));
    stack.push(WalkTask::PopScope);
    stack.push(WalkTask::Expr(body, ctx));
    for (idx, p) in params.iter().enumerate() {
        let p_kind =
            p.ty.and_then(|t| resolve_type_kind(state.ast, state.index, t));
        let matched = args
            .iter()
            .find(|a| a.label == Some(p.name))
            .or_else(|| args.get(idx).filter(|a| a.label.is_none()));
        let origin = if let Some(arg) = matched {
            if let Some(v) = arg.value {
                expr_callable_origin(state, v)
            } else if let Some(lbl) = arg.label {
                state.callable_origin_of_name(lbl)
            } else {
                param_origin(state.ast, state.index, p)
            }
        } else if let Some(def) = p.default {
            expr_callable_origin(state, def)
        } else {
            param_origin(state.ast, state.index, p)
        };
        stack.push(WalkTask::BindLocal(p.name, p_kind, false, origin));
    }
    stack.push(WalkTask::EnterScope);
    stack.push(WalkTask::SetFnCtx(ctx, None));
    for p in params {
        if let Some(def) = p.default {
            let p_struct = match p
                .ty
                .and_then(|t| resolve_type_kind(state.ast, state.index, t))
            {
                Some(RecvKind::Struct(s)) => Some(s),
                _ => None,
            };
            push_expr_with_target(stack, def, ctx, p_struct);
        }
    }
    for arg in args {
        push_call_arg(state, stack, arg, ctx, true);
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
    for arg in args {
        push_call_arg(state, stack, arg, ctx, false);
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

pub(in super::super) fn push_call_arg(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    arg: &CallArg,
    ctx: SpecContext,
    allow_unknown_fn: bool,
) {
    if let Some(v) = arg.value {
        if !allow_unknown_fn
            && ctx.requires_pure_expr()
            && expr_callable_origin(state, v) == CallableOrigin::UnknownFn
        {
            let sp = state.ast.expr_span(v).unwrap_or(arg.span);
            state.refusals.push(ErasedRefusal::ImpureExpr {
                span: sp,
                construct: "function-valued argument with unknown effect".to_owned(),
            });
        }
        stack.push(WalkTask::Expr(v, ctx));
    } else if let Some(label) = arg.label {
        check_item_read(state, label, arg.span, ctx);
        if ctx.requires_pure_expr() {
            match state.callable_origin_of_name(label) {
                CallableOrigin::Impure => {
                    state.refusals.push(ErasedRefusal::ImpureExpr {
                        span: arg.span,
                        construct: format!(
                            "reference to impure callable `{}`",
                            sym_str(state.interner, label)
                        ),
                    });
                }
                CallableOrigin::UnknownFn if !allow_unknown_fn => {
                    state.refusals.push(ErasedRefusal::ImpureExpr {
                        span: arg.span,
                        construct: "function-valued argument with unknown effect".to_owned(),
                    });
                }
                CallableOrigin::KnownPure
                | CallableOrigin::UnknownParam
                | CallableOrigin::UnknownFn => {}
            }
        }
    }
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
    target_struct: Option<SymId>,
) {
    if ctx.requires_pure_expr()
        && let Some(s) = target_struct
        && let Some(fname) = state.index.first_omitted_record_impure_default(s, fields)
    {
        state.refusals.push(ErasedRefusal::ImpureExpr {
            span,
            construct: format!(
                "struct `{}` impure default for `{}`",
                sym_str(state.interner, s),
                sym_str(state.interner, fname)
            ),
        });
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
    target_struct: Option<SymId>,
) {
    match target_struct {
        Some(s) => stack.push(WalkTask::TargetExpr(value, ctx, s)),
        None => stack.push(WalkTask::Expr(value, ctx)),
    }
}

pub(in super::super) fn check_empty_struct_default(
    state: &mut WalkState<'_>,
    span: Span,
    ctx: SpecContext,
    target_struct: Option<SymId>,
) {
    if ctx.requires_pure_expr()
        && let Some(s) = target_struct
        && let Some(fname) = state.index.first_omitted_record_impure_default(s, &[])
    {
        state.refusals.push(ErasedRefusal::ImpureExpr {
            span,
            construct: format!(
                "struct `{}` impure default for `{}`",
                sym_str(state.interner, s),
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
    let explicit_kind = ty.and_then(|t| resolve_type_kind(state.ast, state.index, t));
    let explicit_struct = match explicit_kind {
        Some(RecvKind::Struct(s)) => Some(s),
        _ => None,
    };
    let single_kind = explicit_kind.or_else(|| infer_receiver_kind(state, value));
    let raw_origin = if record_target_has_impure_default(state, explicit_struct, value) {
        CallableOrigin::Impure
    } else {
        expr_callable_origin(state, value)
    };
    let rhs_origin = if raw_origin == CallableOrigin::UnknownParam
        && ty.is_some_and(|t| type_contains_arrow(state.ast, state.index, t))
    {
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

pub(in super::super) fn push_scoped_params(
    state: &WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    params: &[Param],
    body: ExprId,
    ctx: SpecContext,
    ret_struct: Option<SymId>,
) {
    stack.push(WalkTask::SetFnCtx(state.fn_ctx, state.fn_ret_struct));
    stack.push(WalkTask::PopScope);
    push_expr_with_target(stack, body, ctx, ret_struct);
    for p in params {
        let p_kind =
            p.ty.and_then(|t| resolve_type_kind(state.ast, state.index, t));
        let p_orig = param_origin(state.ast, state.index, p);
        stack.push(WalkTask::BindLocal(p.name, p_kind, false, p_orig));
    }
    stack.push(WalkTask::EnterScope);
    stack.push(WalkTask::SetFnCtx(ctx, ret_struct));
    for p in params {
        if let Some(def) = p.default {
            let p_struct = match p
                .ty
                .and_then(|t| resolve_type_kind(state.ast, state.index, t))
            {
                Some(RecvKind::Struct(s)) => Some(s),
                _ => None,
            };
            push_expr_with_target(stack, def, ctx, p_struct);
        }
    }
}

/// Audits struct field default expressions with sibling fields lexically bound
/// so non-erased defaults reading `@erased` sibling fields fail closed while
/// `@erased` defaults may read sibling ghost fields.
pub(in super::super) fn audit_struct_defaults(
    state: &mut WalkState<'_>,
    struct_name: SymId,
    fields: &[StructField],
) {
    state.enter_scope();
    for f in fields {
        if let StructField::Typed {
            name: fname, ty, ..
        } = f
        {
            let is_erased = state.index.erased_fields.contains(&(struct_name, *fname));
            let kind = resolve_type_kind(state.ast, state.index, *ty);
            let origin = if type_contains_arrow(state.ast, state.index, *ty) {
                CallableOrigin::UnknownFn
            } else {
                CallableOrigin::UnknownParam
            };
            state.bind_local(*fname, kind, is_erased, origin);
        }
    }
    for f in fields {
        if let StructField::Typed {
            name: fname,
            ty,
            default: Some(def_expr),
            ..
        } = f
        {
            let fctx = if state.index.erased_fields.contains(&(struct_name, *fname)) {
                SpecContext::ErasedExpr
            } else {
                SpecContext::Runtime
            };
            let tgt = match resolve_type_kind(state.ast, state.index, *ty) {
                Some(RecvKind::Struct(s)) => Some(s),
                _ => None,
            };
            walk_expr_with_target(state, *def_expr, fctx, tgt);
        }
    }
    state.pop_scope();
}
