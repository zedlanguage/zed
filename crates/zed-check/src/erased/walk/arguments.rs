//! Walk call arguments in the context of their selected parameter.
#![forbid(unsafe_code)]

use super::super::model::{ErasedRefusal, SpecContext};
use super::{CallableOrigin, WalkState, WalkTask, check_item_read, expr_callable_origin, sym_str};
use zed_syntax::ast::{CallArg, Param};

pub(super) fn push_params(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    params: &[Param],
    args: &[CallArg],
    ctx: SpecContext,
) {
    let erased: zed_hash::FastHashSet<_> = params
        .iter()
        .filter(|p| state.ast.is_erased_param(p))
        .map(|p| p.name)
        .collect();
    for (i, arg) in args.iter().enumerate() {
        let name = arg.label.or_else(|| params.get(i).map(|p| p.name));
        let ctx = if name.is_some_and(|n| erased.contains(&n)) {
            SpecContext::ErasedExpr
        } else {
            ctx
        };
        push_call_arg(state, stack, arg, ctx, false);
    }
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
