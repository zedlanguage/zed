//! Flow-sensitive occurrence narrowing for collection quantifiers and emptiness
//! checks (`design/03-03 §3.4.1`):
//!
//! - `m.isEmpty` / `m.nonEmpty` narrows `Array` length to `len == 0` vs `len >= 1`.
//! - `m.any(p) == true` narrows `m` non-empty (`len >= 1`).
//! - `m.all(v -> v is T)` narrows element type `V` to `V & T` (or `V \ T` for `is not T`).
//! - `m.none(v -> v is #err)` subtracts `#err` from element type `V`.

#![forbid(unsafe_code)]

use zed_domains::{Congruence, IntDomain, Interval};
use zed_num::Int;
use zed_resolve::DefId;
use zed_syntax::ast::{BinOp, Expr, ExprId};
use zed_types::{TypeId, TypeNode};

use crate::env::TypeEnv;
use crate::narrow::{lower_is_test_type, resolve_single_var};
use crate::narrow_arith::NarrowCtx;

/// Combined collection narrowing entrypoint invoked from [`crate::narrow`]:
/// runs both map-guarantee narrowing and collection-quantifier narrowing.
pub(crate) fn narrow_coll_cond(env: &mut TypeEnv, ctx: NarrowCtx<'_>, expr: &Expr, pol: bool) {
    crate::coll_ops::map_guarantee::narrow_map_cond(env, ctx, expr, pol);
    try_narrow_coll_quant(env, ctx, expr, pol);
}

/// Applies collection-quantifier narrowing when `expr` is `.isEmpty`, `.nonEmpty`,
/// `.any(p)`, `.all(v -> v is T)`, `.none(v -> v is T)`, or `quant == bool_lit`.
pub(crate) fn try_narrow_coll_quant(
    env: &mut TypeEnv,
    ctx: NarrowCtx<'_>,
    expr: &Expr,
    pol: bool,
) -> bool {
    match expr {
        Expr::Binary {
            op: op @ (BinOp::Eq | BinOp::Ne),
            lhs,
            rhs,
        } => narrow_bool_eq(env, ctx, *op == BinOp::Ne, *lhs, *rhs, pol),
        Expr::Field {
            receiver: base,
            field,
        } => {
            let Some(name) = ctx.interner.resolve(*field) else {
                return false;
            };
            narrow_zero_arg_prop(env, ctx, *base, name, pol)
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => {
            let Some(name) = ctx.interner.resolve(*method) else {
                return false;
            };
            if args.is_empty() {
                return narrow_zero_arg_prop(env, ctx, *receiver, name, pol);
            }
            if args.len() == 1
                && let Some(pred_id) = args[0].value
            {
                return narrow_pred_quant(env, ctx, *receiver, name, pred_id, pol);
            }
            false
        }
        _ => false,
    }
}

fn narrow_bool_eq(
    env: &mut TypeEnv,
    ctx: NarrowCtx<'_>,
    is_ne: bool,
    lhs: ExprId,
    rhs: ExprId,
    pol: bool,
) -> bool {
    let (target_id, lit) = match (ctx.ast.expr(lhs), ctx.ast.expr(rhs)) {
        (_, Some(Expr::Bool(b))) => (lhs, *b),
        (Some(Expr::Bool(b)), _) => (rhs, *b),
        _ => return false,
    };
    let eff_pol = (pol ^ is_ne) == lit;
    let Some(target) = ctx.ast.expr(target_id) else {
        return false;
    };
    try_narrow_coll_quant(env, ctx, target, eff_pol)
}

fn narrow_zero_arg_prop(
    env: &mut TypeEnv,
    ctx: NarrowCtx<'_>,
    recv: ExprId,
    name: &str,
    pol: bool,
) -> bool {
    let Some(def) = resolve_var_def(ctx, recv) else {
        return false;
    };
    match name {
        "isEmpty" => narrow_len_emptiness(env, def, pol),
        "nonEmpty" => narrow_len_emptiness(env, def, !pol),
        "any" if pol => narrow_len_emptiness(env, def, false),
        _ => false,
    }
}

fn narrow_pred_quant(
    env: &mut TypeEnv,
    ctx: NarrowCtx<'_>,
    recv: ExprId,
    name: &str,
    pred_id: ExprId,
    pol: bool,
) -> bool {
    let Some(def) = resolve_var_def(ctx, recv) else {
        return false;
    };
    match name {
        "any" if pol => narrow_len_emptiness(env, def, false),
        "all" if pol => {
            let Some((target_ty, negated)) = extract_elem_is_predicate(env, ctx, pred_id) else {
                return false;
            };
            narrow_coll_elem_ty(env, def, target_ty, negated)
        }
        "none" if pol => {
            let Some((target_ty, negated)) = extract_elem_is_predicate(env, ctx, pred_id) else {
                return false;
            };
            narrow_coll_elem_ty(env, def, target_ty, !negated)
        }
        _ => false,
    }
}

fn resolve_var_def(ctx: NarrowCtx<'_>, mut expr: ExprId) -> Option<DefId> {
    loop {
        match ctx.ast.expr(expr)? {
            Expr::Name(_) => return resolve_single_var(ctx.ast, ctx.resolved, expr),
            Expr::Annotated { expr: inner, .. } => expr = *inner,
            _ => return None,
        }
    }
}

fn narrow_len_emptiness(env: &mut TypeEnv, def: DefId, is_empty: bool) -> bool {
    let Some(cur_ty) = env.effective_type(def) else {
        return false;
    };
    let Some(TypeNode::Array { elem, len }) = env.arena.get(cur_ty).cloned() else {
        return false;
    };
    let Some(constraint) = (if is_empty {
        Some(IntDomain::singleton(Int::zero()))
    } else {
        IntDomain::reduce(Interval::at_least(Int::one()), Congruence::top(), None)
    }) else {
        return false;
    };
    let next_len = match len {
        Some(existing) => match existing.meet(&constraint, 256) {
            Ok(Some(d)) => d,
            Ok(None) => {
                env.mark_unreachable();
                return true;
            }
            Err(_) => constraint,
        },
        None => constraint,
    };
    let next_ty = env.arena.array_len(elem, next_len);
    crate::narrow::apply_narrowed_type(env, def, next_ty);
    true
}

fn extract_elem_is_predicate(
    env: &mut TypeEnv,
    ctx: NarrowCtx<'_>,
    mut pred_id: ExprId,
) -> Option<(TypeId, bool)> {
    loop {
        match ctx.ast.expr(pred_id)? {
            Expr::Annotated { expr, .. } => pred_id = *expr,
            Expr::Lambda { params, body } if params.len() == 1 => {
                let param_sym = params[0].name;
                return extract_is_on_param(env, ctx, *body, param_sym, false);
            }
            _ => return None,
        }
    }
}

fn extract_is_on_param(
    env: &mut TypeEnv,
    ctx: NarrowCtx<'_>,
    mut body: ExprId,
    param_sym: zed_intern::SymId,
    flip: bool,
) -> Option<(TypeId, bool)> {
    loop {
        match ctx.ast.expr(body)? {
            Expr::Annotated { expr, .. } => body = *expr,
            Expr::Unary {
                op: zed_syntax::ast::UnaryOp::Not,
                operand,
            } => return extract_is_on_param(env, ctx, *operand, param_sym, !flip),
            Expr::Is {
                expr: target,
                negated,
                ty,
            } => {
                if matches!(ctx.ast.expr(*target), Some(Expr::Name(s)) if *s == param_sym) {
                    let lowered = lower_is_test_type(env, ctx.ast, ctx.resolved, ctx.interner, *ty);
                    return Some((lowered, *negated ^ flip));
                }
                return None;
            }
            _ => return None,
        }
    }
}

fn narrow_coll_elem_ty(
    env: &mut TypeEnv,
    def: DefId,
    target_ty: TypeId,
    subtract_mode: bool,
) -> bool {
    let Some(cur_ty) = env.effective_type(def) else {
        return false;
    };
    let refine = |arena: &mut zed_types::TypeArena, elem: TypeId| {
        if subtract_mode {
            arena.diff(elem, target_ty)
        } else {
            arena.inter([elem, target_ty])
        }
    };
    let next_ty = match env.arena.get(cur_ty).cloned() {
        Some(TypeNode::Array { elem, len }) => {
            let next_elem = refine(&mut env.arena, elem);
            match len {
                Some(d) => env.arena.array_len(next_elem, d),
                None => env.arena.array(next_elem),
            }
        }
        Some(TypeNode::Set(elem)) => {
            let next_elem = refine(&mut env.arena, elem);
            env.arena.set(next_elem)
        }
        Some(TypeNode::Morphism {
            guarantee,
            permission,
            val,
            finite,
        }) => {
            let next_val = refine(&mut env.arena, val);
            env.arena.intern(TypeNode::Morphism {
                guarantee,
                permission,
                val: next_val,
                finite,
            })
        }
        _ => return false,
    };
    crate::narrow::apply_narrowed_type(env, def, next_ty);
    true
}
