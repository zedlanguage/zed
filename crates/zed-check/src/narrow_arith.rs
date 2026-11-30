//! Linear arithmetic (`x ± y cmp c`, `k * x cmp c`) and Euclidean modulo
//! (`x mod m == r`) preimage guard extraction helpers for [`crate::narrow`].

use zed_domains::preimage::Guard;
use zed_domains::{CmpOp, VarId};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{DefId, ResolvedUnit};
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId};

use crate::env::TypeEnv;
use crate::narrow::{apply_guard_1, apply_two_var_guard, apply_var_cmp_const, resolve_single_var};
use crate::ty_lower::eval_const_int;

#[derive(Clone, Copy)]
pub(crate) struct NarrowCtx<'a> {
    pub ast: &'a AstArena,
    pub resolved: &'a ResolvedUnit,
    pub interner: &'a Interner,
}

/// Exact classification of a `x mod m (== | !=) r` guard.
pub(crate) enum ModGuardOutcome {
    /// Sound congruence narrowing `x ≡ rem (mod modulus)`.
    Congruence(DefId, Int, Int),
    /// Statically impossible (`x mod m == r` with `r < 0` or `r >= m`).
    Unreachable(DefId),
    /// Statically always true (`x mod m != r` with `r < 0` or `r >= m`).
    Tautology,
}

pub(crate) fn try_narrow_arith_cmp_const(
    env: &mut TypeEnv,
    ctx: NarrowCtx<'_>,
    expr_id: ExprId,
    op: CmpOp,
    rhs: Int,
) -> bool {
    let Some(Expr::Binary {
        op: arith_op,
        lhs,
        rhs: inner_rhs,
    }) = ctx.ast.expr(expr_id)
    else {
        return false;
    };
    match arith_op {
        BinOp::Add => narrow_add_cmp_const(env, ctx, *lhs, *inner_rhs, op, rhs),
        BinOp::Sub => narrow_sub_cmp_const(env, ctx, *lhs, *inner_rhs, op, rhs),
        BinOp::Mul => narrow_mul_cmp_const(env, ctx, *lhs, *inner_rhs, op, rhs),
        _ => false,
    }
}

fn narrow_add_cmp_const(
    env: &mut TypeEnv,
    ctx: NarrowCtx<'_>,
    lhs: ExprId,
    inner_rhs: ExprId,
    op: CmpOp,
    rhs: Int,
) -> bool {
    if let (Some(x), Some(y)) = (
        resolve_single_var(ctx.ast, ctx.resolved, lhs),
        resolve_single_var(ctx.ast, ctx.resolved, inner_rhs),
    ) {
        apply_two_var_guard(
            env,
            x,
            y,
            Guard::AddCmpConst {
                x: VarId(0),
                y: VarId(1),
                op,
                rhs,
            },
        );
        return true;
    }
    if let (Some(x), Some(k)) = (
        resolve_single_var(ctx.ast, ctx.resolved, lhs),
        eval_const_int(ctx.ast, ctx.interner, inner_rhs),
    ) {
        apply_var_cmp_const(env, x, op, rhs.sub(&k));
        return true;
    }
    if let (Some(k), Some(x)) = (
        eval_const_int(ctx.ast, ctx.interner, lhs),
        resolve_single_var(ctx.ast, ctx.resolved, inner_rhs),
    ) {
        apply_var_cmp_const(env, x, op, rhs.sub(&k));
        return true;
    }
    false
}

fn narrow_sub_cmp_const(
    env: &mut TypeEnv,
    ctx: NarrowCtx<'_>,
    lhs: ExprId,
    inner_rhs: ExprId,
    op: CmpOp,
    rhs: Int,
) -> bool {
    if let (Some(x), Some(y)) = (
        resolve_single_var(ctx.ast, ctx.resolved, lhs),
        resolve_single_var(ctx.ast, ctx.resolved, inner_rhs),
    ) {
        apply_two_var_guard(
            env,
            x,
            y,
            Guard::SubCmpConst {
                x: VarId(0),
                y: VarId(1),
                op,
                rhs,
            },
        );
        return true;
    }
    if let (Some(x), Some(k)) = (
        resolve_single_var(ctx.ast, ctx.resolved, lhs),
        eval_const_int(ctx.ast, ctx.interner, inner_rhs),
    ) {
        apply_var_cmp_const(env, x, op, rhs.add(&k));
        return true;
    }
    false
}

fn narrow_mul_cmp_const(
    env: &mut TypeEnv,
    ctx: NarrowCtx<'_>,
    lhs: ExprId,
    inner_rhs: ExprId,
    op: CmpOp,
    rhs: Int,
) -> bool {
    let pair = eval_const_int(ctx.ast, ctx.interner, lhs)
        .and_then(|k| resolve_single_var(ctx.ast, ctx.resolved, inner_rhs).map(|x| (k, x)))
        .or_else(|| {
            resolve_single_var(ctx.ast, ctx.resolved, lhs)
                .and_then(|x| eval_const_int(ctx.ast, ctx.interner, inner_rhs).map(|k| (k, x)))
        });
    if let Some((coeff, x)) = pair {
        let guard = Guard::ScaleCmpConst {
            coeff,
            x: VarId(0),
            op,
            rhs,
        };
        apply_guard_1(env, x, &guard);
        return true;
    }
    false
}

pub(crate) fn extract_mod_guard(
    ctx: NarrowCtx<'_>,
    cmp: CmpOp,
    lhs: ExprId,
    rhs: ExprId,
) -> Option<ModGuardOutcome> {
    let (mod_expr, rem_val) = match (
        ctx.ast.expr(lhs),
        eval_const_int(ctx.ast, ctx.interner, rhs),
        ctx.ast.expr(rhs),
        eval_const_int(ctx.ast, ctx.interner, lhs),
    ) {
        (Some(Expr::Binary { op: BinOp::Mod, .. }), Some(r), _, _) => (lhs, r),
        (_, _, Some(Expr::Binary { op: BinOp::Mod, .. }), Some(r)) => (rhs, r),
        _ => return None,
    };
    let Some(Expr::Binary {
        lhs: x_expr,
        rhs: m_expr,
        ..
    }) = ctx.ast.expr(mod_expr)
    else {
        return None;
    };
    let def_id = resolve_single_var(ctx.ast, ctx.resolved, *x_expr)?;
    let modulus = eval_const_int(ctx.ast, ctx.interner, *m_expr)?;
    if !modulus.is_positive() {
        return None;
    }
    let in_range = !rem_val.is_negative() && rem_val < modulus;
    match cmp {
        CmpOp::Eq => {
            if !in_range {
                return Some(ModGuardOutcome::Unreachable(def_id));
            }
            Some(ModGuardOutcome::Congruence(def_id, modulus, rem_val))
        }
        CmpOp::Ne => {
            if !in_range {
                return Some(ModGuardOutcome::Tautology);
            }
            if modulus == Int::from(2) {
                let flipped = if rem_val.is_zero() {
                    Int::one()
                } else {
                    Int::zero()
                };
                return Some(ModGuardOutcome::Congruence(def_id, modulus, flipped));
            }
            None
        }
        _ => None,
    }
}
