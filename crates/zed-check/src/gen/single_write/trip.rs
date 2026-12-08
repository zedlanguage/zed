//! Static trip-count upper-bound queries and direct `initial` extraction for
//! nested `loop` and `for` constructs (`design/03-05b §3.2(8)`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_syntax::ast::{AstArena, Expr, ExprId, ForGen, IndexKey, InitTarget, Stmt};

use crate::env::TypeEnv;
use crate::gen_check::boundary_expr::extract_const_range_interval;
use crate::infer::CheckInputs;

use super::lattice::{is_cond_static_false, is_cond_static_true};

/// Static upper bound classification for a nested `loop` or `for`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum TripBound {
    /// Statically proved 0 iterations (dead loop body).
    Zero,
    /// Statically proved at most 1 iteration.
    One,
    /// More than 1 iteration, or statically unknown / unbounded.
    Multi,
}

/// Collects initial-bound variable names directly declared in a loop body block.
pub(super) fn collect_direct_initial_vars(ast: &AstArena, body: ExprId) -> Vec<SymId> {
    let mut vars = Vec::new();
    if let Some(Expr::Block { stmts, .. }) = ast.expr(body) {
        for &sid in stmts {
            if let Some(Stmt::Initial { target, .. }) = ast.stmt(sid) {
                match target {
                    InitTarget::Typed { name, .. } | InitTarget::Indexed { name, .. } => {
                        vars.push(*name);
                    }
                    InitTarget::Names(names) => vars.extend(names.iter().copied()),
                    InitTarget::FrameBoundary { field, .. } => vars.push(*field),
                }
            }
        }
    }
    vars
}

/// Collects all expression children (index keys and RHS values) of `Stmt::Initial`
/// directly in `body` in source order.
pub(super) fn collect_direct_initial_exprs(ast: &AstArena, body: ExprId) -> Vec<ExprId> {
    let mut exprs = Vec::new();
    if let Some(Expr::Block { stmts, .. }) = ast.expr(body) {
        for &sid in stmts {
            if let Some(Stmt::Initial { target, value, .. }) = ast.stmt(sid) {
                if let InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } =
                    target
                {
                    for key in keys {
                        match *key {
                            IndexKey::Bound { iter, .. } => exprs.push(iter),
                            IndexKey::Expr { expr, .. } => exprs.push(expr),
                        }
                    }
                }
                exprs.push(*value);
            }
        }
    }
    exprs
}

/// Determines the static upper trip-count bound `(TripBound, may_be_zero)` for
/// a nested `Expr::Loop`.
pub(super) fn loop_trip_bound(env: &TypeEnv, loop_id: ExprId) -> (TripBound, bool) {
    env.gen_plans
        .loops
        .get(&loop_id)
        .map_or((TripBound::Multi, true), |plan| {
            if let Some(c) = plan.step_count.exact_const {
                return match c {
                    0 => (TripBound::Zero, true),
                    1 => (TripBound::One, plan.step_count.may_be_zero),
                    _ => (TripBound::Multi, plan.step_count.may_be_zero),
                };
            }
            if plan.guards.iter().any(|g| {
                g.pos == crate::gen_check::GuardPos::Before
                    && is_cond_static_false(env, loop_id, g.cond)
            }) {
                return (TripBound::Zero, true);
            }
            (TripBound::Multi, true)
        })
}

/// Determines the static upper trip-count bound `(TripBound, may_be_zero)` for
/// a nested `Expr::For`.
pub(super) fn for_trip_bound(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    for_id: ExprId,
    gens: &[ForGen],
    guard: Option<ExprId>,
) -> (TripBound, bool) {
    if let Some(gd) = guard
        && is_cond_static_false(env, for_id, gd)
    {
        return (TripBound::Zero, true);
    }
    if let Some(plan) = env.gen_plans.loops.get(&for_id)
        && let Some(c) = plan.step_count.exact_const
    {
        return match c {
            0 => (TripBound::Zero, true),
            1 => (TripBound::One, plan.step_count.may_be_zero),
            _ => (TripBound::Multi, plan.step_count.may_be_zero),
        };
    }
    let mut prod: Option<u64> = Some(1);
    for g in gens {
        match static_iter_len(inputs.ast, inputs.interner, g.iter) {
            Some(0) => return (TripBound::Zero, true),
            Some(n) => prod = prod.and_then(|p| p.checked_mul(n)),
            None => prod = None,
        }
    }
    if prod == Some(1) {
        let guard_may_skip = guard.is_some_and(|gd| !is_cond_static_true(env, for_id, gd));
        (TripBound::One, guard_may_skip)
    } else {
        (TripBound::Multi, true)
    }
}

fn static_iter_len(ast: &AstArena, interner: &Interner, iter: ExprId) -> Option<u64> {
    if let Some((lo, hi)) = extract_const_range_interval(ast, interner, iter) {
        return if hi < lo {
            Some(0)
        } else {
            u64::try_from(i128::from(hi) - i128::from(lo) + 1).ok()
        };
    }
    if let Some(Expr::Array(items)) = ast.expr(iter) {
        return u64::try_from(items.len()).ok();
    }
    None
}
