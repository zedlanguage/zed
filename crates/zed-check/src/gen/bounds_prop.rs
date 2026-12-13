//! Bounded integer domain propagation for `loop` step indices (`t` / `next_t`)
//! and bounded `IndexedDef` family axes (`W3`, `WAVEFRONT_ANALYSIS.md` §6 #2).
//!
//! Propagates exact closed `[0, max_steps]` intervals from Presburger step counts
//! and loop-invariant `while` bounds onto carried loop indices, and exact
//! `[lo..=hi]` intervals onto indexed-family axis binders and morphism domains
//! so downstream `proof_opts` unboxes index arithmetic to native `i64` SSA.

#![forbid(unsafe_code)]

use zed_domains::{Bound, Interval};
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_resolve::Resolution;
use zed_syntax::ast::{
    AstArena, BinOp, Expr, ExprId, IndexKey, LoopSyntaxSummary, RangeKind, StopKind, UnaryOp,
};
use zed_types::{TypeArena, TypeId, TypeNode};

use crate::env::{TypeEnv, TypedUnit};
use crate::gen_check::GenLoopPlan;
use crate::gen_check::boundary_expr::{
    extract_const_i64, extract_index_key_const_interval, push_expr_children,
};
use crate::gen_check::presburger::{ClosedFormLen, StepCountKind, synthesize_loop_step_count};
use crate::infer::CheckInputs;

/// Maximum iterative AST depth when extracting bounds from simple affine bound expressions.
const MAX_BOUND_EXPR_DEPTH: usize = 16;

/// Extracts `(lo, hi)` integer bounds from semantic type `ty`, returning `None`
/// when `ty` is not an integer domain or has no finite endpoint.
#[must_use]
pub(crate) fn type_int_bounds(arena: &TypeArena, ty: TypeId) -> Option<(Option<Int>, Option<Int>)> {
    match arena.get(ty) {
        Some(TypeNode::Int(dom)) => match dom.interval() {
            Interval::Empty => None,
            Interval::Range { lo, hi } => {
                let lo_opt = match lo {
                    Bound::Finite(v) => Some(v.clone()),
                    Bound::NegInf | Bound::PosInf => None,
                };
                let hi_opt = match hi {
                    Bound::Finite(v) => Some(v.clone()),
                    Bound::NegInf | Bound::PosInf => None,
                };
                if lo_opt.is_none() && hi_opt.is_none() {
                    None
                } else {
                    Some((lo_opt, hi_opt))
                }
            }
        },
        _ => None,
    }
}

/// Evaluates conservative `(lo, hi)` integer bounds for `eid` during type checking,
/// consulting recorded `env.expr_types`, outer `env.def_types`, integer literals,
/// and simple affine combinations (`+`, `-`, unary `-`).
#[must_use]
pub(crate) fn eval_expr_int_bounds_in_env(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    eid: ExprId,
) -> Option<(Option<Int>, Option<Int>)> {
    eval_expr_bounds_rec(
        inputs.ast,
        inputs.interner,
        eid,
        0,
        &|e| {
            env.expr_types
                .get(e.0)
                .and_then(|&t| type_int_bounds(&env.arena, t))
        },
        &|e, sym| {
            let def_id = match inputs.resolved.expr_resolution(e) {
                Some(Resolution::Single(d)) => Some(*d),
                _ => env.lookup_scope_sym(sym),
            };
            def_id
                .and_then(|d| env.def_types.get(d).copied())
                .and_then(|t| type_int_bounds(&env.arena, t))
        },
    )
}

/// Evaluates conservative `(lo, hi)` integer bounds for `eid` after type checking,
/// consulting `typed.expr_type(eid)` with constant/affine AST fallback.
#[must_use]
pub(crate) fn eval_expr_int_bounds_typed(
    ast: &AstArena,
    interner: &Interner,
    typed: &TypedUnit,
    eid: ExprId,
) -> Option<(Option<Int>, Option<Int>)> {
    eval_expr_bounds_rec(
        ast,
        interner,
        eid,
        0,
        &|e| {
            typed
                .expr_type(e)
                .and_then(|t| type_int_bounds(&typed.arena, t))
        },
        &|_, _| None,
    )
}

fn eval_expr_bounds_rec(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    depth: usize,
    expr_ty_bounds: &impl Fn(ExprId) -> Option<(Option<Int>, Option<Int>)>,
    name_def_bounds: &impl Fn(ExprId, SymId) -> Option<(Option<Int>, Option<Int>)>,
) -> Option<(Option<Int>, Option<Int>)> {
    if depth >= MAX_BOUND_EXPR_DEPTH {
        return None;
    }
    if let Some(c) = extract_const_i64(ast, interner, eid) {
        let v = Int::from(c);
        return Some((Some(v.clone()), Some(v)));
    }
    if let Some(b) = expr_ty_bounds(eid) {
        return Some(b);
    }
    match ast.expr(eid)? {
        Expr::Name(sym) => name_def_bounds(eid, *sym),
        Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        } => {
            let (lo, hi) = eval_expr_bounds_rec(
                ast,
                interner,
                *operand,
                depth + 1,
                expr_ty_bounds,
                name_def_bounds,
            )?;
            Some((hi.map(|v| v.neg()), lo.map(|v| v.neg())))
        }
        Expr::Binary {
            op: op @ (BinOp::Add | BinOp::Sub),
            lhs,
            rhs,
        } => {
            let (alo, ahi) = eval_expr_bounds_rec(
                ast,
                interner,
                *lhs,
                depth + 1,
                expr_ty_bounds,
                name_def_bounds,
            )?;
            let (blo, bhi) = eval_expr_bounds_rec(
                ast,
                interner,
                *rhs,
                depth + 1,
                expr_ty_bounds,
                name_def_bounds,
            )?;
            if *op == BinOp::Add {
                Some((opt_add(alo, blo), opt_add(ahi, bhi)))
            } else {
                Some((opt_sub(alo, bhi), opt_sub(ahi, blo)))
            }
        }
        _ => None,
    }
}

fn opt_add(a: Option<Int>, b: Option<Int>) -> Option<Int> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.add(&y)),
        _ => None,
    }
}

fn opt_sub(a: Option<Int>, b: Option<Int>) -> Option<Int> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.sub(&y)),
        _ => None,
    }
}

/// Computes a sound finite non-negative upper bound on total executed loop steps
/// from a Presburger [`ClosedFormLen`] and expression bound evaluator.
#[must_use]
pub(crate) fn closed_form_max_steps(
    cf: &ClosedFormLen,
    get_bounds: &impl Fn(ExprId) -> Option<(Option<Int>, Option<Int>)>,
) -> Option<Int> {
    match cf {
        ClosedFormLen::ExactConst(c) => Some(Int::from(*c)),
        ClosedFormLen::MaxZero { bound, delta } => {
            let (_, Some(hi)) = get_bounds(*bound)? else {
                return None;
            };
            let shifted = hi.add(&Int::from(*delta));
            Some(if shifted.is_negative() {
                Int::zero()
            } else {
                shifted
            })
        }
        ClosedFormLen::AffineCeilDiv {
            start,
            start_const,
            bound,
            bound_const,
            step,
            inclusive_adj,
            min_steps,
        } => {
            if *step == 0 {
                return None;
            }
            let (a_lo, a_hi) = match (start_const, start) {
                (Some(c), _) => (Some(Int::from(*c)), Some(Int::from(*c))),
                (None, Some(e)) => get_bounds(*e).unwrap_or((None, None)),
                (None, None) => (Some(Int::zero()), Some(Int::zero())),
            };
            let (b_lo, b_hi) = match bound_const {
                Some(c) => (Some(Int::from(*c)), Some(Int::from(*c))),
                None => get_bounds(*bound).unwrap_or((None, None)),
            };
            let adj = Int::from(*inclusive_adj);
            let diff = if *step > 0 {
                b_hi?.sub(&a_lo?).add(&adj)
            } else {
                a_hi?.sub(&b_lo?).add(&adj)
            };
            let abs_s = Int::from(i128::from(*step).abs());
            let raw = if diff <= Int::zero() {
                Int::zero()
            } else {
                diff.add(&abs_s).sub(&Int::one()).div_floor(&abs_s).ok()?
            };
            let min_s = Int::from(*min_steps);
            Some(if raw < min_s { min_s } else { raw })
        }
        ClosedFormLen::Min(items) => {
            let mut best: Option<Int> = None;
            for item in items {
                if let Some(u) = closed_form_max_steps(item, get_bounds) {
                    best = Some(match best {
                        None => u,
                        Some(prev) => {
                            if u < prev {
                                u
                            } else {
                                prev
                            }
                        }
                    });
                }
            }
            best
        }
        ClosedFormLen::DomainLen(_) => None,
    }
}

fn expr_mentions_any(ast: &AstArena, root: ExprId, banned: &FastHashSet<SymId>) -> bool {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        if let Expr::Name(sym) = expr
            && banned.contains(sym)
        {
            return true;
        }
        push_expr_children(ast, expr, &mut stack);
    }
    false
}

fn opt_min_int(a: Option<Int>, b: Option<Int>) -> Option<Int> {
    match (a, b) {
        (Some(x), Some(y)) => Some(if x < y { x } else { y }),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}

/// Extracts a sound upper bound on `step_var` from a single `while` condition
/// (including `&&` conjunctions containing `t < bound`, `t <= bound`, `bound > t`,
/// or `bound >= t`) when `bound` is loop-invariant and has a finite upper bound.
fn while_cond_step_upper_bound(
    ast: &AstArena,
    cond: ExprId,
    step_var: SymId,
    non_invariant: &FastHashSet<SymId>,
    get_bounds: &impl Fn(ExprId) -> Option<(Option<Int>, Option<Int>)>,
) -> Option<Int> {
    let mut best: Option<Int> = None;
    let mut stack = vec![cond];
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        match expr {
            Expr::Binary {
                op: BinOp::And,
                lhs,
                rhs,
            } => {
                stack.push(*lhs);
                stack.push(*rhs);
            }
            Expr::Binary { op, lhs, rhs } => {
                let (bound_expr, delta) = match (op, ast.expr(*lhs), ast.expr(*rhs)) {
                    (BinOp::Lt, Some(Expr::Name(s)), _) if *s == step_var => (*rhs, 0i64),
                    (BinOp::Le, Some(Expr::Name(s)), _) if *s == step_var => (*rhs, 1i64),
                    (BinOp::Gt, _, Some(Expr::Name(s))) if *s == step_var => (*lhs, 0i64),
                    (BinOp::Ge, _, Some(Expr::Name(s))) if *s == step_var => (*lhs, 1i64),
                    _ => continue,
                };
                if expr_mentions_any(ast, bound_expr, non_invariant) {
                    continue;
                }
                if let Some((_, Some(hi))) = get_bounds(bound_expr) {
                    let shifted = hi.add(&Int::from(delta));
                    let clamped = if shifted.is_negative() {
                        Int::zero()
                    } else {
                        shifted
                    };
                    best = opt_min_int(best, Some(clamped));
                }
            }
            _ => {}
        }
    }
    best
}

/// Infers the bounded `[0, max_steps]` [`Interval`] for a loop's step variable `t`
/// during type checking (`gen/loop_check.rs`), falling back to `[0..]` when no
/// finite upper bound can be proved.
#[must_use]
pub(crate) fn infer_loop_step_var_interval(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    summary: &LoopSyntaxSummary,
    step_var: Option<SymId>,
    body: ExprId,
) -> Interval {
    let get_bounds = |e: ExprId| eval_expr_int_bounds_in_env(env, inputs, e);
    let plan = synthesize_loop_step_count(inputs.ast, inputs.interner, summary, step_var, body);
    let mut best = plan.exact_const.map(Int::from);
    if let StepCountKind::Presburger(ref cf) = plan.kind {
        best = opt_min_int(best, closed_form_max_steps(cf, &get_bounds));
    }
    if let Some(sv) = step_var {
        let mut non_inv = FastHashSet::default();
        non_inv.insert(sv);
        non_inv.extend(summary.gen_vars.iter().copied());
        non_inv.extend(summary.step_locals.iter().map(|sl| sl.name));
        for stop in &summary.stops {
            if stop.kind == StopKind::While
                && stop.unconditional
                && let Some(cond) = stop.cond
            {
                let u = while_cond_step_upper_bound(inputs.ast, cond, sv, &non_inv, &get_bounds);
                best = opt_min_int(best, u);
            }
        }
    }
    match best {
        Some(hi) if !hi.is_negative() => {
            Interval::closed(Bound::Finite(Int::zero()), Bound::Finite(hi))
        }
        _ => Interval::at_least(Int::zero()),
    }
}

/// Infers a sound finite upper bound `max_steps` for a lowered loop's carried
/// step index `t` / `next_t` during ZIR elaboration (`elab/lower_gen/unpacked.rs`).
#[must_use]
pub(crate) fn infer_loop_step_max_typed(
    ast: &AstArena,
    interner: &Interner,
    typed: &TypedUnit,
    plan: &GenLoopPlan,
    while_conds: &[ExprId],
) -> Option<Int> {
    let get_bounds = |e: ExprId| eval_expr_int_bounds_typed(ast, interner, typed, e);
    let mut best = plan.step_count.exact_const.map(Int::from);
    if let StepCountKind::Presburger(ref cf) = plan.step_count.kind {
        best = opt_min_int(best, closed_form_max_steps(cf, &get_bounds));
    }
    if let Some(sv) = plan.step_var {
        let mut non_inv = FastHashSet::default();
        non_inv.insert(sv);
        non_inv.extend(plan.gen_vars.iter().map(|gv| gv.name));
        non_inv.extend(plan.step_locals.iter().map(|sl| sl.name));
        for &cond in while_conds {
            let u = while_cond_step_upper_bound(ast, cond, sv, &non_inv, &get_bounds);
            best = opt_min_int(best, u);
        }
    }
    best.filter(|u| !u.is_negative())
}

/// Infers the exact integer [`Interval`] for an indexed-family axis key
/// (`lo..=hi`, `lo..<hi`, or point expression) using `env` bounds (`W3`).
#[must_use]
pub(crate) fn infer_indexed_key_interval_in_env(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    key: IndexKey,
) -> Interval {
    if let Some((lo, hi)) = extract_index_key_const_interval(inputs.ast, inputs.interner, key) {
        return if lo <= hi {
            Interval::from_i64(lo, hi)
        } else {
            Interval::Empty
        };
    }
    let expr_id = match key {
        IndexKey::Bound { iter, .. } => iter,
        IndexKey::Expr { expr, .. } => expr,
    };
    if let Some(Expr::Range { start, kind, end }) = inputs.ast.expr(expr_id) {
        let lo = eval_expr_int_bounds_in_env(env, inputs, *start)
            .and_then(|(l, _)| l)
            .map_or(Bound::NegInf, Bound::Finite);
        let hi = match (kind, end) {
            (RangeKind::Open, _) | (_, None) => Bound::PosInf,
            (RangeKind::Through, Some(end_e)) => eval_expr_int_bounds_in_env(env, inputs, *end_e)
                .and_then(|(_, h)| h)
                .map_or(Bound::PosInf, Bound::Finite),
            (RangeKind::Below, Some(end_e)) => eval_expr_int_bounds_in_env(env, inputs, *end_e)
                .and_then(|(_, h)| h)
                .map_or(Bound::PosInf, |h| Bound::Finite(h.sub(&Int::one()))),
        };
        return Interval::closed(lo, hi);
    }
    if let Some((lo, hi)) = eval_expr_int_bounds_in_env(env, inputs, expr_id) {
        return Interval::closed(
            lo.map_or(Bound::NegInf, Bound::Finite),
            hi.map_or(Bound::PosInf, Bound::Finite),
        );
    }
    Interval::top()
}

/// Retention strategy inferred for a bounded 2D indexed family (`W6`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FamilyRetentionMode {
    /// Retain the complete 2D dense table (`O(m * n)`).
    FullGrid,
    /// Outer-axis lag is `<= 1` and post-construction reads touch only the final
    /// row/cell (and optionally final column): use `FixedRing(2)` two-row ping-pong.
    FixedRing2 {
        /// `true` when post-construction reads also touch the final column `d[i][n]`.
        needs_last_col: bool,
    },
}

/// Selects the physical retention mode for a bounded 2D indexed family (`W6`),
/// reusing [`crate::gen_check::RetentionWindow`] lag bounds.
#[must_use]
pub const fn infer_2d_family_retention(
    outer_max_lag: u32,
    reads_only_last_row: bool,
    reads_only_last_row_or_col: bool,
) -> FamilyRetentionMode {
    if outer_max_lag <= 1 && reads_only_last_row {
        FamilyRetentionMode::FixedRing2 {
            needs_last_col: false,
        }
    } else if outer_max_lag <= 1 && reads_only_last_row_or_col {
        FamilyRetentionMode::FixedRing2 {
            needs_last_col: true,
        }
    } else {
        FamilyRetentionMode::FullGrid
    }
}
