//! AST domain extraction (`IndexKey -> PiecewiseDomain`) and non-key-dependent /
//! algebraic-injectivity `*.` mutating call verification inside `for` and
//! `IndexedDef` bodies (`§4.1, §4.6`).

#[path = "disjoint_mut.rs"]
mod disjoint_mut;

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, Decl, Expr, ExprId, IndexKey, RangeKind, Stmt, StmtId};

use crate::gen_check::boundary_expr::{
    expr_mentions_sym, extract_const_i64, extract_const_range_interval, push_expr_children,
};
use crate::gen_check::disjoint::{ExclusiveArm, PiecewiseDomain};

pub use self::disjoint_mut::{
    E_GEN_NON_INJECTIVE_MUT_KEY, NonInjectiveMutViolation, find_non_injective_mut_calls,
};
pub(crate) use self::disjoint_mut::{MASKED_KEY_DEF, MASKED_KEY_SYM};

/// Extracts a [`PiecewiseDomain`] from a single [`IndexKey`] (interval, residue,
/// symbolic split `0..<warm` / `warm..<n`, or arbitrary).
#[must_use]
pub fn extract_piecewise_domain(
    arena: &AstArena,
    interner: &Interner,
    key: IndexKey,
    arm: Option<ExclusiveArm>,
) -> PiecewiseDomain {
    let span = key.span();
    match key {
        IndexKey::Expr { expr, .. } => {
            if let Some(pt) = extract_const_i64(arena, interner, expr) {
                PiecewiseDomain::Interval {
                    lo: pt,
                    hi: pt,
                    span,
                    arm,
                }
            } else if let Some((modulus, rem)) = extract_affine_residue(arena, interner, expr) {
                PiecewiseDomain::Residue {
                    modulus,
                    rem,
                    lo: None,
                    hi: None,
                    span,
                    arm,
                }
            } else {
                PiecewiseDomain::Arbitrary { span, arm }
            }
        }
        IndexKey::Bound { iter, .. } => {
            if let Some((lo, hi)) = extract_const_range_interval(arena, interner, iter) {
                return PiecewiseDomain::Interval { lo, hi, span, arm };
            }
            if let Some(sym_split) = extract_symbolic_range(arena, interner, iter, span, arm) {
                return sym_split;
            }
            PiecewiseDomain::Arbitrary { span, arm }
        }
    }
}

fn extract_symbolic_range(
    arena: &AstArena,
    interner: &Interner,
    iter: ExprId,
    span: Span,
    arm: Option<ExclusiveArm>,
) -> Option<PiecewiseDomain> {
    let Expr::Range {
        start,
        kind,
        end: Some(end_expr),
    } = arena.expr(iter)?
    else {
        return None;
    };
    let (lo_sym, lo_off) = extract_sym_offset(arena, interner, *start)?;
    let (hi_sym, raw_hi_off) = extract_sym_offset(arena, interner, *end_expr)?;
    let hi_off = match kind {
        RangeKind::Below => raw_hi_off.checked_sub(1)?,
        RangeKind::Through => raw_hi_off,
        RangeKind::Open => return None,
    };
    Some(PiecewiseDomain::SymbolicSplit {
        lo_sym,
        lo_off,
        hi_sym,
        hi_off,
        span,
        arm,
    })
}

fn extract_sym_offset(
    arena: &AstArena,
    interner: &Interner,
    expr: ExprId,
) -> Option<(Option<SymId>, i64)> {
    if let Some(c) = extract_const_i64(arena, interner, expr) {
        return Some((None, c));
    }
    match arena.expr(expr)? {
        Expr::Name(s) => Some((Some(*s), 0)),
        Expr::Binary {
            op: op @ (BinOp::Add | BinOp::Sub),
            lhs,
            rhs,
        } => {
            let Expr::Name(s) = arena.expr(*lhs)? else {
                return None;
            };
            let c = extract_const_i64(arena, interner, *rhs)?;
            let off = if *op == BinOp::Add {
                c
            } else {
                c.checked_neg()?
            };
            Some((Some(*s), off))
        }
        _ => None,
    }
}

fn extract_affine_residue(
    arena: &AstArena,
    interner: &Interner,
    expr: ExprId,
) -> Option<(i64, i64)> {
    match arena.expr(expr)? {
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => extract_mul_modulus(arena, interner, *lhs, *rhs).map(|m| (m, 0)),
        Expr::Binary {
            op: op @ (BinOp::Add | BinOp::Sub),
            lhs,
            rhs,
        } => {
            let Expr::Binary {
                op: BinOp::Mul,
                lhs: ml,
                rhs: mr,
            } = arena.expr(*lhs)?
            else {
                return None;
            };
            let m = extract_mul_modulus(arena, interner, *ml, *mr)?;
            let delta = extract_const_i64(arena, interner, *rhs)?;
            let r = if *op == BinOp::Add {
                delta
            } else {
                delta.saturating_neg()
            };
            Some((m, r.rem_euclid(m)))
        }
        _ => None,
    }
}

fn extract_mul_modulus(
    arena: &AstArena,
    interner: &Interner,
    lhs: ExprId,
    rhs: ExprId,
) -> Option<i64> {
    let m = extract_const_i64(arena, interner, lhs)
        .or_else(|| extract_const_i64(arena, interner, rhs))?;
    (m >= 2).then_some(m)
}

/// Violation emitted when a `*.` mutating call inside an indexed definition or
/// `for` over a domain of size `> 1` targets storage that does not depend on
/// any bound loop key (`design/03-04 §4.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NonKeyMutViolation {
    /// Expression handle of the colliding `*.` call.
    pub expr: ExprId,
    /// Source span of the `*.` call.
    pub span: Span,
}

/// Iteratively inspects `body` for `*.` mutating calls whose receiver does not
/// index by any key in `bound_keys` (stopping at nested lambdas and functions,
/// while descending into `Stmt::Decl` and non-shadowing `Expr::Loop` bodies).
#[must_use]
pub fn find_non_key_mut_calls(
    arena: &AstArena,
    body: ExprId,
    bound_keys: &[SymId],
) -> Vec<NonKeyMutViolation> {
    if bound_keys.is_empty() {
        return Vec::new();
    }
    let key_set: FastHashSet<SymId> = bound_keys.iter().copied().collect();
    let mut violations = Vec::new();
    let mut stack: Vec<(ExprId, FastHashSet<SymId>)> = vec![(body, key_set)];
    while let Some((eid, active_keys)) = stack.pop() {
        let Some(expr) = arena.expr(eid) else {
            continue;
        };
        match expr {
            Expr::Lambda { .. } => {}
            Expr::Loop { step_var, body: lb } => {
                let mut inner_keys = active_keys;
                if let Some(sv) = *step_var {
                    inner_keys.remove(&sv);
                }
                stack.push((*lb, inner_keys));
            }
            Expr::MutMethodCall { receiver, args, .. } => {
                if !receiver_depends_on_any_key(arena, *receiver, &active_keys) {
                    let span = arena.expr_span(eid).unwrap_or_else(Span::synthetic);
                    violations.push(NonKeyMutViolation { expr: eid, span });
                }
                for a in args.iter().filter_map(|a| a.value) {
                    stack.push((a, active_keys.clone()));
                }
                stack.push((*receiver, active_keys));
            }
            Expr::Block { stmts, tail } => {
                let mut children = Vec::new();
                if let Some(t) = *tail {
                    children.push(t);
                }
                for &sid in stmts {
                    push_stmt_exprs_for_mut_scan(arena, sid, &mut children);
                }
                for c in children {
                    stack.push((c, active_keys.clone()));
                }
            }
            _ => {
                let mut children = Vec::new();
                push_expr_children(arena, expr, &mut children);
                for c in children {
                    stack.push((c, active_keys.clone()));
                }
            }
        }
    }
    violations
}

fn receiver_depends_on_any_key(
    arena: &AstArena,
    mut receiver: ExprId,
    keys: &FastHashSet<SymId>,
) -> bool {
    loop {
        match arena.expr(receiver) {
            Some(Expr::Index {
                receiver: inner,
                index,
            }) => {
                if keys.iter().any(|&k| expr_mentions_sym(arena, *index, k)) {
                    return true;
                }
                receiver = *inner;
            }
            Some(
                Expr::Field {
                    receiver: inner, ..
                }
                | Expr::SafeField {
                    receiver: inner, ..
                },
            ) => {
                receiver = *inner;
            }
            _ => return false,
        }
    }
}

pub(super) fn push_stmt_exprs_for_mut_scan(arena: &AstArena, sid: StmtId, stack: &mut Vec<ExprId>) {
    match arena.stmt(sid) {
        Some(
            Stmt::Bind { value, .. }
            | Stmt::While(value)
            | Stmt::Until(value)
            | Stmt::Expr(value)
            | Stmt::Push { value, .. }
            | Stmt::Initial { value, .. }
            | Stmt::IndexedDef { value, .. },
        ) => stack.push(*value),
        Some(Stmt::Return(es)) => stack.extend(es.iter().copied()),
        Some(Stmt::Decl(did)) => {
            let mut cur = *did;
            while let Some(Decl::Annotated { decl, .. }) = arena.decl(cur) {
                cur = *decl;
            }
            if let Some(
                Decl::Bind { value, .. }
                | Decl::Expr(value)
                | Decl::Push { value, .. }
                | Decl::IndexedDef { value, .. },
            ) = arena.decl(cur)
            {
                stack.push(*value);
            }
        }
        _ => {}
    }
}
