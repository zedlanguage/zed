//! Interval proofs under parameter refinements enforced on calls.

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_syntax::ast::{Annot, AstArena, Expr, ExprId, Param};

use super::super::surface_poly::{
    ast_to_poly_with_vars, build_param_intervals, check_interval_cmp,
};
use crate::contracts::require::{bound, predicate};

pub(super) fn proves(
    ast: &AstArena,
    interner: &Interner,
    params: &[Param],
    annots: &[Annot],
    goal: ExprId,
) -> bool {
    let Some(Expr::Binary { op, lhs, rhs }) = ast.expr(goal) else {
        return false;
    };
    let mut intervals = build_param_intervals(ast, params, interner);
    for a in annots
        .iter()
        .filter(|a| interner.resolve(a.name) == Some("require"))
    {
        if let Some((name, interval)) = predicate(a).and_then(|e| bound(ast, interner, e))
            && let Some(iv) = intervals.get_mut(&name.raw())
        {
            *iv = iv.meet(&interval);
        }
    }
    let ints: FastHashSet<_> = params
        .iter()
        .filter(|p| {
            p.ty.and_then(|ty| crate::contracts::integer_domain(ast, interner, ty))
                .is_some()
        })
        .map(|p| p.name.raw())
        .collect();
    let (Some(l), Some(r)) = (
        ast_to_poly_with_vars(ast, *lhs, interner, Some(&ints)),
        ast_to_poly_with_vars(ast, *rhs, interner, Some(&ints)),
    ) else {
        return false;
    };
    check_interval_cmp(*op, &l, &r, &intervals)
}
