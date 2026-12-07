//! Structural AST shape verification for tagged [`TheoryLawKind`] declarations.
//!
//! Prevents forged `TheoryLawKind` tags (e.g. tagging `0 == 0` or `true` as
//! `Commutative` or `Associative`) from unlocking operator notation or e-graph
//! algebraic flags during theory registration.

#![forbid(unsafe_code)]

use zed_intern::SymId;

use super::expr::{TheoryBinOp, TheoryExpr};
use super::model::{TheoryLaw, TheoryLawKind};

/// Returns `true` iff `law`'s binders, premises, and conclusion structurally
/// match its declared [`TheoryLawKind`].
#[must_use]
pub(super) fn law_kind_matches_ast(law: &TheoryLaw) -> bool {
    match law.kind {
        TheoryLawKind::Custom => true,
        TheoryLawKind::Associative(op) => check_associative(law, op),
        TheoryLawKind::Commutative(op) => check_commutative(law, op),
        TheoryLawKind::Identity { op, identity } => check_identity(law, op, identity),
        TheoryLawKind::Inverse { op, inv, identity } => check_inverse(law, op, inv, identity),
        TheoryLawKind::Idempotent(op) => check_idempotent(law, op),
        TheoryLawKind::Distributive { outer, inner } => check_distributive(law, outer, inner),
        TheoryLawKind::Reflexive(rel) => check_reflexive(law, rel),
        TheoryLawKind::Antisymmetric(rel) => check_antisymmetric(law, rel),
        TheoryLawKind::Transitive(rel) => check_transitive(law, rel),
        TheoryLawKind::Total(rel) => check_total(law, rel),
    }
}

fn as_eq(expr: &TheoryExpr) -> Option<(&TheoryExpr, &TheoryExpr)> {
    match expr {
        TheoryExpr::Binary {
            op: TheoryBinOp::Eq,
            lhs,
            rhs,
        } => Some((lhs, rhs)),
        _ => None,
    }
}

fn as_bin_call(expr: &TheoryExpr, expected_op: SymId) -> Option<(&TheoryExpr, &TheoryExpr)> {
    match expr {
        TheoryExpr::Call { func, args } if *func == expected_op && args.len() == 2 => {
            Some((&args[0], &args[1]))
        }
        _ => None,
    }
}

fn as_unary_call(expr: &TheoryExpr, expected_op: SymId) -> Option<&TheoryExpr> {
    match expr {
        TheoryExpr::Call { func, args } if *func == expected_op && args.len() == 1 => {
            Some(&args[0])
        }
        _ => None,
    }
}

fn is_const_call(expr: &TheoryExpr, expected_id: SymId) -> bool {
    matches!(expr, TheoryExpr::Call { func, args } if *func == expected_id && args.is_empty())
}

fn as_bound_var(expr: &TheoryExpr, binders: &[SymId]) -> Option<SymId> {
    match expr {
        TheoryExpr::Var(sym) if binders.contains(sym) => Some(*sym),
        _ => None,
    }
}

fn check_associative(law: &TheoryLaw, op: SymId) -> bool {
    if !law.premises.is_empty() {
        return false;
    }
    let Some((lhs, rhs)) = as_eq(&law.conclusion) else {
        return false;
    };
    matches_assoc_dir(lhs, rhs, op, &law.binders) || matches_assoc_dir(rhs, lhs, op, &law.binders)
}

fn matches_assoc_dir(l: &TheoryExpr, r: &TheoryExpr, op: SymId, binders: &[SymId]) -> bool {
    let Some((ll, c1)) = as_bin_call(l, op) else {
        return false;
    };
    let Some((a1, b1)) = as_bin_call(ll, op) else {
        return false;
    };
    let Some((a2, rr)) = as_bin_call(r, op) else {
        return false;
    };
    let Some((b2, c2)) = as_bin_call(rr, op) else {
        return false;
    };
    let (Some(va), Some(vb), Some(vc)) = (
        as_bound_var(a1, binders),
        as_bound_var(b1, binders),
        as_bound_var(c1, binders),
    ) else {
        return false;
    };
    va != vb
        && vb != vc
        && va != vc
        && as_bound_var(a2, binders) == Some(va)
        && as_bound_var(b2, binders) == Some(vb)
        && as_bound_var(c2, binders) == Some(vc)
}

fn check_commutative(law: &TheoryLaw, op: SymId) -> bool {
    if !law.premises.is_empty() {
        return false;
    }
    let Some((lhs, rhs)) = as_eq(&law.conclusion) else {
        return false;
    };
    let (Some((a1, b1)), Some((b2, a2))) = (as_bin_call(lhs, op), as_bin_call(rhs, op)) else {
        return false;
    };
    let (Some(va), Some(vb)) = (
        as_bound_var(a1, &law.binders),
        as_bound_var(b1, &law.binders),
    ) else {
        return false;
    };
    va != vb
        && as_bound_var(b2, &law.binders) == Some(vb)
        && as_bound_var(a2, &law.binders) == Some(va)
}

fn check_identity(law: &TheoryLaw, op: SymId, identity: SymId) -> bool {
    if !law.premises.is_empty() {
        return false;
    }
    let Some((lhs, rhs)) = as_eq(&law.conclusion) else {
        return false;
    };
    matches_id_dir(lhs, rhs, op, identity, &law.binders)
        || matches_id_dir(rhs, lhs, op, identity, &law.binders)
}

fn matches_id_dir(
    call_side: &TheoryExpr,
    var_side: &TheoryExpr,
    op: SymId,
    identity: SymId,
    binders: &[SymId],
) -> bool {
    let Some(va) = as_bound_var(var_side, binders) else {
        return false;
    };
    let Some((x, y)) = as_bin_call(call_side, op) else {
        return false;
    };
    (is_const_call(x, identity) && as_bound_var(y, binders) == Some(va))
        || (as_bound_var(x, binders) == Some(va) && is_const_call(y, identity))
}

fn check_inverse(law: &TheoryLaw, op: SymId, inv: SymId, identity: SymId) -> bool {
    let Some((lhs, rhs)) = as_eq(&law.conclusion) else {
        return false;
    };
    let Some(va) = matches_inv_dir(lhs, rhs, op, inv, identity, &law.binders)
        .or_else(|| matches_inv_dir(rhs, lhs, op, inv, identity, &law.binders))
    else {
        return false;
    };
    is_valid_inverse_premises(&law.premises, va)
}

fn is_valid_inverse_premises(premises: &[TheoryExpr], var: SymId) -> bool {
    match premises {
        [] => true,
        [
            TheoryExpr::Binary {
                op: TheoryBinOp::Ne,
                lhs,
                rhs,
            },
        ] => {
            (is_sym_var(lhs, var) && is_any_const_call(rhs))
                || (is_any_const_call(lhs) && is_sym_var(rhs, var))
        }
        _ => false,
    }
}

fn is_sym_var(expr: &TheoryExpr, var: SymId) -> bool {
    matches!(expr, TheoryExpr::Var(s) if *s == var)
}

fn is_any_const_call(expr: &TheoryExpr) -> bool {
    matches!(expr, TheoryExpr::Call { args, .. } if args.is_empty())
}

fn matches_inv_dir(
    call_side: &TheoryExpr,
    id_side: &TheoryExpr,
    op: SymId,
    inv: SymId,
    identity: SymId,
    binders: &[SymId],
) -> Option<SymId> {
    if !is_const_call(id_side, identity) {
        return None;
    }
    let (x, y) = as_bin_call(call_side, op)?;
    if let Some(va) = as_unary_call(x, inv).and_then(|arg| as_bound_var(arg, binders))
        && as_bound_var(y, binders) == Some(va)
    {
        return Some(va);
    }
    if let Some(va) = as_unary_call(y, inv).and_then(|arg| as_bound_var(arg, binders))
        && as_bound_var(x, binders) == Some(va)
    {
        return Some(va);
    }
    None
}

fn check_idempotent(law: &TheoryLaw, op: SymId) -> bool {
    if !law.premises.is_empty() {
        return false;
    }
    let Some((lhs, rhs)) = as_eq(&law.conclusion) else {
        return false;
    };
    matches_idem_dir(lhs, rhs, op, &law.binders) || matches_idem_dir(rhs, lhs, op, &law.binders)
}

fn matches_idem_dir(
    call_side: &TheoryExpr,
    var_side: &TheoryExpr,
    op: SymId,
    binders: &[SymId],
) -> bool {
    let Some(va) = as_bound_var(var_side, binders) else {
        return false;
    };
    let Some((x, y)) = as_bin_call(call_side, op) else {
        return false;
    };
    as_bound_var(x, binders) == Some(va) && as_bound_var(y, binders) == Some(va)
}

fn check_distributive(law: &TheoryLaw, outer: SymId, inner: SymId) -> bool {
    if !law.premises.is_empty() {
        return false;
    }
    let Some((lhs, rhs)) = as_eq(&law.conclusion) else {
        return false;
    };
    matches_distrib_dir(lhs, rhs, outer, inner, &law.binders)
        || matches_distrib_dir(rhs, lhs, outer, inner, &law.binders)
}

fn matches_distrib_dir(
    factored: &TheoryExpr,
    expanded: &TheoryExpr,
    outer: SymId,
    inner: SymId,
    binders: &[SymId],
) -> bool {
    let Some((f0, f1)) = as_bin_call(factored, outer) else {
        return false;
    };
    let Some((e0, e1)) = as_bin_call(expanded, inner) else {
        return false;
    };
    let (Some((ea0, ea1)), Some((eb0, eb1))) = (as_bin_call(e0, outer), as_bin_call(e1, outer))
    else {
        return false;
    };
    // Left distributivity: outer(a, inner(b, c)) == inner(outer(a, b), outer(a, c))
    if let Some((vb_e, vc_e)) = as_bin_call(f1, inner)
        && let (Some(va), Some(vb), Some(vc)) = (
            as_bound_var(f0, binders),
            as_bound_var(vb_e, binders),
            as_bound_var(vc_e, binders),
        )
        && va != vb
        && vb != vc
        && va != vc
        && as_bound_var(ea0, binders) == Some(va)
        && as_bound_var(ea1, binders) == Some(vb)
        && as_bound_var(eb0, binders) == Some(va)
        && as_bound_var(eb1, binders) == Some(vc)
    {
        return true;
    }
    // Right distributivity: outer(inner(a, b), c) == inner(outer(a, c), outer(b, c))
    if let Some((va_e, vb_e)) = as_bin_call(f0, inner)
        && let (Some(va), Some(vb), Some(vc)) = (
            as_bound_var(va_e, binders),
            as_bound_var(vb_e, binders),
            as_bound_var(f1, binders),
        )
        && va != vb
        && vb != vc
        && va != vc
        && as_bound_var(ea0, binders) == Some(va)
        && as_bound_var(ea1, binders) == Some(vc)
        && as_bound_var(eb0, binders) == Some(vb)
        && as_bound_var(eb1, binders) == Some(vc)
    {
        return true;
    }
    false
}

fn check_reflexive(law: &TheoryLaw, rel: SymId) -> bool {
    if !law.premises.is_empty() {
        return false;
    }
    let Some((x, y)) = as_bin_call(&law.conclusion, rel) else {
        return false;
    };
    let Some(va) = as_bound_var(x, &law.binders) else {
        return false;
    };
    as_bound_var(y, &law.binders) == Some(va)
}

fn check_antisymmetric(law: &TheoryLaw, rel: SymId) -> bool {
    if law.premises.len() != 2 {
        return false;
    }
    let Some((lhs, rhs)) = as_eq(&law.conclusion) else {
        return false;
    };
    let (Some(va), Some(vb)) = (
        as_bound_var(lhs, &law.binders),
        as_bound_var(rhs, &law.binders),
    ) else {
        return false;
    };
    if va == vb {
        return false;
    }
    let has_ab = law.premises.iter().any(|p| {
        as_bin_call(p, rel).is_some_and(|(x, y)| {
            as_bound_var(x, &law.binders) == Some(va) && as_bound_var(y, &law.binders) == Some(vb)
        })
    });
    let has_ba = law.premises.iter().any(|p| {
        as_bin_call(p, rel).is_some_and(|(x, y)| {
            as_bound_var(x, &law.binders) == Some(vb) && as_bound_var(y, &law.binders) == Some(va)
        })
    });
    has_ab && has_ba
}

fn check_transitive(law: &TheoryLaw, rel: SymId) -> bool {
    if law.premises.len() != 2 {
        return false;
    }
    let Some((c0, c1)) = as_bin_call(&law.conclusion, rel) else {
        return false;
    };
    let (Some(va), Some(vc)) = (
        as_bound_var(c0, &law.binders),
        as_bound_var(c1, &law.binders),
    ) else {
        return false;
    };
    if va == vc {
        return false;
    }
    for p1 in &law.premises {
        let Some((x1, y1)) = as_bin_call(p1, rel) else {
            continue;
        };
        if as_bound_var(x1, &law.binders) != Some(va) {
            continue;
        }
        let Some(vb) = as_bound_var(y1, &law.binders) else {
            continue;
        };
        if vb == va || vb == vc {
            continue;
        }
        let has_bc = law.premises.iter().any(|p2| {
            as_bin_call(p2, rel).is_some_and(|(x2, y2)| {
                as_bound_var(x2, &law.binders) == Some(vb)
                    && as_bound_var(y2, &law.binders) == Some(vc)
            })
        });
        if has_bc {
            return true;
        }
    }
    false
}

fn check_total(law: &TheoryLaw, rel: SymId) -> bool {
    if !law.premises.is_empty() {
        return false;
    }
    let TheoryExpr::Binary {
        op: TheoryBinOp::Or,
        lhs,
        rhs,
    } = &law.conclusion
    else {
        return false;
    };
    let (Some((a1, b1)), Some((b2, a2))) = (as_bin_call(lhs, rel), as_bin_call(rhs, rel)) else {
        return false;
    };
    let (Some(va), Some(vb)) = (
        as_bound_var(a1, &law.binders),
        as_bound_var(b1, &law.binders),
    ) else {
        return false;
    };
    va != vb
        && as_bound_var(b2, &law.binders) == Some(vb)
        && as_bound_var(a2, &law.binders) == Some(va)
}
