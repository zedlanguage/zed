//! Absence-guarded partial-map insertion recognizers and monotone subexpression
//! checks backing [`super::updates`] (`R4-02a/rec-scc`).

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId, UnaryOp};

use crate::rec::push_expr_children_with_owner;

use super::updates::VarDomainClass;

/// Recognizes absence-guarded partial-map insertion:
/// `if k in m { m } else { m.set(k, v) }` or `if k not in m { m.set(k, v) } else { m }`
/// or `if m.contains(k) { m } else { m.set(k, v) }` for the same key `k`.
pub(super) fn try_classify_absence_guarded_insert(
    ast: &AstArena,
    interner: &Interner,
    var: SymId,
    cond: ExprId,
    then_br: ExprId,
    else_br: ExprId,
) -> Option<VarDomainClass> {
    let (is_present, guard_key) = classify_membership_guard(ast, interner, var, cond)?;
    let (present_br, absent_br) = if is_present {
        (then_br, else_br)
    } else {
        (else_br, then_br)
    };
    let ok = is_var_name(ast, unwrap_block_tail(ast, present_br), var)
        && is_matching_key_set(
            ast,
            interner,
            var,
            unwrap_block_tail(ast, absent_br),
            guard_key,
        );
    ok.then_some(VarDomainClass::Definedness)
}

fn extract_presence_key(
    ast: &AstArena,
    interner: &Interner,
    var: SymId,
    eid: ExprId,
) -> Option<ExprId> {
    match ast.expr(eid)? {
        Expr::Binary {
            op: BinOp::In,
            lhs,
            rhs,
        } if is_var_name(ast, *rhs, var) => Some(*lhs),
        Expr::MethodCall {
            receiver,
            method,
            args,
        } if is_var_name(ast, *receiver, var) && interner.resolve(*method) == Some("contains") => {
            args.first().and_then(|a| a.value)
        }
        _ => None,
    }
}

fn classify_membership_guard(
    ast: &AstArena,
    interner: &Interner,
    var: SymId,
    cond: ExprId,
) -> Option<(bool, ExprId)> {
    if let Some(k) = extract_presence_key(ast, interner, var, cond) {
        return Some((true, k));
    }
    match ast.expr(cond)? {
        Expr::Binary {
            op: BinOp::NotIn,
            lhs,
            rhs,
        } if is_var_name(ast, *rhs, var) => Some((false, *lhs)),
        Expr::Unary {
            op: UnaryOp::Not,
            operand,
        } => extract_presence_key(ast, interner, var, *operand).map(|k| (false, k)),
        _ => None,
    }
}

fn is_matching_key_set(
    ast: &AstArena,
    interner: &Interner,
    var: SymId,
    eid: ExprId,
    guard_key: ExprId,
) -> bool {
    let Some(Expr::MethodCall {
        receiver,
        method,
        args,
    }) = ast.expr(eid)
    else {
        return false;
    };
    if !is_var_name(ast, *receiver, var)
        || !matches!(
            interner.resolve(*method),
            Some("set" | "insert" | "insertIfAbsent")
        )
    {
        return false;
    }
    args.first()
        .and_then(|a| a.value)
        .is_some_and(|set_key| same_simple_key(ast, guard_key, set_key))
}

fn same_simple_key(ast: &AstArena, a: ExprId, b: ExprId) -> bool {
    match (ast.expr(a), ast.expr(b)) {
        (Some(Expr::Name(x)), Some(Expr::Name(y)))
        | (Some(Expr::Int(x)), Some(Expr::Int(y)))
        | (Some(Expr::String(x)), Some(Expr::String(y))) => x == y,
        _ => false,
    }
}

/// Single-pass `O(E)` iterative monotonicity check across ALL generation variables
/// in `gen_vars`: rejects any `gen_var` occurring under an antitone operator
/// (`UnaryOp::{Neg, Not}`, `BinOp::Sub` RHS) or, when `disallow_arith_shift` is
/// set (for `max`/`min` updates), under an arithmetic scaling/shifting operator
/// (`Add | Sub | Mul | Div | IntDiv | Mod | Pow`).
pub(super) fn expr_is_monotone_for_vars(
    ast: &AstArena,
    root: ExprId,
    gen_vars: &FastHashSet<SymId>,
    disallow_arith_shift: bool,
) -> bool {
    let mut work = vec![(root, false, false)];
    let mut children = Vec::new();
    while let Some((eid, in_anti, in_shift)) = work.pop() {
        let Some(expr) = ast.expr(eid) else { continue };
        match expr {
            Expr::Name(s) if (in_anti || in_shift) && gen_vars.contains(s) => return false,
            Expr::Unary {
                op: UnaryOp::Neg | UnaryOp::Not,
                operand,
            } => work.push((*operand, true, in_shift)),
            Expr::Binary { op, lhs, rhs } => {
                let shift = in_shift
                    || (disallow_arith_shift
                        && matches!(
                            op,
                            BinOp::Add
                                | BinOp::Sub
                                | BinOp::Mul
                                | BinOp::Div
                                | BinOp::IntDiv
                                | BinOp::Mod
                                | BinOp::Pow
                        ));
                let rhs_anti = in_anti || matches!(op, BinOp::Sub);
                work.push((*lhs, in_anti, shift));
                work.push((*rhs, rhs_anti, shift));
            }
            _ => {
                children.clear();
                push_expr_children_with_owner(ast, eid, None, &mut children);
                for &(child, _) in &children {
                    work.push((child, in_anti, in_shift));
                }
            }
        }
    }
    true
}

fn unwrap_block_tail(ast: &AstArena, mut eid: ExprId) -> ExprId {
    for _ in 0..32 {
        match ast.expr(eid) {
            Some(Expr::Block {
                stmts,
                tail: Some(tail),
            }) if stmts.is_empty() => eid = *tail,
            _ => break,
        }
    }
    eid
}

pub(super) fn is_var_name(ast: &AstArena, eid: ExprId, var: SymId) -> bool {
    matches!(ast.expr(eid), Some(Expr::Name(s)) if *s == var)
}
