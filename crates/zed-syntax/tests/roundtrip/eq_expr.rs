//! Span-insensitive structural equality for expressions.

use zed_syntax::ast::{AstArena, Expr, ExprId};

use super::eq_decl::{params_eq, stmt_eq};
use super::eq_ty_pat::{pat_eq, ty_eq};

pub(crate) fn opt_expr_eq(
    a: &AstArena,
    e1: Option<ExprId>,
    b: &AstArena,
    e2: Option<ExprId>,
) -> bool {
    match (e1, e2) {
        (None, None) => true,
        (Some(x), Some(y)) => expr_eq(a, x, b, y),
        _ => false,
    }
}

pub(crate) fn expr_eq(a: &AstArena, e1: ExprId, b: &AstArena, e2: ExprId) -> bool {
    match (a.expr(e1), b.expr(e2)) {
        (Some(Expr::Int(x)), Some(Expr::Int(y)))
        | (Some(Expr::Rat(x)), Some(Expr::Rat(y)))
        | (Some(Expr::Float(x)), Some(Expr::Float(y)))
        | (Some(Expr::String(x)), Some(Expr::String(y)))
        | (Some(Expr::Name(x)), Some(Expr::Name(y)))
        | (Some(Expr::Atom(x)), Some(Expr::Atom(y))) => x == y,
        (Some(Expr::Bool(x)), Some(Expr::Bool(y))) => x == y,
        (Some(Expr::OpFunc(x)), Some(Expr::OpFunc(y))) => x == y,
        (Some(Expr::This), Some(Expr::This)) | (Some(Expr::Error), Some(Expr::Error)) => true,
        (Some(Expr::Unary { op: o1, operand: x }), Some(Expr::Unary { op: o2, operand: y })) => {
            o1 == o2 && expr_eq(a, *x, b, *y)
        }
        (
            Some(Expr::Binary {
                op: o1,
                lhs: l1,
                rhs: r1,
            }),
            Some(Expr::Binary {
                op: o2,
                lhs: l2,
                rhs: r2,
            }),
        ) => o1 == o2 && expr_eq(a, *l1, b, *l2) && expr_eq(a, *r1, b, *r2),
        (
            Some(Expr::Is {
                expr: x,
                negated: n1,
                ty: t1,
            }),
            Some(Expr::Is {
                expr: y,
                negated: n2,
                ty: t2,
            }),
        ) => n1 == n2 && expr_eq(a, *x, b, *y) && ty_eq(a, *t1, b, *t2),
        (
            Some(Expr::Range {
                start: s1,
                kind: k1,
                end: n1,
            }),
            Some(Expr::Range {
                start: s2,
                kind: k2,
                end: n2,
            }),
        ) => k1 == k2 && expr_eq(a, *s1, b, *s2) && opt_expr_eq(a, *n1, b, *n2),
        (
            Some(Expr::InfixCall {
                op: o1,
                lhs: l1,
                rhs: r1,
            }),
            Some(Expr::InfixCall {
                op: o2,
                lhs: l2,
                rhs: r2,
            }),
        ) => o1 == o2 && expr_eq(a, *l1, b, *l2) && expr_eq(a, *r1, b, *r2),
        (
            Some(Expr::Call {
                callee: c1,
                args: a1,
            }),
            Some(Expr::Call {
                callee: c2,
                args: a2,
            }),
        ) => {
            expr_eq(a, *c1, b, *c2)
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2)
                    .all(|(x, y)| x.label == y.label && opt_expr_eq(a, x.value, b, y.value))
        }
        (
            Some(Expr::MethodCall {
                receiver: r1,
                method: m1,
                args: a1,
            }),
            Some(Expr::MethodCall {
                receiver: r2,
                method: m2,
                args: a2,
            }),
        ) => {
            m1 == m2
                && expr_eq(a, *r1, b, *r2)
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2)
                    .all(|(x, y)| x.label == y.label && opt_expr_eq(a, x.value, b, y.value))
        }
        (
            Some(Expr::Field {
                receiver: r1,
                field: f1,
            }),
            Some(Expr::Field {
                receiver: r2,
                field: f2,
            }),
        )
        | (
            Some(Expr::SafeField {
                receiver: r1,
                field: f1,
            }),
            Some(Expr::SafeField {
                receiver: r2,
                field: f2,
            }),
        ) => f1 == f2 && expr_eq(a, *r1, b, *r2),
        (
            Some(Expr::ReadFacet {
                receiver: r1,
                facet: f1,
            }),
            Some(Expr::ReadFacet {
                receiver: r2,
                facet: f2,
            }),
        ) => f1 == f2 && expr_eq(a, *r1, b, *r2),
        (
            Some(Expr::Index {
                receiver: r1,
                index: i1,
            }),
            Some(Expr::Index {
                receiver: r2,
                index: i2,
            }),
        ) => expr_eq(a, *r1, b, *r2) && expr_eq(a, *i1, b, *i2),
        (Some(Expr::Tuple(xs)), Some(Expr::Tuple(ys)))
        | (Some(Expr::Array(xs)), Some(Expr::Array(ys))) => {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(&x, &y)| expr_eq(a, x, b, y))
        }
        (Some(Expr::Record(xs)), Some(Expr::Record(ys))) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys)
                    .all(|(x, y)| x.name == y.name && opt_expr_eq(a, x.value, b, y.value))
        }
        (
            Some(Expr::Block {
                stmts: s1,
                tail: t1,
            }),
            Some(Expr::Block {
                stmts: s2,
                tail: t2,
            }),
        ) => {
            s1.len() == s2.len()
                && s1.iter().zip(s2).all(|(&x, &y)| stmt_eq(a, x, b, y))
                && opt_expr_eq(a, *t1, b, *t2)
        }
        (
            Some(Expr::Lambda {
                params: p1,
                body: b1,
            }),
            Some(Expr::Lambda {
                params: p2,
                body: b2,
            }),
        ) => params_eq(a, p1, b, p2) && expr_eq(a, *b1, b, *b2),
        (
            Some(Expr::If {
                cond: c1,
                then_branch: t1,
                else_branch: e1,
            }),
            Some(Expr::If {
                cond: c2,
                then_branch: t2,
                else_branch: e2,
            }),
        ) => expr_eq(a, *c1, b, *c2) && expr_eq(a, *t1, b, *t2) && opt_expr_eq(a, *e1, b, *e2),
        (Some(Expr::Else { expr: x, arms: a1 }), Some(Expr::Else { expr: y, arms: a2 })) => {
            expr_eq(a, *x, b, *y)
                && a1.len() == a2.len()
                && a1.iter().zip(a2).all(|(u, v)| {
                    let pat_ok = match (u.pat, v.pat) {
                        (None, None) => true,
                        (Some(p1), Some(p2)) => pat_eq(a, p1, b, p2),
                        _ => false,
                    };
                    pat_ok && expr_eq(a, u.body, b, v.body)
                })
        }
        (
            Some(Expr::Match {
                scrutinee: s1,
                arms: a1,
            }),
            Some(Expr::Match {
                scrutinee: s2,
                arms: a2,
            }),
        ) => {
            expr_eq(a, *s1, b, *s2)
                && a1.len() == a2.len()
                && a1.iter().zip(a2).all(|(u, v)| {
                    pat_eq(a, u.pat, b, v.pat)
                        && opt_expr_eq(a, u.guard, b, v.guard)
                        && expr_eq(a, u.body, b, v.body)
                })
        }
        (
            Some(Expr::With {
                base: b1,
                updates: u1,
            }),
            Some(Expr::With {
                base: b2,
                updates: u2,
            }),
        ) => {
            expr_eq(a, *b1, b, *b2)
                && u1.len() == u2.len()
                && u1
                    .iter()
                    .zip(u2)
                    .all(|(x, y)| x.path == y.path && expr_eq(a, x.value, b, y.value))
        }
        (
            Some(Expr::For {
                gens: g1,
                guard: w1,
                body: b1,
            }),
            Some(Expr::For {
                gens: g2,
                guard: w2,
                body: b2,
            }),
        ) => {
            g1.len() == g2.len()
                && g1
                    .iter()
                    .zip(g2)
                    .all(|(x, y)| x.binders == y.binders && expr_eq(a, x.iter, b, y.iter))
                && opt_expr_eq(a, *w1, b, *w2)
                && expr_eq(a, *b1, b, *b2)
        }
        _ => false,
    }
}
