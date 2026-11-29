//! Span-insensitive structural equality for declarations, statements, and expressions.

use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, Param, Stmt, StmtId, StructField};

use super::eq_ty_pat::{opt_ty_eq, pat_eq, ty_eq};

pub(crate) fn decl_eq(a: &AstArena, d1: DeclId, b: &AstArena, d2: DeclId) -> bool {
    match (a.decl(d1), b.decl(d2)) {
        (
            Some(Decl::Import {
                path: p1,
                kind: k1,
                pin: n1,
            }),
            Some(Decl::Import {
                path: p2,
                kind: k2,
                pin: n2,
            }),
        ) => p1 == p2 && k1 == k2 && n1 == n2,
        (
            Some(Decl::Struct {
                local: l1,
                name: n1,
                type_params: tp1,
                fields: f1,
            }),
            Some(Decl::Struct {
                local: l2,
                name: n2,
                type_params: tp2,
                fields: f2,
            }),
        ) => {
            l1 == l2
                && n1 == n2
                && tp1.len() == tp2.len()
                && tp1
                    .iter()
                    .zip(tp2)
                    .all(|(x, y)| x.positional == y.positional && x.name == y.name)
                && f1.len() == f2.len()
                && f1.iter().zip(f2).all(|(x, y)| struct_field_eq(a, x, b, y))
        }
        (
            Some(Decl::TypeAlias {
                local: l1,
                name: n1,
                type_params: tp1,
                ty: t1,
            }),
            Some(Decl::TypeAlias {
                local: l2,
                name: n2,
                type_params: tp2,
                ty: t2,
            }),
        ) => {
            l1 == l2
                && n1 == n2
                && tp1.len() == tp2.len()
                && tp1
                    .iter()
                    .zip(tp2)
                    .all(|(x, y)| x.positional == y.positional && x.name == y.name)
                && ty_eq(a, *t1, b, *t2)
        }
        (
            Some(Decl::Function {
                local: l1,
                name: n1,
                params: p1,
                ret_ty: r1,
                body: b1,
                tests: ts1,
            }),
            Some(Decl::Function {
                local: l2,
                name: n2,
                params: p2,
                ret_ty: r2,
                body: b2,
                tests: ts2,
            }),
        ) => {
            l1 == l2
                && n1 == n2
                && params_eq(a, p1, b, p2)
                && opt_ty_eq(a, *r1, b, *r2)
                && expr_eq(a, *b1, b, *b2)
                && ts1.len() == ts2.len()
                && ts1.iter().zip(ts2).all(|(x, y)| {
                    expr_eq(a, x.input, b, y.input) && expr_eq(a, x.expected, b, y.expected)
                })
        }
        (
            Some(Decl::Method {
                local: l1,
                receiver: rc1,
                name: n1,
                params: p1,
                ret_ty: r1,
                body: b1,
                tests: ts1,
            }),
            Some(Decl::Method {
                local: l2,
                receiver: rc2,
                name: n2,
                params: p2,
                ret_ty: r2,
                body: b2,
                tests: ts2,
            }),
        ) => {
            l1 == l2
                && rc1 == rc2
                && n1 == n2
                && params_eq(a, p1, b, p2)
                && opt_ty_eq(a, *r1, b, *r2)
                && expr_eq(a, *b1, b, *b2)
                && ts1.len() == ts2.len()
                && ts1.iter().zip(ts2).all(|(x, y)| {
                    expr_eq(a, x.input, b, y.input) && expr_eq(a, x.expected, b, y.expected)
                })
        }
        (
            Some(Decl::Bind {
                local: l1,
                targets: tg1,
                ty: t1,
                value: v1,
            }),
            Some(Decl::Bind {
                local: l2,
                targets: tg2,
                ty: t2,
                value: v2,
            }),
        ) => l1 == l2 && tg1 == tg2 && opt_ty_eq(a, *t1, b, *t2) && expr_eq(a, *v1, b, *v2),
        (
            Some(Decl::Push {
                target: t1,
                value: v1,
            }),
            Some(Decl::Push {
                target: t2,
                value: v2,
            }),
        ) => t1 == t2 && expr_eq(a, *v1, b, *v2),
        (Some(Decl::Expr(e1)), Some(Decl::Expr(e2))) => expr_eq(a, *e1, b, *e2),
        (Some(Decl::Error), Some(Decl::Error)) => true,
        _ => false,
    }
}

fn struct_field_eq(a: &AstArena, f1: &StructField, b: &AstArena, f2: &StructField) -> bool {
    match (f1, f2) {
        (
            StructField::Typed {
                local: l1,
                name: n1,
                ty: t1,
                default: d1,
                ..
            },
            StructField::Typed {
                local: l2,
                name: n2,
                ty: t2,
                default: d2,
                ..
            },
        ) => l1 == l2 && n1 == n2 && ty_eq(a, *t1, b, *t2) && opt_expr_eq(a, *d1, b, *d2),
        (
            StructField::Import {
                path: p1, args: a1, ..
            },
            StructField::Import {
                path: p2, args: a2, ..
            },
        ) => {
            p1 == p2
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2)
                    .all(|(x, y)| x.name == y.name && ty_eq(a, x.ty, b, y.ty))
        }
        _ => false,
    }
}

fn params_eq(a: &AstArena, p1: &[Param], b: &AstArena, p2: &[Param]) -> bool {
    p1.len() == p2.len()
        && p1.iter().zip(p2).all(|(x, y)| {
            x.positional == y.positional
                && x.name == y.name
                && opt_ty_eq(a, x.ty, b, y.ty)
                && opt_expr_eq(a, x.default, b, y.default)
        })
}

fn stmt_eq(a: &AstArena, s1: StmtId, b: &AstArena, s2: StmtId) -> bool {
    match (a.stmt(s1), b.stmt(s2)) {
        (
            Some(Stmt::Bind {
                targets: tg1,
                ty: t1,
                value: v1,
            }),
            Some(Stmt::Bind {
                targets: tg2,
                ty: t2,
                value: v2,
            }),
        ) => tg1 == tg2 && opt_ty_eq(a, *t1, b, *t2) && expr_eq(a, *v1, b, *v2),
        (Some(Stmt::Return(xs)), Some(Stmt::Return(ys))) => {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(&x, &y)| expr_eq(a, x, b, y))
        }
        (
            Some(Stmt::Push {
                target: t1,
                value: v1,
            }),
            Some(Stmt::Push {
                target: t2,
                value: v2,
            }),
        ) => t1 == t2 && expr_eq(a, *v1, b, *v2),
        (Some(Stmt::Expr(e1)), Some(Stmt::Expr(e2))) => expr_eq(a, *e1, b, *e2),
        (Some(Stmt::Decl(d1)), Some(Stmt::Decl(d2))) => decl_eq(a, *d1, b, *d2),
        (Some(Stmt::Error), Some(Stmt::Error)) => true,
        _ => false,
    }
}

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
        _ => false,
    }
}
