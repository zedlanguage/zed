//! Span-insensitive structural equality for declarations and statements.

use zed_syntax::ast::{Annot, AstArena, Decl, DeclId, Param, Stmt, StmtId, StructField};

use super::eq_expr::{expr_eq, opt_expr_eq};
use super::eq_ty_pat::{opt_ty_eq, ty_eq};

fn annot_eq(a: &AstArena, x: &Annot, b: &AstArena, y: &Annot) -> bool {
    x.name == y.name
        && x.has_parens == y.has_parens
        && x.args.len() == y.args.len()
        && x.args
            .iter()
            .zip(&y.args)
            .all(|(u, v)| u.label == v.label && opt_expr_eq(a, u.value, b, v.value))
}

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
        ) => p1 == p2 && k1 == k2 && n1 == n2 && a.import_pin_annot(d1) == b.import_pin_annot(d2),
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
        (
            Some(Decl::Annotated {
                annots: a1,
                decl: x1,
            }),
            Some(Decl::Annotated {
                annots: a2,
                decl: x2,
            }),
        ) => {
            a1.len() == a2.len()
                && a1.iter().zip(a2).all(|(u, v)| annot_eq(a, u, b, v))
                && decl_eq(a, *x1, b, *x2)
        }
        (Some(Decl::UnitAnnot(x)), Some(Decl::UnitAnnot(y))) => annot_eq(a, x, b, y),
        (
            Some(Decl::Signature {
                local: l1,
                name: n1,
                ty: t1,
            }),
            Some(Decl::Signature {
                local: l2,
                name: n2,
                ty: t2,
            }),
        ) => l1 == l2 && n1 == n2 && ty_eq(a, *t1, b, *t2),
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

pub(crate) fn params_eq(a: &AstArena, p1: &[Param], b: &AstArena, p2: &[Param]) -> bool {
    p1.len() == p2.len()
        && p1.iter().zip(p2).all(|(x, y)| {
            x.positional == y.positional
                && x.name == y.name
                && opt_ty_eq(a, x.ty, b, y.ty)
                && opt_expr_eq(a, x.default, b, y.default)
        })
}

pub(crate) fn stmt_eq(a: &AstArena, s1: StmtId, b: &AstArena, s2: StmtId) -> bool {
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
