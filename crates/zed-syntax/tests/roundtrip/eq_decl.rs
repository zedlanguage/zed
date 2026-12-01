//! Iterative span-insensitive structural equality for declarations and statements.

use zed_syntax::ast::{Annot, AstArena, Decl, DeclId, Param, Stmt, StmtId, StructField};

use super::eq_expr::{EqTask, push_opt_expr, push_opt_ty, run_eq};

pub(crate) fn decl_eq(a: &AstArena, d1: DeclId, b: &AstArena, d2: DeclId) -> bool {
    run_eq(a, b, EqTask::Decl(d1, d2))
}

fn push_annot_eq(x: &Annot, y: &Annot, work: &mut Vec<EqTask>) -> bool {
    x.name == y.name
        && x.has_parens == y.has_parens
        && x.args.len() == y.args.len()
        && x.args
            .iter()
            .zip(&y.args)
            .all(|(u, v)| u.label == v.label && push_opt_expr(u.value, v.value, work))
}

pub(crate) fn push_decl_eq(
    a: &AstArena,
    d1: DeclId,
    b: &AstArena,
    d2: DeclId,
    work: &mut Vec<EqTask>,
) -> bool {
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
                && f1
                    .iter()
                    .zip(f2)
                    .all(|(x, y)| push_struct_field_eq(x, y, work))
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
            if l1 != l2
                || n1 != n2
                || tp1.len() != tp2.len()
                || !tp1
                    .iter()
                    .zip(tp2)
                    .all(|(x, y)| x.positional == y.positional && x.name == y.name)
            {
                return false;
            }
            work.push(EqTask::Type(*t1, *t2));
            true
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
            if l1 != l2
                || n1 != n2
                || ts1.len() != ts2.len()
                || !push_params_eq(p1, p2, work)
                || !push_opt_ty(*r1, *r2, work)
            {
                return false;
            }
            work.push(EqTask::Expr(*b1, *b2));
            for (x, y) in ts1.iter().zip(ts2) {
                work.push(EqTask::Expr(x.input, y.input));
                work.push(EqTask::Expr(x.expected, y.expected));
            }
            true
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
            if l1 != l2
                || rc1 != rc2
                || n1 != n2
                || ts1.len() != ts2.len()
                || !push_params_eq(p1, p2, work)
                || !push_opt_ty(*r1, *r2, work)
            {
                return false;
            }
            work.push(EqTask::Expr(*b1, *b2));
            for (x, y) in ts1.iter().zip(ts2) {
                work.push(EqTask::Expr(x.input, y.input));
                work.push(EqTask::Expr(x.expected, y.expected));
            }
            true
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
        ) => {
            if l1 != l2 || tg1 != tg2 || !push_opt_ty(*t1, *t2, work) {
                return false;
            }
            work.push(EqTask::Expr(*v1, *v2));
            true
        }
        (
            Some(Decl::Push {
                target: t1,
                value: v1,
            }),
            Some(Decl::Push {
                target: t2,
                value: v2,
            }),
        ) => {
            if t1 != t2 {
                return false;
            }
            work.push(EqTask::Expr(*v1, *v2));
            true
        }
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
            if a1.len() != a2.len() || !a1.iter().zip(a2).all(|(u, v)| push_annot_eq(u, v, work)) {
                return false;
            }
            work.push(EqTask::Decl(*x1, *x2));
            true
        }
        (Some(Decl::UnitAnnot(x)), Some(Decl::UnitAnnot(y))) => push_annot_eq(x, y, work),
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
        ) => {
            if l1 != l2 || n1 != n2 {
                return false;
            }
            work.push(EqTask::Type(*t1, *t2));
            true
        }
        (Some(Decl::Expr(e1)), Some(Decl::Expr(e2))) => {
            work.push(EqTask::Expr(*e1, *e2));
            true
        }
        (Some(Decl::Error), Some(Decl::Error)) => true,
        _ => false,
    }
}

fn push_struct_field_eq(f1: &StructField, f2: &StructField, work: &mut Vec<EqTask>) -> bool {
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
        ) => {
            if l1 != l2 || n1 != n2 || !push_opt_expr(*d1, *d2, work) {
                return false;
            }
            work.push(EqTask::Type(*t1, *t2));
            true
        }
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
                && a1.iter().zip(a2).all(|(x, y)| {
                    work.push(EqTask::Type(x.ty, y.ty));
                    x.name == y.name
                })
        }
        _ => false,
    }
}

pub(crate) fn push_params_eq(p1: &[Param], p2: &[Param], work: &mut Vec<EqTask>) -> bool {
    p1.len() == p2.len()
        && p1.iter().zip(p2).all(|(x, y)| {
            x.positional == y.positional
                && x.name == y.name
                && push_opt_ty(x.ty, y.ty, work)
                && push_opt_expr(x.default, y.default, work)
        })
}

pub(crate) fn push_stmt_eq(
    a: &AstArena,
    s1: StmtId,
    b: &AstArena,
    s2: StmtId,
    work: &mut Vec<EqTask>,
) -> bool {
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
        ) => {
            if tg1 != tg2 || !push_opt_ty(*t1, *t2, work) {
                return false;
            }
            work.push(EqTask::Expr(*v1, *v2));
            true
        }
        (Some(Stmt::Return(xs)), Some(Stmt::Return(ys))) => {
            if xs.len() != ys.len() {
                return false;
            }
            for (&x, &y) in xs.iter().zip(ys) {
                work.push(EqTask::Expr(x, y));
            }
            true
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
        ) => {
            if t1 != t2 {
                return false;
            }
            work.push(EqTask::Expr(*v1, *v2));
            true
        }
        (Some(Stmt::Expr(e1)), Some(Stmt::Expr(e2))) => {
            work.push(EqTask::Expr(*e1, *e2));
            true
        }
        (Some(Stmt::Decl(d1)), Some(Stmt::Decl(d2))) => {
            work.push(EqTask::Decl(*d1, *d2));
            true
        }
        (Some(Stmt::Error), Some(Stmt::Error)) => true,
        _ => false,
    }
}
