//! Iterative span-insensitive structural equality for declarations and statements.

use zed_syntax::ast::{
    Annot, AstArena, BoundaryItem, Decl, DeclId, ExprId, IndexKey, InitTarget, Param, PatId,
    PushTarget, Stmt, StmtId, StructField,
};

use super::eq_expr::{EqTask, push_opt_expr, push_opt_ty, run_eq};

pub(crate) fn decl_eq(a: &AstArena, d1: DeclId, b: &AstArena, d2: DeclId) -> bool {
    run_eq(a, b, EqTask::Decl(d1, d2))
}

fn push_annot_eq(
    lhs: (&AstArena, DeclId, &Annot),
    rhs: (&AstArena, DeclId, &Annot),
    annot_idx: u32,
    work: &mut Vec<EqTask>,
) -> bool {
    let (a, d1, x) = lhs;
    let (b, d2, y) = rhs;
    x.name == y.name
        && x.has_parens == y.has_parens
        && x.args.len() == y.args.len()
        && x.args.iter().zip(&y.args).enumerate().all(|(i, (u, v))| {
            let arg_idx = u32::try_from(i).unwrap_or(u32::MAX);
            u.label == v.label
                && a.annot_arg_sort_dir(d1, annot_idx, arg_idx)
                    == b.annot_arg_sort_dir(d2, annot_idx, arg_idx)
                && push_opt_expr(u.value, v.value, work)
        })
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
                || !push_decl_params_eq(a, d1, p1, b, d2, p2, work)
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
                || !push_decl_params_eq(a, d1, p1, b, d2, p2, work)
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
            Some(Decl::IndexedDef {
                local: l1,
                name: n1,
                keys: k1,
                value: v1,
                boundaries: b1,
            }),
            Some(Decl::IndexedDef {
                local: l2,
                name: n2,
                keys: k2,
                value: v2,
                boundaries: b2,
            }),
        ) => {
            if l1 != l2
                || n1 != n2
                || !push_index_keys_eq(k1, k2, work)
                || !push_boundaries_eq(b1, b2, work)
            {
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
            if !push_target_eq(t1, t2, work) {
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
            if a1.len() != a2.len()
                || !a1.iter().zip(a2).enumerate().all(|(idx, (u, v))| {
                    push_annot_eq(
                        (a, d1, u),
                        (b, d2, v),
                        u32::try_from(idx).unwrap_or(u32::MAX),
                        work,
                    )
                })
            {
                return false;
            }
            work.push(EqTask::Decl(*x1, *x2));
            true
        }
        (Some(Decl::UnitAnnot(x)), Some(Decl::UnitAnnot(y))) => {
            push_annot_eq((a, d1, x), (b, d2, y), 0, work)
        }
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

pub(crate) fn push_expr_params_eq(
    a: &AstArena,
    e1: ExprId,
    p1: &[Param],
    b: &AstArena,
    e2: ExprId,
    p2: &[Param],
    work: &mut Vec<EqTask>,
) -> bool {
    push_params_eq_with(
        p1,
        p2,
        |idx| a.expr_param_pat(e1, idx),
        |idx| b.expr_param_pat(e2, idx),
        work,
    )
}

fn push_decl_params_eq(
    a: &AstArena,
    d1: DeclId,
    p1: &[Param],
    b: &AstArena,
    d2: DeclId,
    p2: &[Param],
    work: &mut Vec<EqTask>,
) -> bool {
    push_params_eq_with(
        p1,
        p2,
        |idx| a.decl_param_pat(d1, idx),
        |idx| b.decl_param_pat(d2, idx),
        work,
    )
}

fn push_params_eq_with(
    p1: &[Param],
    p2: &[Param],
    pat1: impl Fn(u32) -> Option<PatId>,
    pat2: impl Fn(u32) -> Option<PatId>,
    work: &mut Vec<EqTask>,
) -> bool {
    p1.len() == p2.len()
        && p1.iter().zip(p2).enumerate().all(|(i, (x, y))| {
            let idx = u32::try_from(i).unwrap_or(u32::MAX);
            let pat_ok = match (pat1(idx), pat2(idx)) {
                (None, None) => true,
                (Some(a), Some(b)) => {
                    work.push(EqTask::Pat(a, b));
                    true
                }
                _ => false,
            };
            pat_ok
                && x.positional == y.positional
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
                local: l1,
                targets: tg1,
                ty: t1,
                value: v1,
            }),
            Some(Stmt::Bind {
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
            Some(Stmt::Initial {
                target: tg1,
                value: v1,
                carry_forward: c1,
            }),
            Some(Stmt::Initial {
                target: tg2,
                value: v2,
                carry_forward: c2,
            }),
        ) => {
            if c1 != c2 || !push_init_target_eq(tg1, tg2, work) {
                return false;
            }
            work.push(EqTask::Expr(*v1, *v2));
            true
        }
        (Some(Stmt::While(e1)), Some(Stmt::While(e2)))
        | (Some(Stmt::Until(e1)), Some(Stmt::Until(e2))) => {
            work.push(EqTask::Expr(*e1, *e2));
            true
        }
        (Some(Stmt::Break), Some(Stmt::Break)) => true,
        (
            Some(Stmt::IndexedDef {
                name: n1,
                keys: k1,
                value: v1,
                boundaries: b1,
            }),
            Some(Stmt::IndexedDef {
                name: n2,
                keys: k2,
                value: v2,
                boundaries: b2,
            }),
        ) => {
            if n1 != n2 || !push_index_keys_eq(k1, k2, work) || !push_boundaries_eq(b1, b2, work) {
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
            if !push_target_eq(t1, t2, work) {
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

fn push_target_eq(t1: &PushTarget, t2: &PushTarget, work: &mut Vec<EqTask>) -> bool {
    if t1.path != t2.path || t1.port != t2.port || t1.keys.len() != t2.keys.len() {
        return false;
    }
    for (&k1, &k2) in t1.keys.iter().zip(&t2.keys) {
        work.push(EqTask::Expr(k1, k2));
    }
    true
}

fn push_index_keys_eq(k1: &[IndexKey], k2: &[IndexKey], work: &mut Vec<EqTask>) -> bool {
    if k1.len() != k2.len() {
        return false;
    }
    for (x, y) in k1.iter().zip(k2) {
        match (*x, *y) {
            (
                IndexKey::Bound {
                    name: n1, iter: i1, ..
                },
                IndexKey::Bound {
                    name: n2, iter: i2, ..
                },
            ) => {
                if n1 != n2 {
                    return false;
                }
                work.push(EqTask::Expr(i1, i2));
            }
            (IndexKey::Expr { expr: e1, .. }, IndexKey::Expr { expr: e2, .. }) => {
                work.push(EqTask::Expr(e1, e2));
            }
            _ => return false,
        }
    }
    true
}

fn push_boundaries_eq(b1: &[BoundaryItem], b2: &[BoundaryItem], work: &mut Vec<EqTask>) -> bool {
    if b1.len() != b2.len() {
        return false;
    }
    for (x, y) in b1.iter().zip(b2) {
        if x.name != y.name || !push_index_keys_eq(&x.keys, &y.keys, work) {
            return false;
        }
        work.push(EqTask::Expr(x.value, y.value));
    }
    true
}

fn push_init_target_eq(t1: &InitTarget, t2: &InitTarget, work: &mut Vec<EqTask>) -> bool {
    match (t1, t2) {
        (InitTarget::Typed { name: n1, ty: ty1 }, InitTarget::Typed { name: n2, ty: ty2 }) => {
            if n1 != n2 {
                return false;
            }
            work.push(EqTask::Type(*ty1, *ty2));
            true
        }
        (InitTarget::Names(a), InitTarget::Names(b)) => a == b,
        (
            InitTarget::FrameBoundary {
                loop_name: l1,
                facet: f1,
                keys: k1,
                field: fd1,
            },
            InitTarget::FrameBoundary {
                loop_name: l2,
                facet: f2,
                keys: k2,
                field: fd2,
            },
        ) => l1 == l2 && f1 == f2 && fd1 == fd2 && push_index_keys_eq(k1, k2, work),
        (
            InitTarget::Indexed { name: n1, keys: k1 },
            InitTarget::Indexed { name: n2, keys: k2 },
        ) => n1 == n2 && push_index_keys_eq(k1, k2, work),
        _ => false,
    }
}
