//! Iterative span-insensitive structural equality for expressions (and worklist driver).

use zed_syntax::ast::{AstArena, DeclId, Expr, ExprId, PatId, StmtId, TypeId};

use super::eq_decl::{push_decl_eq, push_expr_params_eq, push_stmt_eq};
use super::eq_ty_pat::{push_pat_eq, push_ty_eq};

#[derive(Clone, Copy)]
pub(crate) enum EqTask {
    Expr(ExprId, ExprId),
    Type(TypeId, TypeId),
    Pat(PatId, PatId),
    Decl(DeclId, DeclId),
    Stmt(StmtId, StmtId),
}

pub(crate) fn push_opt_expr(
    e1: Option<ExprId>,
    e2: Option<ExprId>,
    work: &mut Vec<EqTask>,
) -> bool {
    match (e1, e2) {
        (None, None) => true,
        (Some(x), Some(y)) => {
            work.push(EqTask::Expr(x, y));
            true
        }
        _ => false,
    }
}

pub(crate) fn push_opt_ty(t1: Option<TypeId>, t2: Option<TypeId>, work: &mut Vec<EqTask>) -> bool {
    match (t1, t2) {
        (None, None) => true,
        (Some(x), Some(y)) => {
            work.push(EqTask::Type(x, y));
            true
        }
        _ => false,
    }
}

pub(crate) fn run_eq(a: &AstArena, b: &AstArena, start: EqTask) -> bool {
    let mut work = vec![start];
    while let Some(task) = work.pop() {
        let ok = match task {
            EqTask::Expr(x, y) => push_expr_eq(a, x, b, y, &mut work),
            EqTask::Type(x, y) => push_ty_eq(a, x, b, y, &mut work),
            EqTask::Pat(x, y) => push_pat_eq(a, x, b, y, &mut work),
            EqTask::Decl(x, y) => push_decl_eq(a, x, b, y, &mut work),
            EqTask::Stmt(x, y) => push_stmt_eq(a, x, b, y, &mut work),
        };
        if !ok {
            return false;
        }
    }
    true
}

pub(crate) fn expr_eq(a: &AstArena, e1: ExprId, b: &AstArena, e2: ExprId) -> bool {
    run_eq(a, b, EqTask::Expr(e1, e2))
}

fn push_expr_eq(
    a: &AstArena,
    e1: ExprId,
    b: &AstArena,
    e2: ExprId,
    work: &mut Vec<EqTask>,
) -> bool {
    match (a.expr(e1), b.expr(e2)) {
        (Some(Expr::Int(x)), Some(Expr::Int(y)))
        | (Some(Expr::Rat(x)), Some(Expr::Rat(y)))
        | (Some(Expr::Float(x)), Some(Expr::Float(y)))
        | (Some(Expr::String(x)), Some(Expr::String(y)))
        | (Some(Expr::Name(x)), Some(Expr::Name(y)))
        | (Some(Expr::Atom(x)), Some(Expr::Atom(y))) => x == y,
        (Some(Expr::Bool(x)), Some(Expr::Bool(y))) => x == y,
        (
            Some(Expr::StringInterp { raw: r1, parts: p1 }),
            Some(Expr::StringInterp { raw: r2, parts: p2 }),
        ) => {
            if r1 != r2 || p1.len() != p2.len() {
                return false;
            }
            for (s1, s2) in p1.iter().zip(p2) {
                match (s1, s2) {
                    (
                        zed_syntax::ast::StringPart::Literal(x),
                        zed_syntax::ast::StringPart::Literal(y),
                    ) => {
                        if x != y {
                            return false;
                        }
                    }
                    (
                        zed_syntax::ast::StringPart::Hole(x),
                        zed_syntax::ast::StringPart::Hole(y),
                    ) => {
                        work.push(EqTask::Expr(*x, *y));
                    }
                    _ => return false,
                }
            }
            true
        }
        (Some(Expr::OpFunc(x)), Some(Expr::OpFunc(y))) => x == y,
        (Some(Expr::This), Some(Expr::This))
        | (Some(Expr::Hole), Some(Expr::Hole))
        | (Some(Expr::Error), Some(Expr::Error)) => true,
        (Some(Expr::Unary { op: o1, operand: x }), Some(Expr::Unary { op: o2, operand: y })) => {
            if o1 != o2 {
                return false;
            }
            work.push(EqTask::Expr(*x, *y));
            true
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
        ) => {
            if o1 != o2 {
                return false;
            }
            work.push(EqTask::Expr(*l1, *l2));
            work.push(EqTask::Expr(*r1, *r2));
            true
        }
        (
            Some(Expr::ParBool {
                op: o1,
                operands: xs1,
            }),
            Some(Expr::ParBool {
                op: o2,
                operands: xs2,
            }),
        ) => {
            if o1 != o2 || xs1.len() != xs2.len() {
                return false;
            }
            for (&a, &b) in xs1.iter().zip(xs2) {
                work.push(EqTask::Expr(a, b));
            }
            true
        }
        (
            Some(Expr::Annotated {
                annots: a1,
                expr: e1,
            }),
            Some(Expr::Annotated {
                annots: a2,
                expr: e2,
            }),
        ) => {
            if a1.len() != a2.len()
                || !a1.iter().zip(a2).all(|(x, y)| {
                    x.name == y.name
                        && x.has_parens == y.has_parens
                        && x.args.len() == y.args.len()
                        && x.args.iter().zip(&y.args).all(|(u, v)| {
                            u.label == v.label && push_opt_expr(u.value, v.value, work)
                        })
                })
            {
                return false;
            }
            work.push(EqTask::Expr(*e1, *e2));
            true
        }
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
        ) => {
            if n1 != n2 {
                return false;
            }
            work.push(EqTask::Expr(*x, *y));
            work.push(EqTask::Type(*t1, *t2));
            true
        }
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
        ) => {
            if k1 != k2 || !push_opt_expr(*n1, *n2, work) {
                return false;
            }
            work.push(EqTask::Expr(*s1, *s2));
            true
        }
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
        ) => {
            if o1 != o2 {
                return false;
            }
            work.push(EqTask::Expr(*l1, *l2));
            work.push(EqTask::Expr(*r1, *r2));
            true
        }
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
            if a1.len() != a2.len() {
                return false;
            }
            work.push(EqTask::Expr(*c1, *c2));
            push_expr_call_args_eq(a, e1, a1, b, e2, a2, work)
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
        )
        | (
            Some(Expr::MutMethodCall {
                receiver: r1,
                method: m1,
                args: a1,
            }),
            Some(Expr::MutMethodCall {
                receiver: r2,
                method: m2,
                args: a2,
            }),
        ) => {
            if m1 != m2 || a1.len() != a2.len() {
                return false;
            }
            work.push(EqTask::Expr(*r1, *r2));
            push_expr_call_args_eq(a, e1, a1, b, e2, a2, work)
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
        ) => {
            if f1 != f2 {
                return false;
            }
            work.push(EqTask::Expr(*r1, *r2));
            true
        }
        (
            Some(Expr::ReadFacet {
                receiver: r1,
                facet: f1,
            }),
            Some(Expr::ReadFacet {
                receiver: r2,
                facet: f2,
            }),
        ) => {
            if f1 != f2 {
                return false;
            }
            work.push(EqTask::Expr(*r1, *r2));
            true
        }
        (
            Some(Expr::Index {
                receiver: r1,
                index: i1,
            }),
            Some(Expr::Index {
                receiver: r2,
                index: i2,
            }),
        ) => {
            work.push(EqTask::Expr(*r1, *r2));
            work.push(EqTask::Expr(*i1, *i2));
            true
        }
        (Some(Expr::Tuple(xs)), Some(Expr::Tuple(ys)))
        | (Some(Expr::Array(xs)), Some(Expr::Array(ys))) => {
            if xs.len() != ys.len() {
                return false;
            }
            for (&x, &y) in xs.iter().zip(ys) {
                work.push(EqTask::Expr(x, y));
            }
            true
        }
        (Some(Expr::Record(xs)), Some(Expr::Record(ys))) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys)
                    .all(|(x, y)| x.name == y.name && push_opt_expr(x.value, y.value, work))
        }
        (Some(Expr::Display(x)), Some(Expr::Display(y))) => match (x, y) {
            (zed_syntax::ast::DisplayExpr::Empty, zed_syntax::ast::DisplayExpr::Empty) => true,
            (zed_syntax::ast::DisplayExpr::Set(xs), zed_syntax::ast::DisplayExpr::Set(ys)) => {
                if xs.len() != ys.len() {
                    return false;
                }
                for (&a, &b) in xs.iter().zip(ys) {
                    work.push(EqTask::Expr(a, b));
                }
                true
            }
            (zed_syntax::ast::DisplayExpr::Map(xs), zed_syntax::ast::DisplayExpr::Map(ys)) => {
                if xs.len() != ys.len() {
                    return false;
                }
                for (&(k1, v1), &(k2, v2)) in xs.iter().zip(ys) {
                    work.push(EqTask::Expr(k1, k2));
                    work.push(EqTask::Expr(v1, v2));
                }
                true
            }
            _ => false,
        },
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
            if s1.len() != s2.len() || !push_opt_expr(*t1, *t2, work) {
                return false;
            }
            for (&x, &y) in s1.iter().zip(s2) {
                work.push(EqTask::Stmt(x, y));
            }
            true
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
        ) => {
            work.push(EqTask::Expr(*b1, *b2));
            push_expr_params_eq(a, e1, p1, b, e2, p2, work)
        }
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
        ) => {
            if !push_opt_expr(*e1, *e2, work) {
                return false;
            }
            work.push(EqTask::Expr(*c1, *c2));
            work.push(EqTask::Expr(*t1, *t2));
            true
        }
        (Some(Expr::Else { expr: x, arms: a1 }), Some(Expr::Else { expr: y, arms: a2 })) => {
            if a1.len() != a2.len() {
                return false;
            }
            work.push(EqTask::Expr(*x, *y));
            a1.iter().zip(a2).all(|(u, v)| {
                let pat_ok = match (u.pat, v.pat) {
                    (None, None) => true,
                    (Some(p1), Some(p2)) => {
                        work.push(EqTask::Pat(p1, p2));
                        true
                    }
                    _ => false,
                };
                work.push(EqTask::Expr(u.body, v.body));
                pat_ok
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
            if a1.len() != a2.len() {
                return false;
            }
            work.push(EqTask::Expr(*s1, *s2));
            a1.iter().zip(a2).all(|(u, v)| {
                work.push(EqTask::Pat(u.pat, v.pat));
                work.push(EqTask::Expr(u.body, v.body));
                push_opt_expr(u.guard, v.guard, work)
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
            if u1.len() != u2.len() {
                return false;
            }
            work.push(EqTask::Expr(*b1, *b2));
            u1.iter().zip(u2).all(|(x, y)| {
                work.push(EqTask::Expr(x.value, y.value));
                x.path == y.path
            })
        }
        (
            Some(Expr::WithFacet {
                base: b1,
                facet: f1,
                args: a1,
            }),
            Some(Expr::WithFacet {
                base: b2,
                facet: f2,
                args: a2,
            }),
        ) => {
            if f1 != f2 || a1.len() != a2.len() {
                return false;
            }
            work.push(EqTask::Expr(*b1, *b2));
            push_expr_call_args_eq(a, e1, a1, b, e2, a2, work)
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
            if g1.len() != g2.len() || !push_opt_expr(*w1, *w2, work) {
                return false;
            }
            work.push(EqTask::Expr(*b1, *b2));
            g1.iter().zip(g2).all(|(x, y)| {
                work.push(EqTask::Expr(x.iter, y.iter));
                x.binders == y.binders
            })
        }
        (
            Some(Expr::Loop {
                step_var: s1,
                body: b1,
            }),
            Some(Expr::Loop {
                step_var: s2,
                body: b2,
            }),
        ) => {
            if s1 != s2 {
                return false;
            }
            work.push(EqTask::Expr(*b1, *b2));
            true
        }
        _ => false,
    }
}

fn push_expr_call_args_eq(
    a: &AstArena,
    e1: ExprId,
    a1: &[zed_syntax::ast::CallArg],
    b: &AstArena,
    e2: ExprId,
    a2: &[zed_syntax::ast::CallArg],
    work: &mut Vec<EqTask>,
) -> bool {
    a1.iter().zip(a2).enumerate().all(|(i, (x, y))| {
        let idx = u32::try_from(i).unwrap_or(u32::MAX);
        x.label == y.label
            && a.call_arg_sort_dir(e1, idx) == b.call_arg_sort_dir(e2, idx)
            && push_opt_expr(x.value, y.value, work)
    })
}
