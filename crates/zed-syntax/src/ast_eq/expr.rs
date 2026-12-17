//! Iterative structural equality for expressions across independent interners.

#![forbid(unsafe_code)]

use crate::ast::{CallArg, DisplayExpr, Expr, ExprId, StringPart};

use super::{AstMismatch, EqCtx, EqTask, mismatch};

impl EqCtx<'_> {
    pub(super) fn push_expr_call_args(
        &mut self,
        e1: ExprId,
        a1: &[CallArg],
        e2: ExprId,
        a2: &[CallArg],
    ) -> bool {
        a1.len() == a2.len()
            && a1.iter().zip(a2).enumerate().all(|(i, (x, y))| {
                let idx = u32::try_from(i).unwrap_or(u32::MAX);
                self.opt_sym_eq(x.label, y.label)
                    && self.a.call_arg_sort_dir(e1, idx) == self.b.call_arg_sort_dir(e2, idx)
                    && self.push_call_arg_val(x, y)
            })
    }

    pub(super) fn push_call_arg_val(&mut self, x: &CallArg, y: &CallArg) -> bool {
        if self.allow_arg_pun_equiv {
            match (x.label, x.value, y.label, y.value) {
                (Some(lx), Some(vx), Some(_), None) => {
                    return matches!(self.a.expr(vx), Some(Expr::Name(nx)) if self.ia.resolve(lx) == self.ia.resolve(*nx));
                }
                (Some(_), None, Some(ly), Some(vy)) => {
                    return matches!(self.b.expr(vy), Some(Expr::Name(ny)) if self.ib.resolve(ly) == self.ib.resolve(*ny));
                }
                _ => {}
            }
        }
        self.push_opt_expr(x.value, y.value)
    }

    fn push_expr_slice(&mut self, xs: &[ExprId], ys: &[ExprId]) -> bool {
        if xs.len() != ys.len() {
            return false;
        }
        for (&x, &y) in xs.iter().zip(ys) {
            self.work.push(EqTask::Expr(x, y));
        }
        true
    }

    pub(super) fn step_expr(&mut self, e1: ExprId, e2: ExprId) -> Result<(), AstMismatch> {
        let ok = match (self.a.expr(e1), self.b.expr(e2)) {
            (Some(Expr::Int(x)), Some(Expr::Int(y)))
            | (Some(Expr::Rat(x)), Some(Expr::Rat(y)))
            | (Some(Expr::Float(x)), Some(Expr::Float(y)))
            | (Some(Expr::String(x)), Some(Expr::String(y)))
            | (Some(Expr::Name(x)), Some(Expr::Name(y)))
            | (Some(Expr::Atom(x)), Some(Expr::Atom(y))) => self.sym_eq(*x, *y),
            (Some(Expr::Bool(x)), Some(Expr::Bool(y))) => x == y,
            (Some(Expr::OpFunc(x)), Some(Expr::OpFunc(y))) => x == y,
            (Some(Expr::This), Some(Expr::This)) | (Some(Expr::Hole), Some(Expr::Hole)) => true,
            (
                Some(Expr::StringInterp { parts: p1, .. }),
                Some(Expr::StringInterp { parts: p2, .. }),
            ) => {
                p1.len() == p2.len()
                    && p1.iter().zip(p2).all(|(s1, s2)| match (s1, s2) {
                        (StringPart::Literal(x), StringPart::Literal(y)) => self.sym_eq(*x, *y),
                        (StringPart::Hole(x), StringPart::Hole(y)) => {
                            self.work.push(EqTask::Expr(*x, *y));
                            true
                        }
                        _ => false,
                    })
            }
            (x, y) => self.step_expr_ops(e1, e2, x, y),
        };
        if ok {
            Ok(())
        } else {
            Err(mismatch("expr", format!("expression {:?} != {:?}", e1, e2)))
        }
    }

    fn step_expr_ops(
        &mut self,
        e1: ExprId,
        e2: ExprId,
        x: Option<&Expr>,
        y: Option<&Expr>,
    ) -> bool {
        match (x, y) {
            (
                Some(Expr::Unary { op: o1, operand: a }),
                Some(Expr::Unary { op: o2, operand: b }),
            ) => {
                self.work.push(EqTask::Expr(*a, *b));
                o1 == o2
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
                self.work.push(EqTask::Expr(*l1, *l2));
                self.work.push(EqTask::Expr(*r1, *r2));
                o1 == o2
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
            ) => o1 == o2 && self.push_expr_slice(xs1, xs2),
            _ => self.step_expr_meta_ops(e1, e2, x, y),
        }
    }

    fn step_expr_meta_ops(
        &mut self,
        e1: ExprId,
        e2: ExprId,
        x: Option<&Expr>,
        y: Option<&Expr>,
    ) -> bool {
        match (x, y) {
            (
                Some(Expr::Annotated {
                    annots: a1,
                    expr: sub1,
                }),
                Some(Expr::Annotated {
                    annots: a2,
                    expr: sub2,
                }),
            ) => {
                self.work.push(EqTask::Expr(*sub1, *sub2));
                self.push_expr_annots(e1, e2, a1, a2)
            }
            (
                Some(Expr::Is {
                    expr: x1,
                    negated: n1,
                    ty: t1,
                }),
                Some(Expr::Is {
                    expr: x2,
                    negated: n2,
                    ty: t2,
                }),
            ) => {
                self.work.push(EqTask::Expr(*x1, *x2));
                self.work.push(EqTask::Type(*t1, *t2));
                n1 == n2
            }
            (
                Some(Expr::Range {
                    start: s1,
                    kind: k1,
                    end: en1,
                }),
                Some(Expr::Range {
                    start: s2,
                    kind: k2,
                    end: en2,
                }),
            ) => {
                self.work.push(EqTask::Expr(*s1, *s2));
                k1 == k2 && self.push_opt_expr(*en1, *en2)
            }
            _ => self.step_expr_postfix(e1, e2, x, y),
        }
    }

    fn step_expr_postfix(
        &mut self,
        e1: ExprId,
        e2: ExprId,
        x: Option<&Expr>,
        y: Option<&Expr>,
    ) -> bool {
        match (x, y) {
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
                self.work.push(EqTask::Expr(*c1, *c2));
                self.push_expr_call_args(e1, a1, e2, a2)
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
                self.work.push(EqTask::Expr(*l1, *l2));
                self.work.push(EqTask::Expr(*r1, *r2));
                self.sym_eq(*o1, *o2)
            }
            (
                Some(Expr::MethodCall {
                    receiver: rc1,
                    method: m1,
                    args: a1,
                }),
                Some(Expr::MethodCall {
                    receiver: rc2,
                    method: m2,
                    args: a2,
                }),
            )
            | (
                Some(Expr::MutMethodCall {
                    receiver: rc1,
                    method: m1,
                    args: a1,
                }),
                Some(Expr::MutMethodCall {
                    receiver: rc2,
                    method: m2,
                    args: a2,
                }),
            ) => {
                self.work.push(EqTask::Expr(*rc1, *rc2));
                self.sym_eq(*m1, *m2) && self.push_expr_call_args(e1, a1, e2, a2)
            }
            _ => self.step_expr_access_and_collections(e1, e2, x, y),
        }
    }

    fn step_expr_access_and_collections(
        &mut self,
        e1: ExprId,
        e2: ExprId,
        x: Option<&Expr>,
        y: Option<&Expr>,
    ) -> bool {
        match (x, y) {
            (
                Some(Expr::Field {
                    receiver: rc1,
                    field: f1,
                }),
                Some(Expr::Field {
                    receiver: rc2,
                    field: f2,
                }),
            )
            | (
                Some(Expr::SafeField {
                    receiver: rc1,
                    field: f1,
                }),
                Some(Expr::SafeField {
                    receiver: rc2,
                    field: f2,
                }),
            )
            | (
                Some(Expr::ReadFacet {
                    receiver: rc1,
                    facet: f1,
                }),
                Some(Expr::ReadFacet {
                    receiver: rc2,
                    facet: f2,
                }),
            ) => {
                self.work.push(EqTask::Expr(*rc1, *rc2));
                self.sym_eq(*f1, *f2)
            }
            (
                Some(Expr::Index {
                    receiver: rc1,
                    index: i1,
                }),
                Some(Expr::Index {
                    receiver: rc2,
                    index: i2,
                }),
            ) => {
                self.work.push(EqTask::Expr(*rc1, *rc2));
                self.work.push(EqTask::Expr(*i1, *i2));
                true
            }
            (Some(Expr::Tuple(xs)), Some(Expr::Tuple(ys)))
            | (Some(Expr::Array(xs)), Some(Expr::Array(ys))) => self.push_expr_slice(xs, ys),
            (Some(Expr::Record(fs1)), Some(Expr::Record(fs2))) => {
                fs1.len() == fs2.len()
                    && fs1.iter().zip(fs2).all(|(u, v)| {
                        self.sym_eq(u.name, v.name) && self.push_opt_expr(u.value, v.value)
                    })
            }
            (Some(Expr::Display(d1)), Some(Expr::Display(d2))) => self.push_display(d1, d2),
            _ => self.step_expr_ctrl(e1, e2, x, y),
        }
    }

    fn push_display(&mut self, d1: &DisplayExpr, d2: &DisplayExpr) -> bool {
        match (d1, d2) {
            (DisplayExpr::Empty, DisplayExpr::Empty) => true,
            (DisplayExpr::Set(xs), DisplayExpr::Set(ys)) => self.push_expr_slice(xs, ys),
            (DisplayExpr::Map(m1), DisplayExpr::Map(m2))
            | (DisplayExpr::BiMap(m1), DisplayExpr::BiMap(m2)) => {
                if m1.len() != m2.len() {
                    return false;
                }
                for (&(k1, v1), &(k2, v2)) in m1.iter().zip(m2) {
                    self.work.push(EqTask::Expr(k1, k2));
                    self.work.push(EqTask::Expr(v1, v2));
                }
                true
            }
            _ => false,
        }
    }
}
