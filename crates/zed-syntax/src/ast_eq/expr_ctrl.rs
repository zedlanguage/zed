//! Iterative structural equality for control-flow and compound expressions
//! across independent `(AstArena, Interner)` pairs.

#![forbid(unsafe_code)]

use crate::ast::{Expr, ExprId};

use super::{EqCtx, EqTask};

impl EqCtx<'_> {
    pub(super) fn step_expr_ctrl(
        &mut self,
        e1: ExprId,
        e2: ExprId,
        x: Option<&Expr>,
        y: Option<&Expr>,
    ) -> bool {
        match (x, y) {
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
                if s1.len() != s2.len() || !self.push_opt_expr(*t1, *t2) {
                    return false;
                }
                for (&a, &b) in s1.iter().zip(s2) {
                    self.work.push(EqTask::Stmt(a, b));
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
                self.work.push(EqTask::Expr(*b1, *b2));
                self.push_expr_params(e1, p1, e2, p2)
            }
            (
                Some(Expr::If {
                    cond: c1,
                    then_branch: t1,
                    else_branch: el1,
                }),
                Some(Expr::If {
                    cond: c2,
                    then_branch: t2,
                    else_branch: el2,
                }),
            ) => {
                self.work.push(EqTask::Expr(*c1, *c2));
                self.work.push(EqTask::Expr(*t1, *t2));
                self.a.if_style(e1) == self.b.if_style(e2) && self.push_opt_expr(*el1, *el2)
            }
            (
                Some(Expr::Else {
                    expr: b1,
                    arms: as1,
                }),
                Some(Expr::Else {
                    expr: b2,
                    arms: as2,
                }),
            ) => {
                self.work.push(EqTask::Expr(*b1, *b2));
                as1.len() == as2.len()
                    && as1.iter().zip(as2).all(|(u, v)| {
                        self.work.push(EqTask::Expr(u.body, v.body));
                        self.push_opt_pat(u.pat, v.pat)
                    })
            }
            _ => self.step_expr_match_with(e1, e2, x, y),
        }
    }

    fn step_expr_match_with(
        &mut self,
        e1: ExprId,
        e2: ExprId,
        x: Option<&Expr>,
        y: Option<&Expr>,
    ) -> bool {
        match (x, y) {
            (
                Some(Expr::Match {
                    scrutinee: sc1,
                    arms: as1,
                }),
                Some(Expr::Match {
                    scrutinee: sc2,
                    arms: as2,
                }),
            ) => {
                self.work.push(EqTask::Expr(*sc1, *sc2));
                as1.len() == as2.len()
                    && as1.iter().zip(as2).all(|(u, v)| {
                        self.work.push(EqTask::Pat(u.pat, v.pat));
                        self.work.push(EqTask::Expr(u.body, v.body));
                        self.push_opt_expr(u.guard, v.guard)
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
                self.work.push(EqTask::Expr(*b1, *b2));
                u1.len() == u2.len()
                    && u1.iter().zip(u2).all(|(f1, f2)| {
                        self.work.push(EqTask::Expr(f1.value, f2.value));
                        self.sym_slice_eq(&f1.path, &f2.path)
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
                self.work.push(EqTask::Expr(*b1, *b2));
                self.sym_eq(*f1, *f2) && self.push_expr_call_args(e1, a1, e2, a2)
            }
            (Some(Expr::Without { .. }), Some(Expr::Without { .. })) => {
                self.step_expr_without(e1, e2, x, y)
            }
            (Some(Expr::Remap(_)), Some(Expr::Remap(_))) => self.step_expr_remap(x, y),
            _ => self.step_expr_loops(x, y),
        }
    }

    fn step_expr_loops(&mut self, x: Option<&Expr>, y: Option<&Expr>) -> bool {
        match (x, y) {
            (
                Some(Expr::For {
                    gens: g1,
                    guard: gd1,
                    body: b1,
                }),
                Some(Expr::For {
                    gens: g2,
                    guard: gd2,
                    body: b2,
                }),
            ) => {
                self.work.push(EqTask::Expr(*b1, *b2));
                self.push_opt_expr(*gd1, *gd2)
                    && g1.len() == g2.len()
                    && g1.iter().zip(g2).all(|(u, v)| {
                        self.work.push(EqTask::Expr(u.iter, v.iter));
                        self.push_bind_targets(&u.binders, &v.binders)
                    })
            }
            (
                Some(Expr::Loop {
                    step_var: sv1,
                    body: b1,
                }),
                Some(Expr::Loop {
                    step_var: sv2,
                    body: b2,
                }),
            ) => {
                self.work.push(EqTask::Expr(*b1, *b2));
                self.opt_sym_eq(*sv1, *sv2)
            }
            _ => false,
        }
    }
}
