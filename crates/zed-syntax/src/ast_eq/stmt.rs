//! Iterative structural equality for statements and generation clauses across
//! independent `(AstArena, Interner)` pairs.

#![forbid(unsafe_code)]

use crate::ast::{BindTarget, BoundaryItem, IndexKey, InitTarget, PushTarget, Stmt, StmtId};

use super::{AstMismatch, EqCtx, EqTask, mismatch};

impl EqCtx<'_> {
    pub(super) fn push_bind_targets(&self, t1: &[BindTarget], t2: &[BindTarget]) -> bool {
        t1.len() == t2.len()
            && t1.iter().zip(t2).all(|(x, y)| match (x, y) {
                (BindTarget::Name(s1), BindTarget::Name(s2)) => self.sym_eq(*s1, *s2),
                (BindTarget::Wild, BindTarget::Wild) => true,
                _ => false,
            })
    }

    pub(super) fn push_index_keys(&mut self, k1: &[IndexKey], k2: &[IndexKey]) -> bool {
        k1.len() == k2.len()
            && k1.iter().zip(k2).all(|(x, y)| match (x, y) {
                (
                    IndexKey::Bound {
                        name: n1, iter: i1, ..
                    },
                    IndexKey::Bound {
                        name: n2, iter: i2, ..
                    },
                ) => {
                    self.work.push(EqTask::Expr(*i1, *i2));
                    self.sym_eq(*n1, *n2)
                }
                (IndexKey::Expr { expr: e1, .. }, IndexKey::Expr { expr: e2, .. }) => {
                    self.work.push(EqTask::Expr(*e1, *e2));
                    true
                }
                _ => false,
            })
    }

    pub(super) fn push_boundaries(&mut self, b1: &[BoundaryItem], b2: &[BoundaryItem]) -> bool {
        b1.len() == b2.len()
            && b1.iter().zip(b2).all(|(x, y)| {
                self.work.push(EqTask::Expr(x.value, y.value));
                self.sym_eq(x.name, y.name) && self.push_index_keys(&x.keys, &y.keys)
            })
    }

    pub(super) fn push_push_target(&mut self, p1: &PushTarget, p2: &PushTarget) -> bool {
        if !self.sym_slice_eq(&p1.path, &p2.path)
            || !self.opt_sym_eq(p1.port, p2.port)
            || p1.keys.len() != p2.keys.len()
        {
            return false;
        }
        for (&k1, &k2) in p1.keys.iter().zip(&p2.keys) {
            self.work.push(EqTask::Expr(k1, k2));
        }
        true
    }

    fn push_init_target(&mut self, t1: &InitTarget, t2: &InitTarget) -> bool {
        match (t1, t2) {
            (InitTarget::Typed { name: n1, ty: ty1 }, InitTarget::Typed { name: n2, ty: ty2 }) => {
                self.work.push(EqTask::Type(*ty1, *ty2));
                self.sym_eq(*n1, *n2)
            }
            (InitTarget::Names(ns1), InitTarget::Names(ns2)) => self.sym_slice_eq(ns1, ns2),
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
            ) => {
                self.sym_eq(*l1, *l2)
                    && self.sym_eq(*f1, *f2)
                    && self.sym_eq(*fd1, *fd2)
                    && self.push_index_keys(k1, k2)
            }
            (
                InitTarget::Indexed { name: n1, keys: k1 },
                InitTarget::Indexed { name: n2, keys: k2 },
            ) => self.sym_eq(*n1, *n2) && self.push_index_keys(k1, k2),
            _ => false,
        }
    }

    pub(super) fn step_stmt(&mut self, s1: StmtId, s2: StmtId) -> Result<(), AstMismatch> {
        let meta_ok = self.dot_meta_eq(self.a.stmt_dot_meta(s1), self.b.stmt_dot_meta(s2));
        let ok = meta_ok
            && match (self.a.stmt(s1), self.b.stmt(s2)) {
                (
                    Some(Stmt::Bind {
                        local: l1,
                        targets: t1,
                        ty: ty1,
                        value: v1,
                    }),
                    Some(Stmt::Bind {
                        local: l2,
                        targets: t2,
                        ty: ty2,
                        value: v2,
                    }),
                ) => {
                    self.work.push(EqTask::Expr(*v1, *v2));
                    l1 == l2 && self.push_bind_targets(t1, t2) && self.push_opt_ty(*ty1, *ty2)
                }
                (
                    Some(Stmt::Initial {
                        target: t1,
                        value: v1,
                        carry_forward: cf1,
                    }),
                    Some(Stmt::Initial {
                        target: t2,
                        value: v2,
                        carry_forward: cf2,
                    }),
                ) => {
                    self.work.push(EqTask::Expr(*v1, *v2));
                    cf1 == cf2 && self.push_init_target(t1, t2)
                }
                (Some(Stmt::While(e1)), Some(Stmt::While(e2)))
                | (Some(Stmt::Until(e1)), Some(Stmt::Until(e2)))
                | (Some(Stmt::Expr(e1)), Some(Stmt::Expr(e2))) => {
                    self.work.push(EqTask::Expr(*e1, *e2));
                    true
                }
                (Some(Stmt::Break), Some(Stmt::Break)) => true,
                (x, y) => self.step_stmt_rest(x, y),
            };
        if ok {
            Ok(())
        } else {
            Err(mismatch("stmt", format!("statement {:?} != {:?}", s1, s2)))
        }
    }

    fn step_stmt_rest(&mut self, x: Option<&Stmt>, y: Option<&Stmt>) -> bool {
        match (x, y) {
            (
                Some(Stmt::IndexedDef {
                    name: n1,
                    keys: k1,
                    value: v1,
                    boundaries: bs1,
                }),
                Some(Stmt::IndexedDef {
                    name: n2,
                    keys: k2,
                    value: v2,
                    boundaries: bs2,
                }),
            ) => {
                self.work.push(EqTask::Expr(*v1, *v2));
                self.sym_eq(*n1, *n2)
                    && self.push_index_keys(k1, k2)
                    && self.push_boundaries(bs1, bs2)
            }
            (Some(Stmt::Return(vs1)), Some(Stmt::Return(vs2))) => {
                if vs1.len() != vs2.len() {
                    return false;
                }
                for (&a, &b) in vs1.iter().zip(vs2) {
                    self.work.push(EqTask::Expr(a, b));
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
                self.work.push(EqTask::Expr(*v1, *v2));
                self.push_push_target(t1, t2)
            }
            (
                Some(Stmt::Emit {
                    target: t1,
                    value: v1,
                }),
                Some(Stmt::Emit {
                    target: t2,
                    value: v2,
                }),
            ) => {
                self.work.push(EqTask::Expr(*v1, *v2));
                match (t1, t2) {
                    (Some(a), Some(b)) => self.push_push_target(a, b),
                    (None, None) => true,
                    _ => false,
                }
            }
            (Some(Stmt::Decl(d1)), Some(Stmt::Decl(d2))) => {
                self.work.push(EqTask::Decl(*d1, *d2));
                true
            }
            _ => false,
        }
    }
}
