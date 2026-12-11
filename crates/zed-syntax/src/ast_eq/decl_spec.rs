//! Structural AST equality helpers for `interface`, `law`, `proof`,
//! struct laws, and callable `proof` trailers.

#![forbid(unsafe_code)]

use crate::ast::{Decl, DeclId, Expr, ExprId, InterfaceMember, Param, StructLaw};

use super::{EqCtx, EqTask};

impl EqCtx<'_> {
    pub(super) fn step_expr_without(
        &mut self,
        e1: ExprId,
        e2: ExprId,
        x: Option<&Expr>,
        y: Option<&Expr>,
    ) -> bool {
        let (
            Some(Expr::Without {
                base: b1,
                facet: f1,
                args: a1,
            }),
            Some(Expr::Without {
                base: b2,
                facet: f2,
                args: a2,
            }),
        ) = (x, y)
        else {
            return false;
        };
        self.work.push(EqTask::Expr(*b1, *b2));
        self.sym_eq(*f1, *f2)
            && match (a1, a2) {
                (Some(u), Some(v)) => self.push_expr_call_args(e1, u, e2, v),
                (None, None) => true,
                _ => false,
            }
    }

    pub(super) fn step_expr_remap(&mut self, x: Option<&Expr>, y: Option<&Expr>) -> bool {
        let (Some(Expr::Remap(r1)), Some(Expr::Remap(r2))) = (x, y) else {
            return false;
        };
        if r1.input_tupled != r2.input_tupled
            || r1.output_tupled != r2.output_tupled
            || r1.key_binders.len() != r2.key_binders.len()
            || r1.out_keys.len() != r2.out_keys.len()
            || !self.opt_sym_eq(r1.val_binder.name, r2.val_binder.name)
            || !self.opt_sym_eq(r1.val_label, r2.val_label)
        {
            return false;
        }
        let kb_ok = r1
            .key_binders
            .iter()
            .zip(&r2.key_binders)
            .all(|(a, b)| self.opt_sym_eq(a.name, b.name));
        let ok_ok = r1.out_keys.iter().zip(&r2.out_keys).all(|(a, b)| {
            self.work.push(EqTask::Expr(a.expr, b.expr));
            self.opt_sym_eq(a.label, b.label)
        });
        self.work.push(EqTask::Expr(r1.source, r2.source));
        self.work.push(EqTask::Expr(r1.out_val, r2.out_val));
        kb_ok && ok_ok && self.push_opt_expr(r1.reducer, r2.reducer)
    }

    pub(super) fn push_plain_params(&mut self, p1: &[Param], p2: &[Param]) -> bool {
        p1.len() == p2.len()
            && p1.iter().zip(p2).all(|(x, y)| {
                self.sym_eq(x.name, y.name)
                    && self.a.is_erased_param(x) == self.b.is_erased_param(y)
                    && self.push_opt_ty(x.ty, y.ty)
                    && self.push_opt_expr(x.default, y.default)
            })
    }

    pub(super) fn push_struct_laws(&mut self, l1: &[StructLaw], l2: &[StructLaw]) -> bool {
        l1.len() == l2.len()
            && l1.iter().zip(l2).all(|(x, y)| {
                self.work.push(EqTask::Expr(x.body, y.body));
                x.insert_before == y.insert_before
                    && self.sym_eq(x.name, y.name)
                    && self.push_plain_params(&x.params, &y.params)
            })
    }

    pub(super) fn push_decl_proofs(&mut self, d1: DeclId, d2: DeclId) -> bool {
        let p1 = self.a.decl_proofs(d1);
        let p2 = self.b.decl_proofs(d2);
        if p1.len() != p2.len() {
            return false;
        }
        for (&a, &b) in p1.iter().zip(p2) {
            self.work.push(EqTask::Expr(a, b));
        }
        true
    }

    fn push_interface_member(&mut self, m1: &InterfaceMember, m2: &InterfaceMember) -> bool {
        match (m1, m2) {
            (
                InterfaceMember::Field {
                    name: n1, ty: t1, ..
                },
                InterfaceMember::Field {
                    name: n2, ty: t2, ..
                },
            ) => {
                self.work.push(EqTask::Type(*t1, *t2));
                self.sym_eq(*n1, *n2)
            }
            (
                InterfaceMember::Import {
                    path: p1, args: a1, ..
                },
                InterfaceMember::Import {
                    path: p2, args: a2, ..
                },
            ) => {
                if !self.sym_slice_eq(p1, p2) || a1.len() != a2.len() {
                    return false;
                }
                a1.iter().zip(a2).all(|(x, y)| {
                    self.work.push(EqTask::Type(x.ty, y.ty));
                    self.opt_sym_eq(x.name, y.name)
                })
            }
            (
                InterfaceMember::Law {
                    name: n1,
                    params: p1,
                    body: b1,
                    ..
                },
                InterfaceMember::Law {
                    name: n2,
                    params: p2,
                    body: b2,
                    ..
                },
            ) => {
                self.work.push(EqTask::Expr(*b1, *b2));
                self.sym_eq(*n1, *n2) && self.push_plain_params(p1, p2)
            }
            _ => false,
        }
    }

    pub(super) fn step_decl_spec(
        &mut self,
        d1: DeclId,
        d2: DeclId,
        x: Option<&Decl>,
        y: Option<&Decl>,
    ) -> bool {
        match (x, y) {
            (
                Some(Decl::Interface {
                    local: l1,
                    name: n1,
                    type_params: tp1,
                    members: m1,
                }),
                Some(Decl::Interface {
                    local: l2,
                    name: n2,
                    type_params: tp2,
                    members: m2,
                }),
            ) => {
                l1 == l2
                    && self.sym_eq(*n1, *n2)
                    && self.push_type_param_decls(tp1, tp2)
                    && m1.len() == m2.len()
                    && m1
                        .iter()
                        .zip(m2)
                        .all(|(u, v)| self.push_interface_member(u, v))
            }
            (
                Some(Decl::Law {
                    local: l1,
                    name: n1,
                    params: p1,
                    body: b1,
                    proof: pr1,
                }),
                Some(Decl::Law {
                    local: l2,
                    name: n2,
                    params: p2,
                    body: b2,
                    proof: pr2,
                }),
            ) => {
                self.work.push(EqTask::Expr(*b1, *b2));
                l1 == l2
                    && self.sym_eq(*n1, *n2)
                    && self.push_decl_params(d1, p1, d2, p2)
                    && self.push_opt_expr(*pr1, *pr2)
            }
            (
                Some(Decl::Proof {
                    local: l1,
                    name: n1,
                    params: p1,
                    body: b1,
                }),
                Some(Decl::Proof {
                    local: l2,
                    name: n2,
                    params: p2,
                    body: b2,
                }),
            ) => {
                self.work.push(EqTask::Expr(*b1, *b2));
                l1 == l2 && self.opt_sym_eq(*n1, *n2) && self.push_decl_params(d1, p1, d2, p2)
            }
            _ => false,
        }
    }
}
