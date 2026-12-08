//! Iterative structural equality for declarations, annotations, parameters,
//! and structs across independent `(AstArena, Interner)` pairs.

#![forbid(unsafe_code)]

use crate::ast::{
    Annot, Decl, DeclId, ExprId, ImportKind, Param, StructField, TestCase, TypeId, TypeParamDecl,
};

use super::{AstMismatch, EqCtx, EqTask, mismatch};

impl EqCtx<'_> {
    pub(super) fn push_type_param_decls(&self, p1: &[TypeParamDecl], p2: &[TypeParamDecl]) -> bool {
        p1.len() == p2.len()
            && p1
                .iter()
                .zip(p2)
                .all(|(x, y)| x.positional == y.positional && self.sym_eq(x.name, y.name))
    }

    fn push_decl_annot(
        &mut self,
        d1: DeclId,
        d2: DeclId,
        annot_idx: u32,
        a1: &Annot,
        a2: &Annot,
    ) -> bool {
        self.sym_eq(a1.name, a2.name)
            && a1.has_parens == a2.has_parens
            && a1.args.len() == a2.args.len()
            && a1.args.iter().zip(&a2.args).enumerate().all(|(i, (x, y))| {
                let arg_idx = u32::try_from(i).unwrap_or(u32::MAX);
                self.opt_sym_eq(x.label, y.label)
                    && self.a.annot_arg_sort_dir(d1, annot_idx, arg_idx)
                        == self.b.annot_arg_sort_dir(d2, annot_idx, arg_idx)
                    && self.push_opt_expr(x.value, y.value)
            })
    }

    pub(super) fn push_expr_annots(
        &mut self,
        e1: ExprId,
        e2: ExprId,
        a1: &[Annot],
        a2: &[Annot],
    ) -> bool {
        a1.len() == a2.len()
            && a1.iter().zip(a2).enumerate().all(|(ai, (x, y))| {
                let annot_idx = u32::try_from(ai).unwrap_or(u32::MAX);
                self.sym_eq(x.name, y.name)
                    && x.has_parens == y.has_parens
                    && x.args.len() == y.args.len()
                    && x.args.iter().zip(&y.args).enumerate().all(|(i, (u, v))| {
                        let arg_idx = u32::try_from(i).unwrap_or(u32::MAX);
                        self.opt_sym_eq(u.label, v.label)
                            && self.a.annot_expr_arg_sort_dir(e1, annot_idx, arg_idx)
                                == self.b.annot_expr_arg_sort_dir(e2, annot_idx, arg_idx)
                            && self.push_opt_expr(u.value, v.value)
                    })
            })
    }

    pub(super) fn push_decl_params(
        &mut self,
        d1: DeclId,
        p1: &[Param],
        d2: DeclId,
        p2: &[Param],
    ) -> bool {
        if p1.len() != p2.len() {
            return false;
        }
        for (i, (x, y)) in p1.iter().zip(p2).enumerate() {
            let idx = u32::try_from(i).unwrap_or(u32::MAX);
            if x.positional != y.positional
                || !self.sym_eq(x.name, y.name)
                || !self.push_opt_pat(
                    self.a.decl_param_pat(d1, idx),
                    self.b.decl_param_pat(d2, idx),
                )
                || !self.push_opt_ty(x.ty, y.ty)
                || !self.push_opt_expr(x.default, y.default)
            {
                return false;
            }
        }
        true
    }

    pub(super) fn push_expr_params(
        &mut self,
        e1: ExprId,
        p1: &[Param],
        e2: ExprId,
        p2: &[Param],
    ) -> bool {
        if p1.len() != p2.len() {
            return false;
        }
        for (i, (x, y)) in p1.iter().zip(p2).enumerate() {
            let idx = u32::try_from(i).unwrap_or(u32::MAX);
            if x.positional != y.positional
                || !self.sym_eq(x.name, y.name)
                || !self.push_opt_pat(
                    self.a.expr_param_pat(e1, idx),
                    self.b.expr_param_pat(e2, idx),
                )
                || !self.push_opt_ty(x.ty, y.ty)
                || !self.push_opt_expr(x.default, y.default)
            {
                return false;
            }
        }
        true
    }

    fn push_struct_field(&mut self, f1: &StructField, f2: &StructField) -> bool {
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
                self.work.push(EqTask::Type(*t1, *t2));
                l1 == l2 && self.sym_eq(*n1, *n2) && self.push_opt_expr(*d1, *d2)
            }
            (
                StructField::Import {
                    path: p1, args: a1, ..
                },
                StructField::Import {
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
            _ => false,
        }
    }

    fn push_callable_tail(
        &mut self,
        r1: Option<TypeId>,
        r2: Option<TypeId>,
        b1: ExprId,
        b2: ExprId,
        ts1: &[TestCase],
        ts2: &[TestCase],
    ) -> bool {
        if ts1.len() != ts2.len() || !self.push_opt_ty(r1, r2) {
            return false;
        }
        self.work.push(EqTask::Expr(b1, b2));
        for (x, y) in ts1.iter().zip(ts2) {
            self.work.push(EqTask::Expr(x.input, y.input));
            self.work.push(EqTask::Expr(x.expected, y.expected));
        }
        true
    }

    pub(super) fn step_decl(&mut self, d1: DeclId, d2: DeclId) -> Result<(), AstMismatch> {
        let meta_ok = self.dot_meta_eq(self.a.decl_dot_meta(d1), self.b.decl_dot_meta(d2));
        let ok = meta_ok
            && match (self.a.decl(d1), self.b.decl(d2)) {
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
                ) => {
                    let kind_ok = match (k1, k2) {
                        (ImportKind::Unit { alias: a1 }, ImportKind::Unit { alias: a2 }) => {
                            self.opt_sym_eq(*a1, *a2)
                        }
                        (
                            ImportKind::Selective { names: ns1 },
                            ImportKind::Selective { names: ns2 },
                        ) => self.sym_slice_eq(ns1, ns2),
                        _ => false,
                    };
                    self.sym_slice_eq(p1, p2)
                        && kind_ok
                        && self.opt_sym_eq(*n1, *n2)
                        && self.opt_sym_eq(self.a.import_pin_annot(d1), self.b.import_pin_annot(d2))
                }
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
                        && self.sym_eq(*n1, *n2)
                        && self.push_type_param_decls(tp1, tp2)
                        && f1.len() == f2.len()
                        && f1.iter().zip(f2).all(|(x, y)| self.push_struct_field(x, y))
                        && self.push_struct_laws(self.a.struct_laws(d1), self.b.struct_laws(d2))
                        && self.opt_sym_eq(self.a.struct_grammar(d1), self.b.struct_grammar(d2))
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
                    self.work.push(EqTask::Type(*t1, *t2));
                    l1 == l2 && self.sym_eq(*n1, *n2) && self.push_type_param_decls(tp1, tp2)
                }
                (x, y) => self.step_decl_callable(d1, d2, x, y),
            };
        ok.then_some(())
            .ok_or_else(|| mismatch("decl", format!("declaration {d1:?} != {d2:?}")))
    }

    fn step_decl_callable(
        &mut self,
        d1: DeclId,
        d2: DeclId,
        x: Option<&Decl>,
        y: Option<&Decl>,
    ) -> bool {
        match (x, y) {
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
                    && self.sym_eq(*n1, *n2)
                    && self.push_decl_params(d1, p1, d2, p2)
                    && self.push_callable_tail(*r1, *r2, *b1, *b2, ts1, ts2)
                    && self.push_decl_proofs(d1, d2)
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
                    && self.sym_eq(*rc1, *rc2)
                    && self.sym_eq(*n1, *n2)
                    && self.push_decl_params(d1, p1, d2, p2)
                    && self.push_callable_tail(*r1, *r2, *b1, *b2, ts1, ts2)
                    && self.push_decl_proofs(d1, d2)
            }
            _ => self.step_decl_bindings(d1, d2, x, y),
        }
    }

    fn step_decl_bindings(
        &mut self,
        d1: DeclId,
        d2: DeclId,
        x: Option<&Decl>,
        y: Option<&Decl>,
    ) -> bool {
        match (x, y) {
            (
                Some(Decl::Bind {
                    local: l1,
                    targets: t1,
                    ty: ty1,
                    value: v1,
                }),
                Some(Decl::Bind {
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
                Some(Decl::IndexedDef {
                    local: l1,
                    name: n1,
                    keys: k1,
                    value: v1,
                    boundaries: bs1,
                }),
                Some(Decl::IndexedDef {
                    local: l2,
                    name: n2,
                    keys: k2,
                    value: v2,
                    boundaries: bs2,
                }),
            ) => {
                self.work.push(EqTask::Expr(*v1, *v2));
                l1 == l2
                    && self.sym_eq(*n1, *n2)
                    && self.push_index_keys(k1, k2)
                    && self.push_boundaries(bs1, bs2)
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
                self.work.push(EqTask::Expr(*v1, *v2));
                self.push_push_target(t1, t2)
            }
            _ => self.step_decl_meta(d1, d2, x, y),
        }
    }

    fn step_decl_meta(
        &mut self,
        d1: DeclId,
        d2: DeclId,
        x: Option<&Decl>,
        y: Option<&Decl>,
    ) -> bool {
        match (x, y) {
            (
                Some(Decl::Annotated {
                    annots: a1,
                    decl: sub1,
                }),
                Some(Decl::Annotated {
                    annots: a2,
                    decl: sub2,
                }),
            ) => {
                self.work.push(EqTask::Decl(*sub1, *sub2));
                a1.len() == a2.len()
                    && a1.iter().zip(a2).enumerate().all(|(i, (u, v))| {
                        self.push_decl_annot(d1, d2, u32::try_from(i).unwrap_or(u32::MAX), u, v)
                    })
            }
            (Some(Decl::UnitAnnot(a1)), Some(Decl::UnitAnnot(a2))) => {
                self.push_decl_annot(d1, d2, 0, a1, a2)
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
                self.work.push(EqTask::Type(*t1, *t2));
                l1 == l2 && self.sym_eq(*n1, *n2)
            }
            (Some(Decl::Expr(e1)), Some(Decl::Expr(e2))) => {
                self.work.push(EqTask::Expr(*e1, *e2));
                true
            }
            _ => self.step_decl_spec(d1, d2, x, y),
        }
    }
}
