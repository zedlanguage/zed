//! Iterative structural equality for types and patterns across independent interners.

#![forbid(unsafe_code)]

use crate::ast::{Pat, PatField, PatId, Type, TypeId};

use super::{AstMismatch, EqCtx, EqTask, mismatch};

impl EqCtx<'_> {
    fn check_ty_side_tables(&mut self, t1: TypeId, t2: TypeId) -> bool {
        if self.a.is_any_tuple_type(t1) != self.b.is_any_tuple_type(t2)
            || self.a.is_any_payload_atom(t1) != self.b.is_any_payload_atom(t2)
        {
            return false;
        }
        if !self.push_opt_ty(self.a.arrow_domain_upper(t1), self.b.arrow_domain_upper(t2)) {
            return false;
        }
        let dims_ok = match (self.a.array_type_dims(t1), self.b.array_type_dims(t2)) {
            (Some(d1), Some(d2)) => {
                d1.len() == d2.len()
                    && d1.iter().zip(d2).all(|(x, y)| {
                        self.opt_sym_eq(x.name, y.name) && self.push_opt_expr(x.extent, y.extent)
                    })
            }
            (None, None) => true,
            _ => false,
        };
        let facets_ok = match (self.a.type_facets(t1), self.b.type_facets(t2)) {
            (Some(f1), Some(f2)) => {
                f1.len() == f2.len()
                    && f1.iter().zip(f2).all(|(x, y)| {
                        self.sym_eq(x.facet, y.facet) && self.push_call_args_plain(&x.args, &y.args)
                    })
            }
            (None, None) => true,
            _ => false,
        };
        let bounds_ok = match (self.a.type_bounds(t1), self.b.type_bounds(t2)) {
            (Some(b1), Some(b2)) => {
                b1.len() == b2.len()
                    && b1.iter().zip(b2).all(|(x, y)| {
                        self.work.push(EqTask::Type(x.bound, y.bound));
                        self.sym_eq(x.name, y.name)
                    })
            }
            (None, None) => true,
            _ => false,
        };
        let grammar_ok = self.opt_sym_eq(
            self.a.type_matching_grammar(t1),
            self.b.type_matching_grammar(t2),
        );
        dims_ok && facets_ok && bounds_ok && grammar_ok
    }

    fn push_ty_slice(&mut self, xs: &[TypeId], ys: &[TypeId]) -> bool {
        if xs.len() != ys.len() {
            return false;
        }
        for (&x, &y) in xs.iter().zip(ys) {
            self.work.push(EqTask::Type(x, y));
        }
        true
    }

    pub(super) fn step_ty(&mut self, t1: TypeId, t2: TypeId) -> Result<(), AstMismatch> {
        if !self.check_ty_side_tables(t1, t2) {
            return Err(mismatch(
                "type",
                format!("type metadata {:?} != {:?}", t1, t2),
            ));
        }
        let ok = match (self.a.ty(t1), self.b.ty(t2)) {
            (Some(Type::Name(x)), Some(Type::Name(y))) => self.sym_slice_eq(x, y),
            (
                Some(Type::Apply { path: p1, args: a1 }),
                Some(Type::Apply { path: p2, args: a2 }),
            ) => {
                self.sym_slice_eq(p1, p2)
                    && a1.len() == a2.len()
                    && a1.iter().zip(a2).all(|(x, y)| {
                        self.work.push(EqTask::Type(x.ty, y.ty));
                        self.opt_sym_eq(x.name, y.name)
                    })
            }
            (Some(Type::Atom(x)), Some(Type::Atom(y)))
            | (Some(Type::LitString(x)), Some(Type::LitString(y))) => self.sym_eq(*x, *y),
            (
                Some(Type::AtomApply { name: n1, args: a1 }),
                Some(Type::AtomApply { name: n2, args: a2 }),
            ) => {
                self.sym_eq(*n1, *n2)
                    && a1.len() == a2.len()
                    && a1.iter().zip(a2).all(|(x, y)| {
                        self.work.push(EqTask::Type(x.ty, y.ty));
                        self.opt_sym_eq(x.name, y.name)
                    })
            }
            (Some(Type::AnyAtom), Some(Type::AnyAtom)) | (Some(Type::Infer), Some(Type::Infer)) => {
                true
            }
            (
                Some(Type::LitInt { neg: n1, text: s1 }),
                Some(Type::LitInt { neg: n2, text: s2 }),
            )
            | (
                Some(Type::LitRat { neg: n1, text: s1 }),
                Some(Type::LitRat { neg: n2, text: s2 }),
            )
            | (
                Some(Type::LitFloat { neg: n1, text: s1 }),
                Some(Type::LitFloat { neg: n2, text: s2 }),
            ) => n1 == n2 && self.sym_eq(*s1, *s2),
            (Some(Type::LitBool(x)), Some(Type::LitBool(y))) => x == y,
            (x, y) => self.step_ty_compound(x, y),
        };
        if ok {
            Ok(())
        } else {
            Err(mismatch("type", format!("type {:?} != {:?}", t1, t2)))
        }
    }

    fn step_ty_compound(&mut self, x: Option<&Type>, y: Option<&Type>) -> bool {
        match (x, y) {
            (
                Some(Type::Range {
                    base: b1,
                    low: l1,
                    kind: k1,
                    high: h1,
                }),
                Some(Type::Range {
                    base: b2,
                    low: l2,
                    kind: k2,
                    high: h2,
                }),
            ) => {
                self.work.push(EqTask::Type(*b1, *b2));
                k1 == k2 && self.push_opt_expr(*l1, *l2) && self.push_opt_expr(*h1, *h2)
            }
            (Some(Type::Array(x)), Some(Type::Array(y)))
            | (Some(Type::Not(x)), Some(Type::Not(y))) => {
                self.work.push(EqTask::Type(*x, *y));
                true
            }
            (Some(Type::Tuple(xs)), Some(Type::Tuple(ys)))
            | (Some(Type::And(xs)), Some(Type::And(ys)))
            | (Some(Type::Or(xs)), Some(Type::Or(ys))) => self.push_ty_slice(xs, ys),
            (Some(Type::Record(xs)), Some(Type::Record(ys))) => {
                xs.len() == ys.len()
                    && xs.iter().zip(ys).all(|(x, y)| {
                        self.work.push(EqTask::Type(x.ty, y.ty));
                        self.sym_eq(x.name, y.name)
                    })
            }
            (
                Some(Type::Diff {
                    base: b1,
                    without: w1,
                }),
                Some(Type::Diff {
                    base: b2,
                    without: w2,
                }),
            ) => {
                self.work.push(EqTask::Type(*b1, *b2));
                self.work.push(EqTask::Type(*w1, *w2));
                true
            }
            (
                Some(Type::Arrow {
                    params: p1,
                    partial: r1,
                    ret: ret1,
                }),
                Some(Type::Arrow {
                    params: p2,
                    partial: r2,
                    ret: ret2,
                }),
            ) => {
                self.work.push(EqTask::Type(*ret1, *ret2));
                r1 == r2
                    && p1.len() == p2.len()
                    && p1.iter().zip(p2).all(|(x, y)| {
                        self.work.push(EqTask::Type(x.ty, y.ty));
                        x.positional == y.positional && self.opt_sym_eq(x.name, y.name)
                    })
            }
            _ => false,
        }
    }

    fn push_pat_fields(&mut self, f1: &[PatField], f2: &[PatField]) -> bool {
        f1.len() == f2.len()
            && f1
                .iter()
                .zip(f2)
                .all(|(x, y)| self.sym_eq(x.name, y.name) && self.push_opt_pat(x.pat, y.pat))
    }

    fn push_pat_slice(&mut self, xs: &[PatId], ys: &[PatId]) -> bool {
        if xs.len() != ys.len() {
            return false;
        }
        for (&x, &y) in xs.iter().zip(ys) {
            self.work.push(EqTask::Pat(x, y));
        }
        true
    }

    pub(super) fn step_pat(&mut self, p1: PatId, p2: PatId) -> Result<(), AstMismatch> {
        let ok = match (self.a.pat(p1), self.b.pat(p2)) {
            (Some(Pat::Wild), Some(Pat::Wild)) => true,
            (Some(Pat::Name(x)), Some(Pat::Name(y)))
            | (Some(Pat::String(x)), Some(Pat::String(y))) => self.sym_eq(*x, *y),
            (Some(Pat::Bool(x)), Some(Pat::Bool(y))) => x == y,
            (Some(Pat::Int { neg: n1, text: s1 }), Some(Pat::Int { neg: n2, text: s2 }))
            | (Some(Pat::Rat { neg: n1, text: s1 }), Some(Pat::Rat { neg: n2, text: s2 }))
            | (Some(Pat::Float { neg: n1, text: s1 }), Some(Pat::Float { neg: n2, text: s2 })) => {
                n1 == n2 && self.sym_eq(*s1, *s2)
            }
            (
                Some(Pat::Atom {
                    name: n1,
                    fields: f1,
                    positional: q1,
                }),
                Some(Pat::Atom {
                    name: n2,
                    fields: f2,
                    positional: q2,
                }),
            ) => {
                self.sym_eq(*n1, *n2) && self.push_pat_fields(f1, f2) && self.push_pat_slice(q1, q2)
            }
            (
                Some(Pat::Ctor {
                    path: pa1,
                    fields: f1,
                }),
                Some(Pat::Ctor {
                    path: pa2,
                    fields: f2,
                }),
            ) => self.sym_slice_eq(pa1, pa2) && self.push_pat_fields(f1, f2),
            (Some(Pat::Tuple(xs)), Some(Pat::Tuple(ys)))
            | (Some(Pat::Or(xs)), Some(Pat::Or(ys))) => self.push_pat_slice(xs, ys),
            (Some(Pat::List { items: x, rest: r1 }), Some(Pat::List { items: y, rest: r2 })) => {
                self.opt_sym_eq(*r1, *r2) && self.push_pat_slice(x, y)
            }
            (Some(Pat::Record(f1)), Some(Pat::Record(f2))) => self.push_pat_fields(f1, f2),
            (Some(Pat::Is { binder: b1, ty: t1 }), Some(Pat::Is { binder: b2, ty: t2 })) => {
                self.work.push(EqTask::Type(*t1, *t2));
                self.opt_sym_eq(*b1, *b2)
            }
            (
                Some(Pat::Range {
                    low: l1,
                    kind: k1,
                    high: h1,
                }),
                Some(Pat::Range {
                    low: l2,
                    kind: k2,
                    high: h2,
                }),
            ) => {
                self.work.push(EqTask::Pat(*l1, *l2));
                k1 == k2 && self.push_opt_pat(*h1, *h2)
            }
            _ => false,
        };
        if ok {
            Ok(())
        } else {
            Err(mismatch("pat", format!("pattern {:?} != {:?}", p1, p2)))
        }
    }
}
