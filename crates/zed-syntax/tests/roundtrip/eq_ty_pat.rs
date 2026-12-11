//! Iterative span-insensitive structural equality for types and patterns.

use zed_syntax::ast::{AstArena, Pat, PatField, PatId, Type, TypeId};

use super::eq_expr::{EqTask, push_opt_expr, run_eq};

pub(crate) fn ty_eq(a: &AstArena, t1: TypeId, b: &AstArena, t2: TypeId) -> bool {
    run_eq(a, b, EqTask::Type(t1, t2))
}

pub(crate) fn pat_eq(a: &AstArena, p1: PatId, b: &AstArena, p2: PatId) -> bool {
    run_eq(a, b, EqTask::Pat(p1, p2))
}

pub(crate) fn push_ty_eq(
    a: &AstArena,
    t1: TypeId,
    b: &AstArena,
    t2: TypeId,
    work: &mut Vec<EqTask>,
) -> bool {
    if a.is_any_tuple_type(t1) != b.is_any_tuple_type(t2)
        || a.is_any_payload_atom(t1) != b.is_any_payload_atom(t2)
    {
        return false;
    }
    match (a.arrow_domain_upper(t1), b.arrow_domain_upper(t2)) {
        (Some(u1), Some(u2)) => work.push(EqTask::Type(u1, u2)),
        (None, None) => {}
        _ => return false,
    }
    match (a.array_type_dims(t1), b.array_type_dims(t2)) {
        (Some(d1), Some(d2)) => {
            if d1.len() != d2.len()
                || !d1
                    .iter()
                    .zip(d2)
                    .all(|(x, y)| x.name == y.name && push_opt_expr(x.extent, y.extent, work))
            {
                return false;
            }
        }
        (None, None) => {}
        _ => return false,
    }
    match (a.type_facets(t1), b.type_facets(t2)) {
        (Some(f1), Some(f2)) => {
            if f1.len() != f2.len()
                || !f1.iter().zip(f2).all(|(x, y)| {
                    x.facet == y.facet
                        && x.args.len() == y.args.len()
                        && x.args.iter().zip(&y.args).all(|(a1, a2)| {
                            a1.label == a2.label && push_opt_expr(a1.value, a2.value, work)
                        })
                })
            {
                return false;
            }
        }
        (None, None) => {}
        _ => return false,
    }
    match (a.type_bounds(t1), b.type_bounds(t2)) {
        (Some(b1), Some(b2)) => {
            if b1.len() != b2.len()
                || !b1.iter().zip(b2).all(|(x, y)| {
                    work.push(EqTask::Type(x.bound, y.bound));
                    x.name == y.name
                })
            {
                return false;
            }
        }
        (None, None) => {}
        _ => return false,
    }
    match (a.ty(t1), b.ty(t2)) {
        (Some(Type::Name(x)), Some(Type::Name(y))) => x == y,
        (Some(Type::Apply { path: p1, args: a1 }), Some(Type::Apply { path: p2, args: a2 })) => {
            if p1 != p2 || a1.len() != a2.len() {
                return false;
            }
            a1.iter().zip(a2).all(|(x, y)| {
                work.push(EqTask::Type(x.ty, y.ty));
                x.name == y.name
            })
        }
        (Some(Type::Atom(x)), Some(Type::Atom(y)))
        | (Some(Type::LitString(x)), Some(Type::LitString(y))) => x == y,
        (
            Some(Type::AtomApply { name: n1, args: a1 }),
            Some(Type::AtomApply { name: n2, args: a2 }),
        ) => {
            if n1 != n2 || a1.len() != a2.len() {
                return false;
            }
            a1.iter().zip(a2).all(|(x, y)| {
                work.push(EqTask::Type(x.ty, y.ty));
                x.name == y.name
            })
        }
        (Some(Type::AnyAtom), Some(Type::AnyAtom))
        | (Some(Type::Infer), Some(Type::Infer))
        | (Some(Type::Hole), Some(Type::Hole))
        | (Some(Type::Error), Some(Type::Error)) => true,
        (Some(Type::LitInt { neg: n1, text: s1 }), Some(Type::LitInt { neg: n2, text: s2 }))
        | (Some(Type::LitRat { neg: n1, text: s1 }), Some(Type::LitRat { neg: n2, text: s2 }))
        | (
            Some(Type::LitFloat { neg: n1, text: s1 }),
            Some(Type::LitFloat { neg: n2, text: s2 }),
        ) => n1 == n2 && s1 == s2,
        (Some(Type::LitBool(x)), Some(Type::LitBool(y))) => x == y,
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
            if k1 != k2 || !push_opt_expr(*l1, *l2, work) || !push_opt_expr(*h1, *h2, work) {
                return false;
            }
            work.push(EqTask::Type(*b1, *b2));
            true
        }
        (Some(Type::Array(x)), Some(Type::Array(y))) | (Some(Type::Not(x)), Some(Type::Not(y))) => {
            work.push(EqTask::Type(*x, *y));
            true
        }
        (Some(Type::Tuple(xs)), Some(Type::Tuple(ys)))
        | (Some(Type::And(xs)), Some(Type::And(ys)))
        | (Some(Type::Or(xs)), Some(Type::Or(ys))) => {
            if xs.len() != ys.len() {
                return false;
            }
            for (&x, &y) in xs.iter().zip(ys) {
                work.push(EqTask::Type(x, y));
            }
            true
        }
        (Some(Type::Record(xs)), Some(Type::Record(ys))) => {
            if xs.len() != ys.len() {
                return false;
            }
            xs.iter().zip(ys).all(|(x, y)| {
                work.push(EqTask::Type(x.ty, y.ty));
                x.name == y.name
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
            work.push(EqTask::Type(*b1, *b2));
            work.push(EqTask::Type(*w1, *w2));
            true
        }
        (
            Some(Type::Arrow {
                params: p1,
                partial: r1,
                ret: t1,
            }),
            Some(Type::Arrow {
                params: p2,
                partial: r2,
                ret: t2,
            }),
        ) => {
            if r1 != r2 || p1.len() != p2.len() {
                return false;
            }
            work.push(EqTask::Type(*t1, *t2));
            p1.iter().zip(p2).all(|(x, y)| {
                work.push(EqTask::Type(x.ty, y.ty));
                x.name == y.name
            })
        }
        _ => false,
    }
}

fn push_pat_fields_eq(f1: &[PatField], f2: &[PatField], work: &mut Vec<EqTask>) -> bool {
    f1.len() == f2.len()
        && f1.iter().zip(f2).all(|(x, y)| {
            x.name == y.name
                && match (x.pat, y.pat) {
                    (None, None) => true,
                    (Some(p1), Some(p2)) => {
                        work.push(EqTask::Pat(p1, p2));
                        true
                    }
                    _ => false,
                }
        })
}

pub(crate) fn push_pat_eq(
    a: &AstArena,
    p1: PatId,
    b: &AstArena,
    p2: PatId,
    work: &mut Vec<EqTask>,
) -> bool {
    match (a.pat(p1), b.pat(p2)) {
        (Some(Pat::Wild), Some(Pat::Wild)) | (Some(Pat::Error), Some(Pat::Error)) => true,
        (Some(Pat::Name(x)), Some(Pat::Name(y))) | (Some(Pat::String(x)), Some(Pat::String(y))) => {
            x == y
        }
        (Some(Pat::Bool(x)), Some(Pat::Bool(y))) => x == y,
        (Some(Pat::Int { neg: n1, text: s1 }), Some(Pat::Int { neg: n2, text: s2 }))
        | (Some(Pat::Rat { neg: n1, text: s1 }), Some(Pat::Rat { neg: n2, text: s2 }))
        | (Some(Pat::Float { neg: n1, text: s1 }), Some(Pat::Float { neg: n2, text: s2 })) => {
            n1 == n2 && s1 == s2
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
            if n1 != n2 || q1.len() != q2.len() || !push_pat_fields_eq(f1, f2, work) {
                return false;
            }
            for (&x, &y) in q1.iter().zip(q2) {
                work.push(EqTask::Pat(x, y));
            }
            true
        }
        (
            Some(Pat::Ctor {
                path: p1,
                fields: f1,
            }),
            Some(Pat::Ctor {
                path: p2,
                fields: f2,
            }),
        ) => p1 == p2 && push_pat_fields_eq(f1, f2, work),
        (Some(Pat::Tuple(xs)), Some(Pat::Tuple(ys))) | (Some(Pat::Or(xs)), Some(Pat::Or(ys))) => {
            if xs.len() != ys.len() {
                return false;
            }
            for (&x, &y) in xs.iter().zip(ys) {
                work.push(EqTask::Pat(x, y));
            }
            true
        }
        (Some(Pat::List { items: x, rest: r1 }), Some(Pat::List { items: y, rest: r2 })) => {
            if r1 != r2 || x.len() != y.len() {
                return false;
            }
            for (&u, &v) in x.iter().zip(y) {
                work.push(EqTask::Pat(u, v));
            }
            true
        }
        (Some(Pat::Record(f1)), Some(Pat::Record(f2))) => push_pat_fields_eq(f1, f2, work),
        (Some(Pat::Is { binder: b1, ty: t1 }), Some(Pat::Is { binder: b2, ty: t2 })) => {
            if b1 != b2 {
                return false;
            }
            work.push(EqTask::Type(*t1, *t2));
            true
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
            if k1 != k2 {
                return false;
            }
            work.push(EqTask::Pat(*l1, *l2));
            match (h1, h2) {
                (None, None) => true,
                (Some(x), Some(y)) => {
                    work.push(EqTask::Pat(*x, *y));
                    true
                }
                _ => false,
            }
        }
        _ => false,
    }
}
