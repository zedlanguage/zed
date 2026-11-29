//! Span-insensitive structural equality for types and patterns.

use zed_syntax::ast::{AstArena, Pat, PatField, PatId, Type, TypeId};

use super::eq_expr::opt_expr_eq;

pub(crate) fn opt_ty_eq(
    a: &AstArena,
    t1: Option<TypeId>,
    b: &AstArena,
    t2: Option<TypeId>,
) -> bool {
    match (t1, t2) {
        (None, None) => true,
        (Some(x), Some(y)) => ty_eq(a, x, b, y),
        _ => false,
    }
}

pub(crate) fn ty_eq(a: &AstArena, t1: TypeId, b: &AstArena, t2: TypeId) -> bool {
    match (a.ty(t1), b.ty(t2)) {
        (Some(Type::Name(x)), Some(Type::Name(y))) => x == y,
        (Some(Type::Apply { path: p1, args: a1 }), Some(Type::Apply { path: p2, args: a2 })) => {
            p1 == p2
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2)
                    .all(|(x, y)| x.name == y.name && ty_eq(a, x.ty, b, y.ty))
        }
        (Some(Type::Atom(x)), Some(Type::Atom(y)))
        | (Some(Type::LitString(x)), Some(Type::LitString(y))) => x == y,
        (
            Some(Type::AtomApply { name: n1, args: a1 }),
            Some(Type::AtomApply { name: n2, args: a2 }),
        ) => {
            n1 == n2
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2)
                    .all(|(x, y)| x.name == y.name && ty_eq(a, x.ty, b, y.ty))
        }
        (Some(Type::AnyAtom), Some(Type::AnyAtom))
        | (Some(Type::Infer), Some(Type::Infer))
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
            k1 == k2
                && ty_eq(a, *b1, b, *b2)
                && opt_expr_eq(a, *l1, b, *l2)
                && opt_expr_eq(a, *h1, b, *h2)
        }
        (Some(Type::Array(x)), Some(Type::Array(y))) | (Some(Type::Not(x)), Some(Type::Not(y))) => {
            ty_eq(a, *x, b, *y)
        }
        (Some(Type::Tuple(xs)), Some(Type::Tuple(ys)))
        | (Some(Type::And(xs)), Some(Type::And(ys)))
        | (Some(Type::Or(xs)), Some(Type::Or(ys))) => {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(&x, &y)| ty_eq(a, x, b, y))
        }
        (Some(Type::Record(xs)), Some(Type::Record(ys))) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys)
                    .all(|(x, y)| x.name == y.name && ty_eq(a, x.ty, b, y.ty))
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
        ) => ty_eq(a, *b1, b, *b2) && ty_eq(a, *w1, b, *w2),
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
            r1 == r2
                && ty_eq(a, *t1, b, *t2)
                && p1.len() == p2.len()
                && p1.iter().zip(p2).all(|(x, y)| {
                    x.positional == y.positional && x.name == y.name && ty_eq(a, x.ty, b, y.ty)
                })
        }
        _ => false,
    }
}

fn pat_fields_eq(a: &AstArena, f1: &[PatField], b: &AstArena, f2: &[PatField]) -> bool {
    f1.len() == f2.len()
        && f1.iter().zip(f2).all(|(x, y)| {
            x.name == y.name
                && match (x.pat, y.pat) {
                    (None, None) => true,
                    (Some(p1), Some(p2)) => pat_eq(a, p1, b, p2),
                    _ => false,
                }
        })
}

pub(crate) fn pat_eq(a: &AstArena, p1: PatId, b: &AstArena, p2: PatId) -> bool {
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
            n1 == n2
                && pat_fields_eq(a, f1, b, f2)
                && q1.len() == q2.len()
                && q1.iter().zip(q2).all(|(&x, &y)| pat_eq(a, x, b, y))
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
        ) => p1 == p2 && pat_fields_eq(a, f1, b, f2),
        (Some(Pat::Tuple(xs)), Some(Pat::Tuple(ys))) | (Some(Pat::Or(xs)), Some(Pat::Or(ys))) => {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(&x, &y)| pat_eq(a, x, b, y))
        }
        (Some(Pat::List { items: x, rest: r1 }), Some(Pat::List { items: y, rest: r2 })) => {
            r1 == r2 && x.len() == y.len() && x.iter().zip(y).all(|(&u, &v)| pat_eq(a, u, b, v))
        }
        (Some(Pat::Record(f1)), Some(Pat::Record(f2))) => pat_fields_eq(a, f1, b, f2),
        (Some(Pat::Is { binder: b1, ty: t1 }), Some(Pat::Is { binder: b2, ty: t2 })) => {
            b1 == b2 && ty_eq(a, *t1, b, *t2)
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
            k1 == k2
                && pat_eq(a, *l1, b, *l2)
                && match (h1, h2) {
                    (None, None) => true,
                    (Some(x), Some(y)) => pat_eq(a, *x, b, *y),
                    _ => false,
                }
        }
        _ => false,
    }
}
