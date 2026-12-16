//! Corpus-driven collection read facets (`::len`, `::card`, `::domain`) and
//! bidirectional callback parameter inference for `.foldl` / `.flatMap`.

#![forbid(unsafe_code)]

use zed_domains::Interval;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId};
use zed_types::{TypeId, TypeNode, extract_atoms, without_atoms};

use crate::coll_ops::CollectionOp;
use crate::coll_seq::{classify_homogeneous_coll_union, require_finite};
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::order::extract_order_coll_shape;

use super::wrap_atoms;

/// Checks corpus-driven built-in read facets (`::len`, `::card`, `::domain`).
pub(crate) fn try_check_corpus_read_facet(
    env: &mut TypeEnv,
    interner: &Interner,
    id: ExprId,
    recv_ty: TypeId,
    facet: Option<SymId>,
) -> Option<TypeId> {
    let fname = facet.and_then(|s| interner.resolve(s))?;
    if !matches!(fname, "len" | "card" | "domain") {
        return None;
    }
    let atoms = extract_atoms(&mut env.arena, recv_ty);
    let raw_pure = without_atoms(&mut env.arena, recv_ty);
    let pure = crate::remap::join_morphism_union(&mut env.arena, raw_pure).unwrap_or(raw_pure);
    let span = Span::synthetic();
    let (cop, res) = if fname == "domain" {
        check_domain_facet(env, interner, pure, span)?
    } else {
        check_len_or_card_facet(env, interner, pure, fname, span)?
    };
    env.coll_ops.insert(id, cop);
    Some(wrap_atoms(&mut env.arena, res, atoms))
}

fn check_len_or_card_facet(
    env: &mut TypeEnv,
    interner: &Interner,
    pure: TypeId,
    fname: &str,
    span: Span,
) -> Option<(CollectionOp, TypeId)> {
    let non_neg = env.arena.int_interval(Interval::at_least(Int::zero()));
    if pure == env.interval_set_ty {
        return Some((CollectionOp::IntervalSetLen, non_neg));
    }
    match env.arena.get(pure).cloned()? {
        TypeNode::Array { len, .. } => Some((
            CollectionOp::ArrayLen,
            len.map_or(non_neg, |d| env.arena.int_domain(d)),
        )),
        TypeNode::Bytes => Some((CollectionOp::BytesLen, non_neg)),
        TypeNode::Utf8String => Some((CollectionOp::StrLen, non_neg)),
        TypeNode::Set(_) => Some((CollectionOp::SetLen, non_neg)),
        TypeNode::Range { .. } => {
            require_finite(env, interner, fname, pure, span);
            Some((CollectionOp::RangeLen, non_neg))
        }
        TypeNode::Morphism { .. } => {
            require_finite(env, interner, fname, pure, span);
            Some((CollectionOp::MapLen, non_neg))
        }
        TypeNode::Union(members) => {
            classify_homogeneous_coll_union(env, interner, &members, fname, span)
        }
        _ => None,
    }
}

fn check_domain_facet(
    env: &mut TypeEnv,
    interner: &Interner,
    pure: TypeId,
    span: Span,
) -> Option<(CollectionOp, TypeId)> {
    let non_neg = env.arena.int_interval(Interval::at_least(Int::zero()));
    match env.arena.get(pure).cloned()? {
        TypeNode::Morphism { permission, .. } => {
            require_finite(env, interner, "domain", pure, span);
            let op = CollectionOp::CollDomain {
                is_map: true,
                is_set: false,
            };
            Some((op, env.arena.set(permission)))
        }
        TypeNode::Set(_) | TypeNode::Range { .. } => {
            let op = CollectionOp::CollDomain {
                is_map: false,
                is_set: true,
            };
            Some((op, pure))
        }
        TypeNode::Array { .. } => {
            let op = CollectionOp::CollDomain {
                is_map: false,
                is_set: false,
            };
            Some((op, env.arena.finite_range(non_neg)))
        }
        _ => None,
    }
}

/// Computes bidirectional expected callback parameter types for `.foldl` and `.flatMap`.
pub(crate) fn expected_corpus_method_param_types(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    method: SymId,
    recv_ty: Option<TypeId>,
    args: &[CallArg],
) -> Option<Vec<TypeId>> {
    if let Some(res) =
        crate::coll_search::expected_search_method_param_types(env, inputs, method, recv_ty, args)
    {
        return Some(res);
    }
    let mname = inputs.interner.resolve(method)?;
    let pure = without_atoms(&mut env.arena, recv_ty?);
    let shape = extract_order_coll_shape(&mut env.arena, pure)?;
    let any = env.arena.any;
    match (mname, args.len()) {
        ("foldl", 2) => {
            let acc_ty = args[0]
                .value
                .map_or(any, |e| peek_foldl_init_type(env, inputs, e));
            Some(vec![any, env.arena.func([acc_ty, shape.val], any)])
        }
        ("flatMap", 1) => Some(vec![env.arena.func([shape.val], any)]),
        _ => None,
    }
}

enum PeekFoldlStep {
    Visit(ExprId),
    PackTuple(usize),
    PackRecord(Vec<SymId>),
    PackArray(usize),
}

pub(crate) fn peek_init_arg_type(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    arg_expr: Option<ExprId>,
) -> TypeId {
    arg_expr.map_or(env.arena.any, |e| peek_foldl_init_type(env, inputs, e))
}

fn peek_foldl_init_type(env: &mut TypeEnv, inputs: &CheckInputs<'_>, root: ExprId) -> TypeId {
    let mut work = vec![PeekFoldlStep::Visit(root)];
    let mut vals: Vec<TypeId> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            PeekFoldlStep::PackTuple(n) => {
                let start = vals.len().saturating_sub(n);
                let elems: Vec<TypeId> = vals.drain(start..).collect();
                vals.push(env.arena.tuple(elems));
            }
            PeekFoldlStep::PackRecord(names) => {
                let start = vals.len().saturating_sub(names.len());
                let fvals: Vec<TypeId> = vals.drain(start..).collect();
                vals.push(env.arena.record(names.into_iter().zip(fvals)));
            }
            PeekFoldlStep::PackArray(n) => {
                let start = vals.len().saturating_sub(n);
                let elems: Vec<TypeId> = vals.drain(start..).collect();
                let u = env.arena.union(elems);
                vals.push(env.arena.array(u));
            }
            PeekFoldlStep::Visit(eid) => peek_foldl_expr(env, inputs, eid, &mut work, &mut vals),
        }
    }
    vals.pop().unwrap_or(env.arena.any)
}

fn peek_foldl_expr(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    eid: ExprId,
    work: &mut Vec<PeekFoldlStep>,
    vals: &mut Vec<TypeId>,
) {
    match inputs.ast.expr(eid) {
        Some(Expr::Unary { operand, .. } | Expr::Annotated { expr: operand, .. }) => {
            work.push(PeekFoldlStep::Visit(*operand));
        }
        Some(Expr::Int(_)) => vals.push(env.arena.int_ty),
        Some(Expr::Rat(_)) => vals.push(env.arena.rat_ty),
        Some(Expr::Float(sym)) => {
            let f32_lit = inputs
                .interner
                .resolve(*sym)
                .is_some_and(|s| s.ends_with("f32"));
            vals.push(if f32_lit {
                env.arena.f32_ty
            } else {
                env.arena.f64_ty
            });
        }
        Some(Expr::Bool(_)) => vals.push(env.arena.bool_ty),
        Some(Expr::String(_) | Expr::StringInterp { .. }) => vals.push(env.arena.str_ty),
        Some(Expr::Atom(sym)) => vals.push(env.arena.atom(*sym)),
        Some(Expr::Name(sym)) => {
            let ty = env
                .lookup_scope_sym(*sym)
                .and_then(|d| env.effective_type(d))
                .map_or(env.arena.any, |t| match env.arena.get(t) {
                    Some(TypeNode::Int(_)) => env.arena.int_ty,
                    Some(TypeNode::BoolLit(_)) => env.arena.bool_ty,
                    _ => t,
                });
            vals.push(ty);
        }
        Some(Expr::Array(elems)) if elems.is_empty() => vals.push(env.arena.array(env.arena.never)),
        Some(Expr::Array(elems)) => {
            work.push(PeekFoldlStep::PackArray(elems.len()));
            elems
                .iter()
                .rev()
                .for_each(|&e| work.push(PeekFoldlStep::Visit(e)));
        }
        Some(Expr::Tuple(elems)) => {
            work.push(PeekFoldlStep::PackTuple(elems.len()));
            elems
                .iter()
                .rev()
                .for_each(|&e| work.push(PeekFoldlStep::Visit(e)));
        }
        Some(Expr::Record(fields)) => {
            let pairs: Vec<(SymId, ExprId)> = fields
                .iter()
                .filter_map(|f| f.value.map(|v| (f.name, v)))
                .collect();
            work.push(PeekFoldlStep::PackRecord(
                pairs.iter().map(|&(n, _)| n).collect(),
            ));
            pairs
                .iter()
                .rev()
                .for_each(|&(_, e)| work.push(PeekFoldlStep::Visit(e)));
        }
        _ => vals.push(env.arena.any),
    }
}
