//! Collection element extraction and static non-emptiness analysis for `lhs >< rhs`.

#![forbid(unsafe_code)]

use zed_domains::{Bound, IntDomain};
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId, RangeKind};
use zed_types::{FloatDomain, TypeArena, TypeId, TypeNode, without_atoms};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::ops::extract_int_domain;
use crate::ops_reduce::emit_invalid;

/// Extracted element type and static emptiness metadata of a reducible collection.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ReduceColl {
    pub(crate) elem_ty: TypeId,
    pub(crate) provably_non_empty: bool,
    pub(crate) known_empty: bool,
}

pub(crate) fn extract_reduce_coll(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    lhs_expr: ExprId,
    ty: TypeId,
    emit_diag: bool,
    span: Span,
) -> Option<ReduceColl> {
    match env.arena.get(ty).cloned()? {
        TypeNode::Array { elem, len } => Some(reduce_coll_array(env, elem, len.as_ref())),
        TypeNode::Range { elem, finite } => {
            reduce_coll_range(env, inputs, lhs_expr, ty, elem, finite, emit_diag, span)
        }
        TypeNode::Set(elem) => Some(ReduceColl {
            elem_ty: widen_reduce_elem(&mut env.arena, elem),
            provably_non_empty: false,
            known_empty: elem == env.arena.never,
        }),
        TypeNode::Morphism { val, finite, .. } => {
            reduce_coll_map(env, inputs, ty, val, finite, emit_diag, span)
        }
        TypeNode::Union(members) => {
            reduce_coll_union(env, inputs, lhs_expr, members.to_vec(), emit_diag, span)
        }
        _ => {
            if emit_diag {
                emit_invalid(
                    env,
                    inputs,
                    span,
                    "><",
                    &[ty],
                    "left operand of `><` must be a finite collection (`Vec`, finite range, `Set`, or `Map`)",
                );
            }
            None
        }
    }
}

fn reduce_coll_array(env: &mut TypeEnv, elem: TypeId, len: Option<&IntDomain>) -> ReduceColl {
    let known_empty = elem == env.arena.never
        || len.is_some_and(
            |d| matches!(d.interval().hi(), Some(Bound::Finite(h)) if *h <= Int::zero()),
        );
    let provably_non_empty = !known_empty
        && len.is_some_and(
            |d| matches!(d.interval().lo(), Some(Bound::Finite(l)) if *l >= Int::one()),
        );
    let widened = if known_empty {
        env.arena.never
    } else {
        widen_reduce_elem(&mut env.arena, elem)
    };
    ReduceColl {
        elem_ty: widened,
        provably_non_empty,
        known_empty,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "forwards range element type, finiteness, and diagnostic context"
)]
fn reduce_coll_range(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    lhs_expr: ExprId,
    ty: TypeId,
    elem: TypeId,
    finite: bool,
    emit_diag: bool,
    span: Span,
) -> Option<ReduceColl> {
    if !finite {
        if emit_diag {
            emit_invalid(
                env,
                inputs,
                span,
                "><",
                &[ty],
                "cannot reduce an infinite range",
            );
        }
        return None;
    }
    let known_empty = elem == env.arena.never;
    let widened = if known_empty {
        env.arena.never
    } else {
        widen_reduce_elem(&mut env.arena, elem)
    };
    Some(ReduceColl {
        elem_ty: widened,
        provably_non_empty: !known_empty && range_expr_non_empty(env, inputs, lhs_expr),
        known_empty,
    })
}

fn reduce_coll_map(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    ty: TypeId,
    val: TypeId,
    finite: bool,
    emit_diag: bool,
    span: Span,
) -> Option<ReduceColl> {
    if !finite {
        if emit_diag {
            emit_invalid(
                env,
                inputs,
                span,
                "><",
                &[ty],
                "cannot reduce an infinite map",
            );
        }
        return None;
    }
    Some(ReduceColl {
        elem_ty: widen_reduce_elem(&mut env.arena, val),
        provably_non_empty: false,
        known_empty: val == env.arena.never,
    })
}

fn reduce_coll_union(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    lhs_expr: ExprId,
    members: Vec<TypeId>,
    emit_diag: bool,
    span: Span,
) -> Option<ReduceColl> {
    let mut elems = Vec::with_capacity(members.len());
    let mut all_non_empty = !members.is_empty();
    let mut all_empty = !members.is_empty();
    for m in members {
        let c = extract_reduce_coll(env, inputs, lhs_expr, m, emit_diag, span)?;
        all_non_empty &= c.provably_non_empty;
        all_empty &= c.known_empty;
        if c.elem_ty != env.arena.never {
            elems.push(c.elem_ty);
        }
    }
    let elem_ty = if elems.is_empty() {
        env.arena.never
    } else {
        env.arena.union(elems)
    };
    Some(ReduceColl {
        elem_ty,
        provably_non_empty: all_non_empty,
        known_empty: all_empty,
    })
}

fn range_expr_non_empty(env: &mut TypeEnv, inputs: &CheckInputs<'_>, mut expr: ExprId) -> bool {
    while let Some(Expr::Annotated { expr: inner, .. }) = inputs.ast.expr(expr) {
        expr = *inner;
    }
    let Some(Expr::Range {
        start,
        kind,
        end: Some(end),
    }) = inputs.ast.expr(expr)
    else {
        return false;
    };
    let (Some(st), Some(et)) = (
        env.expr_types.get(start.0).copied(),
        env.expr_types.get(end.0).copied(),
    ) else {
        return false;
    };
    let pure_s = without_atoms(&mut env.arena, st);
    let pure_e = without_atoms(&mut env.arena, et);
    let (Some(lo_dom), Some(hi_dom)) = (
        extract_int_domain(&env.arena, pure_s),
        extract_int_domain(&env.arena, pure_e),
    ) else {
        return false;
    };
    let (Some(Bound::Finite(lo_max)), Some(Bound::Finite(hi_min))) =
        (lo_dom.interval().hi(), hi_dom.interval().lo())
    else {
        return false;
    };
    match kind {
        RangeKind::Through => lo_max <= hi_min,
        RangeKind::Below => lo_max < hi_min,
        RangeKind::Open => false,
    }
}

/// Iteratively widens refined scalar domains (`int[a..=b]`, `{1, 2, 3}`, `bool` literals,
/// refined floats) to their unrefined carrier so repeated reduction combines close under subtyping.
pub(crate) fn widen_reduce_elem(arena: &mut TypeArena, root: TypeId) -> TypeId {
    enum Step {
        Visit(TypeId),
        Union(usize),
        Tuple(usize),
        Array,
        Record(Vec<SymId>, bool),
    }
    let mut work = vec![Step::Visit(root)];
    let mut vals: Vec<TypeId> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Union(n) => {
                let start = vals.len().saturating_sub(n);
                let items: Vec<TypeId> = vals.drain(start..).collect();
                vals.push(arena.union(items));
            }
            Step::Tuple(n) => {
                let start = vals.len().saturating_sub(n);
                let items: Vec<TypeId> = vals.drain(start..).collect();
                vals.push(arena.tuple(items));
            }
            Step::Array => {
                let elem = vals.pop().unwrap_or(arena.any);
                vals.push(arena.array(elem));
            }
            Step::Record(names, open) => {
                let start = vals.len().saturating_sub(names.len());
                let tys: Vec<TypeId> = vals.drain(start..).collect();
                let pairs = names.into_iter().zip(tys);
                let rec = if open {
                    arena.record(pairs)
                } else {
                    arena.closed_record(pairs)
                };
                vals.push(rec);
            }
            Step::Visit(tid) => match arena.get(tid).cloned() {
                Some(TypeNode::Int(_)) => vals.push(arena.int_ty),
                Some(TypeNode::BoolLit(_)) => vals.push(arena.bool_ty),
                Some(TypeNode::Float(FloatDomain::F64(_))) => vals.push(arena.f64_ty),
                Some(TypeNode::Float(FloatDomain::F32(_))) => vals.push(arena.f32_ty),
                Some(TypeNode::Union(ms)) => {
                    work.push(Step::Union(ms.len()));
                    for &m in ms.iter().rev() {
                        work.push(Step::Visit(m));
                    }
                }
                Some(TypeNode::Tuple(es)) => {
                    work.push(Step::Tuple(es.len()));
                    for &e in es.iter().rev() {
                        work.push(Step::Visit(e));
                    }
                }
                Some(TypeNode::Array { elem, .. }) => {
                    work.push(Step::Array);
                    work.push(Step::Visit(elem));
                }
                Some(TypeNode::Record(rec)) => {
                    let names: Vec<SymId> = rec.fields.iter().map(|f| f.name).collect();
                    work.push(Step::Record(names, rec.open));
                    for f in rec.fields.iter().rev() {
                        work.push(Step::Visit(f.ty));
                    }
                }
                _ => vals.push(tid),
            },
        }
    }
    vals.pop().unwrap_or(root)
}
