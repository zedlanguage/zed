//! Zero-arg collection properties (`.len`, `.count`, `.keys`, `.values`),
//! prelude `len(...)`, and `Bytes` / `Range` built-in methods for `zed-check`.

use zed_diag::DiagDoc;
use zed_domains::Interval;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_types::coll_rules::is_finite_iterable;
use zed_types::{TypeId, TypeNode, extract_atoms, is_subtype, without_atoms};

use crate::calls::ResolvedCallArg;
use crate::coll_ops::CollectionOp;
use crate::diag::{E_ARITY_MISMATCH, invalid_op_diag, non_finite_op_diag};
use crate::env::TypeEnv;

/// Checks zero-arg built-in collection properties (`.len`, `.count`, `.keys`, `.values`).
pub(crate) fn try_check_coll_field(
    env: &mut TypeEnv,
    interner: &Interner,
    id: ExprId,
    field: SymId,
    recv_ty: TypeId,
    span: Span,
) -> Option<TypeId> {
    if let Some(ty) =
        crate::coll_corpus::try_check_corpus_coll_field(env, interner, id, field, recv_ty, span)
    {
        return Some(ty);
    }
    if let Some(ty) =
        crate::coll_quant::try_check_coll_quant_field(env, interner, id, field, recv_ty, span)
    {
        return Some(ty);
    }
    let fname = interner.resolve(field)?;
    let atoms = extract_atoms(&mut env.arena, recv_ty);
    let raw_pure = without_atoms(&mut env.arena, recv_ty);
    let pure = crate::remap::join_morphism_union(&mut env.arena, raw_pure).unwrap_or(raw_pure);
    let non_neg = env.arena.int_interval(Interval::at_least(Int::zero()));
    if let Some((cop, res)) = crate::bimap::try_check_bimap_field(env, id, pure, fname) {
        if let Some(op) = cop {
            env.coll_ops.insert(id, op);
        }
        env.resolved_builtin_spans.insert(span);
        return Some(if atoms == env.arena.never {
            res
        } else {
            env.arena.union([res, atoms])
        });
    }
    let (cop, res) = if pure == env.interval_set_ty {
        match fname {
            "len" => (CollectionOp::IntervalSetLen, non_neg),
            "interval_count" | "count" => (CollectionOp::IntervalSetCount, non_neg),
            "is_empty" => (CollectionOp::IntervalSetIsEmpty, env.arena.bool_ty),
            _ => return None,
        }
    } else {
        match (env.arena.get(pure).cloned()?, fname) {
            (TypeNode::Array { len, .. }, "len" | "count") => {
                let ty = len.map_or(non_neg, |d| env.arena.int_domain(d));
                (CollectionOp::ArrayLen, ty)
            }
            (TypeNode::Bytes, "len" | "count") => (CollectionOp::BytesLen, non_neg),
            (TypeNode::Utf8String, "len" | "count") => (CollectionOp::StrLen, non_neg),
            (TypeNode::Utf8String, "byte_len") => (CollectionOp::StrByteLen, non_neg),
            (TypeNode::Utf8String, "lower") => (CollectionOp::StrLower, env.arena.str_ty),
            (TypeNode::Utf8String, "upper") => (CollectionOp::StrUpper, env.arena.str_ty),
            (TypeNode::Utf8String, "trim") => (CollectionOp::StrTrim, env.arena.str_ty),
            (TypeNode::Set(_), "len" | "count") => (CollectionOp::SetLen, non_neg),
            (TypeNode::Range { .. }, "len" | "count") => {
                require_finite(env, interner, fname, pure, span);
                (CollectionOp::RangeLen, non_neg)
            }
            (TypeNode::Morphism { .. }, "len" | "count") => {
                require_finite(env, interner, fname, pure, span);
                (CollectionOp::MapLen, non_neg)
            }
            (TypeNode::Morphism { permission, .. }, "keys") => {
                require_finite(env, interner, fname, pure, span);
                (CollectionOp::MapKeys, env.arena.array(permission))
            }
            (TypeNode::Morphism { val, .. }, "values") => {
                require_finite(env, interner, fname, pure, span);
                (CollectionOp::MapValues, env.arena.array(val))
            }
            (TypeNode::Union(members), "len" | "count") => {
                classify_homogeneous_coll_union(env, interner, &members, fname, span)?
            }
            _ => return None,
        }
    };
    env.coll_ops.insert(id, cop);
    env.resolved_builtin_spans.insert(span);
    Some(if atoms == env.arena.never {
        res
    } else {
        env.arena.union([res, atoms])
    })
}

/// Checks prelude `len(coll)` on arrays, maps, sets, bytes, and ranges,
/// enforcing `finite()` and recording the exact [`CollectionOp`].
pub(crate) fn try_check_prelude_len(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    arg_ty: TypeId,
    span: Span,
) -> Option<TypeId> {
    let atoms = extract_atoms(&mut env.arena, arg_ty);
    let raw_pure = without_atoms(&mut env.arena, arg_ty);
    let pure = crate::remap::join_morphism_union(&mut env.arena, raw_pure).unwrap_or(raw_pure);
    let non_neg = env.arena.int_interval(Interval::at_least(Int::zero()));
    let (cop, res) = if pure == env.interval_set_ty {
        (CollectionOp::IntervalSetLen, non_neg)
    } else {
        match env.arena.get(pure).cloned()? {
            TypeNode::Array { len, .. } => (
                CollectionOp::ArrayLen,
                len.map_or(non_neg, |d| env.arena.int_domain(d)),
            ),
            TypeNode::Bytes => (CollectionOp::BytesLen, non_neg),
            TypeNode::Set(_) => (CollectionOp::SetLen, non_neg),
            TypeNode::Morphism { .. } => {
                require_finite(env, interner, "len", pure, span);
                (CollectionOp::MapLen, non_neg)
            }
            TypeNode::BiMap { .. } => (CollectionOp::MapLen, non_neg),
            TypeNode::Range { .. } => {
                require_finite(env, interner, "len", pure, span);
                (CollectionOp::RangeLen, non_neg)
            }
            TypeNode::Union(members) => {
                classify_homogeneous_coll_union(env, interner, &members, "len", span)?
            }
            _ => return None,
        }
    };
    env.coll_ops.insert(call_id, cop);
    Some(if atoms == env.arena.never {
        res
    } else {
        env.arena.union([res, atoms])
    })
}

pub(crate) fn classify_homogeneous_coll_union(
    env: &mut TypeEnv,
    interner: &Interner,
    members: &[TypeId],
    op_name: &str,
    span: Span,
) -> Option<(CollectionOp, TypeId)> {
    if members.is_empty() {
        return None;
    }
    let non_neg = env.arena.int_interval(Interval::at_least(Int::zero()));
    let first = env.arena.get(members[0]).cloned()?;
    match first {
        TypeNode::Array { .. } => {
            let mut len_tys = Vec::with_capacity(members.len());
            for &m in members {
                let Some(TypeNode::Array { len, .. }) = env.arena.get(m).cloned() else {
                    return None;
                };
                len_tys.push(len.map_or(non_neg, |d| env.arena.int_domain(d)));
            }
            Some((CollectionOp::ArrayLen, env.arena.union(len_tys)))
        }
        TypeNode::Set(_) => members
            .iter()
            .all(|&m| matches!(env.arena.get(m), Some(TypeNode::Set(_))))
            .then_some((CollectionOp::SetLen, non_neg)),
        TypeNode::Range { .. } => {
            if !members
                .iter()
                .all(|&m| matches!(env.arena.get(m), Some(TypeNode::Range { .. })))
            {
                return None;
            }
            for &m in members {
                require_finite(env, interner, op_name, m, span);
            }
            Some((CollectionOp::RangeLen, non_neg))
        }
        _ => None,
    }
}

pub(crate) fn check_bytes_method(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    name: &str,
    args: &[ResolvedCallArg],
    span: Span,
) -> Option<(Vec<TypeId>, TypeId)> {
    match name {
        "get" => {
            let atoms = if expect_arity(env, name, 1, args.len(), span) {
                let (a, ip) = split_arg(env, args[0].ty);
                require_int(env, interner, name, ip, args[0].span);
                a
            } else {
                Vec::new()
            };
            let byte_ty = env.arena.int_interval(Interval::from_i64(0, 255));
            env.coll_ops.insert(call_id, CollectionOp::BytesGet);
            Some((atoms, env.arena.union([byte_ty, env.out_of_bounds_ty])))
        }
        "slice" => {
            let atoms = check_slice_args(env, interner, args, span);
            env.coll_ops.insert(call_id, CollectionOp::BytesSlice);
            Some((atoms, env.arena.bytes_ty))
        }
        "concat" => {
            let atoms = if expect_arity(env, name, 1, args.len(), span) {
                let (a, other_p) = split_arg(env, args[0].ty);
                if !is_subtype(&env.arena, other_p, env.arena.bytes_ty).unwrap_or(false) {
                    let d = invalid_op_diag(
                        &env.arena,
                        interner,
                        args[0].span,
                        "concat",
                        &[other_p],
                        "`Bytes.concat` requires a `Bytes` argument",
                    );
                    env.push_diag(d);
                }
                a
            } else {
                Vec::new()
            };
            env.coll_ops.insert(call_id, CollectionOp::BytesConcat);
            Some((atoms, env.arena.bytes_ty))
        }
        "len" | "count" => {
            let _ = expect_arity(env, name, 0, args.len(), span);
            env.coll_ops.insert(call_id, CollectionOp::BytesLen);
            Some((
                Vec::new(),
                env.arena.int_interval(Interval::at_least(Int::zero())),
            ))
        }
        _ => None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "range method checker inspects element type, receiver type, args, and span"
)]
pub(crate) fn check_range_method(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    name: &str,
    recv_ty: TypeId,
    elem: TypeId,
    args: &[ResolvedCallArg],
    span: Span,
) -> Option<(Vec<TypeId>, TypeId)> {
    match name {
        "get" => {
            let atoms = if expect_arity(env, name, 1, args.len(), span) {
                let (a, kp) = split_arg(env, args[0].ty);
                require_int(env, interner, name, kp, args[0].span);
                a
            } else {
                Vec::new()
            };
            env.coll_ops.insert(call_id, CollectionOp::RangeGet);
            Some((atoms, env.arena.union([elem, env.out_of_bounds_ty])))
        }
        "contains" => {
            let atoms = if expect_arity(env, name, 1, args.len(), span) {
                let (a, k_p) = split_arg(env, args[0].ty);
                require_int(env, interner, name, k_p, args[0].span);
                a
            } else {
                Vec::new()
            };
            env.coll_ops.insert(call_id, CollectionOp::RangeContains);
            Some((atoms, env.arena.bool_ty))
        }
        "slice" => {
            let atoms = check_slice_args(env, interner, args, span);
            env.coll_ops.insert(call_id, CollectionOp::RangeSlice);
            Some((atoms, env.arena.finite_range(elem)))
        }
        "len" | "count" => {
            let _ = expect_arity(env, name, 0, args.len(), span);
            require_finite(env, interner, name, recv_ty, span);
            env.coll_ops.insert(call_id, CollectionOp::RangeLen);
            Some((
                Vec::new(),
                env.arena.int_interval(Interval::at_least(Int::zero())),
            ))
        }
        _ => crate::interval_set::check_range_interval_set_method(
            env, interner, call_id, name, recv_ty, elem, args, span,
        ),
    }
}

pub(crate) fn check_slice_args(
    env: &mut TypeEnv,
    interner: &Interner,
    args: &[ResolvedCallArg],
    span: Span,
) -> Vec<TypeId> {
    if !expect_arity(env, "slice", 2, args.len(), span) {
        return Vec::new();
    }
    let (mut atoms, s_p) = split_arg(env, args[0].ty);
    let (a1, e_p) = split_arg(env, args[1].ty);
    atoms.extend(a1);
    require_int(env, interner, "slice", s_p, args[0].span);
    require_int(env, interner, "slice", e_p, args[1].span);
    atoms
}

pub(crate) fn require_finite(
    env: &mut TypeEnv,
    interner: &Interner,
    op_name: &str,
    ty: TypeId,
    span: Span,
) {
    if !is_finite_iterable(&env.arena, ty) {
        let d = non_finite_op_diag(&env.arena, interner, span, op_name, ty);
        env.push_diag(d);
    }
}

pub(crate) fn require_int(
    env: &mut TypeEnv,
    interner: &Interner,
    op_name: &str,
    ty: TypeId,
    span: Span,
) {
    if ty != env.arena.never && !is_subtype(&env.arena, ty, env.arena.int_ty).unwrap_or(false) {
        let d = invalid_op_diag(
            &env.arena,
            interner,
            span,
            op_name,
            &[ty],
            "collection index/bound must be an integer",
        );
        env.push_diag(d);
    }
}

pub(crate) fn expect_arity(
    env: &mut TypeEnv,
    name: &str,
    expected: usize,
    got: usize,
    span: Span,
) -> bool {
    if got == expected {
        true
    } else {
        env.push_diag(DiagDoc::error(
            E_ARITY_MISMATCH,
            span,
            format!("method `{name}` expects {expected} argument(s), got {got}"),
        ));
        false
    }
}

pub(crate) fn split_arg(env: &mut TypeEnv, ty: TypeId) -> (Vec<TypeId>, TypeId) {
    let a = extract_atoms(&mut env.arena, ty);
    let p = without_atoms(&mut env.arena, ty);
    let atoms = if a == env.arena.never {
        Vec::new()
    } else {
        vec![a]
    };
    (atoms, p)
}

pub(crate) fn index_carrier_compatible(
    arena: &zed_types::TypeArena,
    recv_ty: TypeId,
    idx_ty: TypeId,
) -> bool {
    match arena.get(recv_ty) {
        Some(TypeNode::Array { .. } | TypeNode::Bytes | TypeNode::Range { .. }) => {
            is_subtype(arena, idx_ty, arena.int_ty).unwrap_or(false)
        }
        Some(
            TypeNode::Morphism { permission, .. }
            | TypeNode::BiMap {
                key: permission, ..
            },
        ) => {
            *permission == arena.never
                || arena
                    .carriers(idx_ty)
                    .intersects(arena.carriers(*permission))
        }
        Some(TypeNode::Set(elem)) => {
            *elem == arena.never || arena.carriers(idx_ty).intersects(arena.carriers(*elem))
        }
        _ => !zed_types::is_disjoint(arena, recv_ty, idx_ty).unwrap_or(true),
    }
}
