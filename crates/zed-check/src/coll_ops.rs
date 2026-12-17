//! Collection constructors (`Map`, `Set`, `Bytes`), indexing miss-atom law,
//! membership (`in` / `not in`), float-key NaN exclusion, and `finite()`
//! enforcement for `zed-check`.

pub(crate) mod const_map;
mod ctors;
pub(crate) mod map_guarantee;
pub(crate) mod patch_splice;
pub(crate) mod splice;

use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::{BinOp, ExprId};
use zed_types::coll_rules::is_valid_key_type_declared_fields;
use zed_types::{
    KeyValidity, LookupOutcome, MissAtomKind, TypeId, TypeNode, classify_lookup, extract_atoms,
    is_finite_collection, is_subtype, is_valid_key_type, without_atoms,
};

pub(crate) use self::ctors::check_coll_ctor;
use crate::atom_bubble::merge_operand_atoms;
use crate::diag::{invalid_key_type_diag, invalid_op_diag, non_finite_op_diag};
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;

/// Resolved built-in collection primitive recorded per expression for ZIR and
/// kernel elaboration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CollectionOp {
    ArrayGet,
    ArrayLen,
    ArrayPush,
    ArrayPop,
    ArraySet,
    ArraySlice,
    ArrayConcat,
    MapMake,
    MapGet,
    MapSet,
    MapRemove,
    MapLen,
    MapContains,
    MapNotContains,
    MapKeys,
    MapValues,
    SetMake,
    SetGet,
    SetInsert,
    SetRemove,
    SetLen,
    SetContains,
    SetNotContains,
    SetUnion,
    SetInter,
    SetDiff,
    BytesMake,
    BytesGet,
    BytesLen,
    BytesSlice,
    BytesConcat,
    StrLen,
    StrByteLen,
    StrCharAt,
    StrSlice,
    StrByteAt,
    StrBytes,
    StrCodepoints,
    StrSplit,
    StrLower,
    StrUpper,
    StrTrim,
    StrNfc,
    StrNfd,
    StrNfkc,
    StrNfkd,
    RangeGet,
    RangeLen,
    RangeContains,
    RangeNotContains,
    RangeSlice,
    SeqMake,
    SeqConcat,
    SeqRangeSummary,
    MapPatch {
        ranked: bool,
    },
    ArrayPatch {
        ranked: bool,
        check_oob: bool,
    },
    ArraySplice {
        ranked: bool,
        array_edits: bool,
        check_oob: bool,
    },
    FnPatch {
        ranked: bool,
    },
    IntervalSetEmpty,
    IntervalSetMake,
    IntervalSetFromRange,
    IntervalSetContains,
    IntervalSetNotContains,
    IntervalSetUnion,
    IntervalSetIntersect,
    IntervalSetDiff,
    IntervalSetLen,
    IntervalSetCount,
    IntervalSetIsEmpty,
    CollSum {
        is_float: bool,
    },
    CollFirst,
    CollLast,
    StrJoin,
    CollFoldl,
    CollFlatMap,
    CollDomain {
        is_map: bool,
        is_set: bool,
    },
    StrSliceRange,
    CollIsEmpty {
        carrier: CollQuantCarrier,
        negated: bool,
    },
    ArrayContains,
    ArrayNotContains,
    BytesContains,
    BytesNotContains,
    SetIsSubsetOf,
    SetIsDisjoint,
    CollQuant {
        kind: CollQuantKind,
        carrier: CollQuantCarrier,
        arity: u8,
        unbounded: bool,
    },
    CollCountPred {
        carrier: CollQuantCarrier,
        arity: u8,
    },
    CollSearch(crate::coll_search::CollSearchOp),
}

/// Carrier tag for uniform collection quantifiers and emptiness predicates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum CollQuantCarrier {
    Array,
    Map,
    Set,
    Bytes,
    Range,
    Str,
    IntervalSet,
}

/// Quantifier mode for `m.any`, `m.all`, and `m.none`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum CollQuantKind {
    Any,
    All,
    None,
}

/// Returns `true` when `name` is one of the built-in polymorphic collection
/// constructor names (`Map`, `Set`, `Bytes`, `Seq`).
#[must_use]
pub(crate) fn is_builtin_coll_ctor_name(name: &str) -> bool {
    matches!(name, "Map" | "Set" | "Bytes" | "Seq" | "IntervalSet")
}

/// Validates that `key_ty` is a legal map/set key type (rejecting NaN-capable
/// floats, open records, and functions with [`crate::diag::E_INVALID_KEY_TYPE`]).
pub(crate) fn check_key_type(env: &mut TypeEnv, interner: &Interner, key_ty: TypeId, span: Span) {
    check_key_type_mode(env, interner, key_ty, false, span);
}

/// Validates surface type annotations (`Set(Struct)`, `Map(Struct, V)`, `Struct ->? V`)
/// through declared fields while rejecting `{..}`, functions, and NaN-capable floats.
pub(crate) fn check_annotation_key_type(
    env: &mut TypeEnv,
    interner: &Interner,
    key_ty: TypeId,
    span: Span,
) {
    check_key_type_mode(env, interner, key_ty, true, span);
}

fn check_key_type_mode(
    env: &mut TypeEnv,
    interner: &Interner,
    key_ty: TypeId,
    allow_open_declared: bool,
    span: Span,
) {
    let validity = if allow_open_declared {
        is_valid_key_type_declared_fields(&env.arena, key_ty)
    } else {
        is_valid_key_type(&env.arena, key_ty)
    };
    let reason = match validity {
        KeyValidity::Valid => return,
        KeyValidity::MayContainNan(kind) => format!(
            "floating-point key type `{}` may contain `NaN`",
            kind.name()
        ),
        KeyValidity::ContainsFunction => {
            "function or open-record key types do not have decidable equality or ordering"
                .to_owned()
        }
    };
    let diag = invalid_key_type_diag(&env.arena, interner, span, key_ty, &reason);
    push_constrained_diag(env, interner, diag);
}

/// Enforces Zed's `finite()` requirement on `==` and `!=` operands.
pub(crate) fn check_eq_finiteness(
    env: &mut TypeEnv,
    interner: &Interner,
    op: BinOp,
    lhs: TypeId,
    rhs: TypeId,
    span: Span,
) {
    for ty in [lhs, rhs] {
        if env.blocks.in_interface_law && matches!(env.arena.get(ty), Some(TypeNode::Any)) {
            continue;
        }
        if !is_finite_collection(&env.arena, ty) {
            let diag = non_finite_op_diag(&env.arena, interner, span, op.as_str(), ty);
            push_constrained_diag(env, interner, diag);
        }
    }
}

pub(super) fn with_atoms(arena: &mut zed_types::TypeArena, base: TypeId, atoms: TypeId) -> TypeId {
    if atoms == arena.never {
        base
    } else {
        arena.union([base, atoms])
    }
}

fn try_index_tuple_const(
    arena: &mut zed_types::TypeArena,
    pure_r: TypeId,
    idx_ty: TypeId,
) -> Option<TypeId> {
    let pure_i = without_atoms(arena, idx_ty);
    let idx = match arena.get(pure_i) {
        Some(TypeNode::Int(dom)) => dom
            .interval()
            .as_singleton()
            .and_then(|n| n.to_i64())
            .and_then(|v| usize::try_from(v).ok())?,
        _ => return None,
    };
    match arena.get(pure_r)?.clone() {
        TypeNode::Tuple(items) => items.get(idx).copied(),
        TypeNode::Union(members) if !members.is_empty() => {
            let mut cols = Vec::with_capacity(members.len());
            for m in members {
                let TypeNode::Tuple(items) = arena.get(m)? else {
                    return None;
                };
                cols.push(*items.get(idx)?);
            }
            Some(arena.union(cols))
        }
        _ => None,
    }
}

/// Checks `recv[idx]` using Zed's exact lookup miss-atom law (`#outOfBounds`
/// on `Array`/`Bytes`/`Range`, `#notFound` on `Map`/`Morphism`/`Set`, total on
/// proved-in-bounds accesses, error on incompatible index carriers).
pub(crate) fn check_index_op(
    env: &mut TypeEnv,
    inputs: &crate::infer::CheckInputs<'_>,
    id: ExprId,
    recv_ty: TypeId,
    idx_ty: TypeId,
    span: Span,
) -> TypeId {
    let interner = inputs.interner;
    let atoms_r = extract_atoms(&mut env.arena, recv_ty);
    let raw_pure = without_atoms(&mut env.arena, recv_ty);
    if raw_pure == env.arena.never {
        return atoms_r;
    }
    let pure_r = crate::remap::join_morphism_union(&mut env.arena, raw_pure).unwrap_or(raw_pure);

    if let Some(elem_ty) = try_index_tuple_const(&mut env.arena, pure_r, idx_ty) {
        let atoms_i = extract_atoms(&mut env.arena, idx_ty);
        let bub = merge_operand_atoms(&mut env.arena, env.errs_sym, &[atoms_r, atoms_i]);
        env.coll_ops.insert(id, CollectionOp::ArrayGet);
        return env.arena.union([elem_ty, bub]);
    }

    let Some(cop) = index_coll_op(&env.arena, pure_r) else {
        if recv_ty == env.arena.any {
            env.coll_ops.insert(id, CollectionOp::ArrayGet);
            let atoms_i = extract_atoms(&mut env.arena, idx_ty);
            let bub = merge_operand_atoms(&mut env.arena, env.errs_sym, &[atoms_r, atoms_i]);
            return env.arena.union([env.arena.any, env.out_of_bounds_ty, bub]);
        }
        emit_invalid_op(
            env,
            interner,
            span,
            "[]",
            &[pure_r, idx_ty],
            "indexing requires an array, `Bytes`, `Range`, `Map`, `Set`, or morphism",
        );
        return env.arena.union([env.arena.never, atoms_r]);
    };
    env.coll_ops.insert(id, cop);

    // Keyed maps/sets preserve data-atom keys verbatim; integer-indexed carriers bubble index atoms.
    let (bubbled, key_ty) = if matches!(cop, CollectionOp::MapGet | CollectionOp::SetGet) {
        (atoms_r, idx_ty)
    } else {
        let atoms_i = extract_atoms(&mut env.arena, idx_ty);
        let pure_i = without_atoms(&mut env.arena, idx_ty);
        let bub = merge_operand_atoms(&mut env.arena, env.errs_sym, &[atoms_r, atoms_i]);
        if pure_i == env.arena.never {
            return bub;
        }
        (bub, pure_i)
    };

    let const_outcome = if cop == CollectionOp::MapGet
        && let Some(zed_syntax::ast::Expr::Index { receiver, index }) = inputs.ast.expr(id)
    {
        map_guarantee::try_lookup_const_map(env, inputs, *receiver, Some(*index), key_ty)
    } else {
        None
    };
    let outcome = const_outcome.unwrap_or_else(|| classify_lookup(&mut env.arena, pure_r, key_ty));
    let core = resolve_lookup_outcome(env, interner, cop, pure_r, key_ty, outcome, span);
    with_atoms(&mut env.arena, core, bubbled)
}

fn resolve_lookup_outcome(
    env: &mut TypeEnv,
    interner: &Interner,
    cop: CollectionOp,
    pure_r: TypeId,
    key_ty: TypeId,
    outcome: LookupOutcome,
    span: Span,
) -> TypeId {
    match outcome {
        LookupOutcome::Total(val_ty) => val_ty,
        LookupOutcome::Fallible { val, miss } => {
            let miss_ty = miss_atom_ty(env, miss);
            env.arena.union([val, miss_ty])
        }
        LookupOutcome::AlwaysMiss => {
            if !crate::coll_seq::index_carrier_compatible(&env.arena, pure_r, key_ty) {
                emit_invalid_op(
                    env,
                    interner,
                    span,
                    "[]",
                    &[pure_r, key_ty],
                    "index type is incompatible with collection key domain",
                );
                env.arena.never
            } else {
                miss_atom_ty(env, default_miss_kind(cop))
            }
        }
        LookupOutcome::InvalidReceiver => env.arena.never,
    }
}

/// Checks `key in coll` / `key not in coll` on `Map`, `Morphism`, `Set`, and `Range`.
pub(crate) fn check_in_op(
    env: &mut TypeEnv,
    interner: &Interner,
    id: ExprId,
    negated: bool,
    key_ty: TypeId,
    coll_ty: TypeId,
    span: Span,
) -> TypeId {
    let op_str = if negated { "not in" } else { "in" };
    let bool_ty = env.arena.bool_ty;
    let atoms_r = extract_atoms(&mut env.arena, coll_ty);
    let raw_pure = without_atoms(&mut env.arena, coll_ty);
    let pure_r = crate::remap::join_morphism_union(&mut env.arena, raw_pure).unwrap_or(raw_pure);
    if pure_r == env.arena.never {
        return atoms_r;
    }
    if pure_r == env.interval_set_ty {
        return crate::interval_set::check_interval_set_in_op(
            env, interner, id, negated, key_ty, atoms_r, span,
        );
    }
    let cop = match env.arena.get(pure_r) {
        Some(TypeNode::Morphism { .. } | TypeNode::BiMap { .. }) if negated => {
            CollectionOp::MapNotContains
        }
        Some(TypeNode::Morphism { .. } | TypeNode::BiMap { .. }) => CollectionOp::MapContains,
        Some(TypeNode::Set(_)) if negated => CollectionOp::SetNotContains,
        Some(TypeNode::Set(_)) => CollectionOp::SetContains,
        Some(TypeNode::Array { .. }) if negated => CollectionOp::ArrayNotContains,
        Some(TypeNode::Array { .. }) => CollectionOp::ArrayContains,
        Some(TypeNode::Bytes) if negated => CollectionOp::BytesNotContains,
        Some(TypeNode::Bytes) => CollectionOp::BytesContains,
        Some(TypeNode::Range { .. }) => {
            let atoms_k = extract_atoms(&mut env.arena, key_ty);
            let pure_k = without_atoms(&mut env.arena, key_ty);
            if pure_k != env.arena.never
                && !is_subtype(&env.arena, pure_k, env.arena.int_ty).unwrap_or(false)
            {
                emit_invalid_op(
                    env,
                    interner,
                    span,
                    op_str,
                    &[pure_k, pure_r],
                    "range membership requires an integer key",
                );
            }
            let range_op = if negated {
                CollectionOp::RangeNotContains
            } else {
                CollectionOp::RangeContains
            };
            env.coll_ops.insert(id, range_op);
            let bub = merge_operand_atoms(&mut env.arena, env.errs_sym, &[atoms_r, atoms_k]);
            return if pure_k == env.arena.never {
                bub
            } else {
                with_atoms(&mut env.arena, bool_ty, bub)
            };
        }
        _ => {
            emit_invalid_op(
                env,
                interner,
                span,
                op_str,
                &[key_ty, pure_r],
                "`in` / `not in` requires a `Map`, `Set`, `Range`, or morphism on the right-hand side",
            );
            return bool_ty;
        }
    };
    env.coll_ops.insert(id, cop);
    with_atoms(&mut env.arena, bool_ty, atoms_r)
}

pub(super) fn emit_invalid_op(
    env: &mut TypeEnv,
    interner: &Interner,
    span: Span,
    op: &str,
    tys: &[TypeId],
    msg: &str,
) {
    let d = invalid_op_diag(&env.arena, interner, span, op, tys, msg);
    push_constrained_diag(env, interner, d);
}

pub(crate) fn miss_atom_ty(env: &TypeEnv, kind: MissAtomKind) -> TypeId {
    match kind {
        MissAtomKind::OutOfBounds => env.out_of_bounds_ty,
        MissAtomKind::NotFound => env.not_found_ty,
    }
}

const fn default_miss_kind(op: CollectionOp) -> MissAtomKind {
    if matches!(
        op,
        CollectionOp::ArrayGet | CollectionOp::BytesGet | CollectionOp::RangeGet
    ) {
        MissAtomKind::OutOfBounds
    } else {
        MissAtomKind::NotFound
    }
}

fn index_coll_op(arena: &zed_types::TypeArena, recv_ty: TypeId) -> Option<CollectionOp> {
    match arena.get(recv_ty)? {
        TypeNode::Array { .. } => Some(CollectionOp::ArrayGet),
        TypeNode::Bytes => Some(CollectionOp::BytesGet),
        TypeNode::Range { .. } => Some(CollectionOp::RangeGet),
        TypeNode::Morphism { .. } | TypeNode::BiMap { .. } => Some(CollectionOp::MapGet),
        TypeNode::Set(_) => Some(CollectionOp::SetGet),
        _ => None,
    }
}
