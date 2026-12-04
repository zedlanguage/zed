//! Collection constructors (`Map`, `Set`, `Bytes`), indexing miss-atom law,
//! membership (`in` / `not in`), float-key NaN exclusion, and `finite()`
//! enforcement for `zed-check`.

use zed_domains::Interval;
use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::{BinOp, ExprId};
use zed_types::coll_rules::is_valid_key_type_declared_fields;
use zed_types::{
    KeyValidity, LookupOutcome, MissAtomKind, TypeId, TypeNode, classify_lookup, extract_atoms,
    is_finite_collection, is_subtype, is_valid_key_type, project_tuple_elem, without_atoms,
};

use crate::atom_bubble::merge_operand_atoms;
use crate::calls::ResolvedCallArg;
use crate::diag::{
    E_TYPE_MISMATCH, MismatchDiag, invalid_key_type_diag, invalid_op_diag, non_finite_op_diag,
    type_mismatch_diag,
};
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
    RangeGet,
    RangeLen,
    RangeContains,
    RangeNotContains,
    RangeSlice,
    SeqMake,
    SeqConcat,
    SeqRangeSummary,
}

/// Returns `true` when `name` is one of the built-in polymorphic collection
/// constructor names (`Map`, `Set`, `Bytes`, `Seq`).
#[must_use]
pub(crate) fn is_builtin_coll_ctor_name(name: &str) -> bool {
    matches!(name, "Map" | "Set" | "Bytes" | "Seq")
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
        if !is_finite_collection(&env.arena, ty) {
            let diag = non_finite_op_diag(&env.arena, interner, span, op.as_str(), ty);
            push_constrained_diag(env, interner, diag);
        }
    }
}

fn with_atoms(arena: &mut zed_types::TypeArena, base: TypeId, atoms: TypeId) -> TypeId {
    if atoms == arena.never {
        base
    } else {
        arena.union([base, atoms])
    }
}

/// Checks a built-in collection constructor call `Map(...)`, `Set(...)`, or `Bytes(...)`.
pub(crate) fn check_coll_ctor(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    callee_span: Span,
    name: &str,
    args: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    env.resolved_builtin_spans.insert(callee_span);
    env.resolved_builtin_spans.insert(span);
    match name {
        "Map" => check_map_ctor(env, interner, call_id, args, span),
        "Set" => check_set_ctor(env, interner, call_id, args, span),
        "Bytes" => check_bytes_ctor(env, interner, call_id, args),
        "Seq" => check_seq_ctor(env, call_id, args),
        _ => env.arena.never,
    }
}

fn check_seq_ctor(env: &mut TypeEnv, call_id: ExprId, args: &[ResolvedCallArg]) -> TypeId {
    let elem_ty = env.arena.union(args.iter().map(|a| a.ty));
    env.coll_ops.insert(call_id, CollectionOp::SeqMake);
    if args.len() <= 1 {
        env.orders
            .set_expr_fact(call_id, crate::order::SeqOrderFact::Trivial);
    }
    env.arena.array_exact_len(elem_ty, args.len())
}

fn check_map_ctor(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    args: &[ResolvedCallArg],
    _span: Span,
) -> TypeId {
    let pair_any = env.arena.tuple([env.arena.any, env.arena.any]);
    let mut keys = Vec::with_capacity(args.len());
    let mut vals = Vec::with_capacity(args.len());
    let mut atoms = Vec::new();
    for arg in args {
        let a = extract_atoms(&mut env.arena, arg.ty);
        if a != env.arena.never {
            atoms.push(a);
        }
        let pure = without_atoms(&mut env.arena, arg.ty);
        if pure == env.arena.never {
            continue;
        }
        if is_subtype(&env.arena, pure, pair_any).unwrap_or(false) {
            let k = project_tuple_elem(&mut env.arena, pure, 2, 0);
            let v = project_tuple_elem(&mut env.arena, pure, 2, 1);
            check_key_type(env, interner, k, arg.span);
            keys.push(k);
            vals.push(v);
        } else {
            let d = invalid_op_diag(
                &env.arena,
                interner,
                arg.span,
                "Map",
                &[pure],
                "`Map(...)` entries must be `(key, value)` 2-tuples",
            );
            push_constrained_diag(env, interner, d);
        }
    }
    env.coll_ops.insert(call_id, CollectionOp::MapMake);
    let k_ty = env.arena.union(keys);
    let v_ty = env.arena.union(vals);
    let map_ty = env.arena.map(k_ty, v_ty);
    let bubbled = merge_operand_atoms(&mut env.arena, env.errs_sym, &atoms);
    with_atoms(&mut env.arena, map_ty, bubbled)
}

fn check_set_ctor(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    args: &[ResolvedCallArg],
    _span: Span,
) -> TypeId {
    let mut elems = Vec::with_capacity(args.len());
    for arg in args {
        check_key_type(env, interner, arg.ty, arg.span);
        elems.push(arg.ty);
    }
    env.coll_ops.insert(call_id, CollectionOp::SetMake);
    let elem_ty = env.arena.union(elems);
    env.arena.set(elem_ty)
}

fn check_bytes_ctor(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    args: &[ResolvedCallArg],
) -> TypeId {
    let byte_ty = env.arena.int_interval(Interval::from_i64(0, 255));
    let mut atoms = Vec::new();
    for arg in args {
        let a = extract_atoms(&mut env.arena, arg.ty);
        if a != env.arena.never {
            atoms.push(a);
        }
        let pure = without_atoms(&mut env.arena, arg.ty);
        if pure != env.arena.never && !is_subtype(&env.arena, pure, byte_ty).unwrap_or(false) {
            let d = type_mismatch_diag(
                &env.arena,
                interner,
                MismatchDiag {
                    code: E_TYPE_MISMATCH,
                    span: arg.span,
                    expected: byte_ty,
                    found: pure,
                    context: "`Bytes(...)` element must be in `0..=255`",
                    expected_span: None,
                    repairs: Vec::new(),
                },
            );
            push_constrained_diag(env, interner, d);
        }
    }
    env.coll_ops.insert(call_id, CollectionOp::BytesMake);
    let bubbled = merge_operand_atoms(&mut env.arena, env.errs_sym, &atoms);
    let bytes_ty = env.arena.bytes_ty;
    with_atoms(&mut env.arena, bytes_ty, bubbled)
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
    interner: &Interner,
    id: ExprId,
    recv_ty: TypeId,
    idx_ty: TypeId,
    span: Span,
) -> TypeId {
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
        let d = invalid_op_diag(
            &env.arena,
            interner,
            span,
            "[]",
            &[pure_r, idx_ty],
            "indexing requires an array, `Bytes`, `Range`, `Map`, `Set`, or morphism",
        );
        push_constrained_diag(env, interner, d);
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

    let outcome = classify_lookup(&mut env.arena, pure_r, key_ty);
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
                let d = invalid_op_diag(
                    &env.arena,
                    interner,
                    span,
                    "[]",
                    &[pure_r, key_ty],
                    "index type is incompatible with collection key domain",
                );
                push_constrained_diag(env, interner, d);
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
    let pure_r = without_atoms(&mut env.arena, coll_ty);
    if pure_r == env.arena.never {
        return atoms_r;
    }
    let cop = match env.arena.get(pure_r) {
        Some(TypeNode::Morphism { .. }) if negated => CollectionOp::MapNotContains,
        Some(TypeNode::Morphism { .. }) => CollectionOp::MapContains,
        Some(TypeNode::Set(_)) if negated => CollectionOp::SetNotContains,
        Some(TypeNode::Set(_)) => CollectionOp::SetContains,
        Some(TypeNode::Range { .. }) => {
            let atoms_k = extract_atoms(&mut env.arena, key_ty);
            let pure_k = without_atoms(&mut env.arena, key_ty);
            if pure_k != env.arena.never
                && !is_subtype(&env.arena, pure_k, env.arena.int_ty).unwrap_or(false)
            {
                let d = invalid_op_diag(
                    &env.arena,
                    interner,
                    span,
                    op_str,
                    &[pure_k, pure_r],
                    "range membership requires an integer key",
                );
                push_constrained_diag(env, interner, d);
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
            let d = invalid_op_diag(
                &env.arena,
                interner,
                span,
                op_str,
                &[key_ty, pure_r],
                "`in` / `not in` requires a `Map`, `Set`, `Range`, or morphism on the right-hand side",
            );
            push_constrained_diag(env, interner, d);
            return bool_ty;
        }
    };
    env.coll_ops.insert(id, cop);
    with_atoms(&mut env.arena, bool_ty, atoms_r)
}

pub(crate) fn miss_atom_ty(env: &TypeEnv, kind: MissAtomKind) -> TypeId {
    match kind {
        MissAtomKind::OutOfBounds => env.out_of_bounds_ty,
        MissAtomKind::NotFound => env.not_found_ty,
    }
}

const fn default_miss_kind(op: CollectionOp) -> MissAtomKind {
    match op {
        CollectionOp::ArrayGet | CollectionOp::BytesGet | CollectionOp::RangeGet => {
            MissAtomKind::OutOfBounds
        }
        _ => MissAtomKind::NotFound,
    }
}

fn index_coll_op(arena: &zed_types::TypeArena, recv_ty: TypeId) -> Option<CollectionOp> {
    match arena.get(recv_ty)? {
        TypeNode::Array { .. } => Some(CollectionOp::ArrayGet),
        TypeNode::Bytes => Some(CollectionOp::BytesGet),
        TypeNode::Range { .. } => Some(CollectionOp::RangeGet),
        TypeNode::Morphism { .. } => Some(CollectionOp::MapGet),
        TypeNode::Set(_) => Some(CollectionOp::SetGet),
        _ => None,
    }
}
