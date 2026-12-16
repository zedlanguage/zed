//! Wave Q2 collection witness searches, uniqueness, extrema, bounded `topK`/`bottomK`,
//! non-empty/singleton narrowing, and stubbed reducers (`.fold`, `.foldr`, `.reduce`,
//! `.toArray`) (`design/03-03 §3.4.1`).

#![forbid(unsafe_code)]

mod methods;

use zed_domains::Bound;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId};
use zed_types::{TypeArena, TypeId, TypeNode, extract_atoms, without_atoms};

use self::methods::{
    check_extrema_by, check_find_map, check_foldr_method, check_pred_search, check_reduce_method,
    check_top_bottom_k,
};
use crate::calls::ResolvedCallArg;
use crate::coll_ops::{CollectionOp, check_key_type};
use crate::coll_seq::require_finite;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::order::{bytes_shape, extract_order_coll_shape};
use crate::remap::CollShape;

/// Key-extraction strategy for a normalized collection carrier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CollKeyKind {
    /// Positional index `0..len` (`Array`, `Bytes`).
    Index,
    /// Canonical map keys via `MapKeys` (`Map`/`Morphism`).
    MapKeys,
    /// Self-keyed values `k == v` (`Set`, `Range`).
    SelfVal,
}

/// Wave Q2 collection search, extrema, bounded selection, and reducer operation kinds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SearchKind {
    Find,
    FindLast,
    FindAny,
    FindKey,
    FindEntry,
    FindMap,
    Only,
    OnlyPred,
    Min,
    Max,
    MinBy,
    MaxBy,
    MinMax,
    ArgMin,
    ArgMax,
    TopK,
    BottomK,
    Foldr,
    Reduce2,
    Reduce1,
    ToArray,
}

/// Checked Wave Q2 collection operation payload stored in [`CollectionOp::CollSearch`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CollSearchOp {
    pub(crate) kind: SearchKind,
    pub(crate) two_arg: bool,
    pub(crate) key_kind: CollKeyKind,
    pub(crate) has_by: bool,
}

impl CollSearchOp {
    pub(crate) const fn new(
        kind: SearchKind,
        two_arg: bool,
        key_kind: CollKeyKind,
        has_by: bool,
    ) -> Self {
        Self {
            kind,
            two_arg,
            key_kind,
            has_by,
        }
    }
}

/// Returns `(provably_non_empty, provably_singleton)` for a pure collection type.
#[must_use]
pub(crate) fn coll_non_empty_and_singleton(
    arena: &TypeArena,
    pure_r: TypeId,
    shape: CollShape,
) -> (bool, bool) {
    match arena.get(pure_r) {
        Some(TypeNode::Array { len: Some(d), .. }) => {
            let non_empty = matches!(d.interval().lo(), Some(Bound::Finite(l)) if *l >= Int::one());
            let singleton = d
                .interval()
                .as_singleton()
                .is_some_and(|v| *v == Int::one());
            (non_empty, singleton)
        }
        Some(TypeNode::Morphism { guarantee, .. }) => (*guarantee != arena.never, false),
        Some(TypeNode::Union(members)) if !members.is_empty() => {
            let mut all_ne = true;
            let mut all_sg = true;
            for &m in members {
                let (ne, sg) = coll_non_empty_and_singleton(arena, m, shape);
                all_ne &= ne;
                all_sg &= sg;
            }
            (all_ne, all_sg)
        }
        _ => (shape.guarantee != arena.never, false),
    }
}

/// Extracts `(shape, key_kind)` for `Array`, `Map`/`Morphism`, `Set`, `Range`, or `Bytes`.
pub(crate) fn extract_search_coll_shape(
    arena: &mut TypeArena,
    pure_r: TypeId,
) -> Option<(CollShape, CollKeyKind)> {
    if matches!(arena.get(pure_r), Some(TypeNode::Bytes)) {
        return Some((bytes_shape(arena), CollKeyKind::Index));
    }
    let shape = extract_order_coll_shape(arena, pure_r)?;
    let key_kind = if shape.is_array {
        CollKeyKind::Index
    } else if shape.is_set || matches!(arena.get(pure_r), Some(TypeNode::Range { .. })) {
        CollKeyKind::SelfVal
    } else {
        CollKeyKind::MapKeys
    };
    Some((shape, key_kind))
}

/// Checks zero-arg Wave Q2 properties (`.only`, `.min`, `.max`, `.minMax`, `.toArray`).
pub(crate) fn try_check_search_coll_field(
    env: &mut TypeEnv,
    interner: &Interner,
    id: ExprId,
    field: SymId,
    recv_ty: TypeId,
    span: Span,
) -> Option<TypeId> {
    let fname = interner.resolve(field)?;
    if !matches!(fname, "only" | "min" | "max" | "minMax" | "toArray") {
        return None;
    }
    let atoms_r = extract_atoms(&mut env.arena, recv_ty);
    let pure_r = without_atoms(&mut env.arena, recv_ty);
    let (shape, key_kind) = extract_search_coll_shape(&mut env.arena, pure_r)?;
    require_finite(env, interner, fname, pure_r, span);
    let (non_empty, singleton) = coll_non_empty_and_singleton(&env.arena, pure_r, shape);
    let (kind, res) = match fname {
        "only" => {
            let ty = if singleton {
                shape.val
            } else {
                env.arena
                    .union([shape.val, env.empty_ty, env.remaps.multiple_ty])
            };
            (SearchKind::Only, ty)
        }
        "min" | "max" => {
            let val_pure = without_atoms(&mut env.arena, shape.val);
            check_key_type(env, interner, val_pure, span);
            let ty = if non_empty {
                shape.val
            } else {
                env.arena.union([shape.val, env.empty_ty])
            };
            let k = if fname == "min" {
                SearchKind::Min
            } else {
                SearchKind::Max
            };
            (k, ty)
        }
        "minMax" => {
            let val_pure = without_atoms(&mut env.arena, shape.val);
            check_key_type(env, interner, val_pure, span);
            let pair = env.arena.tuple([shape.val, shape.val]);
            let ty = if non_empty {
                pair
            } else {
                env.arena.union([pair, env.empty_ty])
            };
            (SearchKind::MinMax, ty)
        }
        _ => {
            let arr_ty = match env.arena.get(pure_r).cloned() {
                Some(TypeNode::Array { elem, len: Some(d) }) => env.arena.array_len(elem, d),
                _ => env.arena.array(shape.val),
            };
            (SearchKind::ToArray, arr_ty)
        }
    };
    let cop = CollectionOp::CollSearch(CollSearchOp::new(kind, false, key_kind, false));
    env.coll_ops.insert(id, cop);
    env.resolved_builtin_spans.insert(span);
    Some(wrap_atoms(&mut env.arena, res, atoms_r))
}

/// Checks Wave Q2 methods (witness searches, uniqueness, extrema, `topK`/`bottomK`,
/// `.fold`, `.foldr`, `.reduce`, and 0-arg `.only`/`.min`/`.max`/`.minMax`/`.toArray`).
pub(crate) fn try_check_search_coll_method(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    method: SymId,
    args: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let mname = inputs.interner.resolve(method)?;
    let recv = args.first()?;
    let rest = &args[1..];
    match mname {
        "only" | "min" | "max" | "minMax" | "toArray" if rest.is_empty() => {
            try_check_search_coll_field(env, inputs.interner, call_id, method, recv.ty, span)
        }
        "find" => check_pred_search(env, inputs.interner, call_id, "find", recv.ty, rest, span),
        "findLast" => check_pred_search(
            env,
            inputs.interner,
            call_id,
            "findLast",
            recv.ty,
            rest,
            span,
        ),
        "findAny" => check_pred_search(
            env,
            inputs.interner,
            call_id,
            "findAny",
            recv.ty,
            rest,
            span,
        ),
        "findKey" => check_pred_search(
            env,
            inputs.interner,
            call_id,
            "findKey",
            recv.ty,
            rest,
            span,
        ),
        "findEntry" => check_pred_search(
            env,
            inputs.interner,
            call_id,
            "findEntry",
            recv.ty,
            rest,
            span,
        ),
        "only" => check_pred_search(env, inputs.interner, call_id, "only", recv.ty, rest, span),
        "findMap" => check_find_map(env, inputs.interner, call_id, recv.ty, rest, span),
        "minBy" => check_extrema_by(env, inputs.interner, call_id, "minBy", recv.ty, rest, span),
        "maxBy" => check_extrema_by(env, inputs.interner, call_id, "maxBy", recv.ty, rest, span),
        "argMin" => check_extrema_by(env, inputs.interner, call_id, "argMin", recv.ty, rest, span),
        "argMax" => check_extrema_by(env, inputs.interner, call_id, "argMax", recv.ty, rest, span),
        "topK" => check_top_bottom_k(env, inputs.interner, call_id, "topK", recv.ty, rest, span),
        "bottomK" => check_top_bottom_k(
            env,
            inputs.interner,
            call_id,
            "bottomK",
            recv.ty,
            rest,
            span,
        ),
        "fold" => crate::coll_corpus::check_foldl_like_method(
            env,
            inputs.interner,
            call_id,
            "fold",
            recv.ty,
            rest,
            span,
        ),
        "foldr" => check_foldr_method(env, inputs.interner, call_id, recv.ty, rest, span),
        "reduce" => check_reduce_method(env, inputs.interner, call_id, recv.ty, rest, span),
        _ => None,
    }
}

/// Bidirectional expected callback parameter types for Wave Q2 methods.
pub(crate) fn expected_search_method_param_types(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    method: SymId,
    recv_ty: Option<TypeId>,
    args: &[CallArg],
) -> Option<Vec<TypeId>> {
    let mname = inputs.interner.resolve(method)?;
    let pure = without_atoms(&mut env.arena, recv_ty?);
    let (shape, _) = extract_search_coll_shape(&mut env.arena, pure)?;
    let any = env.arena.any;
    match (mname, args.len()) {
        ("find" | "findLast" | "findAny" | "findKey" | "findEntry" | "only", 1) => {
            Some(vec![cb_fn_ty(
                env,
                inputs.ast,
                args,
                0,
                shape,
                env.arena.bool_ty,
            )])
        }
        ("findMap" | "minBy" | "maxBy" | "argMin" | "argMax", 1) => {
            Some(vec![cb_fn_ty(env, inputs.ast, args, 0, shape, any)])
        }
        ("topK" | "bottomK", 2) => Some(vec![
            env.arena.int_ty,
            cb_fn_ty(env, inputs.ast, args, 1, shape, any),
        ]),
        ("fold", 2) => {
            let acc_ty = crate::coll_corpus::peek_init_arg_type(env, inputs, args[0].value);
            Some(vec![any, env.arena.func([acc_ty, shape.val], any)])
        }
        ("foldr", 2) => {
            let acc_ty = crate::coll_corpus::peek_init_arg_type(env, inputs, args[0].value);
            Some(vec![any, env.arena.func([shape.val, acc_ty], any)])
        }
        ("reduce", 2) => {
            let acc_ty = crate::coll_corpus::peek_init_arg_type(env, inputs, args[1].value);
            Some(vec![env.arena.func([acc_ty, shape.val], any), any])
        }
        ("reduce", 1) => {
            let acc_ty = widen_reduce_acc(&env.arena, shape.val);
            Some(vec![env.arena.func([acc_ty, shape.val], any)])
        }
        _ => None,
    }
}

fn cb_fn_ty(
    env: &mut TypeEnv,
    ast: &AstArena,
    args: &[CallArg],
    slot: usize,
    shape: CollShape,
    ret_ty: TypeId,
) -> TypeId {
    let two_arg = args.get(slot).and_then(|a| a.value).is_some_and(
        |e| matches!(ast.expr(e), Some(Expr::Lambda { params, .. }) if params.len() == 2),
    );
    if two_arg {
        env.arena.func([shape.permission, shape.val], ret_ty)
    } else {
        env.arena.func([shape.val], ret_ty)
    }
}

pub(super) fn wrap_atoms(arena: &mut TypeArena, core: TypeId, atoms: TypeId) -> TypeId {
    if atoms == arena.never {
        core
    } else {
        arena.union([core, atoms])
    }
}

fn widen_reduce_acc(arena: &TypeArena, ty: TypeId) -> TypeId {
    let candidates = [
        arena.int_ty,
        arena.f64_ty,
        arena.f32_ty,
        arena.rat_ty,
        arena.str_ty,
        arena.bool_ty,
    ];
    for base in candidates {
        if zed_types::is_subtype(arena, ty, base).unwrap_or(false) {
            return base;
        }
    }
    ty
}
