//! Iterative multi-level `discardTopDown` typing, non-array family shape
//! extraction, and `#boundary` key-widening (`V | K`) helpers.

use zed_types::{TypeArena, TypeId, TypeNode, is_disjoint, without_atom_tag};
use zed_zir::EmptyLevelPolicy;

use crate::env::TypeEnv;
use crate::remap::{CollShape, extract_collection_shape, join_morphism_union, wrap_atoms};

/// Extracts normalized family bounds `(L, U, V, finite)` ONLY for genuine
/// non-array families (`Morphism`, `Set`, `Range`, or a union of morphisms),
/// matching runtime `discardTopDown` descent (`PMap`/`PSet`/`Range` only,
/// never descending into positional `Array`/`PVec` values).
#[must_use]
pub(crate) fn extract_non_array_family_shape(
    arena: &mut TypeArena,
    ty: TypeId,
) -> Option<CollShape> {
    let norm = join_morphism_union(arena, ty).unwrap_or(ty);
    match arena.get(norm)? {
        TypeNode::Array { .. } => None,
        _ => extract_collection_shape(arena, norm),
    }
}

/// Applies `#boundary` predicate atom semantics: when `pred_atom_ty` may carry
/// `#boundary`, runtime replaces `#boundary` with the entry key `k: K`, so
/// `#boundary` is stripped from `pred_atom_ty` and `val_ty` widens to `val_ty | key_ty`.
#[must_use]
pub(crate) fn apply_boundary_atom_typing(
    env: &mut TypeEnv,
    val_ty: TypeId,
    key_ty: TypeId,
    pred_atom_ty: TypeId,
) -> TypeId {
    if pred_atom_ty == env.arena.never {
        return val_ty;
    }
    let may_be_boundary =
        !is_disjoint(&env.arena, pred_atom_ty, env.remaps.boundary_any_ty).unwrap_or(false);
    let stripped = without_atom_tag(&mut env.arena, pred_atom_ty, env.remaps.boundary_sym);
    let base = if may_be_boundary {
        env.arena.union([val_ty, key_ty])
    } else {
        val_ty
    };
    wrap_atoms(env, base, stripped)
}

/// Computes exact `(td_key_ty, td_val_ty)` input types for a `discardTopDown`
/// callback across all nested non-array family depths:
/// `td_key_ty = K_0 | (K_0, K_1) | (K_0, K_1, K_2) | ...`,
/// `td_val_ty = V_0 | V_1 | V_2 | ...`.
#[must_use]
pub(crate) fn top_down_input_types(arena: &mut TypeArena, shape: CollShape) -> (TypeId, TypeId) {
    let mut key_prefix = vec![shape.permission];
    let mut key_tys = vec![shape.permission];
    let mut val_tys = vec![shape.val];
    let mut cur = shape.val;
    while let Some(inner) = extract_non_array_family_shape(arena, cur) {
        key_prefix.push(inner.permission);
        key_tys.push(arena.tuple(key_prefix.clone()));
        val_tys.push(inner.val);
        if inner.val == cur {
            break;
        }
        cur = inner.val;
    }
    (arena.union(key_tys), arena.union(val_tys))
}

/// Iteratively computes the filtered type of a nested family across all
/// non-array child depths `>= 2` under [`EmptyLevelPolicy`].
#[must_use]
pub(crate) fn type_empty_level_filter_inner(
    env: &mut TypeEnv,
    outer_ty: TypeId,
    policy: EmptyLevelPolicy,
    flag_dropped_atom: bool,
) -> TypeId {
    let Some(outer) = extract_collection_shape(&mut env.arena, outer_ty) else {
        return outer_ty;
    };
    let mut inner_levels: Vec<CollShape> = Vec::new();
    let mut cur = outer.val;
    while let Some(inner) = extract_non_array_family_shape(&mut env.arena, cur) {
        inner_levels.push(inner);
        if inner.val == cur {
            break;
        }
        cur = inner.val;
    }
    let mut inner_ty = cur;
    while let Some(sh) = inner_levels.pop() {
        inner_ty = env
            .arena
            .bounded_morphism(env.arena.never, sh.permission, inner_ty, sh.finite);
    }
    let outer_guarantee = match policy {
        EmptyLevelPolicy::PreserveEmpty => outer.guarantee,
        EmptyLevelPolicy::DropExplicit => env.arena.never,
    };
    let filtered =
        env.arena
            .bounded_morphism(outer_guarantee, outer.permission, inner_ty, outer.finite);
    if matches!(policy, EmptyLevelPolicy::DropExplicit) && flag_dropped_atom {
        env.arena
            .union([filtered, env.remaps.empty_level_dropped_ty])
    } else {
        filtered
    }
}

/// Computes the static output type of `discardTopDown(coll, pred)` across all
/// nested non-array family depths, applying per-level `#boundary` key widening
/// and per-key failure-atom retention.
#[must_use]
pub(crate) fn type_top_down_discard(
    env: &mut TypeEnv,
    pure_r: TypeId,
    pred_atoms: TypeId,
) -> TypeId {
    let Some(outer) = extract_collection_shape(&mut env.arena, pure_r) else {
        return pure_r;
    };
    let mut levels = vec![outer];
    let mut cur = outer.val;
    while let Some(sh) = extract_non_array_family_shape(&mut env.arena, cur) {
        levels.push(sh);
        if sh.val == cur {
            break;
        }
        cur = sh.val;
    }
    let mut out = cur;
    while let Some(sh) = levels.pop() {
        out = apply_boundary_atom_typing(env, out, sh.permission, pred_atoms);
        out = env
            .arena
            .bounded_morphism(env.arena.never, sh.permission, out, sh.finite);
    }
    out
}
