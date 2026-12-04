//! Iterative multi-level `discardTopDown` typing, heterogeneous-union non-array
//! family decomposition, and `#boundary` key-widening (`V | K`) helpers.

use zed_hash::FastHashSet;
use zed_types::{Carrier, TypeArena, TypeId, TypeNode, is_disjoint, without_atom_tag};
use zed_zir::EmptyLevelPolicy;

use crate::env::TypeEnv;
use crate::remap::{CollShape, extract_collection_shape, wrap_atoms};

struct ChildFamilySplit {
    family: Option<CollShape>,
    non_family: Vec<TypeId>,
    opaque_family: bool,
}

struct TopDownLevel {
    shape: CollShape,
    non_family: Vec<TypeId>,
    opaque_family: bool,
}

fn carriers_include_non_array_family(arena: &TypeArena, ty: TypeId) -> bool {
    let cs = arena.carriers(ty);
    cs.contains(Carrier::Map) || cs.contains(Carrier::Set) || cs.contains(Carrier::Range)
}

/// Decomposes a child value type into its joined non-array descendable family
/// arms (`Morphism`, `Set`, `Range`), its non-family leaf arms (scalars, arrays,
/// tuples, records, atoms), and whether any opaque arm (`Any`/`Neg`/`Inter`/`Diff`)
/// could dynamically hold a non-array family at runtime.
fn split_non_array_family_arms(arena: &mut TypeArena, ty: TypeId) -> ChildFamilySplit {
    let mut visited: FastHashSet<TypeId> = FastHashSet::default();
    let mut stack = vec![ty];
    let (mut gs, mut ps, mut vs) = (Vec::new(), Vec::new(), Vec::new());
    let mut all_finite = true;
    let mut non_family = Vec::new();
    let mut opaque_family = false;

    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        match arena.get(cur).cloned() {
            Some(TypeNode::Union(arms)) => stack.extend(arms.into_iter().rev()),
            Some(TypeNode::Mu { .. }) => {
                if let Some(unfolded) = arena.unfolded_mu(cur) {
                    stack.push(unfolded);
                } else {
                    non_family.push(cur);
                }
            }
            Some(TypeNode::Morphism {
                guarantee,
                permission,
                val,
                finite,
            }) => {
                gs.push(guarantee);
                ps.push(permission);
                vs.push(val);
                all_finite &= finite;
            }
            Some(TypeNode::Set(elem)) => {
                gs.push(arena.never);
                ps.push(elem);
                vs.push(elem);
            }
            Some(TypeNode::Range { elem, finite }) => {
                gs.push(elem);
                ps.push(elem);
                vs.push(elem);
                all_finite &= finite;
            }
            Some(TypeNode::Any | TypeNode::Neg(_) | TypeNode::Inter(_) | TypeNode::Diff(_, _)) => {
                if carriers_include_non_array_family(arena, cur) {
                    opaque_family = true;
                }
                non_family.push(cur);
            }
            Some(TypeNode::Never) | None => {}
            Some(_) => non_family.push(cur),
        }
    }

    let family = (!ps.is_empty()).then(|| CollShape {
        guarantee: arena.inter(gs),
        permission: arena.union(ps),
        val: arena.union(vs),
        finite: all_finite,
        is_array: false,
        is_set: false,
    });
    ChildFamilySplit {
        family,
        non_family,
        opaque_family,
    }
}

fn collect_top_down_levels(arena: &mut TypeArena, outer: CollShape) -> Vec<TopDownLevel> {
    let mut levels = Vec::new();
    let mut seen: FastHashSet<TypeId> = FastHashSet::default();
    let mut cur = outer;
    loop {
        let split = split_non_array_family_arms(arena, cur.val);
        let Some(next) = split.family else {
            levels.push(TopDownLevel {
                shape: cur,
                non_family: split.non_family,
                opaque_family: split.opaque_family,
            });
            break;
        };
        if !seen.insert(cur.val) {
            let mut leaves = split.non_family;
            leaves.push(cur.val);
            levels.push(TopDownLevel {
                shape: cur,
                non_family: leaves,
                opaque_family: true,
            });
            break;
        }
        levels.push(TopDownLevel {
            shape: cur,
            non_family: split.non_family,
            opaque_family: split.opaque_family,
        });
        cur = next;
    }
    levels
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
/// callback across all nested non-array family depths (including heterogeneous
/// unions such as `int | Map(int, int)` and `Range(int) | #err`):
/// `td_key_ty = K_0 | (K_0, K_1) | (K_0, K_1, K_2) | ...`,
/// `td_val_ty = V_0 | V_1 | V_2 | ...`.
#[must_use]
pub(crate) fn top_down_input_types(arena: &mut TypeArena, shape: CollShape) -> (TypeId, TypeId) {
    let mut key_prefix = vec![shape.permission];
    let mut key_tys = vec![shape.permission];
    let mut val_tys = vec![shape.val];
    let mut seen: FastHashSet<TypeId> = FastHashSet::default();
    let mut cur = shape.val;
    loop {
        if !seen.insert(cur) {
            key_tys.push(arena.any);
            break;
        }
        let split = split_non_array_family_arms(arena, cur);
        if split.opaque_family {
            key_tys.push(arena.any);
            val_tys.push(arena.any);
        }
        let Some(inner) = split.family else {
            break;
        };
        key_prefix.push(inner.permission);
        key_tys.push(arena.tuple(key_prefix.clone()));
        val_tys.push(inner.val);
        cur = inner.val;
    }
    (arena.union(key_tys), arena.union(val_tys))
}

fn finish_level_val(
    arena: &mut TypeArena,
    mut leaves: Vec<TypeId>,
    child_filtered: Option<TypeId>,
    opaque_family: bool,
) -> TypeId {
    if let Some(cf) = child_filtered {
        leaves.push(cf);
    }
    if opaque_family {
        let any_map = arena.bounded_morphism(arena.never, arena.any, arena.any, false);
        leaves.push(any_map);
    }
    if leaves.is_empty() {
        arena.never
    } else {
        arena.union(leaves)
    }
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
    let mut levels = collect_top_down_levels(&mut env.arena, outer);
    let mut child_filtered: Option<TypeId> = None;
    while let Some(lvl) = levels.pop() {
        let val_ty = finish_level_val(
            &mut env.arena,
            lvl.non_family,
            child_filtered,
            lvl.opaque_family,
        );
        let guarantee = if levels.is_empty() && matches!(policy, EmptyLevelPolicy::PreserveEmpty) {
            lvl.shape.guarantee
        } else {
            env.arena.never
        };
        child_filtered = Some(env.arena.bounded_morphism(
            guarantee,
            lvl.shape.permission,
            val_ty,
            lvl.shape.finite,
        ));
    }
    let filtered = child_filtered.unwrap_or(outer_ty);
    if matches!(policy, EmptyLevelPolicy::DropExplicit) && flag_dropped_atom {
        env.arena
            .union([filtered, env.remaps.empty_level_dropped_ty])
    } else {
        filtered
    }
}

/// Computes the static output type of `discardTopDown(coll, pred)` across all
/// nested non-array family depths (preserving non-family leaf union arms at
/// each level), applying per-level `#boundary` key widening and per-key
/// failure-atom retention.
#[must_use]
pub(crate) fn type_top_down_discard(
    env: &mut TypeEnv,
    pure_r: TypeId,
    pred_atoms: TypeId,
) -> TypeId {
    let Some(outer) = extract_collection_shape(&mut env.arena, pure_r) else {
        return pure_r;
    };
    let mut levels = collect_top_down_levels(&mut env.arena, outer);
    let mut child_filtered: Option<TypeId> = None;
    while let Some(lvl) = levels.pop() {
        let val_ty = finish_level_val(
            &mut env.arena,
            lvl.non_family,
            child_filtered,
            lvl.opaque_family,
        );
        let with_pred = apply_boundary_atom_typing(env, val_ty, lvl.shape.permission, pred_atoms);
        child_filtered = Some(env.arena.bounded_morphism(
            env.arena.never,
            lvl.shape.permission,
            with_pred,
            lvl.shape.finite,
        ));
    }
    child_filtered.unwrap_or(pure_r)
}
