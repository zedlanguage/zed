//! Keyed `.group` typing, nested morphism inference (`(K1 -> K2 -> V)` /
//! `Map(K', Map(K, V))`), `classes(links)` connected-component partition typing,
//! level-name propagation (`§6.3`), and calculus-register `as`/`into` elaboration
//! (`R3-02a`).

use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_types::{TypeArena, TypeId, TypeNode, extract_atoms, without_atoms};
use zed_zir::{EmptyLevelPolicy, LineageTransform, ZirClassesMode};

use crate::calls::ResolvedCallArg;
use crate::coll_ops::check_key_type;
use crate::coll_seq::{expect_arity, require_finite};
use crate::diag::invalid_op_diag;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::remap::{
    CallbackInput, CollShape, RemapOpKind, RemapPlan, build_widen_certificate,
    check_remap_callback, extract_collection_shape, wrap_atoms,
};
use crate::witness::type_to_key_domain;

pub use crate::group_as_into::{
    AsIntoClause, CheckedAsInto, IntoKeyLevel, check_as_into_source, parse_as_into_clause,
};

/// Single key level extracted from a nested morphism type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MorphismLevel {
    /// Statically guaranteed key domain `L`.
    pub guarantee: TypeId,
    /// Statically permitted key domain `U`.
    pub permission: TypeId,
    /// Whether this level's key domain is statically known finite.
    pub finite: bool,
}

/// Source of a level or leaf name for `01-set-theoretic-types.md §6.3` propagation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LevelNameSource {
    /// Explicitly written `name: expr` (never renamed).
    Explicit(String),
    /// Bare source level or `as` binder name.
    SourceBinder(String),
    /// Unnamed derived expression (`"_"`).
    Unnamed,
    /// Operator reduction `k >< op` (mapped through Zed's fixed operator word table).
    ReductionOp {
        /// Operator spelling (e.g. `"+"`, `"*"`, `"++"`).
        op: String,
        /// Optional existing leaf name.
        leaf: Option<String>,
    },
    /// Named function reduction `k >< f`.
    NamedReducer {
        /// Function name.
        name: String,
        /// Optional existing leaf name.
        leaf: Option<String>,
    },
}

/// Constructs a nested morphism type `(L_0 .. U_0) -> (L_1 .. U_1) -> ... -> leaf`
/// from outermost level to innermost level.
#[must_use]
pub fn infer_nested_morphism(
    arena: &mut TypeArena,
    levels: &[(TypeId, TypeId)],
    leaf: TypeId,
    finite: bool,
) -> TypeId {
    let mut cur = leaf;
    for &(guarantee, permission) in levels.iter().rev() {
        cur = arena.bounded_morphism(guarantee, permission, cur, finite);
    }
    cur
}

/// Iteratively peels up to `max_levels` outer collection/morphism levels from `ty`,
/// returning `(levels_outer_to_inner, remaining_leaf_type)`.
#[must_use]
pub fn peel_morphism_levels(
    arena: &mut TypeArena,
    ty: TypeId,
    max_levels: usize,
) -> (Vec<MorphismLevel>, TypeId) {
    let mut levels = Vec::with_capacity(max_levels);
    let mut cur = ty;
    while levels.len() < max_levels {
        let pure = without_atoms(arena, cur);
        let Some(shape) = extract_collection_shape(arena, pure) else {
            break;
        };
        levels.push(MorphismLevel {
            guarantee: shape.guarantee,
            permission: shape.permission,
            finite: shape.finite,
        });
        cur = shape.val;
    }
    (levels, cur)
}

/// Propagates level and leaf names according to `01-set-theoretic-types.md §6.3`:
/// explicit names are preserved verbatim, unnamed expressions become `"_"`, operator
/// reductions map through the normative word table, and derived collisions receive
/// the first free `_2`, `_3`, ... suffix outermost-first.
#[must_use]
pub fn propagate_level_names(sources: &[LevelNameSource]) -> Vec<String> {
    let mut used: FastHashSet<String> = FastHashSet::default();
    let mut out = Vec::with_capacity(sources.len());

    // Reserve explicit names first so derived names never collide with explicit spellings.
    for src in sources {
        if let LevelNameSource::Explicit(name) = src
            && name != "_"
        {
            used.insert(name.clone());
        }
    }

    for src in sources {
        match src {
            LevelNameSource::Explicit(name) => out.push(name.clone()),
            LevelNameSource::Unnamed => out.push("_".to_string()),
            LevelNameSource::SourceBinder(base) => {
                if base == "_" {
                    out.push("_".to_string());
                } else {
                    out.push(pick_free_name(base, &mut used));
                }
            }
            LevelNameSource::ReductionOp { op, leaf } => {
                let word = reduction_op_word(op);
                let base = match leaf.as_deref() {
                    Some(l) if l != "_" && !l.is_empty() => format!("{word}_{l}"),
                    _ => word.to_string(),
                };
                out.push(pick_free_name(&base, &mut used));
            }
            LevelNameSource::NamedReducer { name, leaf } => {
                let base = match leaf.as_deref() {
                    Some(l) if l != "_" && !l.is_empty() => format!("{name}_{l}"),
                    _ => name.clone(),
                };
                out.push(pick_free_name(&base, &mut used));
            }
        }
    }
    out
}

/// Normative fixed operator reduction word table (`01-set-theoretic-types.md §6.3`).
#[must_use]
pub fn reduction_op_word(op: &str) -> &'static str {
    match op {
        "+" => "sum",
        "*" => "product",
        "++" => "concat",
        "&&" => "all",
        "||" => "any",
        "-" => "difference",
        "/" => "quotient",
        "^" => "power",
        "div" => "intQuotient",
        "mod" => "remainder",
        _ => "reduce",
    }
}

fn pick_free_name(base: &str, used: &mut FastHashSet<String>) -> String {
    if used.insert(base.to_string()) {
        return base.to_string();
    }
    let mut suffix = 2u32;
    loop {
        let cand = format!("{base}_{suffix}");
        if used.insert(cand.clone()) {
            return cand;
        }
        suffix = suffix.saturating_add(1);
    }
}

/// Checks keyed grouping `m.group(f)` returning nested `Map(K2, Map(K1, V))`
/// certified by the automatic `WideningResidue` (`Widen`) move.
pub(crate) fn check_group_op(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    pure_r: TypeId,
    shape: CollShape,
    rest: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    if !expect_arity(env, "group", 1, rest.len(), span) {
        let inner = env.arena.map(shape.permission, shape.val);
        return env.arena.map(env.arena.any, inner);
    }
    require_finite(env, inputs.interner, "group", pure_r, span);
    let (two_arg, fn_atoms, group_key_ty) = check_remap_callback(
        env,
        inputs.interner,
        CallbackInput {
            op_name: "group",
            fn_ty: rest[0].ty,
            unary_in: shape.val,
            binary_in: (shape.permission, shape.val),
            span: rest[0].span,
        },
    );
    check_key_type(env, inputs.interner, group_key_ty, rest[0].span);
    check_key_type(env, inputs.interner, shape.permission, span);

    let gk_dom = type_to_key_domain(&env.arena, group_key_ty);
    let never = env.arena.never;
    let outer_guarantee = if shape.guarantee != never && gk_dom.is_singleton() {
        group_key_ty
    } else {
        never
    };
    let nested_ty = infer_nested_morphism(
        &mut env.arena,
        &[(outer_guarantee, group_key_ty), (never, shape.permission)],
        shape.val,
        true,
    );
    let cert = build_widen_certificate(2);
    env.remaps.plans.insert(
        call_id,
        RemapPlan {
            op: RemapOpKind::Group {
                two_arg,
                is_array_src: shape.is_array,
            },
            cert: Some(cert),
            lineage: LineageTransform::Widen,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
            source_key_ty: shape.permission,
            target_key_ty: group_key_ty,
            val_ty: shape.val,
        },
    );
    wrap_atoms(env, nested_ty, fn_atoms)
}

/// Checks `classes(links)` connected-component partitioning, returning canonical
/// nested partition morphism `Map(NodeId, Map(NodeId, ()))` keyed by each
/// component's deterministic minimum key.
pub(crate) fn check_classes_op(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    callee_span: Span,
    args: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    env.resolved_builtin_spans.insert(callee_span);
    env.resolved_builtin_spans.insert(span);
    let unit = env.arena.unit;
    if !expect_arity(env, "classes", 1, args.len(), span) {
        let inner = env.arena.map(env.arena.never, unit);
        return env.arena.map(env.arena.never, inner);
    }
    let atoms_l = extract_atoms(&mut env.arena, args[0].ty);
    let pure_l = without_atoms(&mut env.arena, args[0].ty);
    if pure_l == env.arena.never {
        return atoms_l;
    }
    require_finite(env, interner, "classes", pure_l, args[0].span);

    let Some((node_ty, mode)) = extract_classes_node_ty(&mut env.arena, pure_l) else {
        let d = invalid_op_diag(
            &env.arena,
            interner,
            args[0].span,
            "classes",
            &[pure_l],
            "`classes(links)` expects an array/set of `(a, b)` pairs, a link map `K ->? K`, or an adjacency map `K ->? Set(K)`",
        );
        env.push_diag(d);
        let never = env.arena.never;
        let inner = env.arena.map(never, unit);
        let outer = env.arena.map(never, inner);
        return wrap_atoms(env, outer, atoms_l);
    };
    check_key_type(env, interner, node_ty, args[0].span);

    let never = env.arena.never;
    let partition_ty = infer_nested_morphism(
        &mut env.arena,
        &[(never, node_ty), (never, node_ty)],
        unit,
        true,
    );
    env.remaps.plans.insert(
        call_id,
        RemapPlan {
            op: RemapOpKind::Classes { mode },
            cert: None,
            lineage: LineageTransform::Widen,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
            source_key_ty: node_ty,
            target_key_ty: node_ty,
            val_ty: unit,
        },
    );
    wrap_atoms(env, partition_ty, atoms_l)
}

fn extract_classes_node_ty(
    arena: &mut TypeArena,
    links_ty: TypeId,
) -> Option<(TypeId, ZirClassesMode)> {
    let norm = crate::remap::join_morphism_union(arena, links_ty).unwrap_or(links_ty);
    match arena.get(norm)?.clone() {
        TypeNode::Array { elem, .. } => {
            if elem == arena.never {
                return Some((arena.never, ZirClassesMode::PairSeq));
            }
            Some((
                extract_pair_union_elem(arena, elem)?,
                ZirClassesMode::PairSeq,
            ))
        }
        TypeNode::Set(elem) => {
            if elem == arena.never {
                return Some((arena.never, ZirClassesMode::PairSet));
            }
            Some((
                extract_pair_union_elem(arena, elem)?,
                ZirClassesMode::PairSet,
            ))
        }
        TypeNode::Morphism {
            permission, val, ..
        } => {
            let (neighbor_ty, mode) = match extract_adj_neighbor_ty(arena, val) {
                Some(e) => (e, ZirClassesMode::AdjMap),
                None => (val, ZirClassesMode::LinkMap),
            };
            Some((arena.union([permission, neighbor_ty]), mode))
        }
        _ => None,
    }
}

fn extract_adj_neighbor_ty(arena: &mut TypeArena, val_ty: TypeId) -> Option<TypeId> {
    match arena.get(val_ty)?.clone() {
        TypeNode::Set(e) | TypeNode::Array { elem: e, .. } => Some(e),
        TypeNode::Union(members) if !members.is_empty() => {
            let mut elems = Vec::with_capacity(members.len());
            for m in members {
                match arena.get(m)? {
                    TypeNode::Set(e) | TypeNode::Array { elem: e, .. } => elems.push(*e),
                    _ => return None,
                }
            }
            Some(arena.union(elems))
        }
        _ => None,
    }
}

fn extract_pair_union_elem(arena: &mut TypeArena, ty: TypeId) -> Option<TypeId> {
    match arena.get(ty)?.clone() {
        TypeNode::Tuple(items) if items.len() == 2 => Some(arena.union([items[0], items[1]])),
        TypeNode::Union(members) if !members.is_empty() => {
            let mut parts = Vec::with_capacity(members.len() * 2);
            for m in members {
                let TypeNode::Tuple(items) = arena.get(m)? else {
                    return None;
                };
                if items.len() != 2 {
                    return None;
                }
                parts.push(items[0]);
                parts.push(items[1]);
            }
            Some(arena.union(parts))
        }
        _ => None,
    }
}
