//! Remap conservation law typing (`Repack`, `Widen`, `Truncate`, empty-level
//! preservation), `.rekey` / `.inverse` / `.image` / `.where` / `.map` dispatch,
//! injectivity witness certification, and `#collision` atom bubbling (`R3-02a`).

use zed_domains::{Bound, CatalogEntry, InjectivityRefusal, Interval, KeyDomain};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};
use zed_types::{TypeArena, TypeId, TypeNode, extract_atoms, without_atoms};
use zed_zir::{EmptyLevelPolicy, LineageTransform, RemapMoveKind, ZirClassesMode};

use crate::calls::ResolvedCallArg;
use crate::coll_seq::expect_arity;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::remap_filter::{check_discard_op, check_map_op};
use crate::remap_lit::{
    build_truncate_collision, synthesize_identity_cert, synthesize_widening_cert,
};
use crate::remap_ops::{check_image_op, check_inverse_op, check_rekey_op};
use crate::witness::{
    InjectiveFnInfo, InjectivityCertificate, UniqueFieldInfo, build_refusal_diag,
    type_to_key_domain,
};

pub(crate) use crate::remap_filter::{
    CallbackInput, check_remap_callback, expected_remap_method_param_types,
};
pub(crate) use crate::remap_lit::collect_unit_remap_annots;
pub(crate) use crate::remap_ops::classify_cert_outcome;

/// Resolved collection/remap operation kind recorded per checked expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RemapOpKind {
    /// Key (and optional value) remap via `.rekey(...)`, `.map(...)`, or `reindex(...)`.
    Rekey {
        /// Conservation law structural move category.
        move_kind: RemapMoveKind,
        /// `true` when an explicit value-transform closure is present.
        has_val_fn: bool,
        /// `true` when the key closure expects 2 parameters `(k, v)`.
        key_two_arg: bool,
        /// `true` when the value closure expects 2 parameters `(k, v)`.
        val_two_arg: bool,
        /// `true` when `m.map(f)` keeps keys unchanged and transforms values only.
        value_only: bool,
        /// `true` when the source expression is a positional array `[T]`.
        is_array_src: bool,
    },
    /// Keyed widening grouping via `.group(f)`.
    Group {
        /// `true` when `f` expects `(k, v)`; `false` for 1-arg `v -> k'`.
        two_arg: bool,
        /// `true` when the source expression is a positional array `[T]`.
        is_array_src: bool,
    },
    /// Domain filtering via `.where(p)`, `discard(m, p)`, or `discardTopDown(m, p)`.
    Discard {
        /// `true` for top-down multi-level prefix-closed filtering preserving empty levels.
        top_down: bool,
        /// `true` when `p` expects `(k, v)`; `false` for 1-arg `v -> bool`.
        two_arg: bool,
        /// `true` when the source expression is a positional array `[T]`.
        is_array_src: bool,
    },
    /// Map inversion `.inverse`.
    Inverse,
    /// Value deduplication `.image` (`Set(V)`).
    Image,
    /// Equivalence-class partitioning `classes(links)` (`ClassId ->? (NodeId ->? ())`).
    Classes {
        /// Explicit static graph input encoding mode (`PairSeq`/`PairSet`/`LinkMap`/`AdjMap`).
        mode: ZirClassesMode,
    },
}

/// Checked remap, witness certificate, and lineage plan attached to an expression.
#[derive(Clone, Debug)]
pub struct RemapPlan {
    /// Operation classification for ZIR and kernel lowering.
    pub op: RemapOpKind,
    /// Verified spec-versioned injectivity certificate (when statically certified).
    pub cert: Option<InjectivityCertificate>,
    /// Structural lineage move linking source entries to output entries.
    pub lineage: LineageTransform,
    /// Empty-level preservation policy for nested collections.
    pub empty_level_policy: EmptyLevelPolicy,
    /// `true` iff `#collision` atoms may be surfaced at runtime.
    pub may_collide: bool,
    /// Source key type `K`.
    pub source_key_ty: TypeId,
    /// Target key type `K'` (or outer group key type).
    pub target_key_ty: TypeId,
    /// Output entry value type `V'`.
    pub val_ty: TypeId,
}

impl RemapPlan {
    /// Returns `true` iff this remap carries a verified affine injectivity
    /// certificate safe for linear stride-stepping passes (false for non-diagonal
    /// Entry 10 XOR swizzles).
    #[must_use]
    pub fn is_affine(&self) -> bool {
        self.cert
            .as_ref()
            .is_some_and(InjectivityCertificate::is_affine)
    }
}

/// Per-session remap metadata, `@injective`/`unique` tables, and pre-interned
/// remap atoms (`#collision`, `#emptyLevelDropped`) stored on [`TypeEnv`].
#[derive(Clone, Debug)]
pub struct RemapTable {
    /// Checked remap plans keyed by expression handle.
    pub plans: FastHashMap<ExprId, RemapPlan>,
    /// Declared `@injective` / `@bijective` / `@assume(#injective)` callables.
    pub injective_fns: FastHashMap<DefId, InjectiveFnInfo>,
    /// Declared `@unique` struct fields keyed by `(record_ty, field_sym)`.
    pub unique_fields: FastHashMap<(TypeId, SymId), UniqueFieldInfo>,
    /// Pre-interned `#collision` atom symbol.
    pub collision_sym: SymId,
    /// Pre-interned `#collision` atom type.
    pub collision_ty: TypeId,
    /// Pre-interned `#emptyLevelDropped` atom symbol.
    pub empty_level_dropped_sym: SymId,
    /// Pre-interned `#emptyLevelDropped` atom type.
    pub empty_level_dropped_ty: TypeId,
    /// Pre-interned `#boundary` atom symbol.
    pub boundary_sym: SymId,
    /// Pre-interned `#boundary` bare atom type.
    pub boundary_ty: TypeId,
    /// Pre-interned `#boundary | #boundary(..)` union type for overlap checks.
    pub boundary_any_ty: TypeId,
    /// `R3-02a` keypath provenance, opaque `Origin`, `Expr::Remap`, and `::names` side-table.
    pub wire: crate::keypath_check::RemapWireTable,
    /// Pre-interned `#invalid` atom symbol.
    pub(crate) invalid_sym: SymId,
    /// Pre-interned `#invalid` atom type.
    pub(crate) invalid_ty: TypeId,
    /// Pre-interned `#none` atom type.
    pub(crate) none_ty: TypeId,
    /// Pre-interned `#multiple` atom type.
    pub(crate) multiple_ty: TypeId,
}

impl RemapTable {
    /// Initializes an empty remap table with pre-interned `#collision`,
    /// `#emptyLevelDropped`, `#boundary`, `#invalid`, and `#none` symbols and atom types.
    #[must_use]
    pub fn new(arena: &mut TypeArena, interner: &mut Interner) -> Self {
        let (collision_sym, empty_level_dropped_sym, boundary_sym, invalid_sym, none_sym) = (
            interner.intern("collision"),
            interner.intern("emptyLevelDropped"),
            interner.intern("boundary"),
            interner.intern("invalid"),
            interner.intern("none"),
        );
        let boundary_ty = arena.atom(boundary_sym);
        let boundary_pay = arena.atom_any_payload(boundary_sym);
        let boundary_any_ty = arena.union([boundary_ty, boundary_pay]);
        let wire = crate::keypath_check::RemapWireTable::new(arena, interner);
        Self {
            plans: FastHashMap::default(),
            injective_fns: FastHashMap::default(),
            unique_fields: FastHashMap::default(),
            collision_sym,
            collision_ty: arena.atom(collision_sym),
            empty_level_dropped_sym,
            empty_level_dropped_ty: arena.atom(empty_level_dropped_sym),
            boundary_sym,
            boundary_ty,
            boundary_any_ty,
            wire,
            invalid_sym,
            invalid_ty: arena.atom(invalid_sym),
            none_ty: arena.atom(none_sym),
            multiple_ty: arena.atom(interner.intern("multiple")),
        }
    }
}

/// Normalized collection/morphism shape extracted from a receiver type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CollShape {
    /// Guaranteed present key domain `L`.
    pub guarantee: TypeId,
    /// Permitted key domain `U`.
    pub permission: TypeId,
    /// Entry value type `V`.
    pub val: TypeId,
    /// Whether the domain is statically known finite.
    pub finite: bool,
    /// `true` when receiver is a positional `[T]` array.
    pub is_array: bool,
    /// `true` when receiver is a `Set(T)` self-map.
    pub is_set: bool,
}

impl CollShape {
    const fn new(
        guarantee: TypeId,
        permission: TypeId,
        val: TypeId,
        finite: bool,
        is_array: bool,
        is_set: bool,
    ) -> Self {
        Self {
            guarantee,
            permission,
            val,
            finite,
            is_array,
            is_set,
        }
    }
}

/// Joins a union of bounded morphisms (such as `Map(never, never) | Map(K, V)`
/// produced by `m[k] else #notFound -> Map()`) into a single sound bounded
/// morphism `(inter(L_i) .. union(U_i)) -> union(V_i)`.
#[must_use]
pub(crate) fn join_morphism_union(arena: &mut TypeArena, ty: TypeId) -> Option<TypeId> {
    let TypeNode::Union(members) = arena.get(ty)?.clone() else {
        return None;
    };
    if members.is_empty() {
        return None;
    }
    let mut gs = Vec::with_capacity(members.len());
    let mut ps = Vec::with_capacity(members.len());
    let mut vs = Vec::with_capacity(members.len());
    let mut finite = true;
    for &m in &members {
        let Some(TypeNode::Morphism {
            guarantee,
            permission,
            val,
            finite: f,
        }) = arena.get(m)
        else {
            return None;
        };
        gs.push(*guarantee);
        ps.push(*permission);
        vs.push(*val);
        finite &= *f;
    }
    let (g, p, v) = (arena.inter(gs), arena.union(ps), arena.union(vs));
    Some(arena.bounded_morphism(g, p, v, finite))
}

/// Extracts normalized morphism bounds `(L, U, V, finite)` from `Array`, `Map`/`Morphism`,
/// `Set`, or `Range` types.
#[must_use]
pub fn extract_collection_shape(arena: &mut TypeArena, ty: TypeId) -> Option<CollShape> {
    let norm = join_morphism_union(arena, ty).unwrap_or(ty);
    match arena.get(norm)?.clone() {
        TypeNode::Morphism {
            guarantee: g,
            permission: p,
            val: v,
            finite,
        } => Some(CollShape::new(g, p, v, finite, false, false)),
        TypeNode::Array { elem, len } => {
            let (g, p) = match len.and_then(|d| d.interval().as_singleton().cloned()) {
                Some(n) if n.is_zero() => (arena.never, arena.never),
                Some(n) if n.is_positive() => {
                    let hi = Bound::Finite(n.sub(&Int::one()));
                    let d = arena.int_interval(Interval::closed(Bound::Finite(Int::zero()), hi));
                    (d, d)
                }
                _ => (
                    arena.never,
                    arena.int_interval(Interval::at_least(Int::zero())),
                ),
            };
            Some(CollShape::new(g, p, elem, true, true, false))
        }
        TypeNode::Set(e) => Some(CollShape::new(arena.never, e, e, true, false, true)),
        TypeNode::Range { elem: e, finite } => {
            Some(CollShape::new(arena.never, e, e, finite, false, false))
        }
        _ => None,
    }
}

/// Outcome of discharging Zed's Remap Conservation Law for a structural move.
#[derive(Clone, Debug)]
pub enum ConservationOutcome {
    /// Proved collision-free (`Bijective` / `Injective` / `Backlinked` without `#collision`).
    CollisionFree(InjectivityCertificate),
    /// Statically allowed with explicit runtime `#collision` atom bubbling.
    BubblesCollision(InjectivityCertificate),
    /// Rejected at compile time (`E_REMAP_COLLISION` or `E_REMAP_UNPROVED_INJECTIVE` emitted).
    Rejected,
}

/// Checks a [`RemapMoveKind::Truncate`] conservation obligation: dropping an inner
/// key level requires either an explicit `fold` reduction (`reduced == true`) or
/// statically proved inner cardinality `<= 1` (`is_empty || is_singleton`).
pub fn check_truncate_conservation(
    env: &mut TypeEnv,
    interner: &Interner,
    source: Option<&str>,
    kept_key_ty: TypeId,
    dropped_key_ty: TypeId,
    reduced: bool,
    span: Span,
) -> ConservationOutcome {
    if reduced {
        return ConservationOutcome::CollisionFree(synthesize_identity_cert());
    }
    let dom = type_to_key_domain(&env.arena, dropped_key_ty);
    if dom.is_empty() || dom.is_singleton() {
        return ConservationOutcome::CollisionFree(synthesize_identity_cert());
    }
    let diag = if !matches!(dom, KeyDomain::Unbounded) {
        build_truncate_collision(env, kept_key_ty, dropped_key_ty, span, interner, source)
    } else {
        let refusal = InjectivityRefusal {
            nearest_entry: CatalogEntry::WideningResidue,
            domain_refusal: None,
            reason:
                "truncation drops an inner key level whose cardinality could not be proved `<= 1`"
                    .to_string(),
            repair_hint: "retain the inner key via `.group(...)` or collapse it explicitly with `><`",
        };
        build_refusal_diag(span, &refusal, source)
    };
    env.push_diag(diag);
    ConservationOutcome::Rejected
}

/// Computes the filtered type of a nested family under [`EmptyLevelPolicy`]:
/// - `PreserveEmpty`: outer keys remain present mapping to `{}` (`Map(U2, V)` with `L2 = never`).
/// - `DropExplicit`: outer guarantee drops to `never`, optionally surfacing `#emptyLevelDropped`.
#[must_use]
pub fn type_empty_level_filter(
    env: &mut TypeEnv,
    outer_ty: TypeId,
    policy: EmptyLevelPolicy,
    flag_dropped_atom: bool,
) -> TypeId {
    crate::remap_topdown::type_empty_level_filter_inner(env, outer_ty, policy, flag_dropped_atom)
}

/// Returns `true` for built-in calculus-register remap/group call names.
#[must_use]
pub(crate) fn is_builtin_remap_fn_name(name: &str) -> bool {
    matches!(name, "classes" | "reindex" | "discard" | "discardTopDown")
}

/// Checks zero-arg remap properties `.inverse` and `.image` on collections.
pub(crate) fn try_check_remap_field(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    field: SymId,
    recv_ty: TypeId,
    span: Span,
) -> Option<TypeId> {
    let fname = inputs.interner.resolve(field)?;
    if !matches!(fname, "inverse" | "image") {
        return None;
    }
    let atoms_r = extract_atoms(&mut env.arena, recv_ty);
    let pure_r = without_atoms(&mut env.arena, recv_ty);
    let shape = crate::order::extract_order_coll_shape(&mut env.arena, pure_r)?;
    let recv_expr = match inputs.ast.expr(id) {
        Some(Expr::Field { receiver, .. } | Expr::SafeField { receiver, .. }) => Some(*receiver),
        _ => None,
    };
    let core = if fname == "inverse" {
        check_inverse_op(env, inputs, id, recv_expr, pure_r, shape, span)
    } else {
        check_image_op(env, inputs.interner, id, pure_r, shape, span)
    };
    env.resolved_builtin_spans.insert(span);
    Some(wrap_atoms(env, core, atoms_r))
}

/// Checks built-in remap, grouping, and filtering methods:
/// `.rekey`, `.inverse`, `.image`, `.group`, `.where`, `.map`, and calculus
/// `reindex`, `discard`, `discardTopDown`.
const REMAP_METHODS: &[&str] = &[
    "rekey",
    "reindex",
    "inverse",
    "image",
    "group",
    "where",
    "discard",
    "discardTopDown",
    "map",
];

pub(crate) fn try_check_remap_method(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    method: SymId,
    args: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let mname = inputs.interner.resolve(method)?;
    if !REMAP_METHODS.contains(&mname) {
        return None;
    }
    let recv_arg = args.first()?;
    let rest = &args[1..];
    let atoms_r = extract_atoms(&mut env.arena, recv_arg.ty);
    let pure_r = without_atoms(&mut env.arena, recv_arg.ty);
    let shape = crate::order::extract_order_coll_shape(&mut env.arena, pure_r)?;

    let (recv_expr, arg_exprs) = extract_call_arg_exprs_aligned(inputs.ast, call_id);
    let core = match mname {
        "rekey" | "reindex" => {
            check_rekey_op(env, inputs, call_id, pure_r, shape, rest, &arg_exprs, span)
        }
        "inverse" => {
            let _ = expect_arity(env, "inverse", 0, rest.len(), span);
            check_inverse_op(env, inputs, call_id, recv_expr, pure_r, shape, span)
        }
        "image" => {
            let _ = expect_arity(env, "image", 0, rest.len(), span);
            check_image_op(env, inputs.interner, call_id, pure_r, shape, span)
        }
        "group" => crate::group::check_group_op(env, inputs, call_id, pure_r, shape, rest, span),
        "where" | "discard" | "discardTopDown" => check_discard_op(
            env,
            inputs,
            call_id,
            mname == "discardTopDown",
            pure_r,
            shape,
            rest,
            &arg_exprs,
            span,
        ),
        "map" => check_map_op(env, inputs, call_id, shape, rest, span),
        _ => return None,
    };
    env.resolved_builtin_spans.insert(span);
    if let Some(Expr::Call { callee, .. }) = inputs.ast.expr(call_id)
        && let Some(cspan) = inputs.ast.expr_span(*callee)
    {
        env.resolved_builtin_spans.insert(cspan);
    }
    Some(wrap_atoms(env, core, atoms_r))
}

/// Extracts the receiver expression (if non-punned) and positionally aligned
/// `Option<ExprId>` slots for all trailing arguments (`None` marks a punned
/// argument whose value is not an inline AST expression).
pub(crate) fn extract_call_arg_exprs_aligned(
    ast: &zed_syntax::ast::AstArena,
    call_id: ExprId,
) -> (Option<ExprId>, Vec<Option<ExprId>>) {
    match ast.expr(call_id) {
        Some(Expr::MethodCall { receiver, args, .. }) => {
            let rest = args.iter().map(|a| a.value).collect();
            (Some(*receiver), rest)
        }
        Some(Expr::Call { args, .. }) => {
            let mut it = args.iter().map(|a| a.value);
            let recv = it.next().flatten();
            (recv, it.collect())
        }
        _ => (None, Vec::new()),
    }
}

pub(crate) fn extract_call_arg_exprs(
    ast: &zed_syntax::ast::AstArena,
    call_id: ExprId,
) -> (Option<ExprId>, Vec<ExprId>) {
    let (recv, aligned) = extract_call_arg_exprs_aligned(ast, call_id);
    (recv, aligned.into_iter().flatten().collect())
}

pub(crate) fn wrap_atoms(env: &mut TypeEnv, core: TypeId, atoms: TypeId) -> TypeId {
    if atoms == env.arena.never {
        core
    } else {
        env.arena.union([core, atoms])
    }
}

/// Builds a canonical widening certificate (`CatalogEntry::WideningResidue`) for `.group` / `Widen`.
#[must_use]
pub fn build_widen_certificate(output_arity: usize) -> InjectivityCertificate {
    synthesize_widening_cert(output_arity)
}
