//! Recursive union/struct `.fold` and regular parameterized `.map` type
//! checking (`design/04-01 §5.3`, `R4-02a/fold-map-rec`).
//!
//! - `.fold(alg)` and mutual `.fold(Expr: fe, Stmt: fs)` validate value-position
//!   fold eligibility (`E_REC_FOLD_INELIGIBLE`), complete SCC member algebra
//!   coverage (`E_REC_FOLD_MISSING_MEMBER`), and exact `layer(Name, R) -> R`
//!   domain subtyping (`E_REC_FOLD_ALG_MISMATCH`), recording structural
//!   termination, independent-child parallelism, and `.map(...).fold(...)`
//!   deforestation fusion metadata.
//! - `.map(Param: f, ...)` validates parameterized declarations, strict named
//!   argument passing (even for `positional` type parameters), strictly
//!   positive value-position occurrences of mapped parameters
//!   (`E_REC_MAP_INELIGIBLE`), and canonical transformed `Mu` result synthesis
//!   with functor identity/composition/fusion law flags.

pub(crate) mod elab_shape;
mod elab_shape_ast;
mod fold;
mod index;
mod layer;
mod map;
mod value_pos;

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};
use zed_types::{TypeArena, TypeId, TypeNode, extract_atoms, without_atoms};

use crate::calls::{CallSite, ResolvedCallArg};
use crate::env::{TypeEnv, TypedUnit};
use crate::infer::CheckInputs;
use crate::remap::extract_collection_shape;

use self::fold::check_rec_fold;
use self::index::{
    UnitTypeIndex, ensure_rec_fold_indexed, resolve_receiver_target, split_receiver_atoms,
};
use self::map::check_rec_map;

/// Stable diagnostic code: `.fold` receiver is not a value-position regular recursive type.
pub const E_REC_FOLD_INELIGIBLE: &str = "E_REC_FOLD_INELIGIBLE";
/// Stable diagnostic code: missing, duplicate, unlabeled, or unknown SCC member algebra on `.fold`.
pub const E_REC_FOLD_MISSING_MEMBER: &str = "E_REC_FOLD_MISSING_MEMBER";
/// Stable diagnostic code: `.fold` algebra does not accept `layer(Name, R) -> R`.
pub const E_REC_FOLD_ALG_MISMATCH: &str = "E_REC_FOLD_ALG_MISMATCH";
/// Stable diagnostic code: `.map` target or mapped type parameter violates regular value-position rules.
pub const E_REC_MAP_INELIGIBLE: &str = "E_REC_MAP_INELIGIBLE";

/// Checked algebra metadata for one member of a recursive `.fold` group.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecFoldMemberAlg {
    /// Definition handle of the recursive type or struct member (if named).
    pub def_id: Option<DefId>,
    /// Member declaration name (if named).
    pub name: Option<SymId>,
    /// Substituted one-step functor layer `layer(Member, R_0..R_{k-1})`.
    pub layer_ty: TypeId,
    /// Accepted parameter domain of the supplied algebra callable.
    pub alg_param_ty: TypeId,
    /// Inferred contracted result type `R_i` for this member.
    pub result_ty: TypeId,
}

/// Checked metadata recorded for a recursive `.fold` call expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecFoldPlan {
    /// Target recursive type or struct definition handle (when named).
    pub target_def: Option<DefId>,
    /// Target declaration name (when named).
    pub target_name: Option<SymId>,
    /// Sorted `DefId`s of all members in the recursive type SCC.
    pub scc_members: Vec<DefId>,
    /// Per-member checked layer and algebra types in SCC order.
    pub member_algs: Vec<RecFoldMemberAlg>,
    /// Final return type of this `.fold` expression (including bubbled atoms).
    pub result_ty: TypeId,
    /// Always `true` for accepted structural `.fold` (terminates without extra evidence).
    pub structurally_terminating: bool,
    /// True when independent recursive children may be contracted in parallel (pure algebras).
    pub parallel_independent_children: bool,
    /// Preceding `.map` expression handle when directly eligible for map-fold fusion.
    pub fused_from_map: Option<ExprId>,
    /// Source span of the `.fold` call expression.
    pub span: Span,
}

/// Per-parameter functor transform metadata recorded for a regular `.map` call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecMapParamTransform {
    /// Declared type parameter name (always passed by label to `.map`).
    pub param_name: SymId,
    /// Resolver `DefId` of the formal type parameter.
    pub param_def: Option<DefId>,
    /// True when the type parameter was declared `positional` (still requires label in `.map`).
    pub was_positional: bool,
    /// Source element type entering the mapping function.
    pub src_ty: TypeId,
    /// Target element type produced by the mapping function (atoms stripped).
    pub dst_ty: TypeId,
    /// True when the callback is syntactically the identity function `(x) -> x`.
    pub is_identity: bool,
}

/// Automatic functor law flags recorded on a checked regular `.map` call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FunctorLawFlags {
    /// True when every mapped callback is identity and introduces no failure atoms.
    pub identity_preserving: bool,
    /// Preceding `.map` expression on the same declaration when composable (`g . f`).
    pub composed_from_map: Option<ExprId>,
    /// True when the mapped declaration is fold-eligible and callbacks introduce no failure atoms.
    pub map_fold_fusion_ready: bool,
}

/// Checked metadata recorded for a regular parameterized `.map` call expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecMapPlan {
    /// Parameterized `type` or `struct` declaration `DefId`.
    pub target_def: DefId,
    /// Declaration name symbol.
    pub target_name: SymId,
    /// True when the target declaration belongs to a cyclic recursive type SCC.
    pub is_recursive: bool,
    /// Checked per-parameter transforms in call argument order.
    pub transforms: Vec<RecMapParamTransform>,
    /// Concrete `(param_name, output_ty)` instantiation for all declared type parameters.
    pub output_type_args: Vec<(SymId, TypeId)>,
    /// Synthesized canonical transformed type `Name(Y1, ..., Yn)` (including bubbled atoms).
    pub result_ty: TypeId,
    /// Automatic functor identity, composition, and map-fold fusion law flags.
    pub laws: FunctorLawFlags,
    /// Source span of the `.map` call expression.
    pub span: Span,
}

/// Per-unit table of checked recursive `.fold` and parameterized `.map` plans
/// plus a lazily populated `O(D + S)` unit declaration index.
#[derive(Clone, Debug, Default)]
pub(crate) struct RecFoldTable {
    pub(crate) fold_plans: FastHashMap<ExprId, RecFoldPlan>,
    pub(crate) map_plans: FastHashMap<ExprId, RecMapPlan>,
    pub(crate) index: UnitTypeIndex,
}

impl TypedUnit {
    /// Returns the checked recursive [`RecFoldPlan`] for expression `eid`, if any.
    #[must_use]
    pub fn rec_fold_plan(&self, eid: ExprId) -> Option<&RecFoldPlan> {
        self.rec_fold.fold_plans.get(&eid)
    }

    /// Returns the checked regular parameterized [`RecMapPlan`] for expression `eid`, if any.
    #[must_use]
    pub fn rec_map_plan(&self, eid: ExprId) -> Option<&RecMapPlan> {
        self.rec_fold.map_plans.get(&eid)
    }

    /// Returns all checked recursive `.fold` plans in this unit.
    #[must_use]
    pub const fn rec_fold_plans(&self) -> &FastHashMap<ExprId, RecFoldPlan> {
        &self.rec_fold.fold_plans
    }

    /// Returns all checked regular parameterized `.map` plans in this unit.
    #[must_use]
    pub const fn rec_map_plans(&self) -> &FastHashMap<ExprId, RecMapPlan> {
        &self.rec_fold.map_plans
    }
}

/// Splits top-level loose failure atoms from `ty` while preserving closed
/// `TypeNode::Mu` recursive tagged unions intact as data values.
pub(crate) fn split_loose_atoms(arena: &mut TypeArena, ty: TypeId) -> (TypeId, TypeId) {
    match arena.get(ty).cloned() {
        Some(TypeNode::Mu { .. }) => (ty, arena.never),
        Some(TypeNode::Union(items))
            if items
                .iter()
                .any(|&m| matches!(arena.get(m), Some(TypeNode::Mu { .. }))) =>
        {
            let mut data = Vec::new();
            let mut atoms = Vec::new();
            for m in items {
                if matches!(
                    arena.get(m),
                    Some(TypeNode::Atom(_) | TypeNode::AtomPayload { .. } | TypeNode::AnyAtom)
                ) {
                    atoms.push(m);
                } else {
                    data.push(m);
                }
            }
            let pure = arena.union(data);
            let atom_ty = arena.union(atoms);
            (pure, atom_ty)
        }
        _ => (without_atoms(arena, ty), extract_atoms(arena, ty)),
    }
}

/// Attempts recursive `.fold` or regular parameterized `.map` dispatch on a
/// UFCS method call `recv.fold(...)` / `recv.map(...)`.
///
/// Returns `None` for plain collection receivers (`[T]`, `Map`, `Set`, `Range`)
/// unless `.map` carries named parameter arguments targeting a user-defined
/// parameterized declaration, preserving zero interference with collection ops.
pub(crate) fn try_check_rec_fold_or_map(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    args: &[ResolvedCallArg],
) -> Option<TypeId> {
    let mname = inputs.interner.resolve(site.callee_name)?;
    if mname != "fold" && mname != "map" {
        return None;
    }
    let recv = args.first()?;
    let (prelim_pure, _) = split_loose_atoms(&mut env.arena, recv.ty);
    let recv_expr = match inputs.ast.expr(site.call_id) {
        Some(Expr::MethodCall { receiver, .. }) => Some(*receiver),
        _ => None,
    };

    let is_coll = extract_collection_shape(&mut env.arena, prelim_pure).is_some()
        || prelim_pure == env.arena.str_ty
        || prelim_pure == env.arena.bytes_ty;
    if is_coll {
        if mname == "fold" {
            return None;
        }
        let has_named_arg = args
            .get(1..)
            .is_some_and(|rest| !rest.is_empty() && rest.iter().any(|arg| arg.label.is_some()));
        if !has_named_arg {
            return None;
        }
        ensure_rec_fold_indexed(env, inputs);
        let target = resolve_receiver_target(env, inputs, recv_expr, prelim_pure);
        let has_param_decl = target
            .def_id
            .and_then(|d| env.rec_fold.index.decl_by_def.get(&d).copied())
            .is_some_and(|decl_id| !index::decl_type_params(inputs.ast, decl_id).is_empty());
        if !has_param_decl {
            return None;
        }
    }

    ensure_rec_fold_indexed(env, inputs);
    let target = resolve_receiver_target(env, inputs, recv_expr, prelim_pure);
    let (pure_recv, recv_atoms) = split_receiver_atoms(env, recv.ty, &target);
    if mname == "fold" {
        Some(check_rec_fold(
            env, inputs, site, &target, args, recv_atoms, pure_recv,
        ))
    } else {
        Some(check_rec_map(
            env, inputs, site, &target, args, recv_atoms, pure_recv,
        ))
    }
}
