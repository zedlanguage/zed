//! Recursive type/struct `Mu` lowering, field-wise SCC splitting, mutual-recursion
//! function/binding SCC typing with Bourdoncle WTO widening, and negative-recursive
//! call-site classification (`R4-02a/rec-scc`).
//!
//! All graph and type traversals are strictly iterative (`O(V + E)` Tarjan SCC
//! and Bourdoncle WTO worklists, zero native recursion, `#![forbid(unsafe_code)]`).

mod calls;
mod types;
mod types_split;
mod widen;
mod wto;
mod wto_bridge;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_types::{TypeArena, TypeId};

use crate::env::TypedUnit;
use crate::fix_check::FixClassification;

pub use calls::{NonTotalCallSite, NonTotalReason};
pub(crate) use calls::{
    collect_negative_rec_call_sites, push_decl_exprs, push_expr_children_with_owner,
};
pub use types::lower_all_type_sccs;
pub(crate) use wto::check_ordered_decl_sccs;
pub use wto::infer_recursive_fn_scc_wto;

/// Stable diagnostic code: unguarded (non-contractive) recursive type cycle.
pub const E_REC_NON_CONTRACTIVE: &str = "E_REC_NON_CONTRACTIVE";
/// Stable diagnostic code: non-regular (growing polymorphic) recursive type.
pub const E_REC_NON_REGULAR: &str = "E_REC_NON_REGULAR";
/// Stable diagnostic code: recursive variable in non-monotone-in-emptiness position.
pub const E_REC_NON_MONOTONE: &str = "E_REC_NON_MONOTONE";
/// Stable diagnostic code: recursive type lowering exceeded polynomial node budget.
pub const E_REC_BUDGET_EXCEEDED: &str = "E_REC_BUDGET_EXCEEDED";

/// Field-wise SCC splitting summary for a recursive `struct` declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructFieldSplitInfo {
    /// Definition handle of the recursive `struct`.
    pub struct_def: DefId,
    /// Fields whose field-level SCC is acyclic and were lowered directly as closed types.
    pub acyclic_fields: Vec<SymId>,
    /// Fields participating in a cyclic field-level SCC inside the minimal `mu_group`.
    pub cyclic_fields: Vec<SymId>,
    /// Total number of field-level Tarjan SCCs computed for this struct's type SCC.
    pub field_scc_count: usize,
}

/// Metadata recorded for a recursive `type` / `struct` SCC lowered into `TypeNode::Mu`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecTypeSccInfo {
    /// Sorted `DefId`s of declarations in this recursive type SCC.
    pub members: Vec<DefId>,
    /// True iff this SCC contains a recursive cycle (`members.len() > 1` or self-edge).
    pub is_recursive: bool,
    /// True iff any member's lowered `Mu` type contains a negative recursive occurrence.
    pub has_negative_occurrence: bool,
    /// True iff every lowered member is eligible for structural `.fold`.
    pub fold_eligible: bool,
    /// Per-struct field-wise SCC split summaries within this type SCC.
    pub field_splits: Vec<StructFieldSplitInfo>,
}

/// Metadata recorded for a recursive function or binding SCC checked via Bourdoncle WTO.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnSccInfo {
    /// Sorted `DefId`s of declarations belonging to this recursive SCC.
    pub members: Vec<DefId>,
    /// True iff this SCC is cyclic (`members.len() > 1` or self-edge).
    pub is_recursive: bool,
    /// Bourdoncle WTO widening head `DefId`s selected for this SCC.
    pub wto_heads: Vec<DefId>,
    /// Number of WTO fixpoint passes executed until stabilization.
    pub wto_iterations: usize,
    /// True iff deterministic domain/type widening fired during fixpoint iteration.
    pub widened: bool,
}

/// Unit-level recursion, field-splitting, WTO fixpoint, and non-total call summary
/// stored on [`crate::TypeEnv`] and [`TypedUnit`] for downstream `R4-02a` passes.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RecUnitSummary {
    /// Recursive `type` and `struct` SCCs lowered into contractive `TypeNode::Mu`.
    pub type_sccs: Vec<RecTypeSccInfo>,
    /// `O(1)` index of type/struct `DefId`s with negative recursive occurrences.
    pub negative_rec_defs: FastHashSet<DefId>,
    /// `O(1)` index of type/struct `DefId`s eligible for structural `.fold`.
    pub fold_eligible_defs: FastHashSet<DefId>,
    /// Recursive function/binding SCCs typed via Bourdoncle WTO fixpoints.
    pub fn_sccs: Vec<FnSccInfo>,
    /// Call sites statically flagged as potentially non-terminating (e.g. negative `Mu`).
    pub non_total_calls: Vec<NonTotalCallSite>,
    /// Per-loop `fix` vs `gen` classifications stored for downstream `gen-zir`/`term-verify`.
    pub fix_classifications: FastHashMap<ExprId, FixClassification>,
    /// Target arity recorded when a value-position overload selects an arm with trailing defaults.
    pub(crate) selected_expr_arities: FastHashMap<ExprId, u32>,
    /// Target arity recorded when a punned argument/field selects an overload arm with trailing defaults.
    pub(crate) selected_pun_arities: FastHashMap<crate::infer_step::PunSite, u32>,
}

impl RecUnitSummary {
    /// Returns `true` iff `def` is a recursive type/struct with a negative occurrence.
    #[must_use]
    pub fn is_negative_rec_type(&self, def: DefId) -> bool {
        self.negative_rec_defs.contains(&def)
    }

    /// Returns `true` iff `def` is a recursive type/struct eligible for `.fold`.
    #[must_use]
    pub fn is_fold_eligible_type(&self, def: DefId) -> bool {
        self.fold_eligible_defs.contains(&def)
    }

    /// Returns the field-wise SCC split record for recursive struct `def`, if any.
    #[must_use]
    pub fn struct_field_split(&self, def: DefId) -> Option<&StructFieldSplitInfo> {
        self.type_sccs
            .iter()
            .flat_map(|scc| scc.field_splits.iter())
            .find(|split| split.struct_def == def)
    }

    /// Returns the recursive function SCC record containing `def`, if any.
    #[must_use]
    pub fn fn_scc_of(&self, def: DefId) -> Option<&FnSccInfo> {
        self.fn_sccs
            .iter()
            .find(|scc| scc.members.binary_search(&def).is_ok())
    }
}

impl TypedUnit {
    /// Returns the unit-level recursive type/struct/function SCC summary.
    #[must_use]
    pub const fn rec_summary(&self) -> &RecUnitSummary {
        &self.rec_summary
    }

    /// Returns the overload-selected [`DefId`] for a punned call argument (`name:`), if any.
    #[must_use]
    pub fn selected_call_arg_pun(&self, expr: ExprId, idx: usize) -> Option<DefId> {
        let idx = u32::try_from(idx).ok()?;
        self.selected_pun_entry(crate::infer_step::PunSite::CallArg(expr, idx))
            .flatten()
    }

    /// Returns the overload-selected [`DefId`] for a punned record field (`{ name: }`), if any.
    #[must_use]
    pub fn selected_record_field_pun(&self, expr: ExprId, idx: usize) -> Option<DefId> {
        let idx = u32::try_from(idx).ok()?;
        self.selected_pun_entry(crate::infer_step::PunSite::RecordField(expr, idx))
            .flatten()
    }
}

/// Iteratively peels outermost closed contractive `TypeNode::Mu` wrappers in `O(1)`
/// amortized steps via `TypeArena::unfolded_mu`, returning the guarded head node.
#[must_use]
pub(crate) fn peel_mu_head(arena: &TypeArena, mut ty: TypeId) -> TypeId {
    for _ in 0..64 {
        let Some(unfolded) = arena.unfolded_mu(ty) else {
            break;
        };
        ty = unfolded;
    }
    ty
}

/// Convenience constructor for non-total call site metadata shared across modules.
#[must_use]
pub(crate) const fn make_non_total_call(
    call_expr: ExprId,
    enclosing_def: Option<DefId>,
    callee_ty: TypeId,
    span: Span,
    reason: NonTotalReason,
) -> NonTotalCallSite {
    NonTotalCallSite {
        call_expr,
        enclosing_def,
        callee_ty,
        span,
        reason,
    }
}
