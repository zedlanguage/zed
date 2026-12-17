//! Static sequence order-relation lattice, monotone order propagation,
//! `chunkBy` order-certificate synthesis, static sort-pruning discharge, and
//! range-slice key-order checking (`R3-02b2/seq-order`).

use zed_hash::{FastHashMap, FastHashSet};
use zed_resolve::DefId;
use zed_syntax::ast::ExprId;
use zed_types::TypeId;

mod ast_walk;
mod check;
mod check_helpers;
pub(crate) mod check_slice;
mod chunk;
mod discharge;
pub(crate) mod field_alg;
pub(crate) mod key_extract;
pub(crate) mod lattice;
mod mono_alg;
mod monotone;
mod propagate;
mod slice_diag;

pub(crate) use ast_walk::{contains_control_or_discarded_stmt, push_expr_children};
pub(crate) use check::{try_check_order_field, try_check_order_method};
pub(crate) use check_helpers::expected_builtin_method_param_types;
pub(crate) use check_slice::extract_order_coll_shape;
pub use chunk::{ChunkByCertificate, ChunkByGrouping, synthesize_chunk_by_cert};
pub use discharge::{SortPruningDecision, SortPruningPlan, SortRequest, discharge_sort_pruning};
pub use field_alg::canonicalize_key_expr;
pub(crate) use field_alg::{array_len_bounds, bytes_shape, preserve_array_len_type};
pub use lattice::{OrderDir, OrderKeyId, OrderRelation, SeqOrderFact};
pub use mono_alg::{Monotonicity, propagate_monotone_order};
pub use monotone::{
    classify_key_expr_monotonicity, classify_piecewise_monotonicity, classify_witness_monotonicity,
};
pub(crate) use propagate::{propagate_expr_order, record_callable_return_order};
pub use slice_diag::{
    E_UNPROVED_KEY_ORDER, RangeSliceKind, RangeSlicePlan, SliceByKeyCheck, SliceByKeyDiagCtx,
    check_slice_by_key_requirement,
};

use crate::env::TypedUnit;

/// Recorded static order-analysis plan attached to a checked collection expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SeqOrderPlan {
    /// Discharged sort-pruning plan (`ElideNoOp` / `ReverseOnly` / `StableSort`).
    Sort(SortPruningPlan),
    /// Synthesized `chunkBy` order certificate (`GlobalUniqueKeys` vs `ContiguousRunsOnly`).
    ChunkBy(ChunkByCertificate),
    /// Checked positional or key-ordered range-slice view plan.
    RangeSlice(RangeSlicePlan),
    /// Direction-flipping order reversal (`reverse`).
    Reverse {
        /// Order fact observed before reversal.
        input_order: SeqOrderFact,
        /// Flipped order fact guaranteed after reversal.
        output_order: SeqOrderFact,
    },
    /// Element-wise `.map` order propagation via monotone witness classification.
    MapOrder {
        /// Classified monotonicity of the mapping lambda.
        monotonicity: Monotonicity,
        /// Input sequence order fact.
        input_order: SeqOrderFact,
        /// Propagated output sequence order fact.
        output_order: SeqOrderFact,
    },
    /// Subsequence-preserving `.where` / `.filter` / `discard` order propagation.
    FilterOrder {
        /// Input sequence order fact.
        input_order: SeqOrderFact,
        /// Preserved output sequence order fact.
        output_order: SeqOrderFact,
    },
    /// `.orderedValues` dense rank materialization preserving or establishing order.
    OrderedValues {
        /// Input collection order fact.
        input_order: SeqOrderFact,
        /// Output dense-rank sequence order fact.
        output_order: SeqOrderFact,
    },
}

/// Per-unit static sequence order table stored on [`crate::TypeEnv`] and moved
/// immutably into [`TypedUnit`].
#[derive(Clone, Debug, Default)]
pub(crate) struct OrderTable {
    expr_facts: FastHashMap<ExprId, SeqOrderFact>,
    def_facts: FastHashMap<DefId, SeqOrderFact>,
    fn_ret_facts: FastHashMap<DefId, SeqOrderFact>,
    expr_key_types: FastHashMap<ExprId, TypeId>,
    def_key_types: FastHashMap<DefId, TypeId>,
    fn_ret_key_types: FastHashMap<DefId, TypeId>,
    array_derived_exprs: FastHashSet<ExprId>,
    array_derived_defs: FastHashSet<DefId>,
    array_derived_fn_rets: FastHashSet<DefId>,
    plans: FastHashMap<ExprId, SeqOrderPlan>,
    coll_part_win: FastHashMap<ExprId, crate::coll_part_win::CollPartWinPlan>,
}

impl OrderTable {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn has_expr_fact(&self, id: ExprId) -> bool {
        self.expr_facts.contains_key(&id)
    }

    pub(crate) fn stored_expr_fact(&self, id: ExprId) -> Option<&SeqOrderFact> {
        self.expr_facts.get(&id)
    }

    pub(crate) fn expr_fact(&self, id: ExprId) -> SeqOrderFact {
        self.expr_facts
            .get(&id)
            .cloned()
            .unwrap_or(SeqOrderFact::Unknown)
    }

    pub(crate) fn set_expr_fact(&mut self, id: ExprId, fact: SeqOrderFact) {
        self.expr_facts.insert(id, fact);
    }

    pub(crate) fn stored_def_fact(&self, def: DefId) -> Option<&SeqOrderFact> {
        self.def_facts.get(&def)
    }

    pub(crate) fn expr_key_type(&self, id: ExprId) -> Option<TypeId> {
        self.expr_key_types.get(&id).copied()
    }

    pub(crate) fn set_expr_key_type(&mut self, id: ExprId, ty: TypeId) {
        self.expr_key_types.insert(id, ty);
    }

    pub(crate) fn stored_def_key_type(&self, def: DefId) -> Option<TypeId> {
        self.def_key_types.get(&def).copied()
    }

    pub(crate) fn stored_fn_ret_key_type(&self, def: DefId) -> Option<TypeId> {
        self.fn_ret_key_types.get(&def).copied()
    }

    pub(crate) fn set_fn_ret_key_type(&mut self, def: DefId, ty: TypeId) {
        self.fn_ret_key_types.insert(def, ty);
    }

    pub(crate) fn mark_array_derived(&mut self, id: ExprId) {
        self.array_derived_exprs.insert(id);
    }

    pub(crate) fn is_array_derived(&self, id: ExprId) -> bool {
        self.array_derived_exprs.contains(&id)
    }

    pub(crate) fn is_def_array_derived(&self, def: DefId) -> bool {
        self.array_derived_defs.contains(&def)
    }

    pub(crate) fn mark_fn_ret_array_derived(&mut self, def: DefId) {
        self.array_derived_fn_rets.insert(def);
    }

    pub(crate) fn is_fn_ret_array_derived(&self, def: DefId) -> bool {
        self.array_derived_fn_rets.contains(&def)
    }

    pub(crate) fn bind_def_from_expr(&mut self, def: DefId, val_expr: ExprId) {
        if let Some(fact) = self.expr_facts.get(&val_expr).cloned() {
            self.def_facts.insert(def, fact);
        }
        if let Some(kty) = self.expr_key_types.get(&val_expr).copied() {
            self.def_key_types.insert(def, kty);
        }
        if self.array_derived_exprs.contains(&val_expr) {
            self.array_derived_defs.insert(def);
        }
    }

    pub(crate) fn stored_fn_ret_fact(&self, def: DefId) -> Option<&SeqOrderFact> {
        self.fn_ret_facts.get(&def)
    }

    pub(crate) fn set_fn_ret_fact(&mut self, def: DefId, fact: SeqOrderFact) {
        self.fn_ret_facts.insert(def, fact);
    }

    pub(crate) fn record_plan(&mut self, id: ExprId, plan: SeqOrderPlan) {
        self.plans.insert(id, plan);
    }

    pub(crate) fn record_coll_part_win(
        &mut self,
        id: ExprId,
        plan: crate::coll_part_win::CollPartWinPlan,
    ) {
        self.coll_part_win.insert(id, plan);
    }

    pub(crate) fn coll_part_win_plan(
        &self,
        id: ExprId,
    ) -> Option<&crate::coll_part_win::CollPartWinPlan> {
        self.coll_part_win.get(&id)
    }
}

impl TypedUnit {
    /// Returns the statically inferred [`SeqOrderFact`] for expression `expr`
    /// (`SeqOrderFact::Unknown` when no order was established).
    #[must_use]
    pub fn expr_order_fact(&self, expr: ExprId) -> SeqOrderFact {
        self.orders.expr_fact(expr)
    }

    /// Returns the statically inferred [`SeqOrderFact`] bound to definition `def`
    /// (`SeqOrderFact::Unknown` when absent).
    #[must_use]
    pub fn def_order_fact(&self, def: DefId) -> SeqOrderFact {
        self.orders
            .def_facts
            .get(&def)
            .cloned()
            .unwrap_or(SeqOrderFact::Unknown)
    }

    /// Returns the recorded [`SeqOrderPlan`] for expression `expr`, if any.
    #[must_use]
    pub fn order_plan(&self, expr: ExprId) -> Option<&SeqOrderPlan> {
        self.orders.plans.get(&expr)
    }

    /// Returns the synthesized [`ChunkByCertificate`] for a `chunkBy` expression, if any.
    #[must_use]
    pub fn chunk_by_cert(&self, expr: ExprId) -> Option<&ChunkByCertificate> {
        match self.orders.plans.get(&expr) {
            Some(SeqOrderPlan::ChunkBy(cert)) => Some(cert),
            _ => None,
        }
    }

    /// Returns the discharged [`SortPruningPlan`] for a `sort`/`sortBy` expression, if any.
    #[must_use]
    pub fn sort_pruning_plan(&self, expr: ExprId) -> Option<&SortPruningPlan> {
        match self.orders.plans.get(&expr) {
            Some(SeqOrderPlan::Sort(plan)) => Some(plan),
            _ => None,
        }
    }

    /// Returns the discharged [`SortPruningDecision`] for a `sort`/`sortBy` expression, if any.
    #[must_use]
    pub fn sort_pruning_decision(&self, expr: ExprId) -> Option<SortPruningDecision> {
        self.sort_pruning_plan(expr).map(|p| p.decision)
    }

    /// Returns the checked [`RangeSlicePlan`] for a `slice`/`sliceByKey`/`take`/`drop` expression.
    #[must_use]
    pub fn range_slice_plan(&self, expr: ExprId) -> Option<&RangeSlicePlan> {
        match self.orders.plans.get(&expr) {
            Some(SeqOrderPlan::RangeSlice(plan)) => Some(plan),
            _ => None,
        }
    }
}
