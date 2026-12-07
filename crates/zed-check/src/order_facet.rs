//! Ordering-preservation (`order(...)`), `@nonblocking`, and structural
//! capability-flow (`CapabilitySummary`) safety facets layered atop
//! dead-branch-excluded [`crate::effects::EffectTable`] (`R6-01b/order-cap`,
//! `design/04-04 §5 & §6.2`, `design/03-06 §6.4, §6.7 & §6.10`,
//! `design/05-02 §2.1, §2.5 & §2.10`).
//!
//! All passes are strictly iterative `O(|AST| + V + E)` with zero unbounded
//! recursion, zero global caches, and `O(1)` zero-allocation summary queries.

#![forbid(unsafe_code)]

mod alias_resolve;
mod analyze;
mod capability;
mod collect;
mod eval;
mod eval_ops;
mod nonblocking;
mod order_rules;
mod scc;
mod scc_policy;

use zed_diag::DiagBag;
use zed_ds::DenseMap;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_resolve::{Capability, DefId, ResolvedUnit};
use zed_syntax::ast::{AstArena, DeclId, ExprId};

use crate::effects::{EffectTable, ExternalEffects};
use crate::env::TypedUnit;

pub use self::analyze::{
    OrderCapConfig, analyze_unit_order_cap, analyze_unit_order_cap_with_config,
};
pub use self::capability::{
    CapabilityPolicy, CapabilitySummary, CapabilityViolation, MainMisuseKind,
};
pub use self::nonblocking::{
    BlockingReason, NonblockingStatus, NonblockingViolation, check_nonblocking_port_policy,
};
pub use self::order_rules::{
    OrderLevelFacet, PortOrderMode, check_order_join, check_order_without,
    order_participates_in_typing, order_participates_in_value_equality,
};

/// Permanent diagnostic code emitted when a collection join combines conflicting `order(...)` facets.
pub const E_ORDER_JOIN_CONFLICT: &str = "E_ORDER_JOIN_CONFLICT";
/// Permanent diagnostic code emitted for invalid `without order(...)` removal (`design/04-04 §2.3.5`).
pub const E_ORDER_INVALID_WITHOUT: &str = "E_ORDER_INVALID_WITHOUT";
/// Permanent diagnostic code emitted when a `@nonblocking` function reaches a blocking operation.
pub const E_NONBLOCKING_VIOLATION: &str = "E_NONBLOCKING_VIOLATION";
/// Permanent diagnostic code emitted under `--strict` when `@nonblocking` relies on an assumed FFI annotation.
pub const E_NONBLOCKING_ASSUMED_STRICT: &str = "E_NONBLOCKING_ASSUMED_STRICT";
/// Permanent diagnostic code emitted when live code reaches an ungranted ambient capability.
pub const E_CAPABILITY_DENIED: &str = "E_CAPABILITY_DENIED";
/// Permanent diagnostic code emitted when `main` is called or used as a first-class value (`design/03-06 §6.4`).
pub const E_CAPABILITY_MAIN_VALUE: &str = "E_CAPABILITY_MAIN_VALUE";
/// Framed BLAKE3 tag for quiescent [`OrderCapSummary`] content digests (`design/05-02 §2.10`).
pub const ORDER_CAP_SUMMARY_HASH_TAG: &str = "zed.check.order_cap.summary.v1";

static EMPTY_ORDER_CAP_SUMMARY: OrderCapSummary = OrderCapSummary {
    effects: ExternalEffects::PURE,
    order: OrderLevelFacet::Unordered,
    nonblocking: NonblockingStatus::Nonblocking,
    capabilities: CapabilitySummary {
        effects: ExternalEffects::PURE,
        required: Vec::new(),
        passed_port_params: Vec::new(),
        digest: Digest::ZERO,
    },
    digest: Digest::ZERO,
};

/// Quiescent, dead-branch-excluded summary combining external effects, level
/// ordering, `@nonblocking` status, and structural capability demands
/// (`design/05-02 §2.1 & §2.10`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OrderCapSummary {
    /// Dead-branch-excluded external effects inherited from [`EffectTable`].
    pub effects: ExternalEffects,
    /// Preserved or declared collection/port level ordering facet (`design/04-04 §5`).
    pub order: OrderLevelFacet,
    /// Transitive live `@nonblocking` status (`design/03-06 §6.7`).
    pub nonblocking: NonblockingStatus,
    /// Transitive live structural capability demands (`design/04-04 §6.2`).
    pub capabilities: CapabilitySummary,
    /// Interner-independent framed BLAKE3 digest for quiescent early cutoff.
    pub digest: Digest,
}

impl OrderCapSummary {
    /// Returns the pure, unordered, nonblocking, grant-free bottom summary.
    #[must_use]
    pub fn empty() -> Self {
        EMPTY_ORDER_CAP_SUMMARY.clone()
    }

    /// Returns `true` in `O(1)` iff this summary reaches no blocking operations.
    #[must_use]
    pub const fn is_nonblocking(&self) -> bool {
        !self.nonblocking.is_blocking()
    }

    /// Returns `true` in `O(log k)` (`0 B`) iff `cap` is demanded along live paths.
    #[must_use]
    pub fn has_capability(&self, cap: &Capability) -> bool {
        self.capabilities.has_capability(cap)
    }
}

/// Computes an interner-independent framed BLAKE3 digest over an [`OrderCapSummary`].
#[must_use]
pub fn compute_order_cap_digest(summary: &OrderCapSummary) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(ORDER_CAP_SUMMARY_HASH_TAG);
    h.write_bool(summary.effects.reads_external);
    h.write_bool(summary.effects.writes_external);
    summary.order.write_hash(&mut h);
    summary.nonblocking.write_hash(&mut h);
    h.write_digest(summary.capabilities.digest);
    h.finish()
}

/// Dense unit-wide table of quiescent [`OrderCapSummary`] facts and violations
/// with `O(1)` zero-allocation (`ExpectZero`) summary lookup methods.
#[derive(Clone, Debug, Default)]
pub struct OrderCapTable {
    /// Per-definition quiescent summaries (`DefId -> OrderCapSummary`).
    pub def_summaries: DenseMap<DefId, OrderCapSummary>,
    /// Per-expression quiescent summaries (`ExprId.0 -> OrderCapSummary`).
    pub expr_summaries: DenseMap<u32, OrderCapSummary>,
    /// Per-lambda invocation summaries (`ExprId.0 -> OrderCapSummary`).
    pub lambda_summaries: DenseMap<u32, OrderCapSummary>,
    /// Structured `@nonblocking` violations discovered along live paths.
    pub nonblocking_violations: Vec<NonblockingViolation>,
    /// Structured capability-grant violations discovered along live paths.
    pub capability_violations: Vec<CapabilityViolation>,
    /// Collected diagnostic bag covering ordering, nonblocking, and capability checks.
    pub diags: DiagBag,
}

impl OrderCapTable {
    /// Returns the quiescent [`OrderCapSummary`] for `def` in `O(1)` (`0 B`).
    #[must_use]
    pub fn def_summary(&self, def: DefId) -> &OrderCapSummary {
        self.def_summaries
            .get(def)
            .unwrap_or(&EMPTY_ORDER_CAP_SUMMARY)
    }

    /// Returns the quiescent [`OrderCapSummary`] for `expr` in `O(1)` (`0 B`).
    #[must_use]
    pub fn expr_summary(&self, expr: ExprId) -> &OrderCapSummary {
        self.expr_summaries
            .get(expr.0)
            .unwrap_or(&EMPTY_ORDER_CAP_SUMMARY)
    }

    /// Returns the quiescent invocation [`OrderCapSummary`] for lambda `expr` in `O(1)` (`0 B`).
    #[must_use]
    pub fn lambda_summary(&self, expr: ExprId) -> &OrderCapSummary {
        self.lambda_summaries
            .get(expr.0)
            .unwrap_or(&EMPTY_ORDER_CAP_SUMMARY)
    }

    /// Returns the quiescent [`CapabilitySummary`] for `def` in `O(1)` (`0 B`).
    #[must_use]
    pub fn def_capability_summary(&self, def: DefId) -> &CapabilitySummary {
        &self.def_summary(def).capabilities
    }

    /// Returns the quiescent [`CapabilitySummary`] for `expr` in `O(1)` (`0 B`).
    #[must_use]
    pub fn expr_capability_summary(&self, expr: ExprId) -> &CapabilitySummary {
        &self.expr_summary(expr).capabilities
    }

    /// Returns the quiescent [`OrderLevelFacet`] for `def` in `O(1)` (`0 B`).
    #[must_use]
    pub fn def_order_facet(&self, def: DefId) -> &OrderLevelFacet {
        &self.def_summary(def).order
    }

    /// Returns the quiescent [`OrderLevelFacet`] for `expr` in `O(1)` (`0 B`).
    #[must_use]
    pub fn expr_order_facet(&self, expr: ExprId) -> &OrderLevelFacet {
        &self.expr_summary(expr).order
    }

    /// Returns the quiescent [`NonblockingStatus`] for `def` in `O(1)` (`0 B`).
    #[must_use]
    pub fn def_nonblocking_status(&self, def: DefId) -> &NonblockingStatus {
        &self.def_summary(def).nonblocking
    }

    /// Returns `true` in `O(1)` (`0 B`) iff `def` reaches any blocking operation on live paths.
    #[must_use]
    pub fn def_is_blocking(&self, def: DefId) -> bool {
        self.def_summary(def).nonblocking.is_blocking()
    }

    /// Returns `true` in `O(log k)` (`0 B`) iff `def` demands `cap` along live paths.
    #[must_use]
    pub fn def_has_capability(&self, def: DefId, cap: &Capability) -> bool {
        self.def_summary(def).has_capability(cap)
    }

    /// Returns the precomputed canonical BLAKE3 digest for `def` in `O(1)` (`0 B`).
    #[must_use]
    pub fn def_digest(&self, def: DefId) -> Digest {
        self.def_summary(def).digest
    }

    /// Returns `true` iff any error-severity diagnostic was emitted.
    #[must_use]
    pub fn has_errors(&self) -> bool {
        self.diags.has_errors()
    }
}

/// Convenience entry point running dead-branch-excluded ordering, `@nonblocking`,
/// and capability-flow analysis directly on a checked [`TypedUnit`].
#[must_use]
pub fn check_typed_unit_order_cap(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    config: &OrderCapConfig,
) -> OrderCapTable {
    analyze_unit_order_cap_with_config(
        ast,
        top_decls,
        resolved,
        Some(typed),
        &typed.effects,
        interner,
        config,
    )
}

/// Publishes quiescent capability summaries for every definition in `table` into
/// `effects.def_facts` for downstream `CompileDag` specialization waves.
pub fn publish_capability_summaries_into_effects(
    table: &OrderCapTable,
    effects: &mut EffectTable,
    interner: &mut Interner,
) {
    let mut defs: Vec<DefId> = table.def_summaries.iter().map(|(d, _)| d).collect();
    defs.sort_by_key(|d| d.0);
    for def in defs {
        let cap_sum = table.def_capability_summary(def);
        if cap_sum.required.is_empty() {
            continue;
        }
        let mut merged = effects.def_fact_summary(def).clone();
        cap_sum.merge_into_fact_summary(interner, &mut merged);
        let _ = effects.def_facts.insert(def, merged);
    }
}
