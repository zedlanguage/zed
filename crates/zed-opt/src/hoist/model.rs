//! Plan, witness, refusal, and report types for soft-reactive RVSDG hoisting.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_hash::{Digest, FastHashSet};
use zed_zir::{NodeId, RegionId, ZirError, ZirModule};

/// Domain tag for canonical BLAKE3 hoisting report digests.
pub const DOM_HOIST_REPORT_V1: &str = "zed.opt.hoist.report.v1";

/// Hoisting strategy requested for a single invariant RVSDG node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HoistKind {
    /// Lift all the way to the function's outermost non-loop scope (`depth == 0`).
    InitOnce,
    /// Lift strictly above inner loops down to `target_depth` (`0` = outermost function body).
    LoopInvariant {
        /// Target loop nesting depth after hoisting (`< current_depth`).
        target_depth: u16,
        /// When `true`, fallible ops inside unproven 0-trip loops remain lazy-guarded inside the loop.
        lazy_guarded: bool,
    },
}

/// One candidate node hoisting request inside a [`HoistPlan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HoistDirective {
    /// Target ZIR node to hoist.
    pub node: NodeId,
    /// Requested hoisting kind and target depth.
    pub kind: HoistKind,
}

/// Self-contained hoisting plan and safety side-tables consumed by
/// [`crate::hoist::hoist_invariant_subgraphs`].
#[derive(Clone, Debug, Default)]
pub struct HoistPlan {
    /// Ordered list of candidate nodes to hoist (duplicates fail closed on the second entry).
    pub directives: Vec<HoistDirective>,
    /// `Theta` loop nodes statically proved to execute at least once ($T_{\min} \ge 1$).
    pub known_non_zero_trip_loops: FastHashSet<NodeId>,
    /// Fallible nodes whose failure atoms (`#divByZero`, `#outOfBounds`) are statically discharged.
    pub discharged_fallible_nodes: FastHashSet<NodeId>,
    /// Nodes tainted by `#secret` or residing inside `@cryptosafe` (never hoisted).
    pub secret_nodes: FastHashSet<NodeId>,
    /// Nodes known to perform impure effects (never hoisted).
    pub impure_nodes: FastHashSet<NodeId>,
}

/// Exact fail-closed reason why a candidate hoist directive was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HoistRefusalReason {
    /// `NodeId` does not exist in `module.nodes`.
    NodeOutOfBounds,
    /// Duplicate hoisting directive for the same `NodeId`.
    DuplicateDirective,
    /// Node does not reside inside any `Theta` loop (`depth == 0`).
    NotInLoop,
    /// Requested `target_depth` is not strictly shallower than the node's current loop depth.
    TargetDepthNotShallower,
    /// Node is impure (`PortCall`, non-pure `EdgeFact`, or marked in `impure_nodes`).
    ImpureNode,
    /// Node is `#secret` or inside a `@cryptosafe` region.
    SecretOrCryptosafe,
    /// Node sits inside a conditional (`Gamma`/`ElseHandle`/`ParBool`/`ParFork`) region.
    ConditionalRegion,
    /// Fallible operation cannot be unguardedly lifted out of a potentially zero-trip loop.
    FallibleInZeroTripLoop,
    /// At least one input depends on a loop-varying parameter or unhoisted inner value.
    LoopVariantDependency,
    /// Structural control/meta node (`Theta`, `Gamma`, `Return`, `LoadParam`, `Lambda`, `Apply`)
    /// cannot be hoisted.
    UnsupportedNodeKind,
}

/// Verifiable witness recording one completed RVSDG hoist move.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HoistWitness {
    /// Hoisted ZIR node identifier.
    pub node: NodeId,
    /// Original enclosing `ThetaBody` region.
    pub from_region: RegionId,
    /// Destination dominating ancestor region.
    pub to_region: RegionId,
    /// Original loop nesting depth (`>= 1`).
    pub from_depth: u16,
    /// Destination loop nesting depth (`< from_depth`).
    pub to_depth: u16,
    /// Hoisting kind applied.
    pub kind: HoistKind,
    /// Count of invariant `Theta` parameter inputs remapped to outer values.
    pub remapped_inputs: usize,
}

/// Recorded fail-closed refusal for a candidate directive.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HoistRefusal {
    /// Refused ZIR node identifier.
    pub node: NodeId,
    /// Exact refusal reason.
    pub reason: HoistRefusalReason,
}

/// Summary report and canonical BLAKE3 digest for a [`crate::hoist::hoist_invariant_subgraphs`] run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HoistReport {
    /// Ordered witnesses for all hoisted nodes.
    pub witnesses: Vec<HoistWitness>,
    /// Ordered fail-closed refusals for all rejected directives.
    pub refusals: Vec<HoistRefusal>,
    /// Fallible invariant nodes retained safely inside 0-trip loops under lazy-init guard semantics.
    pub lazy_guarded_nodes: Vec<NodeId>,
    /// Count of nodes hoisted via [`HoistKind::InitOnce`].
    pub hoisted_init_once: usize,
    /// Count of nodes hoisted via [`HoistKind::LoopInvariant`].
    pub hoisted_loop_invariant: usize,
    /// Count of directives refused for safety, invariance, or bounds reasons.
    pub refused_unsafe_count: usize,
    /// Canonical BLAKE3 digest over all witnesses, lazy-guarded nodes, and refusals.
    pub hoist_digest: Digest,
}

/// Complete result of [`crate::hoist::hoist_invariant_subgraphs`]: validated rewritten ZIR + report.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HoistOutcome {
    /// Structurally validated rewritten [`ZirModule`].
    pub module: ZirModule,
    /// Deterministic hoisting report with witnesses and refusals.
    pub report: HoistReport,
}

/// Errors returned by [`crate::hoist::hoist_invariant_subgraphs`].
#[derive(Clone, Debug, Error, PartialEq, Eq)]
pub enum HoistError {
    /// Input module failed structural ZIR validation before hoisting.
    #[error("input ZIR module failed validation before hoisting: {0}")]
    InvalidInputModule(#[from] ZirError),
    /// Rewritten module failed post-hoist structural ZIR validation (invariant bug guard).
    #[error("hoisted ZIR module failed post-pass validation: {0}")]
    PostHoistValidationFailed(ZirError),
    /// Flat value pool exceeded `u32` capacity.
    #[error("ZIR pool capacity overflow while hoisting ({0})")]
    CapacityOverflow(&'static str),
}
