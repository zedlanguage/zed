//! Typed error definitions for static share analysis and plan verification.

use thiserror::Error;
use zed_hash::Digest;

use crate::error::ZirError;
use crate::ir::{FuncId, NodeId, RegionId, ValueId};
use crate::share::PromoteSite;

/// Typed error returned by [`crate::analyze_share`] and [`crate::verify_share_plan`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ShareError {
    /// Underlying [`crate::ZirModule`] failed structural validation.
    #[error("ZIR module failed structural validation: {0}")]
    InvalidZir(#[from] ZirError),
    /// A handle in [`crate::ShareRoots`] is out of bounds for the module.
    #[error("invalid share root {kind}({index}) exceeds bound {bound}")]
    InvalidRoot {
        /// Name of the offending root set.
        kind: &'static str,
        /// Raw handle index.
        index: u32,
        /// Module table length.
        bound: usize,
    },
    /// One of the dense plan maps does not match the module's arena length.
    #[error("share plan table `{table}` length {got} does not match expected {expected}")]
    PlanSizeMismatch {
        /// Plan table name.
        table: &'static str,
        /// Expected module arena length.
        expected: usize,
        /// Actual plan table length.
        got: usize,
    },
    /// A `region_parallel` flag disagrees with parallel scope reachability.
    #[error("region_parallel mismatch for {region}: expected {expected}, found {got}")]
    RegionParallelMismatch {
        /// Offending region.
        region: RegionId,
        /// Expected parallel reachability.
        expected: bool,
        /// Actual flag in the plan.
        got: bool,
    },
    /// A `Local` value escaped into a shared seed, parallel boundary, or port channel.
    #[error("unpromoted Local value {value} escapes at {reason} (region {region}, node {node:?})")]
    UnpromotedEscape {
        /// Region where the escape occurs.
        region: RegionId,
        /// Optional node at the escape site.
        node: Option<NodeId>,
        /// Escaping value illegally marked `Local`.
        value: ValueId,
        /// Description of the violated boundary.
        reason: &'static str,
    },
    /// A container constructor, persistent update, or projection disagrees on child/parent share mode.
    #[error(
        "container share mismatch at node {node} (slot {slot}): input {input} vs output {output}"
    )]
    ContainerShareMismatch {
        /// Container or projection primitive node.
        node: NodeId,
        /// Aliasing operand slot index.
        slot: usize,
        /// Input value.
        input: ValueId,
        /// Output value.
        output: ValueId,
    },
    /// A `Lambda` closure or indirect `Apply` disagrees on capture/param/result/callee share mode.
    #[error("closure share mismatch at node {node}: {lhs} vs {rhs} ({reason})")]
    ClosureShareMismatch {
        /// `Lambda` or indirect `Apply` node.
        node: NodeId,
        /// First value in the mismatched pair.
        lhs: ValueId,
        /// Second value in the mismatched pair.
        rhs: ValueId,
        /// Description of the violated closure invariant.
        reason: &'static str,
    },
    /// A `Gamma`, `Theta`, `ElseHandle`, or `LoadParam` edge disagrees on share mode.
    #[error("control-flow share mismatch at node {node} in region {region}: {lhs} vs {rhs}")]
    ControlFlowShareMismatch {
        /// Structural control node.
        node: NodeId,
        /// Enclosing region.
        region: RegionId,
        /// Source value.
        lhs: ValueId,
        /// Target value.
        rhs: ValueId,
    },
    /// A direct `Apply` call disagrees with the callee's parameter or result share mode.
    #[error("call share mismatch at node {node} calling {callee}: {caller_val} vs {callee_val}")]
    CallShareMismatch {
        /// Direct `Apply` node.
        node: NodeId,
        /// Called function.
        callee: FuncId,
        /// Caller argument or output value.
        caller_val: ValueId,
        /// Callee parameter or result value.
        callee_val: ValueId,
    },
    /// A [`crate::FuncShareSummary`] disagrees with the function's body region or parallel reachability.
    #[error("function summary mismatch for {func}: {reason}")]
    FuncSummaryMismatch {
        /// Offending function.
        func: FuncId,
        /// Description of the discrepancy.
        reason: &'static str,
    },
    /// A required atomic promotion boundary site is missing from `promote_to_atomic`.
    #[error("missing required promote_to_atomic site: {site:?}")]
    MissingPromoteSite {
        /// Required promotion boundary absent from the plan.
        site: PromoteSite,
    },
    /// `promote_to_atomic` is unsorted, duplicated, or references a scalar/`Local`/invalid value.
    #[error("invalid promote_to_atomic entry ({reason}): {site:?}")]
    InvalidPromoteSite {
        /// Offending promotion site.
        site: PromoteSite,
        /// Description of the violated promotion invariant.
        reason: &'static str,
    },
    /// `plan.digest` does not match the recomputed BLAKE3 digest.
    #[error("share plan digest mismatch: expected {expected}, found {found}")]
    DigestMismatch {
        /// Recomputed digest.
        expected: Digest,
        /// Stored digest.
        found: Digest,
    },
}
