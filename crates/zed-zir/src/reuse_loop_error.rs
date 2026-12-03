//! Typed fail-closed error definitions for [`super::ReuseLoopPlan`] planning,
//! independent verification, TRMC lowering, and anti-OOM binary codec.

use thiserror::Error;

use crate::error::ZirError;
use crate::ir::{FuncId, NodeId, RegionId, ValueId};
use crate::rc_insert::RcPlanError;

/// Typed fail-closed error returned by reuse-loop planning, verification, or codec.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ReuseLoopError {
    /// Underlying [`crate::ZirModule`] failed structural validation.
    #[error("ZIR module failed structural validation: {0}")]
    InvalidZir(#[from] ZirError),
    /// Underlying Perceus RC planning or balance verification failed.
    #[error("Perceus RC balance error: {0}")]
    RcBalance(#[from] RcPlanError),
    /// A [`super::ReuseSitePlan`] violated layout/target/non-aliasing/restitution invariants.
    #[error("invalid reuse site at node {target_node} in region {region}: {reason}")]
    InvalidReuseSite {
        /// Owning region.
        region: RegionId,
        /// Target allocation node.
        target_node: NodeId,
        /// Violation detail.
        reason: &'static str,
    },
    /// A [`super::ReuseSitePlan`] forged `StaticUnconditionalInPlace` on a non-unique value.
    #[error("forged static AliasClass::Unique reuse on {value} at node {target_node}: {reason}")]
    ForgedUniqueReuse {
        /// Value lacking static uniqueness proof.
        value: ValueId,
        /// Allocation node claiming unconditional in-place overwrite.
        target_node: NodeId,
        /// Reason static uniqueness was not proved.
        reason: &'static str,
    },
    /// A [`super::FuncEscapeSummary`] claimed a non-escaping bit that can escape or is out of range.
    #[error(
        "forged nonescaping_fn_params bitmask on {func}: claimed 0x{claimed:x}, verified 0x{verified:x}"
    )]
    ForgedNonEscapingMask {
        /// Function with invalid bitmask.
        func: FuncId,
        /// Claimed bitmask.
        claimed: u64,
        /// Independently verified sound bitmask.
        verified: u64,
    },
    /// A closure classified as [`super::ClosureAllocMode::FrameCallable`] may escape or has wrong sentinel.
    #[error("escaping or malformed FrameCallable closure at node {lambda_node}: {reason}")]
    EscapingFrameCallable {
        /// Offending `Lambda` node.
        lambda_node: NodeId,
        /// Reason the closure cannot be stack-allocated.
        reason: &'static str,
    },
    /// A [`super::TrmcLoweredFunc`] entry failed linearity, self-call elimination, or drop-safety checks.
    #[error("invalid Value-Hole TRMC plan on {func}: {reason}")]
    InvalidTrmcPlan {
        /// Offending function.
        func: FuncId,
        /// Reason TRMC invariants failed.
        reason: &'static str,
    },
    /// Summary statistics disagree with the plan vectors.
    #[error("ReuseLoopStats mismatch: {reason}")]
    StatsMismatch {
        /// Discrepancy detail.
        reason: &'static str,
    },
    /// Embedded BLAKE3 digest disagrees with recomputed α-invariant digest.
    #[error("ReuseLoopPlan digest mismatch")]
    DigestMismatch,
    /// Binary codec rejected malformed, truncated, or anti-OOM-violating bytes.
    #[error("ReuseLoopPlan binary codec error: {reason}")]
    Codec {
        /// Specific codec error description.
        reason: &'static str,
    },
}
