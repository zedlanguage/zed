//! Tiny-TCB symbolic cost, critical-path depth, and memory-contract certificate
//! verifier (`R6-03/cost-plan`, `design/04-06 §6`, `design/04-02 §2.4, §5.3`).
//!
//! Depends only on `zed-hash`, `zed-num`, and `zed-zir`: ZERO dependency on
//! `zed-opt`, `zed-domains`, `zed-check`, `zed-stage`, `zed-codegen`, or
//! `zed-driver`.

#![forbid(unsafe_code)]

mod algebra;
pub mod codec;
pub mod dominance;
pub mod expr;
pub mod verify;

use thiserror::Error;
use zed_hash::Digest;
use zed_zir::CostHint;

pub use codec::{
    COST_CERT_HASH_TAG, KIND_COST_CERT, cost_cert_digest, decode_cost_cert, encode_cost_cert,
};
pub use dominance::{
    check_claim_dominates_zero_alloc, cost_at_most_dominates, cost_big_o_dominates,
    cost_little_o_dominates, monomial_big_o_dominates, monomial_little_o_dominates,
};
pub use expr::{
    CostExpr, CostMonomial, CostTerm, ExpFactor, MAX_COST_TERMS, MAX_EXP_BASE_BITS, MAX_EXP_POWER,
    MAX_LOG_EXP, MAX_MONO_FACTORS, MAX_POLY_EXP, SizeVar,
};
pub use verify::{verify_cost_cert, verify_cost_cert_with_subject};

use crate::Grade;

/// Maximum UTF-8 byte length of a super-linearithmic `reason: "..."` explanation.
pub const MAX_REASON_BYTES: usize = 512;

/// Canonical derived work, depth, and memory bounds published by `zed-check`
/// and independently audited by `zed-verify` (`design/05-05 §3.5`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CostBoundsSummary {
    /// Proved lower bound on abstract CPU work (`W_lb <= W_ub`).
    pub work_lb: CostExpr,
    /// Proved upper bound on abstract CPU work (`W_ub`).
    pub work_ub: CostExpr,
    /// Proved upper bound on critical-path depth/span (`D_ub <= W_ub`).
    pub depth_ub: CostExpr,
    /// Proved upper bound on heap allocation in bytes (`0` => `@noalloc`).
    pub alloc_bytes_ub: CostExpr,
    /// Proved upper bound on stack frame bytes (`u64::MAX` if unbounded).
    pub stack_bytes_ub: u64,
    /// `true` when zero intermediate collections are materialized across pipeline stages.
    pub fused: bool,
    /// Static preallocated buffer size in bytes if the function uses preallocated buffers.
    pub preallocated_bytes: Option<u64>,
}

impl CostBoundsSummary {
    /// Projects this summary into a ZIR [`CostHint::WorkSpan`] for `EdgeFact.cost`
    /// publication into downstream fork-quantum (`>= tau_fork`) planning.
    #[must_use]
    pub fn to_zir_cost_hint(&self) -> CostHint {
        let super_constant = self.work_ub.is_super_constant();
        let work_lb = self.work_lb.constant_floor_u64();
        let work_ub = self
            .work_ub
            .eval_const_u64()
            .unwrap_or(u64::MAX)
            .max(work_lb);
        let depth_ub = self
            .depth_ub
            .eval_const_u64()
            .unwrap_or(u64::MAX)
            .min(work_ub);
        let alloc_bytes_ub = self.alloc_bytes_ub.eval_const_u64().unwrap_or(u64::MAX);
        CostHint::WorkSpan {
            work_lb,
            work_ub,
            depth_ub,
            alloc_bytes_ub,
            super_constant,
        }
    }
}

/// Asymptotic or exact upper-bound claim kind (`design/04-06 §6.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CostClaimKind {
    /// Big-O asymptotic upper bound `O(e)`.
    BigO,
    /// Little-o strict asymptotic upper bound `o(e)`.
    LittleO,
    /// Exact monomial-by-monomial upper bound `atMost(e)` (`e - derived >= 0`).
    AtMost,
}

/// Checked work or depth claim attached to a [`CostCert`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CostClaim {
    /// Dominance relation (`O`, `o`, or `atMost`).
    pub kind: CostClaimKind,
    /// Claimed upper-bound cost expression (must be finite / canonical).
    pub bound: CostExpr,
}

/// Resource and memory contract verified alongside work/depth bounds.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct MemoryContract {
    /// Requires `alloc_bytes_ub == 0` (`@noalloc`).
    pub noalloc: bool,
    /// Requires static preallocated buffer bound `<= limit` (`@preallocated`).
    pub preallocated_bytes: Option<u64>,
    /// Requires zero materialized intermediates (`@fused`).
    pub fused: bool,
    /// Requires `stack_bytes_ub <= limit` (`@stack(bytes: ...)`).
    pub stack_bytes_limit: Option<u64>,
}

/// Content-addressed symbolic cost, depth, and memory certificate (`KIND_COST_CERT = 10`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CostCert {
    /// Canonical BLAKE3 subject digest binding this certificate to its function/unit.
    pub subject_digest: Digest,
    /// Derived symbolic work/depth/allocation/stack/fusion summary.
    pub summary: CostBoundsSummary,
    /// Optional declared work claim (`@cost(O/o/atMost(...))`).
    pub work_claim: Option<CostClaim>,
    /// Optional declared critical-path depth claim (`@cost(depth: O/o/atMost(...))`).
    pub depth_claim: Option<CostClaim>,
    /// Declared memory/resource contract (`@noalloc`, `@preallocated`, `@fused`, `@stack`).
    pub memory_contract: MemoryContract,
    /// `true` when the enclosing unit declared `@cost(#required);`.
    pub unit_cost_required: bool,
    /// Explicit justification required by `@cost(#required);` when cost exceeds `O(n log n)`.
    pub super_linearithmic_reason: Option<String>,
}

/// Verification report emitted by [`verify_cost_cert`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CostVerifyReport {
    /// Verification grade (`Grade::Proved`).
    pub grade: Grade,
    /// Canonical domain-separated BLAKE3 digest of the verified [`CostCert`].
    pub cert_digest: Digest,
    /// Projected ZIR `EdgeFact.cost` hint for fork-quantum planning.
    pub zir_cost_hint: CostHint,
    /// `true` when the verified work bound exceeds `O(n log n)` under collapsed size `n`.
    pub exceeds_n_log_n: bool,
}

/// Deterministic fail-closed refusal reasons returned by [`verify_cost_cert`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum CostCertError {
    /// Certificate subject digest did not match the expected subject.
    #[error("cost certificate subject digest mismatch")]
    SubjectDigestMismatch,
    /// A `CostExpr` violated canonical ordering, positivity, or anti-OOM limits.
    #[error("non-canonical cost expression in {field}: {detail}")]
    NonCanonicalExpr {
        /// Certificate field holding the invalid expression.
        field: &'static str,
        /// Exact canonicality failure reason.
        detail: &'static str,
    },
    /// Derived summary violated `work_lb <= work_ub` or `depth_ub <= work_ub`.
    #[error("inconsistent cost bounds summary: {detail}")]
    InconsistentSummary {
        /// Violated ordering invariant.
        detail: &'static str,
    },
    /// Claimed bound was `#unbounded` (explicitly refused by `design/04-06 §6.1`).
    #[error("unbounded {axis} claim is refused")]
    UnboundedClaim {
        /// Either `"work"` or `"depth"`.
        axis: &'static str,
    },
    /// Unit declared `@cost(#required);` but function omitted a work claim or is unbounded.
    #[error("unit `@cost(#required);` violation: {detail}")]
    UnitCostRequiredViolation {
        /// Specific missing claim or unbounded-cost detail.
        detail: &'static str,
    },
    /// Unit declared `@cost(#required);` and cost exceeds `O(n log n)` without `reason: "..."`.
    #[error("super-linearithmic cost exceeds O(n log n) under `@cost(#required);` without reason")]
    MissingSuperLinearithmicReason,
    /// Declared work or depth claim failed to dominate the derived upper bound.
    #[error("{axis} bound does not satisfy claimed {kind:?}")]
    ClaimNotSatisfied {
        /// Either `"work"` or `"depth"`.
        axis: &'static str,
        /// Claimed dominance relation.
        kind: CostClaimKind,
    },
    /// Declared memory/resource contract (`@noalloc`, `@preallocated`, `@fused`, `@stack`) failed.
    #[error("memory contract `{contract}` violated: {detail}")]
    MemoryContractViolated {
        /// Contract name (`"noalloc"`, `"preallocated"`, `"fused"`, or `"stack"`).
        contract: &'static str,
        /// Concrete violation detail.
        detail: &'static str,
    },
}
