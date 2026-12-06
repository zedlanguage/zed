//! Pipeline validation policies, fail-closed error definitions, certified
//! pipeline outputs, and baseline comparison types (`R7-00/survey-llvm-gcc`).

#![forbid(unsafe_code)]

use thiserror::Error;

use super::types::{ClassicalPassId, MiddleEndPhase, PassComplexity};

/// Canonical BLAKE3 domain tag for validated phase-ordering pipeline digests.
pub const PIPELINE_DIGEST_DOMAIN: &str = "zed.opt.phase_pipeline.v1";

/// Validation policy governing [`super::validate::validate_phase_pipeline`] and
/// [`super::validate::validate_phase_pipeline_with_deps`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PipelinePolicy {
    /// Enforce `--debug` source-location preservation filter (`design/05-03 §8`).
    pub debug_mode: bool,
    /// Enforce `@cryptosafe` constant-time safety filter.
    pub cryptosafe_mode: bool,
    /// When `true`, `EliminatedByConstruction` prerequisites are satisfied
    /// statically by RVSDG ZIR invariants and rejected if scheduled redundantly.
    pub zed_rvsdg_mode: bool,
    /// Maximum permitted worst-case complexity class (`zed_cost` in RVSDG mode,
    /// `classical_cost` in classical mode).
    pub max_complexity: PassComplexity,
}

impl PipelinePolicy {
    /// Classical C/C++ `-O3` policy (allows up to `O(n^3)` passes; requires all
    /// explicit SSA/CFG/AA prerequisites).
    #[inline]
    #[must_use]
    pub const fn classical_o3() -> Self {
        Self {
            debug_mode: false,
            cryptosafe_mode: false,
            zed_rvsdg_mode: false,
            max_complexity: PassComplexity::ON3,
        }
    }

    /// Standard Zed RVSDG optimization policy (`O(n log n)` ceiling, zero
    /// `EliminatedByConstruction` redundancy).
    #[inline]
    #[must_use]
    pub const fn zed_speed() -> Self {
        Self {
            debug_mode: false,
            cryptosafe_mode: false,
            zed_rvsdg_mode: true,
            max_complexity: PassComplexity::ONLogN,
        }
    }

    /// Zed `--debug` location-preserving policy (`design/05-03 §8`).
    #[inline]
    #[must_use]
    pub const fn zed_debug() -> Self {
        Self {
            debug_mode: true,
            cryptosafe_mode: false,
            zed_rvsdg_mode: true,
            max_complexity: PassComplexity::ONLogN,
        }
    }

    /// Zed `@cryptosafe` constant-time secret-bearing policy.
    #[inline]
    #[must_use]
    pub const fn zed_cryptosafe() -> Self {
        Self {
            debug_mode: false,
            cryptosafe_mode: true,
            zed_rvsdg_mode: true,
            max_complexity: PassComplexity::ONLogN,
        }
    }
}

/// Fail-closed validation error returned when a pass schedule or dependency
/// graph violates phase-ordering, acyclicity, `--debug`, `@cryptosafe`,
/// soundness, or complexity invariants.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PhaseValidationError {
    /// Pipeline must contain at least one pass.
    #[error("optimization pipeline must not be empty")]
    EmptyPipeline,
    /// A soundness-rejected pass (such as silent fast-math reassociation) was scheduled.
    #[error("pass #{index} ({pass:?}) is rejected for semantic soundness")]
    RejectedForSoundness {
        /// Zero-based pipeline index.
        index: usize,
        /// Rejected pass identifier.
        pass: ClassicalPassId,
    },
    /// An `EliminatedByConstruction` pass was scheduled redundantly in RVSDG mode.
    #[error("pass #{index} ({pass:?}) is already eliminated by construction on RVSDG ZIR")]
    RedundantEliminatedPass {
        /// Zero-based pipeline index.
        index: usize,
        /// Redundant pass identifier.
        pass: ClassicalPassId,
    },
    /// A pass disallowed under `--debug` entered a debug pipeline.
    #[error("pass #{index} ({pass:?}) violates --debug location preservation filter")]
    DebugUnsafePass {
        /// Zero-based pipeline index.
        index: usize,
        /// Offending pass identifier.
        pass: ClassicalPassId,
    },
    /// A pass disallowed under `@cryptosafe` entered a secret-bearing pipeline.
    #[error("pass #{index} ({pass:?}) is forbidden inside @cryptosafe regions")]
    CryptosafeUnsafePass {
        /// Zero-based pipeline index.
        index: usize,
        /// Offending pass identifier.
        pass: ClassicalPassId,
    },
    /// Pass worst-case complexity exceeded `PipelinePolicy::max_complexity`.
    #[error("pass #{index} ({pass:?}) complexity {actual:?} exceeds policy limit {limit:?}")]
    ComplexityCapExceeded {
        /// Zero-based pipeline index.
        index: usize,
        /// Offending pass identifier.
        pass: ClassicalPassId,
        /// Effective pass complexity.
        actual: PassComplexity,
        /// Configured ceiling.
        limit: PassComplexity,
    },
    /// A pass ran in an earlier [`MiddleEndPhase`] than a preceding pass.
    #[error(
        "pass #{index} ({pass:?} in {phase:?}) cannot follow {prev_pass:?} in later phase {prev_phase:?}"
    )]
    IllegalPhaseOrder {
        /// Zero-based pipeline index.
        index: usize,
        /// Preceding pass identifier.
        prev_pass: ClassicalPassId,
        /// Preceding pass phase.
        prev_phase: MiddleEndPhase,
        /// Out-of-order pass identifier.
        pass: ClassicalPassId,
        /// Out-of-order pass phase.
        phase: MiddleEndPhase,
    },
    /// A required prerequisite pass had not run before `pass`.
    #[error("pass #{index} ({pass:?}) requires prerequisite {missing:?} to run earlier")]
    MissingPrerequisite {
        /// Zero-based pipeline index.
        index: usize,
        /// Dependent pass identifier.
        pass: ClassicalPassId,
        /// Missing prerequisite pass identifier.
        missing: ClassicalPassId,
    },
    /// Two conflicting or mutually invalidating passes were scheduled together.
    #[error("pass #{index} ({later:?}) conflicts with earlier pass {earlier:?}")]
    ConflictingPasses {
        /// Zero-based index of `later`.
        index: usize,
        /// Earlier scheduled pass.
        earlier: ClassicalPassId,
        /// Later conflicting pass.
        later: ClassicalPassId,
    },
    /// Explicit dependency edge referenced an out-of-bounds stage index.
    #[error("dependency edge ({from} -> {to}) out of bounds for pipeline length {len}")]
    InvalidDependencyEdge {
        /// Source stage index.
        from: usize,
        /// Destination stage index.
        to: usize,
        /// Number of stages in the pipeline.
        len: usize,
    },
    /// Pass dependency graph contained a cycle detected by `zed_ds::tarjan_scc`.
    #[error("cyclic pass dependency graph detected (scc_len={scc_len}, stage={sample_stage})")]
    CyclicPassDependency {
        /// Vertex count of the cyclic SCC (`1` for a self-loop, `>= 2` for a multi-node cycle).
        scc_len: usize,
        /// Smallest stage index participating in the cycle.
        sample_stage: usize,
    },
    /// Explicit dependency edge `(from -> to)` was violated by schedule order (`from >= to`).
    #[error("dependency edge ({from} -> {to}) violated by schedule order")]
    DependencyOrderViolated {
        /// Prerequisite stage index.
        from: usize,
        /// Dependent stage index.
        to: usize,
    },
}

/// Content-addressed certified optimization pipeline produced by
/// [`super::validate::validate_phase_pipeline`] and
/// [`super::validate::validate_phase_pipeline_with_deps`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedPhasePipeline {
    /// Policy under which this pipeline was certified.
    pub policy: PipelinePolicy,
    /// Validated pass sequence in execution order.
    pub passes: Vec<ClassicalPassId>,
    /// Bitmask of [`MiddleEndPhase`]s present in `passes`.
    pub phases_mask: u8,
    /// Number of `EliminatedByConstruction` passes scheduled (`0` in RVSDG mode).
    pub eliminated_count: usize,
    /// Highest classical complexity present in `passes`.
    pub max_classical_cost: PassComplexity,
    /// Highest Zed RVSDG complexity present in `passes`.
    pub max_zed_cost: PassComplexity,
    /// Canonical BLAKE3 digest over policy, pass order, and explicit dependencies.
    pub pipeline_digest: [u8; 32],
}

/// Quantitative comparison between a classical compiler pipeline and Zed's
/// reduced RVSDG pipeline.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PipelineComparison {
    /// Pass count in the classical baseline pipeline.
    pub baseline_len: usize,
    /// Pass count in the reduced Zed pipeline.
    pub reduced_len: usize,
    /// Number of `EliminatedByConstruction` passes present in `baseline`.
    pub baseline_eliminated_passes: usize,
    /// Number of super-`O(n log n)` passes in `baseline` under classical costs.
    pub baseline_superlinear_count: usize,
    /// Number of super-`O(n log n)` passes in `reduced` under Zed RVSDG costs.
    pub reduced_superlinear_count: usize,
}
