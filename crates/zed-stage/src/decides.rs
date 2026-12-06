//! Staged `@decides` normalizer registry, strict post-`mix` phase ordering,
//! metered `StageLimits(W, M)` reflection runner, and `zed-verify::ProofKernel`
//! `#chain` witness bridge (`R7-03b/theories`, `design/04-06 §4.1–§4.3`,
//! `design/06-03 §144, §163`).
//!
//! Every `@decides` normalizer MUST:
//! 1. Run strictly AFTER `mix` partial evaluation quiescence ([`MixQuiescenceProof`]);
//! 2. Satisfy the checker-stage extension rules (`check_extension_stage`: algebraic
//!    totality, zero `@fuel`, zero ports, definite verdict, never asserting `Axiom`);
//! 3. Carry a soundness law `decide(f).implies(eval(f, env))` registered at
//!    proof grade (`>= Grade::Proved`) in [`zed_verify::LawContext`] before any
//!    `#reflect` verdict is accepted;
//! 4. Execute deterministically under explicit [`crate::StageLimits`] `(W, M)`
//!    with zero hidden heuristics or wall-clock budgets.

#![forbid(unsafe_code)]

pub mod bridge;
mod kernel_exec;
mod norm_chain;
mod norm_sort;
pub mod phase;
pub mod registry;
pub mod runner;

use thiserror::Error;
use zed_hash::Digest;
use zed_verify::ProofError;

use crate::{CycleWitness, StageError};

pub use self::bridge::{
    lower_chain_to_proof_term, lower_rewrite_dir, lower_theory_expr, lower_theory_path,
    lower_theory_val, register_theory_laws_in_kernel, verify_chain_in_proof_kernel,
};
pub use self::phase::{MixQuiescenceProof, verify_decides_dag_ordering};
pub use self::registry::{
    DecidesId, DecidesNormalizerKind, DecidesRegistry, DecidesSpec, RegisteredDecides,
    SoundnessLawSpec,
};
pub use self::runner::{ReflectRequest, ReflectVerdict, run_decides_reflection};

/// Framed `Domain::Cert` BLAKE3 tag for registered `@decides` normalizer digests.
pub const DECIDES_PROC_HASH_TAG: &str = "zed.stage.decides.proc.v1";
/// Framed `Domain::Cert` BLAKE3 tag for accepted reflection verdicts.
pub const DECIDES_VERDICT_HASH_TAG: &str = "zed.stage.decides.verdict.v1";

/// Fail-closed errors returned by `@decides` registration, post-`mix` ordering,
/// `#chain` kernel lowering, and metered `#reflect` execution.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum DecidesError {
    /// Attempted to execute `@decides` before `mix` partial evaluation reached quiescence.
    #[error(
        "`@decides` normalizer requires post-`mix` quiescence ({pending_pe_nodes} pending PE node(s)): {detail}"
    )]
    MixNotQuiescent {
        /// Number of unsettled upstream PE / `GuardSelect` nodes.
        pending_pe_nodes: usize,
        /// Plain-English explanation.
        detail: String,
    },
    /// `@decides` node forms a cycle or back-edge into `mix` on [`crate::CompileDag`].
    #[error("`@decides` cannot feed back into `mix` (Wait-SCC cycle detected)")]
    CycleWithMix {
        /// Shortest cycle witness anchored at a `Once` node.
        witness: CycleWitness,
    },
    /// `@decides` definition violated checker-stage extension rules (`design/04-04 §2.2`).
    #[error("`@decides` normalizer `{name}` rejected by checker-stage rules: {}", diagnostics.join("; "))]
    StageProfileRejected {
        /// Normalizer name.
        name: String,
        /// Diagnostic headlines explaining every violation.
        diagnostics: Vec<String>,
    },
    /// Soundness law `decide(f).implies(eval(f, env))` is missing, malformed, or below proof grade.
    #[error("`@decides` normalizer `{name}` soundness law invalid: {detail}")]
    SoundnessLawInvalid {
        /// Normalizer name.
        name: String,
        /// Detailed explanation.
        detail: String,
    },
    /// Duplicate `@decides` normalizer name in registry.
    #[error("duplicate `@decides` normalizer `{name}`")]
    DuplicateNormalizer {
        /// Conflicting normalizer name.
        name: String,
    },
    /// Unknown `@decides` normalizer handle.
    #[error("unknown `@decides` normalizer `{id:?}`")]
    UnknownNormalizer {
        /// Missing normalizer handle.
        id: DecidesId,
    },
    /// Requested theory interface digest disagrees with the registered `@decides` theory.
    #[error("`@decides` theory interface digest mismatch: expected {expected}, found {found}")]
    TheoryMismatch {
        /// Expected theory interface digest.
        expected: Digest,
        /// Actual theory interface digest in request.
        found: Digest,
    },
    /// Reified formula digest or canonical `eval(f, env) == goal` check failed.
    #[error("`#reflect` reification mismatch: {detail}")]
    ReificationMismatch {
        /// Detailed mismatch explanation.
        detail: String,
    },
    /// Metered reflection exceeded `StageLimits::work_limit` (`W`).
    #[error("`@decides` reflection exceeded work limit ({used} > {limit} steps)")]
    WorkLimitExceeded {
        /// Configured work bound `W`.
        limit: u64,
        /// Steps reached before aborting.
        used: u64,
    },
    /// Metered reflection exceeded `StageLimits::mem_limit_bytes` (`M`).
    #[error("`@decides` reflection exceeded memory limit ({used} > {limit} bytes)")]
    MemoryLimitExceeded {
        /// Configured memory bound `M`.
        limit: usize,
        /// Bytes reached before aborting.
        used: usize,
    },
    /// Normalizer returned `false` or declined to decide the obligation.
    #[error("`@decides` normalizer `{name}` did not establish obligation: {detail}")]
    NormalizerRefuted {
        /// Normalizer name.
        name: String,
        /// Explanation.
        detail: String,
    },
    /// Independent `zed-verify::ProofKernel` rejected the emitted proof witness.
    #[error("independent `ProofKernel` verification failed: {0}")]
    KernelProof(#[from] ProofError),
    /// Underlying staging error.
    #[error(transparent)]
    Stage(#[from] StageError),
    /// `#chain` derivation could not be lowered to `zed-verify::ProofTerm::Chain`.
    #[error("`#chain` lowering to `ProofKernel` failed: {detail}")]
    ChainConversion {
        /// Plain-English explanation.
        detail: String,
    },
}
