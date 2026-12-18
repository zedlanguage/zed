//! Core work-budget, verdict, refusal, and bilinear catalog types for
//! `R6-03/tactics-audit`.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_num::Int;

use crate::bilinear::{BilinearError, RingScope};
use crate::farkas::{FarkasConclusion, FarkasError};
use crate::linear::FarkasCert;
use crate::proof_kernel::{ProofTerm, Theorem};
use crate::proof_replay::ReplayError;

/// Deterministic zero-wall-clock resource limits guarding the Omega/Presburger
/// certificate-producing tactic against exponential blowup.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OmegaWorkBudget {
    /// Maximum number of `FarkasStep`s generated during search.
    pub max_steps: usize,
    /// Maximum number of tracked active/derived rows during elimination.
    pub max_rows: usize,
    /// Maximum exact integer coefficient or RHS bit width permitted (`bit_len`).
    pub max_coeff_bits: u64,
    /// Maximum bounded integer box samples evaluated when searching a gray shadow.
    pub max_box_samples: usize,
}

impl OmegaWorkBudget {
    /// Normative deterministic work budget for routine Presburger proofs.
    pub const DEFAULT: Self = Self {
        max_steps: 16_384,
        max_rows: 8_192,
        max_coeff_bits: 256,
        max_box_samples: 512,
    };

    /// Constructs a custom strict work budget for bounded or adversarial runs.
    #[must_use]
    pub const fn strict(max_steps: usize, max_rows: usize, max_coeff_bits: u64) -> Self {
        Self {
            max_steps,
            max_rows,
            max_coeff_bits,
            max_box_samples: 64,
        }
    }
}

impl Default for OmegaWorkBudget {
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// Fail-closed refusal reasons returned when the Omega/Presburger tactic
/// cannot produce a verified certificate or verified integer counterexample.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum OmegaRefusal {
    /// Input [`crate::LinearProblem`] failed canonical row validation.
    #[error("malformed linear problem: {0}")]
    MalformedProblem(#[from] FarkasError),
    /// Goal mentions a `VarDomain::Rat` variable so strict integer negation is unsound.
    #[error("cannot strictly negate linear goal over rational variable {var}")]
    NonIntegerGoal {
        /// Rational variable index in `problem.goal`.
        var: u32,
    },
    /// Deterministic work budget was reached before proving or refuting.
    #[error("Omega/Presburger work budget exhausted ({kind})")]
    BudgetExceeded {
        /// Exhausted resource tag (`"steps"`, `"rows"`, or `"coeff_bits"`).
        kind: &'static str,
    },
    /// Real shadow is feasible, but integer witness or cutting-plane refutation
    /// remained unresolved within budget.
    #[error("unresolved integer gray shadow within work budget")]
    UnresolvedIntegerShadow,
}

/// Self-checking verdict returned by [`crate::tactics::prove_presburger_linear`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OmegaVerdict {
    /// Unsatisfiability or goal entailment proved via a compacted [`FarkasCert`]
    /// independently replayed through [`crate::verify_farkas`].
    Proved {
        /// Minimal compacted 3-opcode Farkas / Gomory–Chvátal certificate.
        cert: FarkasCert,
        /// Exact conclusion confirmed by [`crate::verify_farkas`].
        conclusion: FarkasConclusion,
        /// Number of derivation steps in the compacted certificate.
        steps_used: usize,
    },
    /// Satisfying integer assignment independently verified against every
    /// premise (and violating `problem.goal` when present).
    Counterexample {
        /// Exact integer assignment indexed by variable `0..problem.domains.len()`.
        assignment: Vec<Int>,
    },
    /// Deterministic fail-closed refusal (never guesses or claims an unverified result).
    Refused(OmegaRefusal),
}

/// Outcome of [`crate::tactics::prove_presburger_with_kernel`], producing a
/// sealed [`Theorem`] verified through [`crate::ProofKernel::verify`].
#[derive(Debug)]
pub enum KernelOmegaOutcome {
    /// Discharged and independently verified by [`crate::ProofKernel::verify`].
    Proved {
        /// Sealed kernel theorem (private fields, cannot be forged).
        theorem: Theorem,
        /// Reproducible LCF [`ProofTerm`] witnessing the theorem.
        proof_term: ProofTerm,
        /// Underlying compacted 3-opcode [`FarkasCert`].
        cert: FarkasCert,
    },
    /// Concrete integer assignment violating the goal while satisfying all hypotheses.
    Counterexample {
        /// Exact integer assignment aligned with `var_map`.
        assignment: Vec<Int>,
    },
    /// Fail-closed tactic refusal.
    Refused(OmegaRefusal),
}

/// Canonical exact-ring bilinear multiplication schemes in the checked-in
/// conformance catalog (`design/04-06 §5(3)`, `design/05-03 §6`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BilinearCatalogKind {
    /// Gauss 3-mul complex multiplication (`2x2 -> 2`, `R = 3`, `D = 1`).
    GaussComplex3Mul,
    /// de Groote / Howell–Lafon 8-mul quaternion multiplication (`4x4 -> 4`, `R = 8`, `D = 2`).
    DeGrooteQuat8Mul,
    /// Karatsuba degree-1 polynomial multiplication (`2x2 -> 3`, `R = 3`, `D = 1`).
    Karatsuba2Limb,
    /// Toom–Cook 3-way (`Toom-3`) polynomial multiplication (`3x3 -> 5`, `R = 5`, `D = 6`).
    ToomCook3Way,
    /// Strassen–Winograd `2x2` matrix multiplication (`4x4 -> 4`, `R = 7`, `D = 1`).
    StrassenWinograd2x2,
}

impl BilinearCatalogKind {
    /// Complete ordered list of all five canonical catalog schemes.
    pub const ALL: [Self; 5] = [
        Self::GaussComplex3Mul,
        Self::DeGrooteQuat8Mul,
        Self::Karatsuba2Limb,
        Self::ToomCook3Way,
        Self::StrassenWinograd2x2,
    ];

    /// Canonical scheme name for diagnostics and audit logs.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::GaussComplex3Mul => "gauss_complex_3mul",
            Self::DeGrooteQuat8Mul => "de_groote_quat_8mul",
            Self::Karatsuba2Limb => "karatsuba_2limb",
            Self::ToomCook3Way => "toom_cook_3way",
            Self::StrassenWinograd2x2 => "strassen_winograd_2x2",
        }
    }

    /// Expected verified bilinear rank `R`.
    #[must_use]
    pub const fn expected_rank(self) -> u32 {
        match self {
            Self::GaussComplex3Mul | Self::Karatsuba2Limb => 3,
            Self::ToomCook3Way => 5,
            Self::StrassenWinograd2x2 => 7,
            Self::DeGrooteQuat8Mul => 8,
        }
    }

    /// Expected verified positive denominator `D`.
    #[must_use]
    pub const fn expected_scale_denom(self) -> u64 {
        match self {
            Self::GaussComplex3Mul | Self::Karatsuba2Limb | Self::StrassenWinograd2x2 => 1,
            Self::DeGrooteQuat8Mul => 2,
            Self::ToomCook3Way => 6,
        }
    }

    /// Expected [`RingScope`] returned by [`crate::verify_bilinear_cert`].
    #[must_use]
    pub fn expected_ring_scope(self) -> RingScope {
        let d = self.expected_scale_denom();
        if d == 1 {
            RingScope::AllCommutativeRings
        } else {
            RingScope::RequiresInvertibleScale(Int::from(d))
        }
    }
}

/// Errors returned by bilinear catalog evaluation and proof-artifact packaging.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum BilinearCatalogError {
    /// Underlying [`crate::verify_bilinear_cert`] check failed.
    #[error("bilinear certificate verification failed: {0}")]
    Verify(#[from] BilinearError),
    /// Input vector length disagrees with `cert.dim_a` or `cert.dim_b`.
    #[error(
        "bilinear evaluation dimension mismatch: \
         expected ({expected_a}, {expected_b}), got ({got_a}, {got_b})"
    )]
    EvalDimMismatch {
        /// Declared `dim_a`.
        expected_a: u32,
        /// Declared `dim_b`.
        expected_b: u32,
        /// Supplied `a.len()`.
        got_a: usize,
        /// Supplied `b.len()`.
        got_b: usize,
    },
    /// Proof-artifact replay failed.
    #[error("proof artifact replay failed: {0}")]
    Replay(#[from] ReplayError),
}
