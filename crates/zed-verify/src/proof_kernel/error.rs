//! Typed rejection reasons of the sealed LCF [`crate::proof_kernel::ProofKernel`].

use thiserror::Error;
use zed_hash::Digest;
use zed_intern::SymId;

use crate::Grade;
use crate::farkas::FarkasError;
use crate::proof_kernel::expr::ProofVal;
use crate::proof_kernel::term::LawId;

/// Rejection reasons of the sealed LCF [`crate::proof_kernel::ProofKernel`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ProofError {
    /// A law binder list or binding map repeated symbol `var`.
    #[error("duplicate binder symbol {var:?}")]
    DuplicateBinder {
        /// Repeated variable symbol.
        var: SymId,
    },
    /// Cited law identifier is not registered in the [`crate::proof_kernel::LawContext`].
    #[error("unknown law {law:?}")]
    UnknownLaw {
        /// Missing law identifier.
        law: LawId,
    },
    /// `Eval` received an empty finite domain (`lo > hi` or empty value list).
    #[error("empty finite domain in #eval for {var:?}")]
    EmptyEvalDomain {
        /// Variable with empty domain.
        var: SymId,
    },
    /// `Eval` Cartesian product cardinality exceeds the configured ceiling.
    #[error("#eval domain cardinality {points} exceeds ceiling {limit}")]
    EvalDomainTooLarge {
        /// Requested points (saturated on overflow).
        points: u64,
        /// Applied limit.
        limit: u32,
    },
    /// `Eval` goal or active hypothesis mentions a free variable absent from `domains`.
    #[error("#eval references unbound variable {var:?}")]
    UnboundEvalVar {
        /// Unbound variable symbol.
        var: SymId,
    },
    /// `Eval` declares a finite domain for `var` not justified by active hypotheses.
    #[error("#eval finite domain for {var:?} is not justified by active hypotheses")]
    UnjustifiedEvalDomain {
        /// Variable whose finite domain lacks an active hypothesis justification.
        var: SymId,
    },
    /// `Eval` encountered a concrete counterexample where the goal evaluated to `false`.
    #[error("#eval refuted by concrete counterexample")]
    EvalCounterexample {
        /// Binding assignment falsifying the goal.
        bindings: Vec<(SymId, ProofVal)>,
    },
    /// `Eval` failed closed (division by zero, type mismatch, or uninterpreted call).
    #[error("#eval failed closed: {reason}")]
    EvalFailed {
        /// Deterministic failure description.
        reason: &'static str,
    },
    /// `Domain` variable map length or domain kind is invalid or duplicates a symbol.
    #[error("#domain linear variable map is invalid")]
    DomainInvalidVarMap,
    /// `Domain` cites a linear premise not present in the active hypotheses.
    #[error("#domain premise {index} is not justified by any active hypothesis")]
    DomainUnboundPremise {
        /// Premise index in [`crate::linear::LinearProblem::premises`].
        index: usize,
    },
    /// `Domain` linear goal row does not match the current goal proposition.
    #[error("#domain linear goal does not match current goal")]
    DomainGoalMismatch,
    /// Underlying 3-opcode Farkas / Gomory–Chvátal replay failed.
    #[error("#domain linear replay failed: {0}")]
    Farkas(#[from] FarkasError),
    /// `Rewrite` cited a law whose conclusion is not an equality `lhs == rhs`.
    #[error("#rewrite law {law:?} conclusion is not an equality")]
    RewriteLawNotEquality {
        /// Cited law identifier.
        law: LawId,
    },
    /// `Rewrite` bindings do not exactly match the law's declared binders.
    #[error("#rewrite bindings do not match law {law:?} binders")]
    RewriteBindingsMismatch {
        /// Cited law identifier.
        law: LawId,
    },
    /// `Rewrite` path does not address a valid subexpression in the current goal.
    #[error("#rewrite path is invalid for current goal")]
    InvalidRewritePath,
    /// `Rewrite` subexpression at `at` does not match the instantiated rule pattern.
    #[error("#rewrite target subexpression does not match rule pattern")]
    RewritePatternMismatch,
    /// `Rewrite` result is neither reflexive, `true`, nor an active hypothesis.
    #[error("#rewrite result is not discharged by reflexivity or active hypotheses")]
    RewriteNotDischarged,
    /// Substitution or rewrite would capture a locally bound variable.
    #[error("binder capture detected for variable {var:?}")]
    CaptureDetected {
        /// Captured variable symbol.
        var: SymId,
    },
    /// `Chain` has zero steps or `claims.len() != steps.len() + 1`.
    #[error("#chain structure invalid (must have >= 1 step and claims == steps + 1)")]
    InvalidChainStructure,
    /// `Chain` endpoints do not match the current goal.
    #[error("#chain endpoints do not match current goal")]
    ChainGoalMismatch,
    /// `Cases` domain is empty, oversized, or lacks an active justifying hypothesis.
    #[error("#cases domain is invalid or unjustified by active hypotheses")]
    UnjustifiedCaseDomain,
    /// `Cases` arms are missing a domain member, duplicate a member, or add an extra arm.
    #[error("#cases arms are not an exact exhaustive cover of the case domain")]
    NonExhaustiveCases,
    /// `Induction` goal/hypotheses lack `on >= 0` or leak `on` into an ambient hypothesis.
    #[error("#induction precondition or variable-freshness check failed for {on:?}")]
    InvalidInduction {
        /// Induction variable symbol.
        on: SymId,
    },
    /// `Use` argument count differs from the law's declared binder count.
    #[error("#use arity mismatch for law {law:?}: expected {expected}, got {found}")]
    LawArityMismatch {
        /// Cited law identifier.
        law: LawId,
        /// Expected argument count.
        expected: usize,
        /// Supplied argument count.
        found: usize,
    },
    /// A law premise required by `Use` or `Rewrite` is not in the active hypotheses.
    #[error("law {law:?} premise {index} is not present in active hypotheses")]
    UnsatisfiedLawPremise {
        /// Cited law identifier.
        law: LawId,
        /// Zero-based missing premise index.
        index: usize,
    },
    /// Instantiated law proposition does not match the current goal.
    #[error("#use instantiated law {law:?} does not match current goal")]
    UseGoalMismatch {
        /// Cited law identifier.
        law: LawId,
    },
    /// `Implies` goal is not `assume => rhs`.
    #[error("#implies goal does not match assumed antecedent")]
    ImpliesGoalMismatch,
    /// `Reflect` soundness law is below proof grade (`Assumed` or `Checked`).
    #[error("#reflect soundness law {law:?} has grade {grade:?}, requiring >= Proved")]
    ReflectSoundnessNotProved {
        /// Soundness law identifier.
        law: LawId,
        /// Actual grade of `law`.
        grade: Grade,
    },
    /// `Reflect` soundness law has no bound reflection decision procedure.
    #[error("#reflect soundness law {law:?} has no bound reflection procedure")]
    ReflectNotBound {
        /// Soundness law identifier.
        law: LawId,
    },
    /// `Reflect` declared `formula_digest` does not match `expr_digest(formula)`.
    #[error("#reflect formula digest mismatch")]
    ReflectDigestMismatch {
        /// Declared digest in the proof term.
        expected: Digest,
        /// Computed canonical digest of `formula`.
        actual: Digest,
    },
    /// `Reflect` formula does not match the current goal.
    #[error("#reflect formula does not match current goal")]
    ReflectFormulaGoalMismatch,
    /// `Reflect` decision procedure returned `false` or rejected the formula.
    #[error("#reflect decision procedure did not establish truth")]
    ReflectDecisionFalse,
    /// `Assume` reason string is empty or whitespace-only.
    #[error("#assume requires a non-empty reason string")]
    EmptyAssumeReason,
}
