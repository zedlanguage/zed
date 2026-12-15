//! Sealed LCF-style 10-constructor tiny-TCB `Proof` kernel (`R6-03`).
//!
//! Implements the ten normative `Proof` constructors of
//! `design/04-type-system-and-verification/06-contracts-and-proofs.md §4.1`:
//! `Eval`, `Domain`, `Rewrite`, `Chain`, `Cases`, `Induction`, `Use`,
//! `Implies`, `Reflect`, and `Assume`.
//!
//! Soundness invariants:
//! - [`Theorem`] has strictly private fields and zero public constructors or
//!   unchecked conversions; it can only be produced by [`ProofKernel::verify`].
//! - [`LawContext`] only registers laws as explicit [`crate::Grade::Axiom`],
//!   bounded [`crate::Grade::Checked`], or already-verified [`Theorem`] values
//!   (inheriting the theorem's exact grade).
//! - Grade combination is strictly monotonic (`min`): an `Assumed` subproof
//!   always propagates [`crate::Grade::Assumed`] and never upgrades to
//!   `Checked` or `Proved`; `Reflect` strictly requires a soundness law at
//!   `>= Grade::Proved`.
//! - Both proof checking and canonical binary encoding/decoding are strictly
//!   iterative (explicit heap worklist stacks, zero native recursion on proof
//!   depth).

mod check;
mod check_rules;
pub mod codec;
mod context;
mod decode;
mod decode_expr;
mod error;
mod eval;
mod expr;
mod expr_ops;
mod hash;
mod linear_bind;
mod reflect;
mod rewrite;
mod term;
mod term_ops;

pub use codec::{
    KIND_PROOF_TERM, PROOF_TERM_HASH_TAG, decode_proof_term, encode_proof_term, proof_term_digest,
};
pub use context::{LawContext, ProofKernel, RegisteredLaw, THEOREM_HASH_TAG, Theorem};
pub use error::ProofError;
pub use expr::{BinOp, ProofExpr, ProofVal, UnOp};
pub use hash::expr_digest;
pub use term::{
    CaseArm, CaseDomain, ChainKind, EvalBinding, EvalDomain, LawId, PathStep, ProofPath, ProofTerm,
    ReflectProc, RewriteDir,
};

/// Hard ceiling on total finite-domain points evaluated by one [`ProofTerm::Eval`].
pub const MAX_EVAL_POINTS: u32 = 65_536;
/// Hard ceiling on finite case arms in one [`ProofTerm::Cases`].
pub const MAX_CASE_ARMS: usize = 4_096;
/// Hard ceiling on exact integer bit width (`|n|`) during proof evaluation.
pub const MAX_PROOF_INT_BITS: u64 = 65_536;
/// Hard ceiling on total evaluator worklist steps executed by one [`ProofTerm::Eval`].
pub const MAX_EVAL_STEPS: u64 = 1_048_576;
/// Hard ceiling on total proof-checker worklist steps executed by one [`ProofKernel::verify`].
pub const MAX_PROOF_STEPS: u64 = 262_144;
