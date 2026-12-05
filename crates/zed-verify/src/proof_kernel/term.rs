//! The ten normative LCF `Proof` constructors and supporting witness types
//! (`06-contracts-and-proofs.md §4.1`).
//!
//! Iterative `Drop`, `Clone`, and `PartialEq` implementations for [`ProofTerm`]
//! live in [`crate::proof_kernel::term_ops`].

use zed_hash::Digest;
use zed_intern::SymId;
use zed_num::Int;

use crate::linear::{LinearCert, LinearProblem};
use crate::proof_kernel::expr::{ProofExpr, ProofVal};

/// Dense identifier referencing a registered law inside a
/// [`crate::proof_kernel::LawContext`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LawId(pub u32);

/// One structural navigation step into a [`ProofExpr`] used by
/// [`ProofTerm::Rewrite`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PathStep {
    /// Descend into [`ProofExpr::Unary::arg`].
    UnaryArg,
    /// Descend into [`ProofExpr::Binary::lhs`].
    BinaryLhs,
    /// Descend into [`ProofExpr::Binary::rhs`].
    BinaryRhs,
    /// Descend into [`ProofExpr::If::cond`].
    IfCond,
    /// Descend into [`ProofExpr::If::then_branch`].
    IfThen,
    /// Descend into [`ProofExpr::If::else_branch`].
    IfElse,
    /// Descend into [`ProofExpr::Tuple`] element at `index`.
    TupleElem(u32),
    /// Descend into [`ProofExpr::Call`] argument at `index`.
    CallArg(u32),
    /// Descend into [`ProofExpr::Let::value`].
    LetValue,
    /// Descend into [`ProofExpr::Let::body`].
    LetBody,
}

/// Ordered sequence of structural steps from the root of a proposition to a
/// target subexpression.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct ProofPath(pub Vec<PathStep>);

/// Direction of an equational rewrite rule `lhs == rhs`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RewriteDir {
    /// Replace `lhs` with `rhs`.
    LeftToRight,
    /// Replace `rhs` with `lhs`.
    RightToLeft,
}

/// Transitivity relation verified by [`ProofTerm::Chain`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ChainKind {
    /// Equality chain `c[0] == c[1] == ... == c[k]`.
    Equality,
    /// Implication chain `c[0] => c[1] => ... => c[k]`.
    Implication,
}

/// Finite domain enumerated by [`ProofTerm::Eval`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum EvalDomain {
    /// Boolean domain `{false, true}`.
    Bool,
    /// Inclusive integer range `lo..=hi` (`lo <= hi`).
    IntRange {
        /// Inclusive lower bound.
        lo: Int,
        /// Inclusive upper bound.
        hi: Int,
    },
    /// Explicit non-empty finite set of values.
    FiniteVals(Vec<ProofVal>),
}

/// Binder assignment for [`ProofTerm::Eval`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct EvalBinding {
    /// Variable symbol being enumerated.
    pub var: SymId,
    /// Finite domain for `var`.
    pub domain: EvalDomain,
}

/// Exhaustive case-split domain for [`ProofTerm::Cases`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CaseDomain {
    /// Boolean excluded-middle split on `on` vs `!on`.
    Bool,
    /// Finite atom union justified by an active disjunction `(on == a0) || ...`.
    FiniteAtoms(Vec<SymId>),
    /// Finite integer range justified by active bounds `lo <= on` and `on <= hi`.
    IntRange {
        /// Inclusive lower bound.
        lo: Int,
        /// Inclusive upper bound.
        hi: Int,
    },
}

/// One branch of a [`ProofTerm::Cases`] split.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CaseArm {
    /// Case value handled by this arm.
    pub value: ProofVal,
    /// Subproof discharging the current goal under this case assumption.
    pub proof: ProofTerm,
}

/// Registered pure iterative decision procedure bound to a reflection soundness law.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReflectProc {
    /// Decides structural boolean and reflexivity tautologies.
    Tautology,
    /// Decides exact multivariate integer polynomial equalities `lhs == rhs`.
    NormalizedPolyEq,
}

/// The ten normative LCF `Proof` constructors of `06-contracts-and-proofs.md §4.1`.
#[derive(Debug, Eq)]
pub enum ProofTerm {
    /// Rung 1: exhaustive evaluation over finite domains justified by active hypotheses.
    Eval {
        /// Variable domains to enumerate (empty for ground propositions).
        domains: Vec<EvalBinding>,
        /// Caller-specified point ceiling (clamped to [`crate::proof_kernel::MAX_EVAL_POINTS`]).
        max_points: u32,
    },
    /// Rung 2: 3-opcode Farkas / Gomory–Chvátal linear contradiction witness.
    Domain {
        /// Mapping from linear variable index `0..problem.domains.len()` to `SymId`.
        var_map: Vec<SymId>,
        /// Linear constraint system bound to active hypotheses and current goal.
        problem: Box<LinearProblem>,
        /// Exact linear contradiction certificate.
        cert: LinearCert,
    },
    /// Single capture-avoiding equational rewrite using a registered equality law.
    Rewrite {
        /// Registered equality law identifier.
        rule: LawId,
        /// Rewrite direction (`lhs -> rhs` or `rhs -> lhs`).
        direction: RewriteDir,
        /// Exact path to the rewritten subexpression inside the current goal.
        at: ProofPath,
        /// Instantiation bindings for every binder of `rule`.
        bindings: Vec<(SymId, ProofExpr)>,
    },
    /// Contiguous transitivity chain linking `claims[0]` to `claims[k]`.
    Chain {
        /// Equality or implication transitivity.
        kind: ChainKind,
        /// Intermediate claims (`claims.len() == steps.len() + 1`).
        claims: Vec<ProofExpr>,
        /// Subproof for each adjacent pair `(claims[i], claims[i + 1])`.
        steps: Vec<ProofTerm>,
    },
    /// Exhaustive case split over a boolean, justified atom union, or justified int range.
    Cases {
        /// Scrutinee expression.
        on: Box<ProofExpr>,
        /// Finite domain covered by `arms`.
        domain: CaseDomain,
        /// One subproof per domain member (exhaustive, duplicate-free).
        arms: Vec<CaseArm>,
    },
    /// Natural-number induction over `on >= 0` (`ih` scoped strictly to `step`).
    Induction {
        /// Induction variable symbol.
        on: SymId,
        /// Base-case proof at `on := 0`.
        base: Box<ProofTerm>,
        /// Step-case proof at `on := on + 1` with scoped `on >= 0` and `ih`.
        step: Box<ProofTerm>,
    },
    /// Instantiate a registered law with positional argument expressions.
    Use {
        /// Registered law identifier.
        rule: LawId,
        /// Argument expressions matching `rule`'s declared binder order.
        args: Vec<ProofExpr>,
    },
    /// Implication introduction: assume `assume`, prove consequent, then discharge.
    Implies {
        /// Antecedent proposition to assume locally.
        assume: Box<ProofExpr>,
        /// Subproof of the consequent under `assume`.
        then: Box<ProofTerm>,
    },
    /// Proof by reflection backed by a proof-grade soundness law.
    Reflect {
        /// Soundness law (`grade >= Grade::Proved`) bound to a [`ReflectProc`].
        sound: LawId,
        /// Reified formula matching the current goal.
        formula: Box<ProofExpr>,
        /// Expected canonical `Domain::Cert` digest of `formula`.
        formula_digest: Digest,
    },
    /// Rung 9 explicit waiver (always produces [`crate::Grade::Assumed`], never upgrades).
    Assume {
        /// Non-empty human-readable justification.
        why: String,
    },
}
