//! Input request, binder domain, induction schema, decision-list, and refusal
//! types for the spec-fixed nine-rung discharge engine (`design/04-06 §3`).

#![forbid(unsafe_code)]

use zed_hash::Digest;
use zed_intern::SymId;
use zed_num::Int;

use crate::discharge::lattice::{ObligationCategory, WaiverRecord};
use crate::proof_kernel::{LawContext, LawId, ProofExpr, ProofTerm, ProofVal};

/// Framed `Domain::Cert` BLAKE3 tag for obligation content addresses.
pub const OBLIGATION_HASH_TAG: &str = "zed.verify.discharge.obligation.v1";

/// Spec-fixed nine rungs of the deterministic discharge ladder (`design/04-06 §3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RungId {
    /// Rung 1: Exhaustive evaluation & parametric naturality index instance.
    Rung1,
    /// Rung 2: Tractable domain reasoning, sparse poly / bilinear / Stirling / normal forms.
    Rung2,
    /// Rung 3: Weakly term-acyclic rewrite / e-graph normalization.
    Rung3,
    /// Rung 4: Structural, Park fixpoint, Hoare loop `@invariant`, and functional induction.
    Rung4,
    /// Rung 5: Ordered decision-list $O(n \log n)$ bypass & non-explosive conditional split.
    Rung5,
    /// Rung 6: Explicit-bound bounded model checking.
    Rung6,
    /// Rung 7: BLAKE3-seeded deterministic property testing with $O(n \log n)$ halving shrinker.
    Rung7,
    /// Rung 8: Checked `Proof` certificate & LCF kernel validation (always validated if present).
    Rung8,
    /// Rung 9: Orthogonal `@assume` waiver recording.
    Rung9,
}

impl RungId {
    /// Canonical 1-based rung number (`1..=9`).
    #[must_use]
    pub const fn number(self) -> u8 {
        match self {
            Self::Rung1 => 1,
            Self::Rung2 => 2,
            Self::Rung3 => 3,
            Self::Rung4 => 4,
            Self::Rung5 => 5,
            Self::Rung6 => 6,
            Self::Rung7 => 7,
            Self::Rung8 => 8,
            Self::Rung9 => 9,
        }
    }
}

/// Optional explicit symbol bindings for recognized prelude algebraic operators
/// (`pow`, `min`, `max`), preventing uninterpreted 2-argument `ProofExpr::Call`
/// symbols from ever being misclassified as algebraic operators.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct OperatorSyms {
    /// Symbol identifying exact integer power `pow(base, exp)`.
    pub pow: Option<SymId>,
    /// Symbol identifying lattice minimum `min(a, b)`.
    pub min: Option<SymId>,
    /// Symbol identifying lattice maximum `max(a, b)`.
    pub max: Option<SymId>,
}

/// Domain declared for an obligation binder.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum BinderDomain {
    /// Boolean domain `{false, true}`.
    Bool,
    /// Finite set of atoms.
    FiniteAtoms(Vec<SymId>),
    /// Explicit finite set of ground values.
    FiniteVals(Vec<ProofVal>),
    /// Finite inclusive integer range `lo..=hi`.
    IntRange {
        /// Inclusive lower bound.
        lo: Int,
        /// Inclusive upper bound.
        hi: Int,
    },
    /// Unbounded exact integers `int`.
    Int,
    /// Fixed non-struct parametric shape (`tuple` or `[T; arity]`) eligible for Rung 1
    /// parametric naturality index-instance evaluation.
    ParametricShape {
        /// Prenex type variable symbol.
        type_var: SymId,
        /// Number of `T` slots in the fixed shape.
        arity: usize,
    },
    /// Finite tuple product of binder domains.
    Tuple(Vec<BinderDomain>),
}

impl BinderDomain {
    /// Returns the exact finite cardinality when this domain is a finite listed domain,
    /// or `None` if unbounded or overflowing `u64`.
    #[must_use]
    pub fn finite_cardinality(&self) -> Option<u64> {
        let mut stack = vec![self];
        let mut total: u64 = 1;
        while let Some(dom) = stack.pop() {
            let factor: u64 = match dom {
                Self::Bool => 2,
                Self::FiniteAtoms(atoms) => u64::try_from(atoms.len()).ok()?,
                Self::FiniteVals(vals) => u64::try_from(vals.len()).ok()?,
                Self::IntRange { lo, hi } => {
                    if hi < lo {
                        0
                    } else {
                        let span = hi.sub(lo).add(&Int::one());
                        u64::try_from(span.to_i64()?).ok()?
                    }
                }
                Self::Int => return None,
                Self::ParametricShape { .. } => 1,
                Self::Tuple(elems) => {
                    for e in elems {
                        stack.push(e);
                    }
                    continue;
                }
            };
            total = total.checked_mul(factor)?;
        }
        Some(total)
    }

    /// Returns `true` iff this domain contains an unbounded integer component.
    #[must_use]
    pub fn is_unbounded(&self) -> bool {
        let mut stack = vec![self];
        while let Some(dom) = stack.pop() {
            match dom {
                Self::Int => return true,
                Self::Tuple(elems) => stack.extend(elems.iter()),
                Self::Bool
                | Self::FiniteAtoms(_)
                | Self::FiniteVals(_)
                | Self::IntRange { .. }
                | Self::ParametricShape { .. } => {}
            }
        }
        false
    }

    /// Returns `true` iff this domain contains any nested [`Self::ParametricShape`].
    #[must_use]
    pub fn contains_parametric(&self) -> bool {
        let mut stack = vec![self];
        while let Some(dom) = stack.pop() {
            match dom {
                Self::ParametricShape { .. } => return true,
                Self::Tuple(elems) => stack.extend(elems.iter()),
                Self::Bool
                | Self::FiniteAtoms(_)
                | Self::FiniteVals(_)
                | Self::IntRange { .. }
                | Self::Int => {}
            }
        }
        false
    }

    /// Returns `true` iff this domain is provably empty (cardinality `0`).
    #[must_use]
    pub fn is_empty_domain(&self) -> bool {
        let mut stack = vec![self];
        while let Some(dom) = stack.pop() {
            match dom {
                Self::FiniteAtoms(a) if a.is_empty() => return true,
                Self::FiniteVals(v) if v.is_empty() => return true,
                Self::IntRange { lo, hi } if hi < lo => return true,
                Self::Tuple(elems) => stack.extend(elems.iter()),
                _ => {}
            }
        }
        false
    }
}

/// Universally quantified binder on an obligation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ObligationBinder {
    /// Binder symbol.
    pub var: SymId,
    /// Declared binder domain.
    pub domain: BinderDomain,
    /// Explicit finite bound written in source for Rung 6 bounded model checking
    /// (NEVER filled by an implicit default cutoff).
    pub explicit_bmc_bound: Option<(Int, Int)>,
}

impl ObligationBinder {
    /// Constructs a binder with no explicit BMC bound.
    #[must_use]
    pub const fn new(var: SymId, domain: BinderDomain) -> Self {
        Self {
            var,
            domain,
            explicit_bmc_bound: None,
        }
    }

    /// Attaches an explicit source-written finite BMC bound for Rung 6.
    #[must_use]
    pub fn with_explicit_bmc_bound(mut self, lo: Int, hi: Int) -> Self {
        self.explicit_bmc_bound = Some((lo, hi));
        self
    }
}

/// Equational rewrite rule candidate for Rung 3 weak term-acyclicity saturation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RewriteLawSpec {
    /// Registered law identifier.
    pub id: LawId,
    /// Universally quantified pattern variables.
    pub binders: Vec<SymId>,
    /// Left-hand pattern.
    pub lhs: ProofExpr,
    /// Right-hand replacement.
    pub rhs: ProofExpr,
}

/// Structural / Park / Hoare / functional induction schema for Rung 4.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InductionHint {
    /// Structural induction on a recursive binder with base value and inductive step expression.
    Structural {
        /// Inducted binder symbol.
        var: SymId,
        /// Base value substituted for `var`.
        base_val: ProofVal,
        /// Step expression substituted for `var` with `ih` available.
        step_expr: ProofExpr,
    },
    /// Park fixpoint induction on a monotone `fix` loop (`P(bottom)` and `P(s) => P(step(s))`).
    ParkFixpoint {
        /// Loop state symbol.
        state_var: SymId,
        /// Uninterpreted reachability predicate symbol; `reach(state_var)` must be a premise.
        reach: SymId,
        /// Least element expression.
        bottom: ProofExpr,
        /// Monotone step expression in terms of `state_var`.
        step_expr: ProofExpr,
    },
    /// Hoare loop `@invariant(p)` induction on `while` or `until` loops.
    HoareLoop {
        /// Loop state symbol.
        state_var: SymId,
        /// Uninterpreted reachability predicate symbol; `reach(state_var)` must be a premise.
        reach: SymId,
        /// Loop initializer expression.
        init: ProofExpr,
        /// Loop guard expression (`while guard` or `until guard`).
        guard: ProofExpr,
        /// Loop step update expression.
        step_expr: ProofExpr,
        /// `false` for `while` (`(p && guard) => p(step)`), `true` for `until` (`p => p(step)`).
        is_until: bool,
    },
    /// Functional induction along a descending recursive call.
    Functional {
        /// Inducted argument symbol.
        var: SymId,
        /// Guard defining the base branch.
        base_cond: ProofExpr,
        /// Descending recursive call argument expression providing `ih`.
        rec_arg: ProofExpr,
    },
}

/// Single ordered clause in a Rung 5 selection decision list.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DecisionClause {
    /// Canonical priority key rank (lower rank wins selection).
    pub key_rank: i64,
    /// Outcome tag selected when this clause wins.
    pub outcome: SymId,
}

/// Ordered decision-list specification eligible for Rung 5 $O(n \log n)$ bypass.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecisionListSpec {
    /// Selection operator symbol matched against the obligation goal shape.
    pub op: SymId,
    /// Ordered selection clauses.
    pub clauses: Vec<DecisionClause>,
    /// Claimed algebraic property over the decision list.
    pub claim: DecisionListClaim,
}

/// Algebraic operator property decided in $O(n \log n)$ on ordered decision lists.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DecisionListClaim {
    /// Associativity `op(op(a, b), c) == op(a, op(b, c))`.
    Associative,
    /// Commutativity `op(a, b) == op(b, a)` (requires symmetric tie-breaking on equal keys).
    Commutative,
    /// Idempotence `op(a, a) == a`.
    Idempotent,
    /// Identity `op(e, a) == a && op(a, e) == a` given explicit identity clause rank.
    Identity {
        /// Key rank of the candidate identity element (`>= max clause key_rank`).
        identity_rank: i64,
    },
}

/// Deterministic structural refusal category (`design/04-06 §3`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RefusalClass {
    /// Rung 2 anti-blowup cost-model ceiling `W` exceeded before expansion.
    ExpansionWorkExceeded {
        /// Predicted deterministic expansion work units.
        predicted_work: u64,
        /// Configured deterministic bound `W`.
        limit: u64,
    },
    /// Rung 2 undecidable / Hilbert's 10th nonlinear Diophantine boundary.
    NonlinearDiophantine,
    /// Rung 3 rewrite rule set failed static weak term-acyclicity check.
    CyclicRewriteSystem,
    /// Rung 5 non-explosive split halted because both branches remained open.
    SplitBothHalvesOpen {
        /// Digest of the splitting condition.
        split_digest: Digest,
    },
    /// Rung 6 skipped because source did not write explicit finite bounds.
    NoExplicitBmcBound,
    /// Rung 8 written or pinned `Proof` failed independent kernel validation.
    StaleOrInvalidProof,
}

/// Structured deterministic refusal emitted when a tractable boundary is hit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructuralRefusal {
    /// Rung issuing the refusal.
    pub rung: RungId,
    /// Refusal category.
    pub class: RefusalClass,
    /// Plain-English explanation naming the exceeded tractable boundary.
    pub detail: String,
}

/// Concrete counterexample witness refuting an obligation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CounterexampleWitness {
    /// Rung that discovered the refutation.
    pub rung: RungId,
    /// Concrete binder assignment falsifying the proposition.
    pub bindings: Vec<(SymId, ProofVal)>,
    /// Number of $O(n \log n)$ shrink steps applied (`0` if direct).
    pub shrink_steps: u32,
    /// Human-readable description of the counterexample.
    pub detail: String,
}

/// Deterministic, zero-wall-clock configuration for [`crate::discharge::discharge_obligation`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DischargeConfig {
    /// Deterministic bounds for certificate-producing integer elimination at rung 2.
    pub omega_budget: crate::OmegaWorkBudget,
    /// Maximum finite-domain evaluation points for Rung 1 / Rung 6.
    pub max_eval_points: u64,
    /// Deterministic anti-blowup work ceiling `W` for Rung 2 polynomial expansion.
    pub expansion_work_bound: u64,
    /// Number of deterministic BLAKE3-seeded cases for Rung 7 property testing.
    pub prop_test_cases: u32,
    /// Maximum saturation iterations for Rung 3 weakly term-acyclic rewrites.
    pub max_rewrite_steps: u32,
    /// Maximum linear one-sided split depth for Rung 5.
    pub max_split_depth: u32,
    /// Explicit symbols identifying recognized `pow`/`min`/`max` operators.
    pub op_syms: OperatorSyms,
}

impl Default for DischargeConfig {
    fn default() -> Self {
        Self {
            omega_budget: crate::OmegaWorkBudget::DEFAULT,
            max_eval_points: 4_096,
            expansion_work_bound: 16_384,
            prop_test_cases: 32,
            max_rewrite_steps: 64,
            max_split_depth: 8,
            op_syms: OperatorSyms::default(),
        }
    }
}

/// Full input request submitted to the nine-rung discharge engine.
#[derive(Clone, Debug)]
pub struct DischargeRequest<'a> {
    /// Human-readable obligation name (e.g. `addComm` or `f::ensure#0`).
    pub name: String,
    /// Policy category for §2.2 tier evaluation.
    pub category: ObligationCategory,
    /// Quantified binders in declaration order.
    pub binders: Vec<ObligationBinder>,
    /// Active premises assumed to hold (`premises => goal`).
    pub premises: Vec<ProofExpr>,
    /// Target boolean proposition.
    pub goal: ProofExpr,
    /// Whether parametric binders satisfy the §3 Rung 1 naturality precondition.
    pub parametric_naturality_safe: bool,
    /// Already-proved equational rewrite rules eligible for Rung 3.
    pub rewrite_laws: Vec<RewriteLawSpec>,
    /// Optional induction schema extracted from definition/loop structure for Rung 4.
    pub induction_hint: Option<InductionHint>,
    /// Optional ordered decision-list spec for Rung 5 $O(n \log n)$ bypass.
    pub decision_list: Option<DecisionListSpec>,
    /// Optional written or pinned Rung 8 `ProofTerm` (ALWAYS validated if present).
    pub rung8_proof: Option<ProofTerm>,
    /// Sealed `LawContext` for Rung 8 `ProofKernel::verify`.
    pub law_ctx: Option<&'a LawContext>,
    /// Optional orthogonal `@assume` waiver for Rung 9.
    pub waiver: Option<WaiverRecord>,
}

impl<'a> DischargeRequest<'a> {
    /// Creates a minimal soundness obligation request over `binders` and `goal`.
    #[must_use]
    pub fn soundness(
        name: impl Into<String>,
        binders: Vec<ObligationBinder>,
        goal: ProofExpr,
    ) -> Self {
        Self {
            name: name.into(),
            category: ObligationCategory::SoundnessOrSafety,
            binders,
            premises: Vec::new(),
            goal,
            parametric_naturality_safe: false,
            rewrite_laws: Vec::new(),
            induction_hint: None,
            decision_list: None,
            rung8_proof: None,
            law_ctx: None,
            waiver: None,
        }
    }
}
