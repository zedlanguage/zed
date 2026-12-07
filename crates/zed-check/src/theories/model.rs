//! Core data types, evidence grades, partial-operation arrows, model records,
//! and interface-pinned cache boundaries for algebraic `theory`/`model`
//! declarations (`design/04-01 §7–§8`, `design/04-06 §4.3`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_types::TypeId;

use super::MODEL_CONFORMANCE_KEY_TAG;
use super::expr::TheoryExpr;
use super::expr_subst::expr_digest;

/// Dense `Copy` handle identifying a registered algebraic theory in [`super::TheoryRegistry`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TheoryId(pub u32);

impl Id for TheoryId {
    #[inline]
    fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    #[inline]
    fn to_u32(self) -> u32 {
        self.0
    }
}

/// Evidence grade in the obligation lattice (`design/04-01 §7.2`, `design/04-06 §2.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TheoryEvidenceGrade {
    /// No evidence achieved.
    Unknown,
    /// Property-tested obligation (below proof grade).
    Obligated,
    /// Bounded model check (below proof grade).
    Bounded,
    /// Explicit `@assume` waiver (never licenses model conformance or rewrites).
    Assumed,
    /// Exhaustively checked over the complete finite domain (proof grade).
    CheckedExhaustive,
    /// Mechanically proved over an infinite domain (proof grade).
    Proved,
    /// Language-specification axiom (proof grade).
    Axiom,
}

impl TheoryEvidenceGrade {
    /// Returns `true` iff this grade reaches proof grade (`CheckedExhaustive`,
    /// `Proved`, or `Axiom`) and licenses model conformance & theory rewrites.
    #[must_use]
    pub const fn is_proof_grade(self) -> bool {
        matches!(self, Self::CheckedExhaustive | Self::Proved | Self::Axiom)
    }

    /// Monotone meet (`min`) of two evidence grades (`design/04-01 §7.2`).
    #[must_use]
    pub fn meet(self, other: Self) -> Self {
        self.min(other)
    }
}

/// One arrow arm of a (possibly intersection-typed) theory operation signature
/// (`design/04-01 §8.1(3)`, e.g. `Field.inv`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArrowRequirement {
    /// Positional parameter types for this arrow arm.
    pub param_types: Vec<TypeId>,
    /// Optional domain guard predicate (e.g. `a != zero` or `a == zero`).
    pub guard: Option<TheoryExpr>,
    /// Result type for this arrow arm (may be a failure atom such as `#divByZero`).
    pub ret_type: TypeId,
    /// `true` iff this arrow arm denotes a required failure branch (rejects junk totalizations).
    pub is_failure_arrow: bool,
}

/// Required operation declared inside an algebraic `theory` (`interface`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TheoryOpSpec {
    /// Semantic operation name (e.g. `add`, `mul`, `inv`, `zero`, `one`).
    pub name: SymId,
    /// Arity (`0` for constants such as `zero`/`one`, `1` for unary, `2` for binary).
    pub arity: u16,
    /// One or more intersection arrow requirements satisfied simultaneously by every model.
    pub arrows: Vec<ArrowRequirement>,
    /// Earlier theory operations referenced inside `arrows` (validated against forward refs).
    pub referenced_ops: Vec<SymId>,
    /// Declaration span.
    pub span: Span,
}

/// Abstract `@erased` specification predicate required inside a theory (`design/04-01 §8.1(1)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TheoryPredicateSpec {
    /// Predicate name.
    pub name: SymId,
    /// Parameter count.
    pub arity: u16,
    /// Canonical BLAKE3 signature digest.
    pub signature_digest: Digest,
    /// Declaration span.
    pub span: Span,
}

/// Structural classification of an algebraic theory law (drives operator notation rules).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TheoryLawKind {
    /// Associativity law on binary operation `op`.
    Associative(SymId),
    /// Commutativity law on binary operation `op`.
    Commutative(SymId),
    /// Identity law for `op` with constant `identity`.
    Identity {
        /// Binary operation name.
        op: SymId,
        /// Identity constant name.
        identity: SymId,
    },
    /// Inverse law for `op`, inverse `inv`, and identity `identity`.
    Inverse {
        /// Binary operation name.
        op: SymId,
        /// Inverse operation name.
        inv: SymId,
        /// Identity constant name.
        identity: SymId,
    },
    /// Idempotence law `op(x, x) == x`.
    Idempotent(SymId),
    /// Distributivity law of `outer` over `inner`.
    Distributive {
        /// Distributing operation.
        outer: SymId,
        /// Inner operation.
        inner: SymId,
    },
    /// Reflexivity of a binary relation `rel`.
    Reflexive(SymId),
    /// Antisymmetry of a binary relation `rel`.
    Antisymmetric(SymId),
    /// Transitivity of a binary relation `rel`.
    Transitive(SymId),
    /// Totality of a binary relation `rel`.
    Total(SymId),
    /// General user-written equational or implicational law.
    Custom,
}

/// Abstract `law` obligation declared inside a `theory`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TheoryLaw {
    /// Law identifier name.
    pub name: SymId,
    /// Structural property classification.
    pub kind: TheoryLawKind,
    /// Universally quantified value binders in declaration order.
    pub binders: Vec<SymId>,
    /// Curried implication premises (empty for unconditional equations).
    pub premises: Vec<TheoryExpr>,
    /// Consequent proposition (commonly an equality `lhs == rhs`).
    pub conclusion: TheoryExpr,
    /// Declaration span.
    pub span: Span,
}

impl TheoryLaw {
    /// Computes the canonical interning-order-independent `Domain::Cert` BLAKE3 digest.
    #[must_use]
    pub fn canonical_digest(&self, interner: &Interner) -> Digest {
        let mut h = Hasher::new(Domain::Cert);
        h.write_str("zed.check.theories.law.v1");
        h.write_str(interner.resolve(self.name).unwrap_or("_"));
        h.write_u64(self.binders.len() as u64);
        for &b in &self.binders {
            h.write_str(interner.resolve(b).unwrap_or("_"));
        }
        h.write_u64(self.premises.len() as u64);
        for p in &self.premises {
            h.write_digest(expr_digest(p, interner));
        }
        h.write_digest(expr_digest(&self.conclusion, interner));
        h.finish()
    }

    /// Reconstructs the full curried implication proposition `p_0 => ... => conclusion`.
    #[must_use]
    pub fn full_prop(&self) -> TheoryExpr {
        let mut cur = self.conclusion.clone();
        for prem in self.premises.iter().rev() {
            cur = TheoryExpr::implies(prem.clone(), cur);
        }
        cur
    }
}

/// Base theory import clause `import BaseTheory(T)` inside a `theory` declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TheoryImport {
    /// Imported base theory identifier.
    pub base: TheoryId,
    /// Optional operation renamings `(base_op_name, local_op_name)` when importing.
    pub op_renames: Vec<(SymId, SymId)>,
    /// Optional law renamings `(base_law_name, local_law_name)` when importing a base
    /// theory multiple times under distinct operation renames.
    pub law_renames: Vec<(SymId, SymId)>,
    /// Import clause span.
    pub span: Span,
}

impl TheoryImport {
    /// Creates a plain import of `base` with no operation or law renamings.
    #[must_use]
    pub const fn plain(base: TheoryId, span: Span) -> Self {
        Self {
            base,
            op_renames: Vec::new(),
            law_renames: Vec::new(),
            span,
        }
    }
}

/// Surface algebraic `theory` declaration (`interface` with `>= 1` `law` member).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TheoryDecl {
    /// Theory name (e.g. `Monoid`, `CommRing`, `Field`).
    pub name: SymId,
    /// Carrier/type parameter names (e.g. `[T]`).
    pub type_params: Vec<SymId>,
    /// Imported base theories (diamond DAG supported via `O(V + E)` memoization).
    pub imports: Vec<TheoryImport>,
    /// Operations declared directly by this theory.
    pub ops: Vec<TheoryOpSpec>,
    /// `@erased` abstract specification predicates declared directly by this theory.
    pub erased_predicates: Vec<TheoryPredicateSpec>,
    /// Laws declared directly by this theory.
    pub laws: Vec<TheoryLaw>,
    /// Declaration span.
    pub span: Span,
}

/// Flattened, diamond-deduplicated view of a validated algebraic theory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExpandedTheory {
    /// Registered theory identifier.
    pub id: TheoryId,
    /// Theory name.
    pub name: SymId,
    /// Type parameter names.
    pub type_params: Vec<SymId>,
    /// All required operations (inherited + own) in deterministic declaration order.
    pub ops: Vec<TheoryOpSpec>,
    /// All required `@erased` predicates (inherited + own).
    pub erased_predicates: Vec<TheoryPredicateSpec>,
    /// All required laws (inherited + own).
    pub laws: Vec<TheoryLaw>,
    /// Fast `O(1)` lookup from operation symbol to index in `ops`.
    pub op_index: FastHashMap<SymId, usize>,
    /// Fast `O(1)` lookup from law symbol to index in `laws`.
    pub law_index: FastHashMap<SymId, usize>,
    /// `true` iff `add` has a declared commutativity law (`design/04-01 §8.1(4)`).
    pub has_commutative_add: bool,
    /// `true` iff `mul` has a declared commutativity law (`design/04-01 §8.1(4)`).
    pub has_commutative_mul: bool,
    /// `true` iff this theory declares an `inv` operation (`design/04-01 §8.1(4)`).
    pub has_inv_op: bool,
    /// Canonical interface-pinned BLAKE3 digest strictly independent of any model
    /// implementation digest (`design/04-01 §8.1(2)`, `design/04-06 §4.3(3)`).
    pub interface_digest: Digest,
}

/// Carrier-level axiom validity status (e.g. `f64` refutes `+` associativity).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CarrierAxiomStatus {
    /// Carrier satisfies all built-in laws required for algebraic theories.
    Valid,
    /// Carrier statically refutes a required algebraic property with a witness.
    Refuted {
        /// Refuted property or law name (e.g. `"add_assoc"` on `f64`).
        property: String,
        /// Concrete counterexample witness.
        witness: String,
    },
}

/// Concrete operation implementation provided by a model value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModelOpImpl {
    /// Operation name matching a [`TheoryOpSpec`].
    pub name: SymId,
    /// Implemented arrow signatures (must cover every arrow required by the theory).
    pub arrows: Vec<ArrowRequirement>,
    /// `true` iff satisfied via an in-scope UFCS function (`design/04-01 §4.2(7)`).
    pub via_ufcs: bool,
    /// Private implementation content digest (NEVER leaks into caller proof cache keys!).
    pub impl_digest: Digest,
    /// Definition span.
    pub span: Span,
}

/// Discharged law evidence supplied by a concrete model for one theory law.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModelLawProof {
    /// Theory law name being discharged.
    pub law_name: SymId,
    /// Achieved evidence grade (must satisfy `grade.is_proof_grade()`).
    pub grade: TheoryEvidenceGrade,
    /// Optional explicit `@assume` waiver reason (orthogonal; never upgrades grade).
    pub waiver_reason: Option<String>,
    /// `true` iff the law was statically refuted on this model.
    pub is_refuted: bool,
    /// Counterexample witness when `is_refuted == true`.
    pub counterexample: Option<String>,
    /// Content digest of the model-side law proof witness.
    pub witness_digest: Digest,
    /// Proof or binding span.
    pub span: Span,
}

/// Concrete model value checked for conformance against an algebraic theory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModelDecl {
    /// Model name (ordinary value/struct binding name).
    pub name: SymId,
    /// Carrier type instantiating the theory's type parameter.
    pub carrier_ty: TypeId,
    /// Canonical carrier name (used in diagnostics and cache keys).
    pub carrier_name: SymId,
    /// Carrier-level axiom checks (any `Refuted` entry blocks model conformance).
    pub carrier_axioms: Vec<CarrierAxiomStatus>,
    /// Private implementation content address of this model (excluded from caller proof keys!).
    pub impl_digest: Digest,
    /// Concrete operation implementations.
    pub ops: Vec<ModelOpImpl>,
    /// Concrete `@erased` specification predicates `(name, is_pure, span)`.
    pub erased_preds: Vec<(SymId, bool, Span)>,
    /// Law discharge records for every law in the target theory.
    pub law_proofs: Vec<ModelLawProof>,
    /// Model ascription/binding span.
    pub span: Span,
}

/// Model conformance cache key `(model_impl_digest, theory_interface_digest, carrier_name, law_proofs_digest)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ModelConformanceKey {
    /// Model implementation content digest.
    pub model_impl_digest: Digest,
    /// Target theory interface-pinned digest.
    pub theory_interface_digest: Digest,
    /// Carrier type arguments digest.
    pub type_args_digest: Digest,
    /// Canonical BLAKE3 digest over the model's sorted law-proof records.
    pub law_proofs_digest: Digest,
}

impl ModelConformanceKey {
    /// Computes the canonical `Domain::Cert` BLAKE3 cache key digest with zero heap allocation.
    #[must_use]
    pub fn key_digest(self) -> Digest {
        let mut h = Hasher::new(Domain::Cert);
        h.write_str(MODEL_CONFORMANCE_KEY_TAG);
        h.write_digest(self.model_impl_digest);
        h.write_digest(self.theory_interface_digest);
        h.write_digest(self.type_args_digest);
        h.write_digest(self.law_proofs_digest);
        h.finish()
    }
}

/// Interface-pinned boundary key exported to downstream callers (`design/04-06 §4.3(3)`).
///
/// By construction this type holds ONLY `theory_interface_digest` and NEVER any
/// provider `model_impl_digest`, guaranteeing caller proofs survive provider swaps.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CallerProofBoundary {
    /// Interface-pinned theory signature digest.
    pub theory_interface_digest: Digest,
}

/// Conformance check summary returned by [`super::TheoryRegistry::check_model_conformance`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConformanceReport {
    /// Checked theory handle.
    pub theory: TheoryId,
    /// Interface-pinned boundary exposed to downstream callers (independent of model impl!).
    pub caller_boundary: CallerProofBoundary,
    /// Model-side cache key digest (depends on `model.impl_digest`).
    pub model_cache_key_digest: Digest,
    /// Number of operations verified.
    pub verified_ops: usize,
    /// Number of `@erased` predicates verified.
    pub verified_erased_preds: usize,
    /// Number of theory laws verified at proof grade.
    pub verified_laws: usize,
    /// Minimum proof grade achieved across all verified laws.
    pub min_law_grade: TheoryEvidenceGrade,
    /// `true` iff served directly from the model conformance cache.
    pub cache_hit: bool,
}
