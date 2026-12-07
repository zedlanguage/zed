#![forbid(unsafe_code)]

//! Core proof-step, law-flag, trace-preservation witness, and [`EGraphCert`]
//! container types for [`super`] (`R7-02a/egraph-cert`).

use zed_hash::Digest;
use zed_zir::{ValueId, VersionRank};

use super::codec::compute_egraph_cert_digest;
use super::term::{CertNode, CertSort, CertTermId};

/// `@cryptosafe` safety classification attached to a rewrite justification.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum CertRewriteSafety {
    /// DIT-preserving, branch-free on both public and secret values.
    SecretSafe = 0,
    /// Refused on any secret-tainted term.
    PublicOnly = 1,
    /// Eliminates a `Wipe` barrier; always refused on wipe/secret terms.
    EliminatesWipe = 2,
}

impl CertRewriteSafety {
    /// Decodes a canonical tag byte into [`CertRewriteSafety`].
    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::SecretSafe),
            1 => Some(Self::PublicOnly),
            2 => Some(Self::EliminatesWipe),
            _ => None,
        }
    }
}

/// Bitmask of proof-enablement law flags authorized for an e-graph certificate.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct CertLawFlags(u8);

impl CertLawFlags {
    /// Exact unbounded-integer ring laws bit.
    pub const EXACT_INTEGER_BIT: u8 = 1 << 0;
    /// Exact Boolean, bitwise, and `ctselect` laws bit.
    pub const EXACT_BOOLEAN_BITWISE_BIT: u8 = 1 << 1;
    /// Explicit `@approx` / `#reals` IEEE float rewrite opt-in bit.
    pub const APPROX_OR_REALS_BIT: u8 = 1 << 2;
    /// Explicit distributive expansion law bit.
    pub const DISTRIBUTIVE_BIT: u8 = 1 << 3;
    /// Mask of all defined bits.
    pub const VALID_MASK: u8 = Self::EXACT_INTEGER_BIT
        | Self::EXACT_BOOLEAN_BITWISE_BIT
        | Self::APPROX_OR_REALS_BIT
        | Self::DISTRIBUTIVE_BIT;

    /// Empty law flag set.
    pub const EMPTY: Self = Self(0);
    /// Default exact algebraic law flags (`ExactInteger | ExactBooleanBitwise`).
    pub const EXACT_DEFAULT: Self = Self(Self::EXACT_INTEGER_BIT | Self::EXACT_BOOLEAN_BITWISE_BIT);
    /// All valid law flags enabled.
    pub const ALL: Self = Self(Self::VALID_MASK);

    /// Constructs a validated bitmask, returning `None` if unknown bits are set.
    #[must_use]
    pub const fn from_bits(bits: u8) -> Option<Self> {
        if (bits & !Self::VALID_MASK) == 0 {
            Some(Self(bits))
        } else {
            None
        }
    }

    /// Returns the raw canonical bitmask byte.
    #[must_use]
    pub const fn bits(self) -> u8 {
        self.0
    }

    /// Returns `true` when every bit in `mask` is set.
    #[must_use]
    pub const fn contains_bits(self, mask: u8) -> bool {
        (self.0 & mask) == mask
    }

    /// Returns a copy with `mask` bits enabled (masked to valid bits).
    #[must_use]
    pub const fn with_bits(self, mask: u8) -> Self {
        Self((self.0 | mask) & Self::VALID_MASK)
    }
}

/// Structural match-time guard on a [`super::VerifiedCustomRule`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CertRuleGuard {
    /// No carrier/wipe restriction beyond safety and flags.
    Always,
    /// Only fires on non-float-tainted terms.
    NonFloatClass,
    /// Only fires on float-tainted terms.
    FloatClassOnly,
    /// Refuses when any matched term carries a `Wipe` barrier.
    NoWipeInMatched,
}

/// Atomic justification for one proved equality [`CertStep`] (`lhs == rhs`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CertJustification {
    /// Structural reflexivity (`lhs == rhs`).
    Reflexivity,
    /// Equational application of a trusted built-in or policy-registered rule.
    Rule {
        /// Stable deterministic rule ID.
        rule_id: u32,
        /// `true` when matching `(rule.lhs, rule.rhs)` to `(lhs, rhs)`; `false` for reverse.
        forward: bool,
        /// Claimed `@cryptosafe` safety class (independently cross-checked against the rule kernel).
        safety: CertRewriteSafety,
    },
    /// Exact constant folding or `PublicOnly` n-ary AC annihilation.
    ConstantFold {
        /// `true` when `lhs` folds to `rhs`; `false` when `rhs` folds to `lhs`.
        forward: bool,
        /// Claimed `@cryptosafe` safety class (re-derived and verified by the replayer).
        safety: CertRewriteSafety,
    },
    /// Associative-commutative flattening, permutation, identity stripping, or idempotence.
    AcCanonicalize {
        /// `true` when `lhs` reduces/canonicalizes to `rhs`; `false` for reverse.
        forward: bool,
    },
    /// Structural congruence (`f(a_0, ..., a_{k-1}) == f(b_0, ..., b_{k-1})`).
    Congruence {
        /// One earlier proved step index (`< current_step`) per child, or [`super::SELF_EQUAL_STEP`].
        child_proofs: Vec<u32>,
    },
    /// Transitive chain combining `>= 2` strictly earlier proved steps.
    Chain {
        /// Strictly earlier step indices (`< current_step`) chaining `lhs == ... == rhs`.
        step_ids: Vec<u32>,
    },
}

/// One machine-checkable equational proof step establishing `lhs == rhs`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CertStep {
    /// Left-hand term handle in [`EGraphCert::terms`].
    pub lhs: CertTermId,
    /// Right-hand term handle in [`EGraphCert::terms`].
    pub rhs: CertTermId,
    /// Atomic proof justification replayed independently by `zed-verify`.
    pub justification: CertJustification,
}

/// Exact ZIR `VersionRank` preservation binding across an e-graph rewrite.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VersionPreservationEntry {
    /// Post-rewrite SSA value handle in `after_module.values`.
    pub after_value: ValueId,
    /// Pre-rewrite provenance SSA value handle in `before_module.values`.
    pub before_value: ValueId,
    /// Exact preserved [`VersionRank`].
    pub expected_rank: VersionRank,
}

/// Witness certifying exact `VersionRank` and DDG Tiers 1–3 `TraceOrderCert`
/// preservation across a pre-rewrite -> post-rewrite ZIR module transition.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TraceOrderPreservationWitness {
    /// α-invariant digest of the pre-rewrite [`zed_zir::ZirModule`].
    pub before_module_alpha_hash: Digest,
    /// Canonical `cert_digest` of the pre-rewrite [`crate::TraceOrderCert`].
    pub before_trace_cert_digest: Digest,
    /// α-invariant digest of the post-rewrite [`zed_zir::ZirModule`].
    pub after_module_alpha_hash: Digest,
    /// Canonical `cert_digest` of the post-rewrite [`crate::TraceOrderCert`].
    pub after_trace_cert_digest: Digest,
    /// Strictly ascending (by `after_value`) exact version-rank preservation table.
    pub preserved_versions: Vec<VersionPreservationEntry>,
}

/// Self-contained compact union-explanation proof certificate verified by `zed-verify`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct EGraphCert {
    /// Post-ordered DAG-shared term arena (`c.0 < i` for every child `c` of `terms[i]`).
    pub terms: Vec<CertNode>,
    /// Root term handle of the initial expression before rewriting.
    pub initial_root: CertTermId,
    /// Root term handle of the extracted/rewritten expression after rewriting.
    pub final_root: CertTermId,
    /// Strictly ascending, unique `Var(u32)` indices marked `@cryptosafe` secret.
    pub secret_vars: Vec<u32>,
    /// Strictly ascending, unique term handles explicitly marked `@cryptosafe` secret.
    pub secret_roots: Vec<CertTermId>,
    /// Proof-enablement law flags active during saturation.
    pub active_flags: CertLawFlags,
    /// Ordered, non-circular equational proof steps deriving `initial_root == final_root`.
    pub steps: Vec<CertStep>,
    /// Optional ZIR `TraceOrderCert` exact-version & trace-acyclicity preservation witness.
    pub trace_preservation: Option<TraceOrderPreservationWitness>,
    /// Strictly ascending, unique `(var_id, CertSort)` carrier declarations for `CertNode::Var`.
    pub var_sorts: Vec<(u32, CertSort)>,
    /// Framed `Domain::Cert` BLAKE3-256 digest over the canonical encoding of all payload fields.
    pub cert_digest: Digest,
}

impl EGraphCert {
    /// Builds a new [`EGraphCert`] with default exact law flags, empty secret
    /// annotations, and no trace witness, stamping its canonical BLAKE3-256 digest.
    #[must_use]
    pub fn new(
        terms: Vec<CertNode>,
        initial_root: CertTermId,
        final_root: CertTermId,
        steps: Vec<CertStep>,
    ) -> Self {
        let mut cert = Self {
            terms,
            initial_root,
            final_root,
            secret_vars: Vec::new(),
            secret_roots: Vec::new(),
            active_flags: CertLawFlags::EXACT_DEFAULT,
            steps,
            trace_preservation: None,
            var_sorts: Vec::new(),
            cert_digest: Digest::ZERO,
        };
        cert.restamp_digest();
        cert
    }

    /// Attaches canonical sorted `(var_id, CertSort)` declarations and re-stamps [`Self::cert_digest`].
    #[must_use]
    pub fn with_var_sorts(mut self, var_sorts: Vec<(u32, CertSort)>) -> Self {
        self.var_sorts = var_sorts;
        self.restamp_digest();
        self
    }

    /// Sets `@cryptosafe` secret variable and root annotations and re-stamps [`Self::cert_digest`].
    #[must_use]
    pub fn with_secrets(mut self, secret_vars: Vec<u32>, secret_roots: Vec<CertTermId>) -> Self {
        self.secret_vars = secret_vars;
        self.secret_roots = secret_roots;
        self.restamp_digest();
        self
    }

    /// Sets active proof-enablement law flags and re-stamps [`Self::cert_digest`].
    #[must_use]
    pub fn with_active_flags(mut self, active_flags: CertLawFlags) -> Self {
        self.active_flags = active_flags;
        self.restamp_digest();
        self
    }

    /// Attaches or clears the `TraceOrderCert` preservation witness and re-stamps [`Self::cert_digest`].
    #[must_use]
    pub fn with_trace_preservation(
        mut self,
        witness: Option<TraceOrderPreservationWitness>,
    ) -> Self {
        self.trace_preservation = witness;
        self.restamp_digest();
        self
    }

    /// Recomputes and stores [`Self::cert_digest`] over the canonical payload encoding.
    pub fn restamp_digest(&mut self) {
        self.cert_digest = compute_egraph_cert_digest(self);
    }

    /// Returns `true` iff [`Self::cert_digest`] matches the recomputed canonical digest.
    #[must_use]
    pub fn verify_digest(&self) -> bool {
        self.cert_digest == compute_egraph_cert_digest(self)
    }
}
