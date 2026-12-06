//! Normative Obligation Grade Lattice, orthogonal waiver records, and monotonic
//! three-tier build policy (`design/04-06 §2.1–§2.2`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use zed_hash::Digest;
use zed_span::Span;

use crate::Grade;

/// Normative compiler obligation grade lattice (`design/04-06 §2.1`):
///
/// `Axiom > CheckedExhaustive(domain) | Proved(cert) > Bounded(instance) > Obligated(testId) > Unknown`
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ObligationGrade {
    /// No positive evidence has been collected yet.
    Unknown,
    /// Deterministic property testing passed on generated cases (below proof grade).
    Obligated {
        /// Canonical test-suite digest derived from the obligation's content address.
        test_id: Digest,
        /// Number of deterministic cases evaluated.
        case_count: u32,
    },
    /// Bounded model checking passed on an explicitly written finite bound (below proof grade).
    Bounded {
        /// Digest of the explicit bound instance.
        bound_digest: Digest,
        /// Number of points checked within the explicit bound.
        checked_points: u64,
    },
    /// Exhaustive evaluation over the complete finite binder domain or parametric index instance.
    CheckedExhaustive {
        /// Digest of the enumerated domain or parametric index shape.
        domain_digest: Digest,
        /// Number of exhaustive points verified.
        checked_points: u64,
    },
    /// Mechanically proved over an unbounded domain with an independently verified certificate.
    Proved {
        /// Canonical BLAKE3 digest of the verifying certificate or discharge witness.
        cert_digest: Digest,
    },
    /// Primitive kernel axiom.
    Axiom,
}

impl ObligationGrade {
    /// Returns `true` iff this grade is proof grade (`Axiom`, `CheckedExhaustive`, or `Proved`).
    ///
    /// Only proof-grade obligations license semantic rewrites, check eliminations,
    /// or optimization transformations (`design/04-06 §2.1`).
    #[must_use]
    pub const fn is_proof_grade(&self) -> bool {
        matches!(
            self,
            Self::Axiom | Self::CheckedExhaustive { .. } | Self::Proved { .. }
        )
    }

    /// Returns the coarse lattice rank (`0..=4`), where `CheckedExhaustive` and `Proved`
    /// share rank `3` as incomparable proof-grade peers.
    #[must_use]
    pub const fn lattice_rank(&self) -> u8 {
        match self {
            Self::Unknown => 0,
            Self::Obligated { .. } => 1,
            Self::Bounded { .. } => 2,
            Self::CheckedExhaustive { .. } | Self::Proved { .. } => 3,
            Self::Axiom => 4,
        }
    }

    /// Partial-order comparison on the exact obligation grade lattice.
    ///
    /// Returns `None` for incomparable peers at the same rank with distinct evidence
    /// (for example `CheckedExhaustive(domain)` vs `Proved(cert)`).
    #[must_use]
    pub fn partial_cmp_lattice(&self, other: &Self) -> Option<Ordering> {
        if self == other {
            return Some(Ordering::Equal);
        }
        match self.lattice_rank().cmp(&other.lattice_rank()) {
            Ordering::Less => Some(Ordering::Less),
            Ordering::Greater => Some(Ordering::Greater),
            Ordering::Equal => None,
        }
    }

    /// Maps this obligation grade down to the kernel [`Grade`] summary.
    #[must_use]
    pub const fn to_kernel_grade(&self) -> Grade {
        match self {
            Self::Axiom => Grade::Axiom,
            Self::CheckedExhaustive { .. } | Self::Proved { .. } => Grade::Proved,
            Self::Bounded { .. } | Self::Obligated { .. } => Grade::Checked,
            Self::Unknown => Grade::Assumed,
        }
    }

    /// Canonical short name used in obligation reports and diagnostics.
    #[must_use]
    pub const fn label(&self) -> &'static str {
        match self {
            Self::Unknown => "Unknown",
            Self::Obligated { .. } => "Obligated",
            Self::Bounded { .. } => "Bounded",
            Self::CheckedExhaustive { .. } => "CheckedExhaustive",
            Self::Proved { .. } => "Proved",
            Self::Axiom => "Axiom",
        }
    }
}

/// Source of an orthogonal written waiver (`design/04-06 §2.1 & §2.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WaiverKind {
    /// Written `@assume(...)` or `#assume(...)` waiver.
    Assume,
    /// Written `check: #off` bypass.
    CheckOff,
    /// Written `@fair` liveness fairness waiver.
    Fair,
    /// Unchecked foreign-library assertion not granted in `zed.manifest`.
    ForeignUngranted,
    /// Foreign-library assertion explicitly granted in `zed.manifest`.
    ForeignGranted,
}

/// Orthogonal waiver recorded beside an obligation's achieved [`ObligationGrade`].
///
/// Refutation at any rung ALWAYS overrides waivers and fails the build.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct WaiverRecord {
    /// Source span introducing the waiver.
    pub site: Span,
    /// Waiver category.
    pub kind: WaiverKind,
    /// Non-empty human justification.
    pub reason: String,
}

impl WaiverRecord {
    /// Constructs a new [`WaiverRecord`].
    #[must_use]
    pub fn new(site: Span, kind: WaiverKind, reason: impl Into<String>) -> Self {
        Self {
            site,
            kind,
            reason: reason.into(),
        }
    }
}

/// Monotonic three build tiers of Zed (`design/04-06 §2.2`).
///
/// Each tier enforces every requirement of the preceding tier plus its own:
/// `Default < Strict < Total`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BuildTier {
    /// Standard `zedc build`.
    #[default]
    Default,
    /// Strict `zedc build --strict`.
    Strict,
    /// Total `zedc build --total` (selects static schedule by default).
    Total,
}

impl BuildTier {
    /// Canonical CLI flag representation.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Default => "build",
            Self::Strict => "build --strict",
            Self::Total => "build --total",
        }
    }
}

/// Complete build policy combining [`BuildTier`] with orthogonal `preallocated`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct BuildPolicy {
    /// Active monotonic build tier.
    pub tier: BuildTier,
    /// Orthogonal constant-peak-memory requirement (`design/04-06 §2.2` note).
    pub preallocated: bool,
}

impl BuildPolicy {
    /// Standard `zedc build`.
    pub const DEFAULT: Self = Self {
        tier: BuildTier::Default,
        preallocated: false,
    };
    /// Strict `zedc build --strict`.
    pub const STRICT: Self = Self {
        tier: BuildTier::Strict,
        preallocated: false,
    };
    /// Total `zedc build --total`.
    pub const TOTAL: Self = Self {
        tier: BuildTier::Total,
        preallocated: false,
    };

    /// Returns a copy of this policy with orthogonal `preallocated` enabled.
    #[must_use]
    pub const fn with_preallocated(mut self, preallocated: bool) -> Self {
        self.preallocated = preallocated;
        self
    }
}

/// Diagnostic enforcement action prescribed by the §2.2 tier policy table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TierAction {
    /// No diagnostic emitted.
    Silent,
    /// Informational note emitted.
    Note,
    /// Advisory warning emitted.
    Warn,
    /// Build rejected with compile error.
    Reject,
}

impl TierAction {
    /// Returns `true` iff this action rejects the build.
    #[must_use]
    pub const fn is_reject(self) -> bool {
        matches!(self, Self::Reject)
    }
}

/// Normative rows of the §2.2 build-tier obligation policy table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ObligationCategory {
    /// Soundness / safety obligation (`law`, `@invariant`, `@ensure`, refinement, demanded facet).
    SoundnessOrSafety,
    /// Refuted obligation or refuted carrier property (e.g. `@assume(@associative)` on `f64 +`).
    Refuted,
    /// Value hole or proof hole (`?`).
    Hole,
    /// Unproven `#bug` site not eliminated by checking.
    UnprovenBugSite,
    /// Written trust (`@assume`, `check: #off`, `@fair`, ungranted foreign assertion).
    WrittenTrust,
    /// Foreign assertion explicitly granted in `zed.manifest`.
    GrantedForeignAssertion,
    /// `libzed` OS layer declarations.
    LibzedOsLayer,
    /// Non-isolated foreign library.
    NonIsolatedForeign,
    /// Value without proved memory bound in terms of inputs.
    UnprovedMemoryBound,
    /// `@equivalent` switch below proof grade without `inputs:`.
    EquivalentWithoutInputs,
    /// Code not proved to terminate (or wait/push/read without timeout under `#block`).
    UnprovedTermination,
    /// Orthogonal `preallocated` constant peak memory bound check.
    PreallocatedMemoryBound,
}

/// Evaluates the exact normative §2.2 build-tier policy table.
///
/// Guarantees monotonicity across `BuildTier::Default <= Strict <= Total`.
#[must_use]
pub const fn evaluate_tier_policy(
    policy: BuildPolicy,
    category: ObligationCategory,
    is_proof_grade: bool,
) -> TierAction {
    match category {
        ObligationCategory::Refuted | ObligationCategory::Hole => TierAction::Reject,
        ObligationCategory::LibzedOsLayer => TierAction::Silent,
        ObligationCategory::GrantedForeignAssertion => TierAction::Note,
        ObligationCategory::SoundnessOrSafety => {
            if is_proof_grade {
                TierAction::Silent
            } else {
                TierAction::Reject
            }
        }
        ObligationCategory::PreallocatedMemoryBound => {
            if policy.preallocated && !is_proof_grade {
                TierAction::Reject
            } else {
                TierAction::Silent
            }
        }
        ObligationCategory::UnprovenBugSite
        | ObligationCategory::WrittenTrust
        | ObligationCategory::NonIsolatedForeign
        | ObligationCategory::UnprovedMemoryBound
        | ObligationCategory::EquivalentWithoutInputs => {
            if is_proof_grade && !matches!(category, ObligationCategory::WrittenTrust) {
                return TierAction::Silent;
            }
            match policy.tier {
                BuildTier::Default => TierAction::Warn,
                BuildTier::Strict | BuildTier::Total => TierAction::Reject,
            }
        }
        ObligationCategory::UnprovedTermination => {
            if is_proof_grade {
                return TierAction::Silent;
            }
            match policy.tier {
                BuildTier::Default | BuildTier::Strict => TierAction::Warn,
                BuildTier::Total => TierAction::Reject,
            }
        }
    }
}
