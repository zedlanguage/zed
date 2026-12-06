//! Algebraic and proof-enabled rewrite rules, `@cryptosafe` secret-safety
//! filtering, and strict IEEE float opt-in flags (`R7-02a/ematch-rules`).
//!
//! Built-in algebraic and proof-enabled rule catalogs are re-exported here
//! ([`standard_algebraic_rules`], [`distributive_rule`]).

#![forbid(unsafe_code)]

use super::analysis::RewriteSafety;
use super::pat::{EPat, EmatchError};

pub use super::rules_catalog::{distributive_rule, standard_algebraic_rules};

/// Proof-grade law capability flag gating algebraic rewrite rule admission.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum ProofLawFlag {
    /// Exact unbounded-integer ring identities (`+`, `*`, `-`, `neg`, `abs`, factoring).
    ExactInteger = 1 << 0,
    /// Exact Boolean, bitwise, and branch-free `ctselect` identities.
    ExactBooleanBitwise = 1 << 1,
    /// Explicit `@approx` / `#reals` opt-in enabling IEEE float algebraic rewrites.
    ApproxOrReals = 1 << 2,
    /// Explicit opt-in enabling expanding distributive rewrites under backoff budgets.
    Distributive = 1 << 3,
}

/// Compact `Copy` bitmask of active [`ProofLawFlag`]s (`O(1)` zero-allocation queries).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct ProofLawSet(u8);

impl ProofLawSet {
    /// Empty law set (only unflagged rules enabled).
    pub const EMPTY: Self = Self(0);
    /// Default exact algebraic law set (`ExactInteger | ExactBooleanBitwise`, no float reassociation).
    pub const EXACT_DEFAULT: Self =
        Self((ProofLawFlag::ExactInteger as u8) | (ProofLawFlag::ExactBooleanBitwise as u8));
    /// All law flags enabled (including `ApproxOrReals` and `Distributive`).
    pub const ALL: Self = Self(
        (ProofLawFlag::ExactInteger as u8)
            | (ProofLawFlag::ExactBooleanBitwise as u8)
            | (ProofLawFlag::ApproxOrReals as u8)
            | (ProofLawFlag::Distributive as u8),
    );

    /// Returns a copy of this set with `flag` enabled.
    #[must_use]
    pub const fn with(self, flag: ProofLawFlag) -> Self {
        Self(self.0 | (flag as u8))
    }

    /// Returns a copy of this set with `flag` disabled.
    #[must_use]
    pub const fn without(self, flag: ProofLawFlag) -> Self {
        Self(self.0 & !(flag as u8))
    }

    /// Returns `true` when `flag` is enabled in this set.
    #[must_use]
    pub const fn contains(self, flag: ProofLawFlag) -> bool {
        (self.0 & (flag as u8)) != 0
    }
}

/// Structural match-time guard evaluated in `O(1)` before applying a rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RuleGuard {
    /// No carrier/wipe restriction beyond [`RewriteSafety`] and [`ProofLawFlag`].
    Always,
    /// Only fires when the matched root and bound classes are not IEEE float-tainted.
    NonFloatClass,
    /// Only fires when the matched root or a bound class is IEEE float-tainted.
    FloatClassOnly,
    /// Refuses to fire whenever any matched class carries a `Wipe` barrier.
    NoWipeInMatched,
}

/// One validated algebraic or proof-enabled e-graph rewrite rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EGraphRewriteRule {
    /// Stable deterministic rule identifier (recorded in `MergeReason::Explicit`).
    pub id: u32,
    /// Human-readable rule name for diagnostics and proof inspection.
    pub name: String,
    /// Left-hand side pattern matched in the e-graph.
    pub lhs: EPat,
    /// Right-hand side pattern instantiated on match.
    pub rhs: EPat,
    /// `@cryptosafe` constant-time safety classification.
    pub safety: RewriteSafety,
    /// Match-time structural carrier/wipe guard.
    pub guard: RuleGuard,
    /// Optional proof-enablement flag required for this rule to fire.
    pub requires_proof_flag: Option<ProofLawFlag>,
}

impl EGraphRewriteRule {
    /// Constructs and validates a rewrite rule, ensuring every RHS variable is bound in `lhs`.
    pub fn new(
        id: u32,
        name: impl Into<String>,
        lhs: EPat,
        rhs: EPat,
        safety: RewriteSafety,
        guard: RuleGuard,
        requires_proof_flag: Option<ProofLawFlag>,
    ) -> Result<Self, EmatchError> {
        rhs.validate_rhs_vars(&lhs)?;
        Ok(Self::from_valid(
            id,
            name,
            lhs,
            rhs,
            safety,
            guard,
            requires_proof_flag,
        ))
    }

    pub(crate) fn from_valid(
        id: u32,
        name: impl Into<String>,
        lhs: EPat,
        rhs: EPat,
        safety: RewriteSafety,
        guard: RuleGuard,
        requires_proof_flag: Option<ProofLawFlag>,
    ) -> Self {
        Self {
            id,
            name: name.into(),
            lhs,
            rhs,
            safety,
            guard,
            requires_proof_flag,
        }
    }

    /// Zero-allocation `O(1)` admission guard checking proof flags, `@cryptosafe`
    /// secret/wipe invariants, and strict IEEE float isolation.
    #[must_use]
    pub const fn is_permitted(
        &self,
        active_flags: ProofLawSet,
        root_secret: bool,
        any_bound_secret: bool,
        any_wipe: bool,
        is_float_class: bool,
    ) -> bool {
        if let Some(flag) = self.requires_proof_flag
            && !active_flags.contains(flag)
        {
            return false;
        }
        let is_secret = root_secret || any_bound_secret;
        let safety_ok = match self.safety {
            RewriteSafety::SecretSafe => true,
            RewriteSafety::PublicOnly => !is_secret,
            RewriteSafety::EliminatesWipe => !is_secret && !any_wipe,
        };
        if !safety_ok {
            return false;
        }
        match self.guard {
            RuleGuard::Always => true,
            RuleGuard::NonFloatClass => !is_float_class,
            RuleGuard::FloatClassOnly => is_float_class,
            RuleGuard::NoWipeInMatched => !any_wipe,
        }
    }
}
