//! Structured surface obligation, `callLocation` purity, and `@deprecated(use:)`
//! report types (`design/04-06 §1–§2`, `design/04-07 §1.1 & §4.3`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, Severity};
use zed_hash::{Digest, FastHashMap};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::ExprId;

use super::{E_CALL_LOCATION_ESCAPE, W_DEPRECATED};

/// Monotonic three build tiers mirrored at the surface checker boundary (`design/04-06 §2.2`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CheckBuildTier {
    /// Standard `zedc build`.
    #[default]
    Default,
    /// Strict `zedc build --strict`.
    Strict,
    /// Total `zedc build --total`.
    Total,
}

/// Complete surface build policy combining [`CheckBuildTier`] with orthogonal `preallocated`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct CheckBuildPolicy {
    /// Active monotonic build tier.
    pub tier: CheckBuildTier,
    /// Orthogonal constant-peak-memory requirement.
    pub preallocated: bool,
}

impl CheckBuildPolicy {
    /// Standard `zedc build`.
    pub const DEFAULT: Self = Self {
        tier: CheckBuildTier::Default,
        preallocated: false,
    };
    /// Strict `zedc build --strict`.
    pub const STRICT: Self = Self {
        tier: CheckBuildTier::Strict,
        preallocated: false,
    };
    /// Total `zedc build --total`.
    pub const TOTAL: Self = Self {
        tier: CheckBuildTier::Total,
        preallocated: false,
    };

    /// Returns a copy of this policy with `preallocated` toggled.
    #[must_use]
    pub const fn with_preallocated(mut self, preallocated: bool) -> Self {
        self.preallocated = preallocated;
        self
    }
}

/// Algebraic property claimed via `@associative`, `@commutative`, `@idempotent`,
/// `@injective`, or `@bijective`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AlgebraicClaimKind {
    /// `@associative`
    Associative,
    /// `@commutative`
    Commutative,
    /// `@idempotent`
    Idempotent,
    /// `@injective`
    Injective,
    /// `@bijective`
    Bijective,
}

impl AlgebraicClaimKind {
    /// Canonical annotation spelling without `@`.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Associative => "associative",
            Self::Commutative => "commutative",
            Self::Idempotent => "idempotent",
            Self::Injective => "injective",
            Self::Bijective => "bijective",
        }
    }
}

/// Classification of a collected surface obligation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SurfaceObligationKind {
    /// `@law` declaration or `@law(p)` annotation.
    Law,
    /// `@ensure(p)` postcondition on a function or method.
    Ensure,
    /// `@invariant(p)` attached to a `struct`.
    StructInvariant,
    /// `@invariant(p)` attached to a `loop` or `for` expression.
    LoopInvariant,
    /// `@exhaustive` exhaustiveness claim on a `match` or declaration.
    Exhaustive,
    /// Algebraic law claim (`@associative` / `@commutative` / `@idempotent`).
    AlgebraicClaim(AlgebraicClaimKind),
}

/// Surface obligation grade mirroring the normative lattice (`design/04-06 §2.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SurfaceGrade {
    /// Unproved / unknown.
    Unknown,
    /// Property tested (below proof grade).
    Obligated,
    /// Bounded model checked (below proof grade).
    Bounded,
    /// Exhaustively checked over a finite domain (proof grade).
    CheckedExhaustive,
    /// Mechanically proved (proof grade).
    Proved,
    /// Kernel axiom (proof grade).
    Axiom,
}

impl SurfaceGrade {
    /// Returns `true` iff this grade is proof grade.
    #[must_use]
    pub const fn is_proof_grade(self) -> bool {
        matches!(self, Self::CheckedExhaustive | Self::Proved | Self::Axiom)
    }

    /// Canonical label for diagnostics and obligation reports.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Unknown => "Unknown",
            Self::Obligated => "Obligated",
            Self::Bounded => "Bounded",
            Self::CheckedExhaustive => "CheckedExhaustive",
            Self::Proved => "Proved",
            Self::Axiom => "Axiom",
        }
    }
}

/// Single collected and checked surface obligation record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceObligationRecord {
    /// Human-readable obligation identifier (e.g. `addComm`, `f::ensure#0`).
    pub name: String,
    /// Obligation category.
    pub kind: SurfaceObligationKind,
    /// Source span of the obligation annotation or declaration.
    pub span: Span,
    /// Expression AST node representing the boolean proposition, if any.
    pub expr_id: Option<ExprId>,
    /// Achieved grade on the obligation lattice.
    pub grade: SurfaceGrade,
    /// `true` when statically refuted (always fails build, overriding `@assume`).
    pub refuted: bool,
    /// Concrete counterexample description when refuted.
    pub refutation_witness: Option<String>,
    /// Optional orthogonal `@assume` waiver span.
    pub waiver_span: Option<Span>,
    /// `true` when `@assume` was written on an already proof-grade obligation.
    pub unneeded_waiver: bool,
    /// Canonical `Domain::Cert` BLAKE3 obligation digest.
    pub obligation_digest: Digest,
}

/// Reason a `callLocation` reference violated the §1.1(6) diagnostic-only invariant.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CallLocationEscapeKind {
    /// Returned from a pure runtime function.
    PureValueReturn,
    /// Observed in structural equality or ordering (`==`, `!=`, `<`, `<=`, `>`, `>=`).
    EqualityOrComparison,
    /// Observed inside a `@memoized` function or cache key.
    MemoizedKey,
    /// Passed to a pure runtime computation or operator.
    PureComputation,
}

/// Recorded violation of the §1.1(6) diagnostic-only `callLocation` rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallLocationViolation {
    /// Source span of the offending `callLocation` observation.
    pub span: Span,
    /// Escape category.
    pub kind: CallLocationEscapeKind,
    /// Concise plain-English explanation.
    pub detail: String,
}

impl CallLocationViolation {
    /// Renders this violation as a structured [`DiagDoc`].
    #[must_use]
    pub fn to_diag(&self) -> DiagDoc {
        DiagDoc::error(
            E_CALL_LOCATION_ESCAPE,
            self.span,
            format!("`callLocation` cannot escape diagnostic context: {}.", self.detail),
        )
        .with_note(
            "`callLocation` is diagnostic-only metadata excluded from pure runtime values, `==`, `@memoized` keys, and ZIR hashes.",
        )
    }
}

/// Recorded use of a `@deprecated` declaration and optional verified repair.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeprecatedSite {
    /// Deprecated declaration symbol.
    pub callee: SymId,
    /// Declared replacement identifier from `@deprecated(use: ...)`, if valid & compatible.
    pub replacement: Option<String>,
    /// Use-site source span.
    pub span: Span,
    /// Declaration-site source span.
    pub decl_span: Span,
    /// Verified `BehaviorPreserving` repair edit when `use:` is valid and re-parses cleanly.
    pub repair: Option<RepairOption>,
}

impl DeprecatedSite {
    /// Renders this deprecation use as a structured `W_DEPRECATED` warning [`DiagDoc`].
    #[must_use]
    pub fn to_diag(&self, interner: &Interner) -> DiagDoc {
        let name = interner.resolve(self.callee).unwrap_or("_");
        let headline = match &self.replacement {
            Some(rep) => format!("`{name}` is deprecated. Use `{rep}` instead."),
            None => format!("`{name}` is deprecated."),
        };
        let mut doc = DiagDoc::warning(W_DEPRECATED, self.span, headline).with_secondary_label(
            self.decl_span,
            format!("`{name}` marked `@deprecated` here"),
        );
        if let Some(repair) = &self.repair {
            doc = doc.with_repair(repair.clone());
        }
        doc
    }
}

/// Complete result of checking surface obligations, `callLocation` purity,
/// and `@deprecated(use:)` uses on a compilation unit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObligationsReport {
    /// All collected surface obligations in source order.
    pub obligations: Vec<SurfaceObligationRecord>,
    /// Number of valid diagnostic-only `callLocation` uses verified.
    pub call_location_uses_valid: usize,
    /// All `callLocation` purity violations (`E_CALL_LOCATION_ESCAPE`).
    pub call_location_violations: Vec<CallLocationViolation>,
    /// All uses of `@deprecated` declarations (`W_DEPRECATED`).
    pub deprecated_sites: Vec<DeprecatedSite>,
    /// All emitted diagnostics (errors, warnings, and notes) in deterministic order.
    pub diagnostics: Vec<DiagDoc>,
    index: FastHashMap<Digest, usize>,
}

impl ObligationsReport {
    pub(super) fn new(
        obligations: Vec<SurfaceObligationRecord>,
        call_location_uses_valid: usize,
        call_location_violations: Vec<CallLocationViolation>,
        deprecated_sites: Vec<DeprecatedSite>,
        diagnostics: Vec<DiagDoc>,
    ) -> Self {
        let mut index =
            FastHashMap::with_capacity_and_hasher(obligations.len(), Default::default());
        for (i, rec) in obligations.iter().enumerate() {
            index.entry(rec.obligation_digest).or_insert(i);
        }
        Self {
            obligations,
            call_location_uses_valid,
            call_location_violations,
            deprecated_sites,
            diagnostics,
            index,
        }
    }

    /// Looks up a collected obligation by canonical BLAKE3 digest in `O(1)` time
    /// with zero heap allocations.
    #[must_use]
    pub fn lookup_obligation(&self, digest: Digest) -> Option<&SurfaceObligationRecord> {
        let &idx = self.index.get(&digest)?;
        self.obligations.get(idx)
    }

    /// Returns `true` iff any `Severity::Error` diagnostic was emitted.
    #[must_use]
    pub fn has_errors(&self) -> bool {
        self.diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error)
    }

    /// Returns `true` iff zero errors were emitted.
    #[must_use]
    pub fn is_ok(&self) -> bool {
        !self.has_errors()
    }

    /// Counts emitted `Severity::Warning` diagnostics.
    #[must_use]
    pub fn warning_count(&self) -> usize {
        self.diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Warning)
            .count()
    }

    /// Counts emitted `Severity::Note` diagnostics.
    #[must_use]
    pub fn note_count(&self) -> usize {
        self.diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Note)
            .count()
    }
}

#[cfg(test)]
mod slice_d4_cov_tests {
    use crate::obligations::call_loc_hash::semantic_ast_digest_erasing_call_location;
    use crate::obligations::{CheckBuildPolicy, check_unit_obligations};
    use zed_intern::Interner;
    use zed_span::FileId;
    use zed_syntax::{SyntaxMode, parse_module_with_mode};

    #[test]
    fn obligations_surface_eval_and_call_loc_hash_paths() {
        let src = r#"
            @law
            law_imp(a: bool, b: bool) = a.implies(b || true);
            @call_location
            log_with_facet(xs: [int]) = {
                local n = xs#len;
                local r = 1/2;
                (n, r)
            };
        "#;
        let mut interner = Interner::new();
        let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
        let _ = check_unit_obligations(
            &parsed.arena,
            &parsed.top_decls,
            &interner,
            Some(src),
            CheckBuildPolicy::default(),
        );
        let _ =
            semantic_ast_digest_erasing_call_location(&parsed.arena, &parsed.top_decls, &interner);
    }
}
