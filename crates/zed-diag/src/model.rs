//! Core structured diagnostic IR, labels, derivation chains, and deterministic bag.

use std::fmt;

use zed_span::Span;

use crate::repair::RepairOption;
use crate::target_blocker::TargetBlocker;

/// Severity of a compiler diagnostic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Severity {
    /// Prevents compilation from succeeding.
    Error,
    /// Reports a non-fatal hazard.
    Warning,
    /// Adds contextual explanation.
    Note,
    /// Opt-in optimization remark; never fails builds or counts as a warning.
    Remark,
}

impl Severity {
    /// Returns the lowercase canonical label for text and JSON renderers.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Error => "error",
            Self::Warning => "warning",
            Self::Note => "note",
            Self::Remark => "remark",
        }
    }
}

impl fmt::Display for Severity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Closed set of diagnostic rule codes exempt from the 5-step derivation
/// truncation rule (`design/04-07 §3.1` cycle exception, `C1-02`/`A1-18`).
pub const CYCLE_CODES: [&str; 6] = [
    "E_RES_CYCLE",
    "E_STAGE_CYCLE",
    "E_TYPE_CYCLE",
    "E_IMPORT_CYCLE",
    "E_DEF_CYCLE",
    "E_CONSTRAINT_CYCLE",
];

/// Stable diagnostic identifier (for suppression, tooling, and tests).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DiagCode(pub &'static str);

impl DiagCode {
    /// Returns the underlying diagnostic code string.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        self.0
    }

    /// Returns `true` when this code is in [`CYCLE_CODES`] (exempt from 5-step
    /// derivation truncation per `design/04-07 §3.1`, without sniffing headline prose).
    #[must_use]
    pub fn is_cycle_code(self) -> bool {
        CYCLE_CODES.contains(&self.0)
    }
}

impl From<&'static str> for DiagCode {
    fn from(value: &'static str) -> Self {
        Self(value)
    }
}

impl AsRef<str> for DiagCode {
    fn as_ref(&self) -> &str {
        self.0
    }
}

impl PartialEq<&str> for DiagCode {
    fn eq(&self, other: &&str) -> bool {
        self.0 == *other
    }
}

impl fmt::Display for DiagCode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

/// Visual emphasis of a source-attached [`Label`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LabelStyle {
    /// Primary failure site (`^` carets).
    Primary,
    /// Supporting context site (`-` underlines).
    Secondary,
}

/// Source-attached annotation on a diagnostic.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Label {
    /// Highlighted source span.
    pub span: Span,
    /// Plain-English explanation at this span.
    pub message: String,
    /// Whether this label is the primary failure site.
    pub primary: bool,
}

impl Label {
    /// Creates a primary label at `span`.
    #[must_use]
    pub fn primary(span: Span, message: impl Into<String>) -> Self {
        Self {
            span,
            message: message.into(),
            primary: true,
        }
    }

    /// Creates a secondary context label at `span`.
    #[must_use]
    pub fn secondary(span: Span, message: impl Into<String>) -> Self {
        Self {
            span,
            message: message.into(),
            primary: false,
        }
    }

    /// Returns the typed [`LabelStyle`] of this label.
    #[must_use]
    pub const fn style(&self) -> LabelStyle {
        if self.primary {
            LabelStyle::Primary
        } else {
            LabelStyle::Secondary
        }
    }
}

/// Single ordered step in a diagnostic's causal derivation chain.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DerivationStep {
    /// Optional source span that introduced or justified this step.
    pub span: Option<Span>,
    /// Concise plain-English explanation of the step.
    pub message: String,
}

impl DerivationStep {
    /// Creates a derivation step with an optional source span.
    #[must_use]
    pub fn new(span: Option<Span>, message: impl Into<String>) -> Self {
        Self {
            span,
            message: message.into(),
        }
    }
}

/// Complete structured compiler diagnostic document.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DiagDoc {
    /// Stable diagnostic identifier.
    pub code: DiagCode,
    /// Diagnostic severity.
    pub severity: Severity,
    /// Primary code-form plain-English headline.
    pub headline: String,
    /// Primary and secondary source-attached labels.
    pub labels: Vec<Label>,
    /// Ordered causal derivation chain explaining how the issue was deduced.
    pub derivation: Vec<DerivationStep>,
    /// Supporting plain explanatory notes.
    pub notes: Vec<String>,
    /// Machine-applicable verified repair options.
    pub repairs: Vec<RepairOption>,
    /// Active surface-syntax domain/refinement constraints at the failure site (`design/04-07 §7`).
    pub active_constraints: Vec<String>,
    /// Structured target/backend refusal payload when compilation is blocked (`design/05-04 §5`).
    pub target_blocker: Option<TargetBlocker>,
}

impl DiagDoc {
    /// Creates a diagnostic with the given severity and primary span.
    #[must_use]
    pub fn new(
        severity: Severity,
        code: impl Into<DiagCode>,
        span: Span,
        headline: impl Into<String>,
    ) -> Self {
        Self {
            code: code.into(),
            severity,
            headline: headline.into(),
            labels: vec![Label::primary(span, String::new())],
            derivation: Vec::new(),
            notes: Vec::new(),
            repairs: Vec::new(),
            active_constraints: Vec::new(),
            target_blocker: None,
        }
    }

    /// Creates an error-severity diagnostic with a primary span.
    #[must_use]
    pub fn error(code: impl Into<DiagCode>, span: Span, headline: impl Into<String>) -> Self {
        Self::new(Severity::Error, code, span, headline)
    }

    /// Creates a warning-severity diagnostic with a primary span.
    #[must_use]
    pub fn warning(code: impl Into<DiagCode>, span: Span, headline: impl Into<String>) -> Self {
        Self::new(Severity::Warning, code, span, headline)
    }

    /// Creates a note-severity diagnostic with a primary span.
    #[must_use]
    pub fn note(code: impl Into<DiagCode>, span: Span, headline: impl Into<String>) -> Self {
        Self::new(Severity::Note, code, span, headline)
    }

    /// Creates an opt-in optimization remark diagnostic with a primary span.
    #[must_use]
    pub fn remark(code: impl Into<DiagCode>, span: Span, headline: impl Into<String>) -> Self {
        Self::new(Severity::Remark, code, span, headline)
    }

    /// Appends a primary or secondary label (backwards-compatible builder).
    #[must_use]
    pub fn with_label(mut self, span: Span, message: impl Into<String>, primary: bool) -> Self {
        self.labels.push(Label {
            span,
            message: message.into(),
            primary,
        });
        self
    }

    /// Appends a primary label.
    #[must_use]
    pub fn with_primary_label(mut self, span: Span, message: impl Into<String>) -> Self {
        self.labels.push(Label::primary(span, message));
        self
    }

    /// Appends a secondary context label.
    #[must_use]
    pub fn with_secondary_label(mut self, span: Span, message: impl Into<String>) -> Self {
        self.labels.push(Label::secondary(span, message));
        self
    }

    /// Appends a step to the causal derivation chain.
    #[must_use]
    pub fn with_derivation_step(mut self, span: Option<Span>, message: impl Into<String>) -> Self {
        self.derivation.push(DerivationStep::new(span, message));
        self
    }

    /// Appends an explanatory note.
    #[must_use]
    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }

    /// Appends a machine-applicable repair option (accepts [`crate::Repair`] or [`RepairOption`]).
    #[must_use]
    pub fn with_repair(mut self, repair: impl Into<RepairOption>) -> Self {
        self.repairs.push(repair.into());
        self
    }

    /// Appends a single active surface-syntax domain/relational constraint premise.
    #[must_use]
    pub fn with_active_constraint(mut self, constraint: impl Into<String>) -> Self {
        self.active_constraints.push(constraint.into());
        self
    }

    /// Appends multiple active surface-syntax domain/relational constraint premises.
    #[must_use]
    pub fn with_active_constraints(
        mut self,
        constraints: impl IntoIterator<Item = impl Into<String>>,
    ) -> Self {
        self.active_constraints
            .extend(constraints.into_iter().map(Into::into));
        self
    }

    /// Attaches a structured [`TargetBlocker`] refusal payload.
    #[must_use]
    pub fn with_target_blocker(mut self, blocker: TargetBlocker) -> Self {
        self.target_blocker = Some(blocker);
        self
    }

    /// Returns the primary span, falling back to the first label span if none is marked primary.
    #[must_use]
    pub fn primary_span(&self) -> Option<Span> {
        self.labels
            .iter()
            .find(|l| l.primary)
            .or_else(|| self.labels.first())
            .map(|l| l.span)
    }
}

/// Deterministic collector of diagnostics with sorted, deduplicated emission.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DiagBag {
    items: Vec<DiagDoc>,
}

impl DiagBag {
    /// Creates an empty diagnostic bag.
    #[must_use]
    pub const fn new() -> Self {
        Self { items: Vec::new() }
    }

    /// Appends a diagnostic.
    pub fn push(&mut self, diag: DiagDoc) {
        self.items.push(diag);
    }

    /// Appends all diagnostics from an iterator.
    pub fn extend_docs(&mut self, docs: impl IntoIterator<Item = DiagDoc>) {
        self.items.extend(docs);
    }

    /// Returns the number of currently recorded diagnostics (before deduplication).
    #[must_use]
    pub fn len(&self) -> usize {
        self.items.len()
    }

    /// Returns `true` when no diagnostics are recorded.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    /// Returns `true` if any error-severity diagnostic was recorded.
    #[must_use]
    pub fn has_errors(&self) -> bool {
        self.items.iter().any(|d| d.severity == Severity::Error)
    }

    /// Counts diagnostics with [`Severity::Error`].
    #[must_use]
    pub fn error_count(&self) -> usize {
        self.items
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .count()
    }

    /// Counts diagnostics with [`Severity::Warning`] (strictly excludes [`Severity::Remark`]).
    #[must_use]
    pub fn warning_count(&self) -> usize {
        self.items
            .iter()
            .filter(|d| d.severity == Severity::Warning)
            .count()
    }

    /// Counts diagnostics with [`Severity::Remark`].
    #[must_use]
    pub fn remark_count(&self) -> usize {
        self.items
            .iter()
            .filter(|d| d.severity == Severity::Remark)
            .count()
    }

    /// Returns recorded diagnostics in insertion order.
    #[must_use]
    pub fn as_slice(&self) -> &[DiagDoc] {
        &self.items
    }

    /// Sorts diagnostics deterministically by `(primary_span, severity, code, headline, ...)`
    /// and removes exact duplicates in `O(n log n)`.
    pub fn sort_and_dedup(&mut self) {
        self.items.sort_by(|a, b| {
            a.primary_span()
                .cmp(&b.primary_span())
                .then_with(|| a.severity.cmp(&b.severity))
                .then_with(|| a.code.cmp(&b.code))
                .then_with(|| a.headline.cmp(&b.headline))
                .then_with(|| a.cmp(b))
        });
        self.items.dedup();
    }

    /// Consumes the bag and returns deterministically sorted, deduplicated diagnostics.
    #[must_use]
    pub fn into_sorted(mut self) -> Vec<DiagDoc> {
        self.sort_and_dedup();
        self.items
    }
}
