//! Rich structured syntax diagnostics with primary/secondary spans and verified
//! machine-applicable source repairs.
//!
//! Mirrors `zed-diag`'s pure data model (`DiagDoc` / `Label` / `RepairOption` /
//! `TextEdit`) without widening Layer-1 `zed-syntax` crate dependencies, so
//! downstream drivers convert `SyntaxDiag` losslessly into rendered diagnostics.

use thiserror::Error;
use zed_span::Span;

pub use crate::diag_convert::{syntax_error_to_diag, syntax_errors_to_diags};

/// Severity of a structured syntax diagnostic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SyntaxSeverity {
    /// Prevents compilation from succeeding.
    Error,
    /// Reports a non-fatal syntax hazard.
    Warning,
    /// Adds contextual explanation.
    Note,
}

/// Source-attached primary or secondary diagnostic label.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SyntaxLabel {
    /// Highlighted source span.
    pub span: Span,
    /// Plain-English explanation attached to this span.
    pub message: String,
    /// True for the primary failure-site label, false for secondary context.
    pub primary: bool,
}

impl SyntaxLabel {
    /// Creates a primary failure-site label.
    #[must_use]
    pub fn primary(span: Span, message: impl Into<String>) -> Self {
        Self {
            span,
            message: message.into(),
            primary: true,
        }
    }

    /// Creates a secondary context label.
    #[must_use]
    pub fn secondary(span: Span, message: impl Into<String>) -> Self {
        Self {
            span,
            message: message.into(),
            primary: false,
        }
    }
}

/// Single byte-range replacement edit within a source file.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SyntaxEdit {
    /// Byte span to replace (zero-width for pure insertions).
    pub span: Span,
    /// Replacement UTF-8 text (empty for pure deletions).
    pub replacement: String,
}

/// Error returned when applying a [`SyntaxRepair`] against a source string fails.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum RepairApplyError {
    /// Edit span is inverted or extends beyond the source length.
    #[error("edit span {start}..{end} is out of bounds for source length {len}")]
    OutOfBounds {
        /// Start byte offset.
        start: usize,
        /// End byte offset.
        end: usize,
        /// Source length in bytes.
        len: usize,
    },
    /// Edit boundary lands in the middle of a UTF-8 scalar value.
    #[error("edit offset {offset} is not a valid UTF-8 character boundary")]
    InvalidUtf8Boundary {
        /// Offending byte offset.
        offset: usize,
    },
    /// Two edits in the same repair overlap.
    #[error("overlapping edits at byte offset {offset}")]
    OverlappingEdits {
        /// Start offset of the overlapping edit.
        offset: usize,
    },
}

/// Closed 7-variant mirror of `zed_diag::RepairSafety` (`design/04-07 §4.3`),
/// preserving Layer-1 `zed-syntax` crate isolation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SyntaxRepairSafety {
    /// Changes whitespace, layout, encoding hygiene, or syntactic punctuation only.
    #[default]
    FormatOnly,
    /// Preserves runtime behavior identically for every accepted input.
    BehaviorPreserving,
    /// Introduces explicit local error handling or runtime guard without API changes.
    LocalControlOrFallback,
    /// Modifies a declared or exported signature/type.
    ApiChanging,
    /// Alters manifest capability grants, ports, or target requirements.
    CapabilityOrTargetChanging,
    /// Relaxes numeric precision or reduction ordering.
    PrecisionOrOrderRelaxing,
    /// Introduces an explicit unchecked assumption site.
    ProofWaiver,
}

impl SyntaxRepairSafety {
    /// Returns the canonical kebab-case tier identifier.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::FormatOnly => "format-only",
            Self::BehaviorPreserving => "behavior-preserving",
            Self::LocalControlOrFallback => "local-control-or-fallback",
            Self::ApiChanging => "api-changing",
            Self::CapabilityOrTargetChanging => "capability-or-target-changing",
            Self::PrecisionOrOrderRelaxing => "precision-or-order-relaxing",
            Self::ProofWaiver => "proof-waiver",
        }
    }
}

/// Machine-applicable source repair option composed of one or more non-overlapping edits.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SyntaxRepair {
    /// Plain-English repair title shown in the repair menu.
    pub title: String,
    /// Byte-range edits comprising this repair.
    pub edits: Vec<SyntaxEdit>,
    /// Semantic safety tier of this syntax repair (`design/04-07 §4.3`).
    pub safety: SyntaxRepairSafety,
}

impl SyntaxRepair {
    /// Creates a single-edit repair option (defaulting to [`SyntaxRepairSafety::FormatOnly`]).
    #[must_use]
    pub fn single(title: impl Into<String>, span: Span, replacement: impl Into<String>) -> Self {
        Self {
            title: title.into(),
            edits: vec![SyntaxEdit {
                span,
                replacement: replacement.into(),
            }],
            safety: SyntaxRepairSafety::FormatOnly,
        }
    }

    /// Creates a multi-edit repair option (defaulting to [`SyntaxRepairSafety::FormatOnly`]).
    #[must_use]
    pub fn multi(title: impl Into<String>, edits: Vec<SyntaxEdit>) -> Self {
        Self {
            title: title.into(),
            edits,
            safety: SyntaxRepairSafety::FormatOnly,
        }
    }

    /// Attaches an explicit [`SyntaxRepairSafety`] classification to this syntax repair.
    #[must_use]
    pub const fn with_safety(mut self, safety: SyntaxRepairSafety) -> Self {
        self.safety = safety;
        self
    }

    /// Applies all edits in this repair to `source`, validating bounds, UTF-8
    /// boundaries, and non-overlap in `O(n + k log k)`.
    pub fn apply(&self, source: &str) -> Result<String, RepairApplyError> {
        let mut sorted: Vec<&SyntaxEdit> = self.edits.iter().collect();
        sorted.sort_by_key(|e| (e.span.start.as_usize(), e.span.end.as_usize()));

        let len = source.len();
        let mut cursor = 0usize;
        let mut out = String::with_capacity(len);
        for edit in sorted {
            let start = edit.span.start.as_usize();
            let end = edit.span.end.as_usize();
            if start > end || end > len {
                return Err(RepairApplyError::OutOfBounds { start, end, len });
            }
            if !source.is_char_boundary(start) {
                return Err(RepairApplyError::InvalidUtf8Boundary { offset: start });
            }
            if !source.is_char_boundary(end) {
                return Err(RepairApplyError::InvalidUtf8Boundary { offset: end });
            }
            if start < cursor {
                return Err(RepairApplyError::OverlappingEdits { offset: start });
            }
            out.push_str(&source[cursor..start]);
            out.push_str(&edit.replacement);
            cursor = end;
        }
        out.push_str(&source[cursor..]);
        Ok(out)
    }
}

/// Structured syntax diagnostic with stable code, primary/secondary labels,
/// explanatory notes, and machine-applicable repairs.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SyntaxDiag {
    /// Stable diagnostic code (`E_LEX_*` or `E_SYN_*`).
    pub code: &'static str,
    /// Diagnostic severity.
    pub severity: SyntaxSeverity,
    /// Concise plain-English headline.
    pub headline: String,
    /// Primary and secondary source-attached labels.
    pub labels: Vec<SyntaxLabel>,
    /// Supporting plain-English notes.
    pub notes: Vec<String>,
    /// Verified machine-applicable repairs.
    pub repairs: Vec<SyntaxRepair>,
}

impl SyntaxDiag {
    /// Returns the primary source span of this diagnostic, if any.
    #[must_use]
    pub fn primary_span(&self) -> Option<Span> {
        for label in &self.labels {
            if label.primary {
                return Some(label.span);
            }
        }
        Some(self.labels.first()?.span)
    }
}

#[cfg(test)]
mod tests {
    use super::{SyntaxDiag, SyntaxLabel, SyntaxRepair, SyntaxRepairSafety as S, SyntaxSeverity};
    use zed_span::{BytePos, FileId, Span};

    #[test]
    fn primary_span_covers_primary_secondary_and_empty_labels() {
        let sp1 = Span::new(FileId(0), BytePos(0), BytePos(1));
        let sp2 = Span::new(FileId(0), BytePos(2), BytePos(3));
        let mut diag = SyntaxDiag {
            code: "E_TEST",
            severity: SyntaxSeverity::Error,
            headline: String::new(),
            labels: Vec::new(),
            notes: Vec::new(),
            repairs: Vec::new(),
        };
        assert_eq!(diag.primary_span(), None);
        diag.labels.push(SyntaxLabel::secondary(sp1, "sec"));
        assert_eq!(diag.primary_span(), Some(sp1));
        diag.labels.push(SyntaxLabel::primary(sp2, "pri"));
        assert_eq!(diag.primary_span(), Some(sp2));
    }

    #[test]
    fn syntax_repair_safety_names_and_builder_cover_all_tiers() {
        let pairs = [
            (S::FormatOnly, "format-only"),
            (S::BehaviorPreserving, "behavior-preserving"),
            (S::LocalControlOrFallback, "local-control-or-fallback"),
            (S::ApiChanging, "api-changing"),
            (
                S::CapabilityOrTargetChanging,
                "capability-or-target-changing",
            ),
            (S::PrecisionOrOrderRelaxing, "precision-or-order-relaxing"),
            (S::ProofWaiver, "proof-waiver"),
        ];
        assert_eq!(S::default(), S::FormatOnly);
        let sp = Span::new(FileId(0), BytePos(0), BytePos(1));
        for (tier, name) in pairs {
            assert_eq!(tier.as_str(), name);
            assert_eq!(
                SyntaxRepair::single("fix", sp, "x")
                    .with_safety(tier)
                    .safety,
                tier
            );
        }
    }
}
