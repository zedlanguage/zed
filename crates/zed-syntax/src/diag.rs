//! Rich structured syntax diagnostics with primary/secondary spans and verified
//! machine-applicable source repairs.
//!
//! Mirrors `zed-diag`'s pure data model (`DiagDoc` / `Label` / `RepairOption` /
//! `TextEdit`) without widening Layer-1 `zed-syntax` crate dependencies, so
//! downstream drivers convert `SyntaxDiag` losslessly into rendered diagnostics.

use thiserror::Error;
use zed_span::Span;

use crate::error::SyntaxError;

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

fn primary_err(
    code: &'static str,
    err: &SyntaxError,
    span: Span,
    msg: impl Into<String>,
    note: Option<&str>,
    repairs: Vec<SyntaxRepair>,
) -> SyntaxDiag {
    SyntaxDiag {
        code,
        severity: SyntaxSeverity::Error,
        headline: err.to_string(),
        labels: vec![SyntaxLabel::primary(span, msg)],
        notes: note.map(|n| vec![n.to_owned()]).unwrap_or_default(),
        repairs,
    }
}

/// Converts a single [`SyntaxError`] into a rich [`SyntaxDiag`].
#[must_use]
pub fn syntax_error_to_diag(err: &SyntaxError) -> SyntaxDiag {
    match err {
        SyntaxError::UnclosedDelimiter {
            open,
            close,
            open_span,
            span,
        } => {
            let mut doc = primary_err(
                "E_SYN_UNCLOSED_DELIMITER",
                err,
                *span,
                format!("expected `{close}` here"),
                Some(&format!("match `{open}` with closing `{close}`")),
                vec![SyntaxRepair::single(
                    format!("insert missing `{close}`"),
                    Span::new(span.file, span.start, span.start),
                    *close,
                )],
            );
            doc.labels.push(SyntaxLabel::secondary(
                *open_span,
                format!("unclosed `{open}` opened here"),
            ));
            doc
        }
        SyntaxError::UnexpectedToken {
            expected,
            found,
            span,
        } => unexpected_token_diag(err, expected, found, *span),
        SyntaxError::NestingTooDeep { limit, span } => primary_err(
            "E_SYN_NESTING_TOO_DEEP",
            err,
            *span,
            format!("nesting exceeds maximum depth of {limit}"),
            Some("extract deeply nested subexpressions into named bindings"),
            Vec::new(),
        ),
        SyntaxError::NonAssociativeOp { op, span } => primary_err(
            "E_SYN_NON_ASSOCIATIVE",
            err,
            *span,
            format!("`{op}` cannot be chained without parentheses"),
            Some("parenthesize explicitly, e.g. `(a == b) == c` or `(a < b) && (b < c)`"),
            Vec::new(),
        ),
        SyntaxError::UnexpectedChar { ch, span } => primary_err(
            "E_LEX_UNEXPECTED_CHAR",
            err,
            *span,
            format!("unexpected character `{ch}`"),
            Some("remove or escape this character"),
            vec![
                SyntaxRepair::single(format!("remove unexpected `{ch}`"), *span, "")
                    .with_safety(SyntaxRepairSafety::BehaviorPreserving),
            ],
        ),
        _ => hygiene_error_to_diag(err),
    }
}

fn hygiene_error_to_diag(err: &SyntaxError) -> SyntaxDiag {
    match err {
        SyntaxError::ForbiddenBidiChar { ch, span } => primary_err(
            "E_LEX_BIDI_CHAR",
            err,
            *span,
            format!("forbidden bidi control U+{:04X}", *ch as u32),
            Some("Unicode bidirectional control characters are forbidden in Zed source files"),
            vec![SyntaxRepair::single(
                "remove bidirectional control character",
                *span,
                "",
            )],
        ),
        SyntaxError::ForbiddenBom { span } => primary_err(
            "E_LEX_FORBIDDEN_BOM",
            err,
            *span,
            "remove leading UTF-8 BOM (U+FEFF)",
            Some("Zed source files must be UTF-8 without a byte order mark"),
            vec![SyntaxRepair::single("remove leading UTF-8 BOM", *span, "")],
        ),
        SyntaxError::NonNfcSource { span } => primary_err(
            "E_LEX_NON_NFC",
            err,
            *span,
            "sequence is not in Unicode NFC form",
            Some("normalize source files to Unicode Normalization Form C (NFC) before compiling"),
            Vec::new(),
        ),
        SyntaxError::SourceTooLarge { len, span } => primary_err(
            "E_LEX_SOURCE_TOO_LARGE",
            err,
            *span,
            format!("file is {len} bytes (maximum is {} bytes)", u32::MAX),
            Some("split oversized source files into smaller modules"),
            Vec::new(),
        ),
        _ => lex_error_to_diag(err),
    }
}

fn unexpected_token_diag(
    err: &SyntaxError,
    expected: &'static str,
    found: &str,
    span: Span,
) -> SyntaxDiag {
    let mut repairs = Vec::new();
    let insert_at = Span::new(span.file, span.start, span.start);
    if expected == ";" {
        repairs.push(SyntaxRepair::single("insert missing `;`", insert_at, ";"));
    } else if expected == "->" {
        repairs.push(SyntaxRepair::single(
            "insert missing `->`",
            insert_at,
            " -> ",
        ));
    }
    primary_err(
        "E_SYN_UNEXPECTED_TOKEN",
        err,
        span,
        format!("expected {expected}, found `{found}`"),
        None,
        repairs,
    )
}

fn lex_error_to_diag(err: &SyntaxError) -> SyntaxDiag {
    match err {
        SyntaxError::UnterminatedString { span } => primary_err(
            "E_LEX_UNTERMINATED_STRING",
            err,
            *span,
            "string literal is not closed before end of line or file",
            Some("close single-line strings with `\"`, or use `\"\"\"` for multi-line strings"),
            vec![SyntaxRepair::single(
                "insert closing `\"`",
                Span::new(span.file, span.end, span.end),
                "\"",
            )],
        ),
        SyntaxError::UnterminatedBlockComment { span } => primary_err(
            "E_LEX_UNTERMINATED_COMMENT",
            err,
            *span,
            "block comment starts here",
            Some("Zed block comments nest; every `/*` needs a matching `*/`"),
            vec![SyntaxRepair::single(
                "close block comment with `*/`",
                Span::new(span.file, span.end, span.end),
                " */",
            )],
        ),
        SyntaxError::InvalidEscape { reason, span } => primary_err(
            "E_LEX_INVALID_ESCAPE",
            err,
            *span,
            *reason,
            Some("valid escapes are \\n, \\t, \\r, \\0, \\\\, \\\", \\$, and \\u{HEX}"),
            Vec::new(),
        ),
        SyntaxError::InvalidNumber {
            reason,
            repair,
            span,
        } => {
            let repairs = repair
                .as_ref()
                .map(|fixed| {
                    vec![
                        SyntaxRepair::single(format!("replace with `{fixed}`"), *span, fixed)
                            .with_safety(SyntaxRepairSafety::BehaviorPreserving),
                    ]
                })
                .unwrap_or_default();
            primary_err(
                "E_LEX_INVALID_NUMBER",
                err,
                *span,
                *reason,
                Some(
                    "decimal numbers forbid leading zeros; float suffixes (`f16`, `bf16`, `f32`, `f64`) require a decimal point or exponent",
                ),
                repairs,
            )
        }
        SyntaxError::InvalidInfix { reason, span } => primary_err(
            "E_LEX_INVALID_INFIX",
            err,
            *span,
            *reason,
            Some("infix operators wrap a single non-keyword identifier as `~name~`"),
            Vec::new(),
        ),
        _ => primary_err(
            "E_LEX_INVALID_ATOM",
            err,
            err.span(),
            "expected atom name after `#`",
            Some("atoms have the form `#name` or wildcard `#_`"),
            Vec::new(),
        ),
    }
}

impl SyntaxDiag {
    /// Returns the primary source span of this diagnostic, if any.
    #[must_use]
    pub fn primary_span(&self) -> Option<Span> {
        self.labels
            .iter()
            .find(|l| l.primary)
            .or_else(|| self.labels.first())
            .map(|l| l.span)
    }
}

/// Converts a slice of [`SyntaxError`]s into deterministically source-ordered,
/// deduplicated [`SyntaxDiag`]s.
#[must_use]
pub fn syntax_errors_to_diags(errors: &[SyntaxError]) -> Vec<SyntaxDiag> {
    let mut diags: Vec<SyntaxDiag> = errors.iter().map(syntax_error_to_diag).collect();
    diags.sort_by(|a, b| {
        a.primary_span()
            .cmp(&b.primary_span())
            .then_with(|| a.cmp(b))
    });
    diags.dedup();
    diags
}

#[cfg(test)]
mod tests {
    use super::{SyntaxRepair, SyntaxRepairSafety as S};
    use zed_span::{BytePos, FileId, Span};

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
