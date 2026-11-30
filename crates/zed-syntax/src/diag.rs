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
    /// True for the primary failure site, false for secondary context.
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

/// Machine-applicable source repair option composed of one or more non-overlapping edits.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SyntaxRepair {
    /// Plain-English repair title shown in the repair menu.
    pub title: String,
    /// Byte-range edits comprising this repair.
    pub edits: Vec<SyntaxEdit>,
}

impl SyntaxRepair {
    /// Creates a single-edit repair option.
    #[must_use]
    pub fn single(title: impl Into<String>, span: Span, replacement: impl Into<String>) -> Self {
        Self {
            title: title.into(),
            edits: vec![SyntaxEdit {
                span,
                replacement: replacement.into(),
            }],
        }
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

/// Converts a single [`SyntaxError`] into a rich [`SyntaxDiag`].
#[must_use]
pub fn syntax_error_to_diag(err: &SyntaxError) -> SyntaxDiag {
    match err {
        SyntaxError::UnclosedDelimiter {
            open,
            close,
            open_span,
            span,
        } => SyntaxDiag {
            code: "E_SYN_UNCLOSED_DELIMITER",
            severity: SyntaxSeverity::Error,
            headline: err.to_string(),
            labels: vec![
                SyntaxLabel::primary(*span, format!("expected `{close}` here")),
                SyntaxLabel::secondary(*open_span, format!("unclosed `{open}` opened here")),
            ],
            notes: vec![format!("match `{open}` with closing `{close}`")],
            repairs: vec![SyntaxRepair::single(
                format!("insert missing `{close}`"),
                Span::new(span.file, span.start, span.start),
                *close,
            )],
        },
        SyntaxError::UnexpectedToken {
            expected,
            found,
            span,
        } => unexpected_token_diag(err, expected, found, *span),
        SyntaxError::NestingTooDeep { limit, span } => SyntaxDiag {
            code: "E_SYN_NESTING_TOO_DEEP",
            severity: SyntaxSeverity::Error,
            headline: err.to_string(),
            labels: vec![SyntaxLabel::primary(
                *span,
                format!("nesting exceeds maximum depth of {limit}"),
            )],
            notes: vec!["extract deeply nested subexpressions into named bindings".to_owned()],
            repairs: Vec::new(),
        },
        SyntaxError::NonAssociativeOp { op, span } => SyntaxDiag {
            code: "E_SYN_NON_ASSOCIATIVE",
            severity: SyntaxSeverity::Error,
            headline: err.to_string(),
            labels: vec![SyntaxLabel::primary(
                *span,
                format!("`{op}` cannot be chained without parentheses"),
            )],
            notes: vec![
                "parenthesize explicitly, e.g. `(a == b) == c` or `(a < b) && (b < c)`".to_owned(),
            ],
            repairs: Vec::new(),
        },
        SyntaxError::UnexpectedChar { ch, span } => SyntaxDiag {
            code: "E_LEX_UNEXPECTED_CHAR",
            severity: SyntaxSeverity::Error,
            headline: err.to_string(),
            labels: vec![SyntaxLabel::primary(
                *span,
                format!("unexpected character `{ch}`"),
            )],
            notes: vec!["remove or escape this character".to_owned()],
            repairs: vec![SyntaxRepair::single(
                format!("remove unexpected `{ch}`"),
                *span,
                "",
            )],
        },
        SyntaxError::ForbiddenBidiChar { ch, span } => bidi_diag(err, *ch, *span),
        SyntaxError::ForbiddenBom { span } => bom_diag(err, *span),
        SyntaxError::NonNfcSource { span } => non_nfc_diag(err, *span),
        SyntaxError::SourceTooLarge { len, span } => source_too_large_diag(err, *len, *span),
        _ => lex_error_to_diag(err),
    }
}

fn bidi_diag(err: &SyntaxError, ch: char, span: Span) -> SyntaxDiag {
    SyntaxDiag {
        code: "E_LEX_BIDI_CHAR",
        severity: SyntaxSeverity::Error,
        headline: err.to_string(),
        labels: vec![SyntaxLabel::primary(
            span,
            format!("forbidden bidi control U+{:04X}", ch as u32),
        )],
        notes: vec![
            "Unicode bidirectional control characters are forbidden in Zed source files".to_owned(),
        ],
        repairs: vec![SyntaxRepair::single(
            "remove bidirectional control character",
            span,
            "",
        )],
    }
}

fn bom_diag(err: &SyntaxError, span: Span) -> SyntaxDiag {
    SyntaxDiag {
        code: "E_LEX_FORBIDDEN_BOM",
        severity: SyntaxSeverity::Error,
        headline: err.to_string(),
        labels: vec![SyntaxLabel::primary(
            span,
            "remove leading UTF-8 BOM (U+FEFF)",
        )],
        notes: vec!["Zed source files must be UTF-8 without a byte order mark".to_owned()],
        repairs: vec![SyntaxRepair::single("remove leading UTF-8 BOM", span, "")],
    }
}

fn non_nfc_diag(err: &SyntaxError, span: Span) -> SyntaxDiag {
    SyntaxDiag {
        code: "E_LEX_NON_NFC",
        severity: SyntaxSeverity::Error,
        headline: err.to_string(),
        labels: vec![SyntaxLabel::primary(
            span,
            "sequence is not in Unicode NFC form",
        )],
        notes: vec![
            "normalize source files to Unicode Normalization Form C (NFC) before compiling"
                .to_owned(),
        ],
        repairs: Vec::new(),
    }
}

fn source_too_large_diag(err: &SyntaxError, len: usize, span: Span) -> SyntaxDiag {
    SyntaxDiag {
        code: "E_LEX_SOURCE_TOO_LARGE",
        severity: SyntaxSeverity::Error,
        headline: err.to_string(),
        labels: vec![SyntaxLabel::primary(
            span,
            format!("file is {len} bytes (maximum is {} bytes)", u32::MAX),
        )],
        notes: vec!["split oversized source files into smaller modules".to_owned()],
        repairs: Vec::new(),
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
    SyntaxDiag {
        code: "E_SYN_UNEXPECTED_TOKEN",
        severity: SyntaxSeverity::Error,
        headline: err.to_string(),
        labels: vec![SyntaxLabel::primary(
            span,
            format!("expected {expected}, found `{found}`"),
        )],
        notes: Vec::new(),
        repairs,
    }
}

fn lex_error_to_diag(err: &SyntaxError) -> SyntaxDiag {
    match err {
        SyntaxError::UnterminatedString { span } => SyntaxDiag {
            code: "E_LEX_UNTERMINATED_STRING",
            severity: SyntaxSeverity::Error,
            headline: err.to_string(),
            labels: vec![SyntaxLabel::primary(
                *span,
                "string literal is not closed before end of line or file",
            )],
            notes: vec![
                "close single-line strings with `\"`, or use `\"\"\"` for multi-line strings"
                    .to_owned(),
            ],
            repairs: vec![SyntaxRepair::single(
                "insert closing `\"`",
                Span::new(span.file, span.end, span.end),
                "\"",
            )],
        },
        SyntaxError::UnterminatedBlockComment { span } => SyntaxDiag {
            code: "E_LEX_UNTERMINATED_COMMENT",
            severity: SyntaxSeverity::Error,
            headline: err.to_string(),
            labels: vec![SyntaxLabel::primary(*span, "block comment starts here")],
            notes: vec!["Zed block comments nest; every `/*` needs a matching `*/`".to_owned()],
            repairs: vec![SyntaxRepair::single(
                "close block comment with `*/`",
                Span::new(span.file, span.end, span.end),
                " */",
            )],
        },
        SyntaxError::InvalidEscape { reason, span } => SyntaxDiag {
            code: "E_LEX_INVALID_ESCAPE",
            severity: SyntaxSeverity::Error,
            headline: err.to_string(),
            labels: vec![SyntaxLabel::primary(*span, *reason)],
            notes: vec![
                "valid escapes are \\n, \\t, \\r, \\0, \\\\, \\\", \\$, and \\u{HEX}".to_owned(),
            ],
            repairs: Vec::new(),
        },
        SyntaxError::InvalidNumber {
            reason,
            repair,
            span,
        } => {
            let repairs = repair
                .as_ref()
                .map(|fixed| {
                    vec![SyntaxRepair::single(
                        format!("replace with `{fixed}`"),
                        *span,
                        fixed.clone(),
                    )]
                })
                .unwrap_or_default();
            SyntaxDiag {
                code: "E_LEX_INVALID_NUMBER",
                severity: SyntaxSeverity::Error,
                headline: err.to_string(),
                labels: vec![SyntaxLabel::primary(*span, *reason)],
                notes: vec![
                    "decimal numbers forbid leading zeros; float suffixes (`f16`, `bf16`, `f32`, `f64`) require a decimal point or exponent"
                        .to_owned(),
                ],
                repairs,
            }
        }
        SyntaxError::InvalidInfix { reason, span } => SyntaxDiag {
            code: "E_LEX_INVALID_INFIX",
            severity: SyntaxSeverity::Error,
            headline: err.to_string(),
            labels: vec![SyntaxLabel::primary(*span, *reason)],
            notes: vec![
                "infix operators wrap a single non-keyword identifier as `~name~`".to_owned(),
            ],
            repairs: Vec::new(),
        },
        _ => SyntaxDiag {
            code: "E_LEX_INVALID_ATOM",
            severity: SyntaxSeverity::Error,
            headline: err.to_string(),
            labels: vec![SyntaxLabel::primary(
                err.span(),
                "expected atom name after `#`",
            )],
            notes: vec!["atoms have the form `#name` or wildcard `#_`".to_owned()],
            repairs: Vec::new(),
        },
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
            .then_with(|| a.code.cmp(b.code))
            .then_with(|| a.severity.cmp(&b.severity))
            .then_with(|| a.headline.cmp(&b.headline))
            .then_with(|| a.labels.cmp(&b.labels))
            .then_with(|| a.notes.cmp(&b.notes))
            .then_with(|| a.repairs.cmp(&b.repairs))
    });
    diags.dedup();
    diags
}
