//! Machine-applicable verified surface repair edits and typed patch errors.

use thiserror::Error;
use zed_span::{FileId, Span};

/// Typed errors returned when validating or applying [`RepairOption`] edits.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum DiagError {
    /// An edit targets a different file than the source text being patched.
    #[error("repair edit targets file {found:?}, expected {expected:?}")]
    FileMismatch {
        /// Expected target file.
        expected: FileId,
        /// File named by the edit span.
        found: FileId,
    },
    /// An edit span has `start > end` (constructed directly without `Span::new`).
    #[error(
        "repair edit span {}..{} is inverted (start > end)",
        span.start.0,
        span.end.0
    )]
    InvertedSpan {
        /// Inverted edit span.
        span: Span,
    },
    /// An edit span exceeds the byte length of the source text.
    #[error(
        "repair edit span {}..{} exceeds source length {len}",
        span.start.0,
        span.end.0
    )]
    OutOfBounds {
        /// Out-of-bounds edit span.
        span: Span,
        /// Source text byte length.
        len: usize,
    },
    /// An edit span starts or ends inside a multi-byte UTF-8 character.
    #[error(
        "repair edit span {}..{} splits a UTF-8 character boundary",
        span.start.0,
        span.end.0
    )]
    InvalidCharBoundary {
        /// Misaligned edit span.
        span: Span,
    },
    /// Two edits in the same repair option overlap.
    #[error(
        "repair edits overlap: {}..{} and {}..{}",
        first.start.0,
        first.end.0,
        second.start.0,
        second.end.0
    )]
    OverlappingEdits {
        /// Earlier edit span.
        first: Span,
        /// Overlapping later edit span.
        second: Span,
    },
}

/// Single machine-applicable text edit replacing `span` with `replacement`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TextEdit {
    /// Source byte span to replace.
    pub span: Span,
    /// Replacement UTF-8 text.
    pub replacement: String,
}

/// Single-span candidate repair edit (backwards-compatible shorthand for [`RepairOption`]).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Repair {
    /// Span replaced by `replacement`.
    pub span: Span,
    /// Replacement source text.
    pub replacement: String,
    /// Human-readable description of the repair.
    pub description: String,
}

/// Candidate machine-applicable surface repair consisting of one or more verified edits.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RepairOption {
    /// Plain-English description of the repair action.
    pub description: String,
    /// Non-overlapping text edits applied together.
    pub edits: Vec<TextEdit>,
}

impl RepairOption {
    /// Creates a repair option with a single replacement span.
    #[must_use]
    pub fn single(
        span: Span,
        replacement: impl Into<String>,
        description: impl Into<String>,
    ) -> Self {
        Self {
            description: description.into(),
            edits: vec![TextEdit {
                span,
                replacement: replacement.into(),
            }],
        }
    }

    /// Creates a coordinated multi-edit repair option.
    #[must_use]
    pub fn multi(description: impl Into<String>, edits: Vec<TextEdit>) -> Self {
        Self {
            description: description.into(),
            edits,
        }
    }

    /// Validates all edits against `source` (in `file`) and produces the patched
    /// source text in `O(n + e log e)` without mutating `source`.
    pub fn apply(&self, source: &str, file: FileId) -> Result<String, DiagError> {
        let mut ordered: Vec<&TextEdit> = self.edits.iter().collect();
        ordered.sort_by_key(|e| (e.span.start, e.span.end));

        let mut prev: Option<Span> = None;
        for edit in &ordered {
            if edit.span.file != file {
                return Err(DiagError::FileMismatch {
                    expected: file,
                    found: edit.span.file,
                });
            }
            let start = edit.span.start.as_usize();
            let end = edit.span.end.as_usize();
            if start > end {
                return Err(DiagError::InvertedSpan { span: edit.span });
            }
            if end > source.len() {
                return Err(DiagError::OutOfBounds {
                    span: edit.span,
                    len: source.len(),
                });
            }
            if !source.is_char_boundary(start) || !source.is_char_boundary(end) {
                return Err(DiagError::InvalidCharBoundary { span: edit.span });
            }
            if let Some(prev_span) = prev
                && edit.span.start < prev_span.end
            {
                return Err(DiagError::OverlappingEdits {
                    first: prev_span,
                    second: edit.span,
                });
            }
            prev = Some(edit.span);
        }

        let mut out = String::with_capacity(source.len());
        let mut cursor = 0usize;
        for edit in ordered {
            let start = edit.span.start.as_usize();
            let end = edit.span.end.as_usize();
            if let Some(unchanged) = source.get(cursor..start) {
                out.push_str(unchanged);
            }
            out.push_str(&edit.replacement);
            cursor = end;
        }
        if let Some(tail) = source.get(cursor..) {
            out.push_str(tail);
        }
        Ok(out)
    }
}

impl From<Repair> for RepairOption {
    fn from(r: Repair) -> Self {
        Self::single(r.span, r.replacement, r.description)
    }
}
