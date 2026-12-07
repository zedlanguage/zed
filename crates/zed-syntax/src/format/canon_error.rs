//! Fail-closed error type for [`super::canon::format_source_canonical`] and
//! [`super::canon::verify_formatted_ast_equality`] (`R9-01b/canon-fmt`).

#![forbid(unsafe_code)]

use std::fmt;

use crate::ast_eq::AstMismatch;
use crate::error::SyntaxError;

/// Fail-closed error returned by [`super::format_source_canonical`] and
/// [`super::verify_formatted_ast_equality`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CanonicalFormatError {
    /// The input source contained lexical or syntactic errors and was not modified.
    ParseFailed(Vec<SyntaxError>),
    /// Re-parsing the formatted output unexpectedly produced syntax errors.
    ReparseFailed {
        /// Candidate formatted text that failed re-parse verification.
        formatted: String,
        /// Diagnostics produced when re-parsing `formatted`.
        errors: Vec<SyntaxError>,
    },
    /// Re-parsed AST differed structurally from the original parsed AST.
    AstMismatch {
        /// Candidate formatted text that failed structural AST equality.
        formatted: String,
        /// Exact structural mismatch location and detail.
        mismatch: AstMismatch,
    },
    /// Formatting relocated, dropped, or duplicated a comment relative to its
    /// token anchor sequence.
    CommentRelocated {
        /// Candidate formatted text that failed comment-anchor verification.
        formatted: String,
        /// Zero-based index of the first mismatched comment anchor.
        index: usize,
    },
}

impl fmt::Display for CanonicalFormatError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ParseFailed(errs) => {
                write!(f, "source has {} syntax error(s)", errs.len())
            }
            Self::ReparseFailed { errors, .. } => {
                write!(
                    f,
                    "internal formatter check failed: formatted output has {} syntax error(s)",
                    errors.len()
                )
            }
            Self::AstMismatch { mismatch, .. } => {
                write!(
                    f,
                    "internal formatter AST equality check failed: {mismatch}"
                )
            }
            Self::CommentRelocated { index, .. } => {
                write!(
                    f,
                    "internal formatter comment anchor check failed at comment index {index}"
                )
            }
        }
    }
}

impl std::error::Error for CanonicalFormatError {}
