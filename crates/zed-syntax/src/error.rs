//! Typed lexical and syntactic errors with exact source spans and valid repairs.

use thiserror::Error;
use zed_span::Span;

/// Lexical or syntactic error with exact source [`Span`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum SyntaxError {
    /// Unexpected character in source input.
    #[error("unexpected character `{ch}`")]
    UnexpectedChar {
        /// Offending character.
        ch: char,
        /// Byte span of the character.
        span: Span,
    },
    /// Forbidden Unicode bidirectional control character (`lexical.peg:6`).
    #[error("forbidden bidirectional control character U+{:04X}", *ch as u32)]
    ForbiddenBidiChar {
        /// Offending bidi control scalar.
        ch: char,
        /// Byte span of the character.
        span: Span,
    },
    /// Forbidden leading UTF-8 byte order mark (`U+FEFF`, `design/02-01 §1.1`).
    #[error("forbidden leading UTF-8 byte order mark (U+FEFF)")]
    ForbiddenBom {
        /// Byte span covering the 3-byte leading BOM.
        span: Span,
    },
    /// Source text is not in Unicode Normalization Form C (`design/02-01 §1.2`).
    #[error("source text must be in Unicode Normalization Form C (NFC)")]
    NonNfcSource {
        /// Byte span covering the non-NFC character cluster.
        span: Span,
    },
    /// Source file exceeds the 4 GiB (`u32::MAX`) span limit.
    #[error(
        "source file length {len} exceeds maximum supported size of {} bytes",
        u32::MAX
    )]
    SourceTooLarge {
        /// Actual source length in bytes.
        len: usize,
        /// Start-of-file span.
        span: Span,
    },
    /// Nesting depth exceeded the parser safety bound.
    #[error("syntax nesting depth exceeds maximum limit of {limit}")]
    NestingTooDeep {
        /// Maximum supported nesting depth.
        limit: u32,
        /// Source span where the nesting limit was exceeded.
        span: Span,
    },
    /// Chained non-associative comparison, equality, or range operator (`syntax.peg:125-139,149`).
    #[error("non-associative operator `{op}` cannot be chained without parentheses")]
    NonAssociativeOp {
        /// Operator spelling.
        op: &'static str,
        /// Source span of the chained operator.
        span: Span,
    },
    /// Unterminated string literal.
    #[error("unterminated string literal")]
    UnterminatedString {
        /// Span from opening quote to newline or EOF.
        span: Span,
    },
    /// Unterminated nested block comment `/* ...`.
    #[error("unterminated block comment")]
    UnterminatedBlockComment {
        /// Span from opening `/*` to EOF.
        span: Span,
    },
    /// Invalid escape sequence inside a string literal.
    #[error("invalid string escape: {reason}")]
    InvalidEscape {
        /// Plain-English explanation.
        reason: &'static str,
        /// Span covering the invalid escape.
        span: Span,
    },
    /// Malformed numeric literal (with an optional valid replacement).
    #[error("invalid numeric literal: {reason}")]
    InvalidNumber {
        /// Plain-English explanation.
        reason: &'static str,
        /// Valid self-lexing replacement literal, if unambiguously repairable.
        repair: Option<String>,
        /// Span of the malformed numeric token.
        span: Span,
    },
    /// Invalid `~name~` infix operator.
    #[error("invalid infix operator: {reason}")]
    InvalidInfix {
        /// Plain-English explanation.
        reason: &'static str,
        /// Span covering the invalid infix token.
        span: Span,
    },
    /// Malformed atom literal (e.g. bare `#` without a valid name).
    #[error("invalid atom literal")]
    InvalidAtom {
        /// Span covering the malformed atom.
        span: Span,
    },
    /// Missing closing delimiter with both opening and expected-closing spans.
    #[error("unclosed `{open}`: expected matching `{close}`")]
    UnclosedDelimiter {
        /// Opening delimiter spelling (`(`, `[`, or `{`).
        open: &'static str,
        /// Expected closing delimiter spelling (`)`, `]`, or `}`).
        close: &'static str,
        /// Source span of the opening delimiter.
        open_span: Span,
        /// Source span where the closing delimiter was expected.
        span: Span,
    },
    /// Unexpected token encountered during parsing.
    #[error("expected {expected}, found {found}")]
    UnexpectedToken {
        /// Human-readable description of what was expected.
        expected: &'static str,
        /// Spelling or description of the token found.
        found: String,
        /// Span of the unexpected token.
        span: Span,
    },
}

impl SyntaxError {
    /// Returns the primary source [`Span`] associated with this error.
    #[must_use]
    pub const fn span(&self) -> Span {
        match self {
            Self::UnexpectedChar { span, .. }
            | Self::ForbiddenBidiChar { span, .. }
            | Self::ForbiddenBom { span }
            | Self::NonNfcSource { span }
            | Self::SourceTooLarge { span, .. }
            | Self::NestingTooDeep { span, .. }
            | Self::NonAssociativeOp { span, .. }
            | Self::UnterminatedString { span }
            | Self::UnterminatedBlockComment { span }
            | Self::InvalidEscape { span, .. }
            | Self::InvalidNumber { span, .. }
            | Self::InvalidInfix { span, .. }
            | Self::InvalidAtom { span }
            | Self::UnclosedDelimiter { span, .. }
            | Self::UnexpectedToken { span, .. } => *span,
        }
    }
}
