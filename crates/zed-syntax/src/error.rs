//! Typed lexical and syntactic errors with exact source spans and valid repairs.

use thiserror::Error;
use zed_span::Span;

/// Lexical or syntactic error with exact source [`Span`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum SyntaxError {
    /// Unexpected character in source input.
    #[error("unexpected character `{}`", format_diag_char(*ch))]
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
    /// Source file exceeds the `u32::MAX - 1` (`zed_span::MAX_SOURCE_LEN`) span limit.
    #[error(
        "source file length {len} exceeds maximum supported size of {} bytes",
        zed_span::MAX_SOURCE_LEN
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
    /// Unparenthesized mixing of sequential (`&&`/`||`) and parallel (`&&&`/`|||`)
    /// boolean operators at the same precedence level (`design/03-02 §2.6`).
    #[error("cannot mix `{first_op}` and `{second_op}` without parentheses")]
    MixedParSeqBool {
        /// Preceding operator spelling (`"&&"`, `"&&&"`, `"||"`, or `"|||"`).
        first_op: &'static str,
        /// Conflicting operator spelling at the same precedence level.
        second_op: &'static str,
        /// Span covering the left chain `(a first_op b)` before `second_op`.
        lhs_span: Span,
        /// Span covering the middle operand `b` right before `second_op`.
        mid_span: Span,
        /// Span covering the right operand `c` right after `second_op`.
        rhs_span: Span,
        /// Span of the conflicting operator token.
        span: Span,
    },
    /// Unterminated string literal.
    #[error("unterminated string literal")]
    UnterminatedString {
        /// Valid closing delimiter repair, if unambiguously repairable (`"` or `"""`).
        repair: Option<String>,
        /// Span from opening quote to newline or EOF.
        span: Span,
    },
    /// Unterminated nested block comment `/* ...`.
    #[error("unterminated block comment")]
    UnterminatedBlockComment {
        /// Number of unclosed `/*` nesting levels remaining at EOF.
        unclosed_depth: u32,
        /// Span from opening `/*` to EOF.
        span: Span,
    },
    /// Invalid dedentation prefix on a content line inside `"""..."""`.
    #[error("invalid triple-quoted string indentation: {reason}")]
    InvalidStringIndent {
        /// Plain-English explanation.
        reason: &'static str,
        /// Span covering the offending leading whitespace or character.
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
    /// Block `{ ... }` expression written directly inside an `if`/`match`/`for` head (`design/02-02 §3.1`).
    #[error("block expression in condition/head position must be parenthesized")]
    BlockInHead {
        /// Span covering the offending `{ ... }` block.
        span: Span,
    },
    /// Display literal (`{ x: 1 }`, `{ 1, 2 }`, `{ "a" -> 1 }`) or bare ungrouped
    /// lambda (`{ x -> x }`, `{ (a, b) -> a + b }`) written directly in body
    /// position (`design/02-02 §3.1`).
    #[error("display literal or bare lambda in body position must be parenthesized")]
    DisplayInBody {
        /// Span covering the offending `{ ... }` construct.
        span: Span,
        /// When `true` (`if`/`for`/`fn` block), a display repair wraps as
        /// `{ ({ ... }) }` instead of `({ ... })`.
        wrap_in_block: bool,
        /// Inner expression span when the offending body is a bare ungrouped lambda
        /// whose verified repair wraps the lambda as `{ (x -> x) }`.
        lambda_span: Option<Span>,
    },
    /// Mixed map (`k -> v`) and set (`k`) entries inside a single `{ ... }` display (`design/02-02 §3.1`).
    #[error("cannot mix map `k -> v` entries and set elements in one display")]
    MixedDisplayEntries {
        /// Span covering the offending `{ ... }` display.
        span: Span,
    },
    /// Wildcard `_` written in an `initial` declaration target (`design/03-04 §4.1`).
    #[error("wildcard `_` is not allowed in an `initial` target")]
    WildcardInInitial {
        /// Span covering the offending `_` token.
        span: Span,
    },
    /// `local` prefix placed on an `initial` statement (`design/03-04 §4.1`).
    #[error("`initial` declarations cannot be marked `local`")]
    LocalInitial {
        /// Span covering the offending `local` keyword.
        span: Span,
        /// Span covering `local ` up to `initial` for clean deletion repair.
        delete_span: Span,
    },
    /// Contextual `with carryForward` attached to a keyed/frame `initial` target (`design/03-04 §4.1`).
    #[error("`with carryForward` is only valid on unkeyed `initial` statements")]
    CarryForwardOnKeyedInitial {
        /// Span covering `with carryForward`.
        span: Span,
        /// Span from end of initializer expression through `carryForward` for clean deletion repair.
        delete_span: Span,
    },
    /// Value expression written after `break` (`design/03-04 §4.3`).
    #[error("`break;` does not accept a value expression")]
    BreakWithValue {
        /// Span covering the stray value expression.
        span: Span,
        /// Span from end of `break` through end of the stray value for clean deletion repair.
        delete_span: Span,
    },
    /// Retired `local` keyword inside a block body under default-local syntax.
    #[error("`local` is retired inside block bodies (bindings are local by default)")]
    RetiredLocalBinding {
        /// Span of the `local` keyword.
        local_span: Span,
        /// Span covering `local ` for clean deletion repair.
        delete_span: Span,
        /// Primary error span.
        span: Span,
    },
    /// Leading `.` exposure used on a unit top-level declaration.
    #[error("leading `.` exposure is not permitted at unit top-level")]
    TopLevelDotBinding {
        /// Span of the leading `.` token.
        dot_span: Span,
        /// Primary error span.
        span: Span,
    },
    /// Leading `.` applied to wildcard `_`.
    #[error("wildcard `_` cannot be dot-exposed (`._`)")]
    DotWildcard {
        /// Span of the leading `.` token.
        dot_span: Span,
        /// Span covering `._`.
        span: Span,
    },
    /// Redundant inner `.` inside whole-group dot-exposed destructuring.
    #[error("redundant inner `.` inside whole-group dot-exposed destructuring")]
    RedundantDotExposure {
        /// Span of the outer whole-group `.`.
        outer_dot_span: Span,
        /// Span of the redundant inner `.`.
        inner_dot_span: Span,
        /// Primary error span.
        span: Span,
    },
    /// Whole-group dot shorthand exposing zero named targets (`.(_, _)` or `.{ a: _ }`).
    #[error("whole-group dot exposure contains only wildcards")]
    EmptyDotExposure {
        /// Span of the leading `.` token.
        dot_span: Span,
        /// Span covering the destructuring LHS.
        span: Span,
    },
    /// Leading `.` used in expression position instead of a block-binding LHS.
    #[error("leading `.` is only valid on block-binding LHS targets, not expressions")]
    LeadingDotExpr {
        /// Span of the leading `.` token.
        dot_span: Span,
        /// Primary error span.
        span: Span,
    },
    /// Leading `.` applied to a next-state update (`.x'`) or frame boundary.
    #[error("leading `.` is not allowed on next-state update `{name}'` or frame boundary")]
    DotOnStateUpdate {
        /// Span of the leading `.` token.
        dot_span: Span,
        /// Un-primed variable name.
        name: String,
        /// Optional zero-width insertion span before the matching `initial <name>`.
        init_name_start: Option<Span>,
        /// Primary error span.
        span: Span,
    },
    /// Mixed brace-less `then <expr>` and braced `{ ... }` branches in one `if..else` chain.
    #[error("cannot mix brace-less `then` and braced `{{ ... }}` branches in an `if..else` chain")]
    MixedIfBranchForm {
        /// Primary error span.
        span: Span,
        /// Structured verified repair metadata.
        repair: MixedIfRepair,
    },
    /// Brace-less `if cond then expr` omits its required `else` branch.
    #[error("brace-less `if ... then` expression requires a matching `else` branch")]
    IfThenMissingElse {
        /// Zero-width span at the end of the `then` branch for inserting ` else ...`.
        insert_else_at: Span,
        /// Span from `then` up to the start of the branch expression.
        then_to_body_open: Span,
        /// Zero-width span at the end of the branch expression.
        body_end: Span,
        /// Primary error span.
        span: Span,
    },
    /// Missing `;` before `.x = expr;` after a preceding expression statement.
    #[error("unexpected `=` after member access; missing `;` before dot-exposed binding")]
    MissingSemiBeforeDotBind {
        /// Zero-width span immediately before `.`.
        dot_start: Span,
        /// Span of the `=` token.
        eq_span: Span,
        /// Primary error span.
        span: Span,
    },
    /// Bare `e else d` without an explicit failure-atom pattern (`#atom ->` or `_ ->`).
    #[error("bare `else` failure handler requires an explicit pattern (`#atom ->` or `_ ->`)")]
    BareElse {
        /// Span of the `else` keyword token.
        else_span: Span,
        /// Zero-width span immediately before the fallback body expression.
        insert_pat_at: Span,
        /// Primary error span covering the bare `else` tail.
        span: Span,
    },
    /// Arrow type mixes named (`a: T`) and unnamed (`U`) parameters.
    #[error("arrow type parameters must be either all named or all unnamed")]
    HalfNamedArrow {
        /// Span covering the parenthesized arrow parameter list.
        span: Span,
    },
    /// Chained `else ... else ...` failure clauses on a single expression (`E_SYNTAX_CHAINED_ELSE`).
    #[error(
        "only one `else` clause is allowed per expression; separate multiple failure arms with `,` (`else #a -> ..., #b -> ...`) or braces (`else {{ #a -> ..., #b -> ... }}`)"
    )]
    ChainedElse {
        /// Span of the offending extra `else` keyword token.
        else_span: Span,
        /// Primary error span covering the chained `else` clause.
        span: Span,
    },
}

/// Repair strategy metadata for [`SyntaxError::MixedIfBranchForm`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MixedIfRepair {
    /// Wrap a bare expression `else` arm in `{ ... }` to match braced block form.
    WrapExprInBraces {
        /// Zero-width span at the start of the bare expression arm.
        arm_start: Span,
        /// Zero-width span at the end of the bare expression arm.
        arm_end: Span,
    },
    /// Remove `then ` to convert a mixed branch to braced block form.
    SwitchThenToBlock {
        /// Span covering `then` (and optional trailing space).
        then_delete_span: Span,
    },
    /// Insert `then ` before a block arm in a brace-less `if..then..else` chain.
    InsertThenBeforeBlock {
        /// Zero-width span at the opening `{` of the block arm.
        block_start: Span,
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
            | Self::MixedParSeqBool { span, .. }
            | Self::UnterminatedString { span, .. }
            | Self::UnterminatedBlockComment { span, .. }
            | Self::InvalidStringIndent { span, .. }
            | Self::InvalidEscape { span, .. }
            | Self::InvalidNumber { span, .. }
            | Self::InvalidInfix { span, .. }
            | Self::InvalidAtom { span }
            | Self::UnclosedDelimiter { span, .. }
            | Self::UnexpectedToken { span, .. }
            | Self::BlockInHead { span }
            | Self::DisplayInBody { span, .. }
            | Self::MixedDisplayEntries { span }
            | Self::WildcardInInitial { span }
            | Self::LocalInitial { span, .. }
            | Self::CarryForwardOnKeyedInitial { span, .. }
            | Self::BreakWithValue { span, .. }
            | Self::RetiredLocalBinding { span, .. }
            | Self::TopLevelDotBinding { span, .. }
            | Self::DotWildcard { span, .. }
            | Self::RedundantDotExposure { span, .. }
            | Self::EmptyDotExposure { span, .. }
            | Self::LeadingDotExpr { span, .. }
            | Self::DotOnStateUpdate { span, .. }
            | Self::MixedIfBranchForm { span, .. }
            | Self::IfThenMissingElse { span, .. }
            | Self::MissingSemiBeforeDotBind { span, .. }
            | Self::BareElse { span, .. }
            | Self::HalfNamedArrow { span }
            | Self::ChainedElse { span, .. } => *span,
        }
    }
}

/// Formats a scalar for diagnostics, escaping control, invisible/format, and
/// Unicode noncharacter code points as `U+XXXX` (`design/02-01 §1.5`).
#[must_use]
pub(crate) fn format_diag_char(ch: char) -> String {
    let cp = ch as u32;
    let must_escape = ch.is_control()
        || matches!(
            cp,
            0x00AD
                | 0x034F
                | 0x061C
                | 0x115F..=0x1160
                | 0x17B4..=0x17B5
                | 0x180B..=0x180F
                | 0x200B..=0x200F
                | 0x2028..=0x202F
                | 0x2060..=0x206F
                | 0x3164
                | 0xFE00..=0xFE0F
                | 0xFEFF
                | 0xFFA0
                | 0xFFF0..=0xFFFF
                | 0xFDD0..=0xFDEF
        )
        || (cp & 0xFFFF) >= 0xFFFE;
    if must_escape {
        format!("U+{cp:04X}")
    } else {
        ch.to_string()
    }
}
