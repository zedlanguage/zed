//! Typed error enums and structured `#syntaxError(pos:, expected:, open:)`
//! payloads for user-defined grammars (`design/06-01 §1.7`).

#![forbid(unsafe_code)]

use thiserror::Error;

use crate::error::SyntaxError;

use super::ir::GrammarMode;

/// Errors returned while parsing user grammar source text into [`super::ir::UserGrammarSpec`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum GrammarParseError {
    /// Underlying Zed lexical error.
    #[error("lexical error in grammar specification: {0}")]
    Lex(#[from] SyntaxError),
    /// Unexpected token encountered while parsing a grammar declaration.
    #[error("grammar syntax error at byte {offset}: expected {expected}, found {found}")]
    UnexpectedToken {
        /// Byte offset in source.
        offset: u32,
        /// Expected construct description.
        expected: &'static str,
        /// Actual token description.
        found: String,
    },
    /// Invalid string literal escape sequence.
    #[error("invalid string literal at byte {offset}: {message}")]
    InvalidString {
        /// Byte offset in source.
        offset: u32,
        /// Error explanation.
        message: String,
    },
    /// Invalid or malformed facet call inside a grammar item.
    #[error("invalid grammar facet `{facet}` at byte {offset}: {reason}")]
    InvalidFacet {
        /// Facet name.
        facet: String,
        /// Byte offset in source.
        offset: u32,
        /// Reason for rejection.
        reason: &'static str,
    },
    /// Source contained zero grammar declarations.
    #[error("grammar specification contains no struct or type grammar declarations")]
    EmptySpec,
}

/// Static verification errors enforcing bijectivity, termination, and mode separation.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum GrammarVerifyError {
    /// Two rules share the same name.
    #[error("duplicate grammar rule `{name}`")]
    DuplicateRule {
        /// Duplicated rule name.
        name: String,
    },
    /// Expression references a rule that is neither declared nor built-in.
    #[error("undefined grammar rule `{target}` referenced in `{rule}`")]
    UndefinedRule {
        /// Enclosing rule name.
        rule: String,
        /// Missing target rule name.
        target: String,
    },
    /// Two items in the same sequence capture the same field name.
    #[error("duplicate capture field `{field}` in grammar rule `{rule}`")]
    DuplicateCaptureField {
        /// Enclosing rule name.
        rule: String,
        /// Duplicated field name.
        field: String,
    },
    /// Optional `?` cannot be combined with `sep`.
    #[error("optional `?` cannot be combined with `sep` in rule `{rule}`")]
    InvalidSeparatedOptional {
        /// Enclosing rule name.
        rule: String,
    },
    /// Repetition (`*` or `+`) wraps a nullable expression (`design/02-02 §7.4`).
    #[error("nullable repetition in grammar rule `{rule}` could match empty input infinitely")]
    NullableRepetition {
        /// Enclosing rule name.
        rule: String,
    },
    /// Separated list `p sep q` has both `p` and `q` nullable (`design/02-02 §7.4`).
    #[error(
        "nullable separated list in grammar rule `{rule}` (both element and separator can match empty)"
    )]
    NullableSeparatedList {
        /// Enclosing rule name.
        rule: String,
    },
    /// Left-recursive cycle lacks any productive non-left-recursive base alternative.
    #[error("unguarded left-recursion in grammar cycle: {}", cycle.join(" -> "))]
    UnguardedLeftRecursion {
        /// Sorted member rule names of the unproductive cycle.
        cycle: Vec<String>,
    },
    /// Mixing text and binary grammar items or cross-mode references (`design/06-01 §1.7.1`).
    #[error("mixed text and binary grammar items in rule `{rule}`: {detail}")]
    MixedTextAndBinary {
        /// Enclosing rule name.
        rule: String,
        /// Explanation of the conflicting items.
        detail: String,
    },
    /// Multi-byte binary scalar lacks explicit `endian(#big)` or `endian(#little)`.
    #[error(
        "multi-byte binary scalar `{scalar}` in rule `{rule}` requires explicit `with endian(#big | #little)`"
    )]
    MissingEndianness {
        /// Enclosing rule name.
        rule: String,
        /// Scalar type name.
        scalar: String,
    },
    /// Sub-byte binary item lacks explicit `bitorder(#msb)` or `bitorder(#lsb)`.
    #[error(
        "sub-byte binary item (`bits({bits})`) in rule `{rule}` requires explicit `with bitorder(#msb | #lsb)`"
    )]
    MissingBitOrder {
        /// Enclosing rule name.
        rule: String,
        /// Declared bit width (`1..=7`).
        bits: u16,
    },
    /// Binary struct has unaligned sub-byte bitfield width at struct boundary.
    #[error(
        "binary struct `{rule}` has unaligned bit width ({total_bits} bits not divisible by 8)"
    )]
    UnalignedBitWidth {
        /// Enclosing rule name.
        rule: String,
        /// Total static bit width.
        total_bits: u64,
    },
    /// `length(f)` names a field not declared earlier in the enclosing struct.
    #[error("`length({field})` in rule `{rule}` references unknown or later field")]
    UnknownLengthField {
        /// Enclosing rule name.
        rule: String,
        /// Missing count field name.
        field: String,
    },
    /// `length(f)` references a non-integer field.
    #[error("`length({field})` in rule `{rule}` requires an integer scalar count field")]
    NonIntegerLengthField {
        /// Enclosing rule name.
        rule: String,
        /// Referenced field name.
        field: String,
    },
    /// `length(f)` element lacks statically fixed width required for `O(1)` suffix check.
    #[error("`length({field})` in rule `{rule}` requires a fixed-width element type")]
    VariableWidthLengthElement {
        /// Enclosing rule name.
        rule: String,
        /// Referenced count field name.
        field: String,
    },
    /// `tagged(f, ...)` names a field not declared earlier or non-integer.
    #[error("`tagged({field}, ...)` in rule `{rule}` references unknown or non-integer tag field")]
    UnknownTagField {
        /// Enclosing rule name.
        rule: String,
        /// Referenced tag field name.
        field: String,
    },
    /// `tagged(f, ...)` contains duplicate constant tag values.
    #[error("duplicate tag value `{tag}` in `tagged(...)` of rule `{rule}`")]
    DuplicateUnionTag {
        /// Enclosing rule name.
        rule: String,
        /// Duplicated tag constant.
        tag: i64,
    },
    /// `tagged(f, ...)` tag count does not match alternative count.
    #[error("`tagged(...)` in rule `{rule}` declares {tags} tags for {alts} alternatives")]
    TagCountMismatch {
        /// Enclosing rule name.
        rule: String,
        /// Number of declared tags.
        tags: usize,
        /// Number of alternatives.
        alts: usize,
    },
    /// Struct grammar drops variable matched input without a field capture.
    #[error("non-invertible uncaptured variable item in struct grammar `{rule}`: {item}")]
    UncapturedVariableItem {
        /// Enclosing rule name.
        rule: String,
        /// Description of the uncaptured item.
        item: String,
    },
    /// Ordered choice alternatives overlap without a hint-kind alternative witness.
    #[error(
        "overlapping ordered-choice alternatives {earlier_alt} and {later_alt} in rule `{rule}` lack emission-disjointness"
    )]
    OverlappingChoice {
        /// Enclosing rule name.
        rule: String,
        /// 0-based index of earlier shadowing alternative.
        earlier_alt: usize,
        /// 0-based index of later shadowed alternative.
        later_alt: usize,
    },
    /// Invalid facet usage on an expression or rule.
    #[error("invalid facet usage in rule `{rule}`: {reason}")]
    InvalidFacet {
        /// Enclosing rule name.
        rule: String,
        /// Explanation.
        reason: &'static str,
    },
}

/// Structured `#syntaxError(pos:, expected:, open:)` payload (`design/06-01 §1.7.4`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GrammarSyntaxError {
    /// Farthest Unicode code-point offset (text mode) or byte offset (binary mode).
    pub pos: usize,
    /// Exact byte offset corresponding to `pos`.
    pub byte_pos: usize,
    /// Canonical sorted deduplicated list of expected literals/rules at `pos`.
    pub expected: Vec<String>,
    /// Active stack of open grammar rules at the farthest failure site.
    pub open: Vec<String>,
}

/// Runtime parsing / printing errors for a compiled user grammar.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum GrammarExecError {
    /// Requested root rule is not declared in this compiled grammar.
    #[error("unknown grammar root rule `{name}`")]
    UnknownRule {
        /// Missing rule name.
        name: String,
    },
    /// Invoked text API on a binary grammar or binary API on a text grammar.
    #[error(
        "grammar mode mismatch: grammar is {} mode, cannot invoke {} operation",
        grammar_mode.as_str(),
        requested_mode.as_str()
    )]
    ModeMismatch {
        /// Actual mode of the compiled grammar.
        grammar_mode: GrammarMode,
        /// Requested API mode.
        requested_mode: GrammarMode,
    },
    /// Input failed to parse against the compiled grammar.
    #[error("syntax error at {} (expected: {})", .0.pos, .0.expected.join(", "))]
    Syntax(GrammarSyntaxError),
    /// Value supplied to serializer violates the grammar schema or relational constraint.
    #[error("serialization schema mismatch in rule `{rule}`: {detail}")]
    SerializeMismatch {
        /// Rule name being serialized.
        rule: String,
        /// Human-readable mismatch reason.
        detail: String,
    },
    /// Input exceeds 32-bit offset capacity.
    #[error("input length {len} exceeds 32-bit grammar offset limit")]
    InputTooLarge {
        /// Input byte length.
        len: usize,
    },
    /// Non-ASCII recovery delimiter would risk splitting multi-byte UTF-8 sequences.
    #[error("recovery sync delimiter 0x{byte:02x} must be an ASCII byte (0x00..=0x7f)")]
    InvalidSyncDelimiter {
        /// Rejected non-ASCII delimiter byte.
        byte: u8,
    },
}
