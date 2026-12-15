//! Zero-compiler-dependency runtime PEG user-grammar bytecode (`ZUG1`) types
//! and public parse/print entrypoints (`R7-03b/user-grammar`, `design/02-02 §7`).
//!
//! Shared by both `zed-rt::abi_user_grammar` (Cranelift JIT & standalone `< 1 MB`
//! AOT ELFs) and `zed-driver`'s `zed-kernel` evaluator hook to guarantee bit-exact
//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT`).

#![forbid(unsafe_code)]

mod binary;
mod bitfield;
mod decode;
mod memo;
mod parse;
mod parse_step;
mod print;

pub use self::decode::decode_zug1;

/// Four-byte magic prefix identifying a compiled `ZUG1` user-grammar table.
pub const ZUG1_MAGIC: &[u8; 4] = b"ZUG1";

/// Operating mode of a compiled `ZUG1` grammar table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RtGrammarMode {
    /// Phrase/token UTF-8 text grammar (`parseText` / `serializeText`).
    Text,
    /// Fixed/tagged/length-prefixed binary wire grammar (`parseBytes` / `serializeBytes`).
    Binary,
}

/// Rule declaration kind inside a `ZUG1` grammar table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RtRuleKind {
    /// Phrase-level `struct T grammar { ... }` skipping ASCII whitespace between items.
    StructPhrase,
    /// Binary `struct T grammar { ... }` with zero skipped whitespace.
    StructBinary,
    /// Exact token-level `type T = Utf8String matching grammar { ... }`.
    Token,
    /// Union rule `type U = A | B | ...`.
    Union,
}

/// Built-in ASCII character classes supported by `ZUG1` grammars.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RtCharClass {
    /// ASCII letters `[A-Za-z]`.
    Alpha,
    /// ASCII decimal digits `[0-9]`.
    Digit,
    /// ASCII alphanumeric `[A-Za-z0-9]`.
    Alnum,
    /// ASCII whitespace `[ \t\r\n]`.
    Space,
    /// Any single UTF-8 scalar / byte.
    Any,
}

/// Scalar wire types supported by binary `ZUG1` grammars.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RtScalarType {
    /// Signed 64-bit integer.
    Int,
    /// Unsigned 8-bit integer.
    U8,
    /// Unsigned 16-bit integer.
    U16,
    /// Unsigned 32-bit integer.
    U32,
    /// Unsigned 64-bit integer.
    U64,
    /// Signed 8-bit integer.
    I8,
    /// Signed 16-bit integer.
    I16,
    /// Signed 32-bit integer.
    I32,
    /// Signed 64-bit integer.
    I64,
    /// IEEE-754 binary32 float.
    F32,
    /// IEEE-754 binary64 float.
    F64,
    /// Boolean wire byte (`0` or `1`).
    Bool,
}

/// Repetition quantifier on a grammar item.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RtRepeatKind {
    /// Exactly once.
    Once,
    /// Zero or more (`*`).
    ZeroOrMore,
    /// One or more (`+`).
    OneOrMore,
    /// Optional (`?`).
    Optional,
}

/// Byte endianness for multi-byte binary scalar fields.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RtEndian {
    /// No explicit endianness.
    None,
    /// Big-endian byte order.
    Big,
    /// Little-endian byte order.
    Little,
}

/// Single rule entry decoded from a `ZUG1` table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RtGrammarRule {
    /// Rule name for diagnostics.
    pub name: String,
    /// Rule kind (`StructPhrase`, `StructBinary`, `Token`, `Union`).
    pub kind: RtRuleKind,
    /// `true` iff this rule belongs to a guarded left-recursive SCC.
    pub is_lr: bool,
    /// Root expression index inside [`RtGrammarProgram::exprs`].
    pub root_expr: u32,
    /// Interned field symbol IDs captured by this rule (sorted ascending).
    pub field_syms: Vec<u32>,
}

/// Single expression node decoded from a `ZUG1` table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RtGExpr {
    /// Exact UTF-8 string literal.
    Literal(String),
    /// Exact raw byte literal (`bytes(...)`).
    BytesLit(Vec<u8>),
    /// Built-in character class.
    CharClass(RtCharClass),
    /// Binary scalar wire type.
    Scalar(RtScalarType),
    /// Reference to another rule by index.
    RuleRef(u32),
    /// Ordered sequence referencing `children[start..start+len]`.
    Seq {
        /// Start index in `children`.
        start: u32,
        /// Number of elements.
        len: u16,
    },
    /// Ordered choice referencing `children[start..start+len]`.
    Choice {
        /// Start index in `children`.
        start: u32,
        /// Number of alternatives.
        len: u16,
    },
    /// Single grammar item with optional capture, repetition, separator, and binary facets.
    Item {
        /// Optional captured record field symbol ID.
        capture_sym: Option<u32>,
        /// Primary expression index.
        primary: u32,
        /// Repetition quantifier.
        repeat: RtRepeatKind,
        /// Optional separator expression index (`sep`).
        sep: Option<u32>,
        /// Optional binary endianness facet.
        endian: RtEndian,
        /// Optional `length(field)` field symbol ID.
        length_field_sym: Option<u32>,
        /// Optional `tagged(field, tags...)` field symbol ID.
        tagged_field_sym: Option<u32>,
        /// Start index into `tags`.
        tags_start: u32,
        /// Number of tags.
        tags_len: u16,
    },
    /// Bit-packed binary scalar field (`with bits(1..=64)` and `with bitorder(#msb | #lsb)`).
    BitField {
        /// Optional captured record field symbol ID.
        capture_sym: Option<u32>,
        /// Underlying scalar signedness/kind.
        scalar: RtScalarType,
        /// Exact bit width (`1..=64`).
        bits: u8,
        /// `false` for MSB-first (network bit order), `true` for LSB-first.
        lsb: bool,
    },
}

/// Decoded `ZUG1` compiled grammar program ready for iterative execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RtGrammarProgram {
    /// Strict operating mode (`Text` or `Binary`).
    pub mode: RtGrammarMode,
    /// Interned atom ID for `#syntaxError`.
    pub syntax_error_sym: u32,
    /// Interned record field ID for `pos`.
    pub pos_sym: u32,
    /// Interned record field ID for `expected`.
    pub expected_sym: u32,
    /// Interned atom ID for `#none`.
    pub none_sym: u32,
    /// Compiled rules indexed by `rule_idx`.
    pub rules: Vec<RtGrammarRule>,
    /// Flat expression arena.
    pub exprs: Vec<RtGExpr>,
    /// Flat child expression index pool for `Seq` and `Choice`.
    pub children: Vec<u32>,
    /// Flat integer tag pool for `tagged(...)`.
    pub tags: Vec<i64>,
}

/// Neutral runtime value produced by `ZUG1` parsing and consumed by `ZUG1` printing.
#[derive(Clone, Debug, PartialEq)]
pub enum RtGrammarVal {
    /// UTF-8 string (token match or text capture).
    Str(String),
    /// Raw byte buffer (binary capture).
    Bytes(Vec<u8>),
    /// Signed 64-bit integer.
    Int(i64),
    /// Canonicalized IEEE-754 `f64`.
    F64(f64),
    /// Boolean scalar.
    Bool(bool),
    /// Absent optional capture (`#none`).
    NoneAtom,
    /// Ordered sequence (`*`, `+`, `sep`, `length(f)`).
    List(Vec<RtGrammarVal>),
    /// Structural record with fields `(sym_id, value)` sorted ascending by `sym_id`.
    Record(Vec<(u32, RtGrammarVal)>),
}

/// Structured syntax error mapped to `#syntaxError(pos:, expected:)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RtGrammarSyntaxError {
    /// Exact UTF-8 codepoint (text) or byte (binary) offset of farthest failure.
    pub pos: i64,
    /// Human-readable description of expected token or rule.
    pub expected: String,
}

/// Outcome of executing a `ZUG1` parse or serialize call.
#[derive(Clone, Debug, PartialEq)]
pub enum RtGrammarOutcome {
    /// Successfully parsed or serialized value.
    Ok(RtGrammarVal),
    /// Structured `#syntaxError(pos:, expected:)`.
    SyntaxError(RtGrammarSyntaxError),
    /// Malformed bytecode, out-of-range rule index, or mismatched input/value type.
    Invalid,
}

/// Parses UTF-8 text `input` under rule `rule_idx` of `prog` in `O(N)` time.
#[must_use]
pub fn parse_text(prog: &RtGrammarProgram, rule_idx: u32, input: &str) -> RtGrammarOutcome {
    if prog.mode != RtGrammarMode::Text {
        return RtGrammarOutcome::Invalid;
    }
    parse::parse_text_impl(prog, rule_idx, input)
}

/// Parses delimited records in `input` separated by `delim` with linear `O(N)`
/// error recovery, returning a `Vec` of per-record [`RtGrammarOutcome`]s.
#[must_use]
pub fn parse_text_recovering(
    prog: &RtGrammarProgram,
    rule_idx: u32,
    input: &str,
    delim: &str,
) -> Option<Vec<RtGrammarOutcome>> {
    if prog.mode != RtGrammarMode::Text || (rule_idx as usize) >= prog.rules.len() {
        return None;
    }
    Some(parse::parse_text_recovering_impl(
        prog, rule_idx, input, delim,
    ))
}

/// Canonically prints `val` under text rule `rule_idx` of `prog` in `O(N)` time.
#[must_use]
pub fn serialize_text(
    prog: &RtGrammarProgram,
    rule_idx: u32,
    val: &RtGrammarVal,
) -> RtGrammarOutcome {
    if prog.mode != RtGrammarMode::Text {
        return RtGrammarOutcome::Invalid;
    }
    print::serialize_text_impl(prog, rule_idx, val)
}

/// Parses binary wire `input` under binary rule `rule_idx` of `prog` in `O(N)` time.
#[must_use]
pub fn parse_bytes(prog: &RtGrammarProgram, rule_idx: u32, input: &[u8]) -> RtGrammarOutcome {
    if prog.mode != RtGrammarMode::Binary {
        return RtGrammarOutcome::Invalid;
    }
    binary::parse_bytes_impl(prog, rule_idx, input)
}

/// Canonically serializes `val` into binary wire bytes under rule `rule_idx` of `prog`.
#[must_use]
pub fn serialize_bytes(
    prog: &RtGrammarProgram,
    rule_idx: u32,
    val: &RtGrammarVal,
) -> RtGrammarOutcome {
    if prog.mode != RtGrammarMode::Binary {
        return RtGrammarOutcome::Invalid;
    }
    binary::serialize_bytes_impl(prog, rule_idx, val)
}
