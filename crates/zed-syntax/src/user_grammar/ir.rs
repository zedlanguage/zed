//! Flat arena IR, facets, and relational constraints for user-defined
//! bijective grammars (`struct T grammar { ... }` and
//! `type T = Utf8String matching grammar { ... };`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_span::Span;

/// Strict operating mode of a compiled user grammar (`design/06-01 §1.7.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GrammarMode {
    /// Text grammar: exposes `parse_text` / `serialize_text` only.
    Text,
    /// Binary grammar: exposes `parse_bytes` / `serialize_bytes` only.
    Binary,
}

impl GrammarMode {
    /// Human-readable mode name for diagnostics.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Text => "text",
            Self::Binary => "binary",
        }
    }
}

/// Declaration flavor of a user grammar rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RuleKind {
    /// Phrase-level text struct grammar (`struct Name grammar { ... }`).
    StructPhrase,
    /// Exact token-level text grammar (`type Name = Utf8String matching grammar { ... };`).
    Token,
    /// Ordered union of named grammar rules (`type Name = A | B | ...;`).
    Union,
    /// Binary struct grammar (`struct Name grammar { ... }` with binary items/facets).
    BinaryStruct,
}

/// Built-in ASCII / Unicode character classes inside grammar blocks (`design/02-02 §7.3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CharClass {
    /// ASCII letter (`A-Z`, `a-z`).
    Alpha,
    /// ASCII decimal digit (`0-9`).
    Digit,
    /// ASCII letter or digit (`A-Z`, `a-z`, `0-9`).
    Alnum,
    /// ASCII whitespace (`' '`, `'\t'`, `'\r'`, `'\n'`).
    Space,
    /// Any Unicode scalar value.
    Any,
}

impl CharClass {
    /// Tests whether `ch` matches this character class.
    #[must_use]
    pub const fn matches(self, ch: char) -> bool {
        match self {
            Self::Alpha => ch.is_ascii_alphabetic(),
            Self::Digit => ch.is_ascii_digit(),
            Self::Alnum => ch.is_ascii_alphanumeric(),
            Self::Space => matches!(ch, ' ' | '\t' | '\r' | '\n'),
            Self::Any => true,
        }
    }

    /// Canonical display name of this character class.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Alpha => "alpha",
            Self::Digit => "digit",
            Self::Alnum => "alnum",
            Self::Space => "space",
            Self::Any => "any",
        }
    }
}

/// Built-in scalar leaf types supported in text and binary struct grammars.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ScalarType {
    /// Signed integer (`int`; or sub-byte `int with bits(n)`).
    Int,
    /// Boolean (`bool`).
    Bool,
    /// IEEE 754 binary64 float (`f64`, bitwise canonicalized NaN).
    F64,
    /// IEEE 754 binary32 float (`f32`, bitwise canonicalized NaN).
    F32,
    /// Unsigned 8-bit integer (`u8`, binary mode).
    U8,
    /// Unsigned 16-bit integer (`u16`, binary mode, requires `endian`).
    U16,
    /// Unsigned 32-bit integer (`u32`, binary mode, requires `endian`).
    U32,
    /// Unsigned 64-bit integer (`u64`, binary mode, requires `endian`).
    U64,
    /// Signed 8-bit integer (`i8`, binary mode).
    I8,
    /// Signed 16-bit integer (`i16`, binary mode, requires `endian`).
    I16,
    /// Signed 32-bit integer (`i32`, binary mode, requires `endian`).
    I32,
    /// Signed 64-bit integer (`i64`, binary mode, requires `endian`).
    I64,
}

impl ScalarType {
    /// Parses a built-in scalar type name.
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "int" => Some(Self::Int),
            "bool" => Some(Self::Bool),
            "f64" => Some(Self::F64),
            "f32" => Some(Self::F32),
            "u8" => Some(Self::U8),
            "u16" => Some(Self::U16),
            "u32" => Some(Self::U32),
            "u64" => Some(Self::U64),
            "i8" => Some(Self::I8),
            "i16" => Some(Self::I16),
            "i32" => Some(Self::I32),
            "i64" => Some(Self::I64),
            _ => None,
        }
    }

    /// Canonical name of this scalar type.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Int => "int",
            Self::Bool => "bool",
            Self::F64 => "f64",
            Self::F32 => "f32",
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
        }
    }

    /// Returns `true` when this scalar type is inherently binary-only.
    #[must_use]
    pub const fn is_binary_only(self) -> bool {
        matches!(
            self,
            Self::U8
                | Self::U16
                | Self::U32
                | Self::U64
                | Self::I8
                | Self::I16
                | Self::I32
                | Self::I64
        )
    }

    /// Returns `true` when this scalar type represents an integer.
    #[must_use]
    pub const fn is_integer(self) -> bool {
        matches!(
            self,
            Self::Int
                | Self::U8
                | Self::U16
                | Self::U32
                | Self::U64
                | Self::I8
                | Self::I16
                | Self::I32
                | Self::I64
        )
    }

    /// Fixed bit width in binary wire layout, if inherently fixed-width.
    #[must_use]
    pub const fn binary_bit_width(self) -> Option<u16> {
        match self {
            Self::U8 | Self::I8 | Self::Bool => Some(8),
            Self::U16 | Self::I16 => Some(16),
            Self::U32 | Self::I32 | Self::F32 => Some(32),
            Self::U64 | Self::I64 | Self::F64 => Some(64),
            Self::Int => None,
        }
    }
}

/// Byte order for multi-byte binary scalars (`design/06-01 §1.7.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Endianness {
    /// Big-endian (`endian(#big)`).
    Big,
    /// Little-endian (`endian(#little)`).
    Little,
}

/// Bit order for sub-byte binary fields (`design/06-01 §1.7.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BitOrder {
    /// Most-significant bit first (`bitorder(#msb)`).
    Msb,
    /// Least-significant bit first (`bitorder(#lsb)`).
    Lsb,
}

/// Repetition modifier on a `GItem`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RepeatKind {
    /// Exactly one occurrence (or `1+` when paired with `sep`).
    One,
    /// Zero or more (`*`).
    ZeroOrMore,
    /// One or more (`+`).
    OneOrMore,
    /// Optional (`?`).
    Optional,
}

/// Facet attached to a grammar item via `with FacetCall`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum GrammarFacet {
    /// Explicit bit width `with bits(n)`.
    Bits(u16),
    /// Explicit multi-byte endianness `with endian(#big | #little)`.
    Endian(Endianness),
    /// Explicit sub-byte bit ordering `with bitorder(#msb | #lsb)`.
    BitOrder(BitOrder),
    /// Field-counted repetition `with length(field_name)`.
    Length(SymId),
    /// Constant-tag union dispatch `with tagged(tag_field, t0, t1, ...)`.
    Tagged {
        /// Prior integer tag field name in the enclosing struct.
        tag_field: SymId,
        /// Distinct constant integer tags (one per union alternative).
        tags: Vec<i64>,
    },
    /// Fixed byte offset assertion `with at(offset)`.
    At(u64),
    /// Sentinel-byte-terminated sequence `with terminated(byte)`.
    Terminated(u8),
    /// Explicit hint-kind witness for overlapping ordered alternatives `with alt(name)`.
    HintAlt(SymId),
}

impl GrammarFacet {
    /// Returns `true` when this facet implies binary grammar mode.
    #[must_use]
    pub const fn is_binary_facet(&self) -> bool {
        matches!(
            self,
            Self::Bits(_)
                | Self::Endian(_)
                | Self::BitOrder(_)
                | Self::Length(_)
                | Self::Tagged { .. }
                | Self::At(_)
                | Self::Terminated(_)
        )
    }
}

/// Compact `Copy` handle into [`UserGrammarSpec::exprs`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GExprId(pub u32);

/// Flat-arena user grammar expression node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GExpr {
    /// Ordered choice `a | b | ...` stored as a slice in `children`.
    Choice {
        /// Start offset in `UserGrammarSpec::children`.
        start: u32,
        /// Number of alternatives (`>= 2`).
        len: u32,
    },
    /// Sequence `i0 i1 ...` stored as a slice in `children`.
    Seq {
        /// Start offset in `UserGrammarSpec::children`.
        start: u32,
        /// Number of items (`>= 1`).
        len: u32,
    },
    /// Single grammar item `(name:)? primary (*|+|?)? (sep primary)? (with facet)*`.
    Item {
        /// Optional captured struct field name.
        capture: Option<SymId>,
        /// Primary expression handle.
        primary: GExprId,
        /// Repetition quantifier.
        repeat: RepeatKind,
        /// Optional separator expression (`sep GPrimary`).
        sep: Option<GExprId>,
        /// Start offset in `UserGrammarSpec::facets`.
        facets_start: u32,
        /// Number of attached facets.
        facets_len: u32,
    },
    /// Exact UTF-8 text literal (`"{"`, `":"`, ...).
    Literal(String),
    /// Fixed binary byte literal (`bytes(0x89, 0x50, ...)`).
    BytesLit(Vec<u8>),
    /// Built-in ASCII / Unicode character class.
    CharClass(CharClass),
    /// Built-in scalar type (`int`, `f64`, `u32`, ...).
    Scalar(ScalarType),
    /// Reference to another declared grammar rule.
    RuleRef(SymId),
}

/// Single rule declaration inside a [`UserGrammarSpec`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UserGrammarRule {
    /// Interned rule name.
    pub name: SymId,
    /// Declaration kind (`StructPhrase`, `Token`, `Union`, or `BinaryStruct`).
    pub kind: RuleKind,
    /// Root grammar expression handle.
    pub body: GExprId,
    /// Source span of the declaration.
    pub span: Span,
}

/// Complete flat-arena user grammar specification parsed from Zed source.
#[derive(Clone, Debug)]
pub struct UserGrammarSpec {
    /// Symbol interner owning all rule, field, and witness names.
    pub interner: Interner,
    /// Rules in declaration order.
    pub rules: Vec<UserGrammarRule>,
    /// Flat arena of grammar expression nodes.
    pub exprs: Vec<GExpr>,
    /// Flat pool of child expression handles for `Choice` and `Seq`.
    pub children: Vec<GExprId>,
    /// Flat pool of attached item facets.
    pub facets: Vec<GrammarFacet>,
}

impl UserGrammarSpec {
    /// Resolves an interned symbol to its string slice.
    #[must_use]
    pub fn sym_str(&self, sym: SymId) -> &str {
        self.interner.resolve(sym).unwrap_or("")
    }

    /// Slices the attached facets of an `Item` node.
    #[must_use]
    pub fn item_facets(&self, start: u32, len: u32) -> &[GrammarFacet] {
        let s = start as usize;
        let e = s.saturating_add(len as usize);
        self.facets.get(s..e).unwrap_or(&[])
    }

    /// Slices the child expressions of a `Choice` or `Seq` node.
    #[must_use]
    pub fn child_slice(&self, start: u32, len: u32) -> &[GExprId] {
        let s = start as usize;
        let e = s.saturating_add(len as usize);
        self.children.get(s..e).unwrap_or(&[])
    }
}

/// Relational domain constraint derived from binary grammar facets.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RelationalConstraint {
    /// `list_field.count == count_field` with fixed element bit width (`O(1)` suffix bound).
    FieldCount {
        /// Enclosing rule name.
        rule: String,
        /// Repeated field name.
        list_field: String,
        /// Preceding integer count field name.
        count_field: String,
        /// Fixed bit width of each repeated element.
        elem_bit_width: u64,
    },
    /// `branch_field` selected by `tag_field` across sorted distinct constant tags.
    TaggedUnion {
        /// Enclosing rule name.
        rule: String,
        /// Tagged branch field name.
        branch_field: String,
        /// Preceding integer tag field name.
        tag_field: String,
        /// Canonical sorted `(tag_value, alt_index)` dispatch table.
        sorted_tags: Vec<(i64, u32)>,
    },
}
