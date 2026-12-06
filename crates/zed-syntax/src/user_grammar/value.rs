//! Flat arena value representation (`ParsedDocument`), bitwise-canonicalized
//! float comparison, iterative structural equality, and recovery batch outputs.

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};

use super::error::GrammarSyntaxError;

/// Canonical quiet NaN bit pattern for `f64` (`design/06-01 §1.7.4`).
pub const CANON_F64_NAN_BITS: u64 = 0x7ff8_0000_0000_0000;

/// Canonical quiet NaN bit pattern for `f32` (`design/06-01 §1.7.4`).
pub const CANON_F32_NAN_BITS: u32 = 0x7fc0_0000;

/// Canonicalizes `f64` NaN bit patterns while preserving `-0.0` vs `+0.0`.
#[must_use]
pub const fn canonicalize_f64_bits(v: f64) -> u64 {
    if v.is_nan() {
        CANON_F64_NAN_BITS
    } else {
        v.to_bits()
    }
}

/// Canonicalizes `f32` NaN bit patterns while preserving `-0.0` vs `+0.0`.
#[must_use]
pub const fn canonicalize_f32_bits(v: f32) -> u32 {
    if v.is_nan() {
        CANON_F32_NAN_BITS
    } else {
        v.to_bits()
    }
}

/// Compact `Copy` handle into [`ParsedDocument::nodes`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ParsedValueId(pub u32);

/// Scalar leaf value stored in a [`ParsedDocument`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ScalarValue {
    /// Signed 64-bit integer value.
    Int(i64),
    /// Unsigned 64-bit integer value.
    UInt(u64),
    /// Boolean value.
    Bool(bool),
    /// Canonicalized IEEE 754 `f64` bit pattern (canonical NaN; preserves `-0.0`).
    F64Bits(u64),
    /// Canonicalized IEEE 754 `f32` bit pattern (canonical NaN; preserves `-0.0`).
    F32Bits(u32),
}

impl ScalarValue {
    /// Constructs a canonicalized `f64` scalar value.
    #[must_use]
    pub const fn from_f64(v: f64) -> Self {
        Self::F64Bits(canonicalize_f64_bits(v))
    }

    /// Constructs a canonicalized `f32` scalar value.
    #[must_use]
    pub const fn from_f32(v: f32) -> Self {
        Self::F32Bits(canonicalize_f32_bits(v))
    }

    /// Extracts an `i64` integer value if this scalar is an integer within `i64`.
    #[must_use]
    pub fn as_i64(self) -> Option<i64> {
        match self {
            Self::Int(n) => Some(n),
            Self::UInt(n) => i64::try_from(n).ok(),
            Self::Bool(_) | Self::F64Bits(_) | Self::F32Bits(_) => None,
        }
    }
}

/// Named field entry inside a parsed struct node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParsedField {
    /// Interned field name (interned in [`ParsedDocument::interner`]).
    pub name: SymId,
    /// Value handle stored in [`ParsedDocument::nodes`].
    pub value: ParsedValueId,
}

/// Single parsed value node stored in flat arena [`ParsedDocument`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParsedNode {
    /// Struct grammar instance (`struct T grammar { ... }`).
    Struct {
        /// Rule name symbol in `ParsedDocument::interner`.
        rule: SymId,
        /// Chosen top-level alternative index (`0` when non-choice).
        alt_index: u32,
        /// Start offset into `ParsedDocument::fields`.
        fields_start: u32,
        /// Number of captured fields.
        fields_len: u32,
    },
    /// Union wrapper (`type U = A | B;`) tagging which member rule matched.
    Union {
        /// Union rule name symbol.
        rule: SymId,
        /// Matched alternative index (`0..k`).
        alt_index: u32,
        /// Inner matched value handle.
        inner: ParsedValueId,
    },
    /// Exact token match (`type T = Utf8String matching grammar { ... };`).
    Token {
        /// Token rule name symbol (or synthetic literal capture symbol).
        rule: SymId,
        /// Start byte offset into `ParsedDocument::text_pool`.
        text_start: u32,
        /// Byte length inside `ParsedDocument::text_pool`.
        text_len: u32,
    },
    /// Repeated sequence (`*`, `+`, `sep`, or `length(f)`).
    List {
        /// Start offset into `ParsedDocument::items`.
        items_start: u32,
        /// Number of elements.
        items_len: u32,
    },
    /// Optional value (`p?`): `Some(id)` or `None` (`#none`).
    Optional(Option<ParsedValueId>),
    /// Scalar leaf value (`int`, `f64`, `f32`, `bool`, `u8`..`u64`, `i8`..`i64`).
    Scalar(ScalarValue),
    /// Raw binary byte slice (e.g. `terminated(byte)` payload).
    Bytes {
        /// Start offset into `ParsedDocument::byte_pool`.
        bytes_start: u32,
        /// Length in bytes.
        bytes_len: u32,
    },
}

/// Flat-arena parsed document owning all nodes with zero recursive heap trees.
///
/// Safe to construct, inspect, compare, serialize, and drop at arbitrary nesting
/// depth (`10,000+` levels) using `O(N)` heap space and `O(1)` Rust call stack.
#[derive(Clone, Debug)]
pub struct ParsedDocument {
    /// Symbol interner for rule and field names.
    pub interner: Interner,
    /// Root rule name.
    pub root_rule: SymId,
    /// Root value handle.
    pub root: ParsedValueId,
    /// Flat node arena.
    pub nodes: Vec<ParsedNode>,
    /// Flat struct field pool.
    pub fields: Vec<ParsedField>,
    /// Flat list item pool.
    pub items: Vec<ParsedValueId>,
    /// Flat UTF-8 text pool for token slices.
    pub text_pool: String,
    /// Flat raw byte pool for binary byte slices.
    pub byte_pool: Vec<u8>,
}

impl ParsedDocument {
    /// Returns the node for `id`.
    #[must_use]
    pub fn node(&self, id: ParsedValueId) -> Option<ParsedNode> {
        self.nodes.get(id.0 as usize).copied()
    }

    /// Resolves a symbol stored in this document.
    #[must_use]
    pub fn sym_str(&self, sym: SymId) -> &str {
        self.interner.resolve(sym).unwrap_or("")
    }

    /// Returns the fields of a `ParsedNode::Struct`.
    #[must_use]
    pub fn struct_fields(&self, id: ParsedValueId) -> &[ParsedField] {
        match self.node(id) {
            Some(ParsedNode::Struct {
                fields_start,
                fields_len,
                ..
            }) => {
                let s = fields_start as usize;
                let e = s.saturating_add(fields_len as usize);
                self.fields.get(s..e).unwrap_or(&[])
            }
            _ => &[],
        }
    }

    /// Looks up a named field on a `ParsedNode::Struct` by name.
    #[must_use]
    pub fn field_by_name(&self, id: ParsedValueId, name: &str) -> Option<ParsedValueId> {
        let sym = self.interner.get(name)?;
        self.struct_fields(id)
            .iter()
            .find(|f| f.name == sym)
            .map(|f| f.value)
    }

    /// Returns the elements of a `ParsedNode::List`.
    #[must_use]
    pub fn list_items(&self, id: ParsedValueId) -> &[ParsedValueId] {
        match self.node(id) {
            Some(ParsedNode::List {
                items_start,
                items_len,
            }) => {
                let s = items_start as usize;
                let e = s.saturating_add(items_len as usize);
                self.items.get(s..e).unwrap_or(&[])
            }
            _ => &[],
        }
    }

    /// Returns the UTF-8 text slice of a `ParsedNode::Token`.
    #[must_use]
    pub fn token_text(&self, id: ParsedValueId) -> Option<&str> {
        match self.node(id) {
            Some(ParsedNode::Token {
                text_start,
                text_len,
                ..
            }) => {
                let s = text_start as usize;
                let e = s.saturating_add(text_len as usize);
                self.text_pool.get(s..e)
            }
            _ => None,
        }
    }

    /// Returns the raw byte slice of a `ParsedNode::Bytes`.
    #[must_use]
    pub fn byte_slice(&self, id: ParsedValueId) -> Option<&[u8]> {
        match self.node(id) {
            Some(ParsedNode::Bytes {
                bytes_start,
                bytes_len,
            }) => {
                let s = bytes_start as usize;
                let e = s.saturating_add(bytes_len as usize);
                self.byte_pool.get(s..e)
            }
            _ => None,
        }
    }

    /// Returns the total number of arena nodes allocated in this document.
    #[must_use]
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }
}

/// Strictly iterative `O(N)` structural equality between two [`ParsedDocument`]s.
///
/// Compares rule names, field names, branch indices, token text, byte slices,
/// and canonicalized scalar values (including bitwise canonical NaN and `-0.0`
/// vs `+0.0`) independent of arena allocation order or interner symbol numbering.
#[must_use]
pub fn documents_equal(lhs: &ParsedDocument, rhs: &ParsedDocument) -> bool {
    if lhs.sym_str(lhs.root_rule) != rhs.sym_str(rhs.root_rule) {
        return false;
    }
    let mut stack = vec![(lhs.root, rhs.root)];
    while let Some((lid, rid)) = stack.pop() {
        let (Some(ln), Some(rn)) = (lhs.node(lid), rhs.node(rid)) else {
            return false;
        };
        if !compare_nodes(lhs, rhs, ln, rn, &mut stack) {
            return false;
        }
    }
    true
}

fn compare_nodes(
    lhs: &ParsedDocument,
    rhs: &ParsedDocument,
    ln: ParsedNode,
    rn: ParsedNode,
    stack: &mut Vec<(ParsedValueId, ParsedValueId)>,
) -> bool {
    match (ln, rn) {
        (ParsedNode::Struct { .. }, ParsedNode::Struct { .. }) => {
            compare_struct_nodes(lhs, rhs, ln, rn, stack)
        }
        (
            ParsedNode::Union {
                rule: lr,
                alt_index: la,
                inner: li,
            },
            ParsedNode::Union {
                rule: rr,
                alt_index: ra,
                inner: ri,
            },
        ) => {
            if lhs.sym_str(lr) != rhs.sym_str(rr) || la != ra {
                return false;
            }
            stack.push((li, ri));
            true
        }
        (ParsedNode::Token { .. }, ParsedNode::Token { .. }) => {
            compare_token_nodes(lhs, rhs, ln, rn)
        }
        (
            ParsedNode::List {
                items_start: ls,
                items_len: ll,
            },
            ParsedNode::List {
                items_start: rs,
                items_len: rl,
            },
        ) => compare_lists(lhs, rhs, (ls, ll), (rs, rl), stack),
        (ParsedNode::Optional(a), ParsedNode::Optional(b)) => match (a, b) {
            (Some(x), Some(y)) => {
                stack.push((x, y));
                true
            }
            (None, None) => true,
            _ => false,
        },
        (ParsedNode::Scalar(a), ParsedNode::Scalar(b)) => a == b,
        (
            ParsedNode::Bytes {
                bytes_start: ls,
                bytes_len: ll,
            },
            ParsedNode::Bytes {
                bytes_start: rs,
                bytes_len: rl,
            },
        ) => {
            let le = (ls as usize).saturating_add(ll as usize);
            let re = (rs as usize).saturating_add(rl as usize);
            match (
                lhs.byte_pool.get(ls as usize..le),
                rhs.byte_pool.get(rs as usize..re),
            ) {
                (Some(a), Some(b)) => a == b,
                _ => false,
            }
        }
        _ => false,
    }
}

fn compare_struct_nodes(
    lhs: &ParsedDocument,
    rhs: &ParsedDocument,
    ln: ParsedNode,
    rn: ParsedNode,
    stack: &mut Vec<(ParsedValueId, ParsedValueId)>,
) -> bool {
    let (
        ParsedNode::Struct {
            rule: lr,
            alt_index: la,
            fields_start: lfs,
            fields_len: lfl,
        },
        ParsedNode::Struct {
            rule: rr,
            alt_index: ra,
            fields_start: rfs,
            fields_len: rfl,
        },
    ) = (ln, rn)
    else {
        return false;
    };
    if lhs.sym_str(lr) != rhs.sym_str(rr) || la != ra || lfl != rfl {
        return false;
    }
    let lfe = (lfs as usize).saturating_add(lfl as usize);
    let rfe = (rfs as usize).saturating_add(rfl as usize);
    let (Some(lf), Some(rf)) = (
        lhs.fields.get(lfs as usize..lfe),
        rhs.fields.get(rfs as usize..rfe),
    ) else {
        return false;
    };
    for (a, b) in lf.iter().zip(rf.iter()).rev() {
        if lhs.sym_str(a.name) != rhs.sym_str(b.name) {
            return false;
        }
        stack.push((a.value, b.value));
    }
    true
}

fn compare_token_nodes(
    lhs: &ParsedDocument,
    rhs: &ParsedDocument,
    ln: ParsedNode,
    rn: ParsedNode,
) -> bool {
    let (
        ParsedNode::Token {
            rule: lr,
            text_start: ls,
            text_len: ll,
        },
        ParsedNode::Token {
            rule: rr,
            text_start: rs,
            text_len: rl,
        },
    ) = (ln, rn)
    else {
        return false;
    };
    let le = (ls as usize).saturating_add(ll as usize);
    let re = (rs as usize).saturating_add(rl as usize);
    lhs.sym_str(lr) == rhs.sym_str(rr)
        && match (
            lhs.text_pool.get(ls as usize..le),
            rhs.text_pool.get(rs as usize..re),
        ) {
            (Some(a), Some(b)) => a == b,
            _ => false,
        }
}

fn compare_lists(
    lhs: &ParsedDocument,
    rhs: &ParsedDocument,
    l: (u32, u32),
    r: (u32, u32),
    stack: &mut Vec<(ParsedValueId, ParsedValueId)>,
) -> bool {
    if l.1 != r.1 {
        return false;
    }
    let le = (l.0 as usize).saturating_add(l.1 as usize);
    let re = (r.0 as usize).saturating_add(r.1 as usize);
    let (Some(li), Some(ri)) = (
        lhs.items.get(l.0 as usize..le),
        rhs.items.get(r.0 as usize..re),
    ) else {
        return false;
    };
    for (&a, &b) in li.iter().zip(ri.iter()).rev() {
        stack.push((a, b));
    }
    true
}

/// One parsed or recovered record inside a multi-record stream (`parse_text_recovering`).
#[derive(Clone, Debug)]
pub struct RecoveredRecord {
    /// 0-based record index in the input stream.
    pub index: usize,
    /// Starting byte offset of this record in the full input stream.
    pub stream_byte_offset: usize,
    /// Parsed document on success, or structured `#syntaxError(pos:, expected:, open:)` on failure.
    pub outcome: Result<ParsedDocument, GrammarSyntaxError>,
}

/// Aggregate result of linear-time stream error recovery (`parse_text_recovering`).
#[derive(Clone, Debug)]
pub struct RecoveredBatch {
    /// Per-record outcomes in stream order.
    pub records: Vec<RecoveredRecord>,
    /// Number of records parsed cleanly.
    pub ok_count: usize,
    /// Number of malformed records recovered past.
    pub error_count: usize,
}
