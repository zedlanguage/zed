//! Canonical dynamic runtime type-test ZIR descriptors (`ZEDTY\x01\x00\x00`)
//! for `x is [not] T` and `match` `is` patterns (`R1-07b/lower-expr`).
//!
//! Encoded inside `Unit`-typed `ConstVal::Bytes` passed as input `0` to
//! `PrimOp::RangeContains` (mirroring [`crate::interval_set::TestIntervalSetSpec`]),
//! preserving lossless binary/text codecs, α-invariant BLAKE3 hashing, zero RC
//! overhead on the descriptor constant, and standalone `< 1 MB` AOT support.

#![forbid(unsafe_code)]

use crate::facts::ZirType;
use crate::ir::{ConstVal, NodeKind, ValueId, ValueOrigin, ZirModule};

/// 8-byte domain-separated magic prefix identifying a dynamic [`TypeTestSpec`]
/// stored inside a `Unit`-typed `ConstVal::Bytes`.
pub const TYPE_TEST_SPEC_MAGIC: &[u8; 8] = b"ZEDTY\x01\x00\x00";

/// Primitive or compound value carrier tested at runtime.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TypeTestCarrier {
    /// Unit `()`.
    Unit = 0,
    /// Boolean `bool`.
    Bool = 1,
    /// Unbounded integer `int` (inline `i64` or `BigInt`).
    Int = 2,
    /// Exact rational `rat`.
    Rat = 3,
    /// Floating-point scalar (`f64`/`f32`/`f16`/`bf16`).
    Float = 4,
    /// Immutable UTF-8 string `Utf8String`.
    Utf8String = 5,
    /// Immutable byte sequence `Bytes`.
    Bytes = 6,
    /// Indexed sequence / persistent array `[T]`.
    Array = 7,
    /// Persistent set `Set(T)`.
    Set = 8,
    /// Persistent finite map `Map(K, V)`.
    Map = 9,
    /// Integer range `Range(int)`.
    Range = 10,
    /// Canonical `IntervalSet`.
    IntervalSet = 11,
    /// Structural record `{ ... }`.
    Record = 12,
    /// Positional tuple `( ... )`.
    Tuple = 13,
    /// First-class closure/function.
    Fn = 14,
    /// Any bare or payload-carrying atom `#_`.
    AnyAtom = 15,
    /// Universal type `any`.
    Any = 16,
    /// Empty type `never`.
    Never = 17,
}

impl TypeTestCarrier {
    /// Decodes a wire carrier tag byte.
    #[must_use]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Unit),
            1 => Some(Self::Bool),
            2 => Some(Self::Int),
            3 => Some(Self::Rat),
            4 => Some(Self::Float),
            5 => Some(Self::Utf8String),
            6 => Some(Self::Bytes),
            7 => Some(Self::Array),
            8 => Some(Self::Set),
            9 => Some(Self::Map),
            10 => Some(Self::Range),
            11 => Some(Self::IntervalSet),
            12 => Some(Self::Record),
            13 => Some(Self::Tuple),
            14 => Some(Self::Fn),
            15 => Some(Self::AnyAtom),
            16 => Some(Self::Any),
            17 => Some(Self::Never),
            _ => None,
        }
    }
}

/// Flat arena predicate node inside [`TypeTestSpec`] (zero recursive pointers).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TypeTestNode {
    /// Runtime value carrier discriminant check.
    Carrier(TypeTestCarrier),
    /// Exact boolean literal check (`true` / `false`).
    BoolLit(bool),
    /// Integer carrier plus optional inclusive `i64` lower/upper bounds.
    IntBound {
        /// Optional inclusive lower bound.
        lo: Option<i64>,
        /// Optional inclusive upper bound.
        hi: Option<i64>,
    },
    /// Integer carrier plus Euclidean residue check `x mod modulus == rem`.
    IntMod {
        /// Strictly positive modulus (`>= 1`).
        modulus: i64,
        /// Canonical residue (`0 <= rem < modulus`).
        rem: i64,
    },
    /// Integer carrier plus sorted disjoint closed `i64` interval membership.
    IntSet(Vec<(i64, i64)>),
    /// Floating-point carrier plus optional IEEE 754 `totalOrder` bounds and NaN flag.
    FloatBound {
        /// Optional inclusive lower bound bits (`f64::to_bits`).
        lo_bits: Option<u64>,
        /// Optional inclusive upper bound bits (`f64::to_bits`).
        hi_bits: Option<u64>,
        /// Whether `NaN` values satisfy this test.
        may_nan: bool,
    },
    /// Bare or payload atom carrying interned tag `SymId(u32)`.
    AtomTag(u32),
    /// Bare atom carrying tag `SymId(u32)` with zero payload elements.
    AtomBare(u32),
    /// Payload-carrying atom `#tag(payload)` matching child node `payload`.
    AtomPayload {
        /// Interned atom tag symbol id.
        tag: u32,
        /// Child [`TypeTestNode`] index testing the payload.
        payload: u32,
    },
    /// Positional tuple of exact arity with per-slot child predicate indices.
    Tuple(Vec<u32>),
    /// Structural record check (sorted `(field_sym, node_idx)` pairs).
    Record {
        /// Sorted `(field_sym, predicate_node_idx)` requirements.
        fields: Vec<(u32, u32)>,
        /// `true` for open width-subtyped records; `false` for exact closed records.
        open: bool,
    },
    /// Array/PVec/PamSeq check where every element satisfies `nodes[elem]`.
    Array(u32),
    /// Disjunction: matches iff at least one child node matches.
    Union(Vec<u32>),
    /// Conjunction: matches iff every child node matches.
    Inter(Vec<u32>),
    /// Logical negation of child node.
    Not(u32),
}

/// Self-contained iterative runtime type-test descriptor.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypeTestSpec {
    /// When `true`, negates the final boolean outcome (`x is not T`).
    pub negated: bool,
    /// Root node index in [`Self::nodes`].
    pub root: u32,
    /// Flat node arena (all child indices `< nodes.len()`).
    pub nodes: Vec<TypeTestNode>,
}

impl TypeTestSpec {
    /// Builds a single-node carrier type-test descriptor.
    #[must_use]
    pub fn carrier(carrier: TypeTestCarrier, negated: bool) -> Self {
        Self {
            negated,
            root: 0,
            nodes: vec![TypeTestNode::Carrier(carrier)],
        }
    }

    /// Serializes `self` into the canonical `ZEDTY\x01\x00\x00` little-endian binary format.
    #[must_use]
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(17 + self.nodes.len() * 8);
        out.extend_from_slice(TYPE_TEST_SPEC_MAGIC);
        out.push(u8::from(self.negated));
        out.extend_from_slice(&self.root.to_le_bytes());
        let count = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX);
        out.extend_from_slice(&count.to_le_bytes());
        for node in &self.nodes {
            encode_node(node, &mut out);
        }
        out
    }

    /// Decodes a canonical `ZEDTY\x01\x00\x00` byte slice, validating all bounds
    /// and acyclic/in-range child indices strictly iteratively.
    #[must_use]
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 17 || &bytes[..8] != TYPE_TEST_SPEC_MAGIC {
            return None;
        }
        let negated = (bytes[8] & 1) != 0;
        let root = u32::from_le_bytes([bytes[9], bytes[10], bytes[11], bytes[12]]);
        let count = u32::from_le_bytes([bytes[13], bytes[14], bytes[15], bytes[16]]) as usize;
        if count == 0
            || (root as usize) >= count
            || bytes.len().saturating_sub(17) < count.checked_mul(2)?
        {
            return None;
        }
        let mut cur = 17usize;
        let mut nodes = Vec::with_capacity(count);
        for _ in 0..count {
            nodes.push(decode_node(bytes, &mut cur, count)?);
        }
        if cur != bytes.len() {
            return None;
        }
        Some(Self {
            negated,
            root,
            nodes,
        })
    }
}

fn encode_node(node: &TypeTestNode, out: &mut Vec<u8>) {
    match node {
        TypeTestNode::Carrier(c) => {
            out.push(0);
            out.push(*c as u8);
        }
        TypeTestNode::BoolLit(b) => {
            out.push(1);
            out.push(u8::from(*b));
        }
        TypeTestNode::IntBound { lo, hi } => {
            out.push(2);
            let flags = u8::from(lo.is_some()) | (u8::from(hi.is_some()) << 1);
            out.push(flags);
            out.extend_from_slice(&lo.unwrap_or(0).to_le_bytes());
            out.extend_from_slice(&hi.unwrap_or(0).to_le_bytes());
        }
        TypeTestNode::IntMod { modulus, rem } => {
            out.push(3);
            out.extend_from_slice(&modulus.to_le_bytes());
            out.extend_from_slice(&rem.to_le_bytes());
        }
        TypeTestNode::IntSet(ivs) => {
            out.push(4);
            let n = u32::try_from(ivs.len()).unwrap_or(u32::MAX);
            out.extend_from_slice(&n.to_le_bytes());
            for &(lo, hi) in ivs {
                out.extend_from_slice(&lo.to_le_bytes());
                out.extend_from_slice(&hi.to_le_bytes());
            }
        }
        TypeTestNode::FloatBound {
            lo_bits,
            hi_bits,
            may_nan,
        } => {
            out.push(5);
            let flags = u8::from(lo_bits.is_some())
                | (u8::from(hi_bits.is_some()) << 1)
                | (u8::from(*may_nan) << 2);
            out.push(flags);
            out.extend_from_slice(&lo_bits.unwrap_or(0).to_le_bytes());
            out.extend_from_slice(&hi_bits.unwrap_or(0).to_le_bytes());
        }
        TypeTestNode::AtomTag(sym) => {
            out.push(6);
            out.extend_from_slice(&sym.to_le_bytes());
        }
        TypeTestNode::AtomBare(sym) => {
            out.push(7);
            out.extend_from_slice(&sym.to_le_bytes());
        }
        TypeTestNode::AtomPayload { tag, payload } => {
            out.push(8);
            out.extend_from_slice(&tag.to_le_bytes());
            out.extend_from_slice(&payload.to_le_bytes());
        }
        TypeTestNode::Tuple(xs) => encode_u32_list(9, xs, out),
        TypeTestNode::Record { fields, open } => {
            out.push(10);
            out.push(u8::from(*open));
            let n = u32::try_from(fields.len()).unwrap_or(u32::MAX);
            out.extend_from_slice(&n.to_le_bytes());
            for &(k, v) in fields {
                out.extend_from_slice(&k.to_le_bytes());
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
        TypeTestNode::Array(elem) => {
            out.push(11);
            out.extend_from_slice(&elem.to_le_bytes());
        }
        TypeTestNode::Union(xs) => encode_u32_list(12, xs, out),
        TypeTestNode::Inter(xs) => encode_u32_list(13, xs, out),
        TypeTestNode::Not(inner) => {
            out.push(14);
            out.extend_from_slice(&inner.to_le_bytes());
        }
    }
}

fn encode_u32_list(tag: u8, xs: &[u32], out: &mut Vec<u8>) {
    out.push(tag);
    let n = u32::try_from(xs.len()).unwrap_or(u32::MAX);
    out.extend_from_slice(&n.to_le_bytes());
    for &x in xs {
        out.extend_from_slice(&x.to_le_bytes());
    }
}

fn read_u8(bytes: &[u8], cur: &mut usize) -> Option<u8> {
    let b = *bytes.get(*cur)?;
    *cur += 1;
    Some(b)
}

fn read_u32(bytes: &[u8], cur: &mut usize) -> Option<u32> {
    let end = cur.checked_add(4)?;
    let arr: [u8; 4] = bytes.get(*cur..end)?.try_into().ok()?;
    *cur = end;
    Some(u32::from_le_bytes(arr))
}

fn read_i64(bytes: &[u8], cur: &mut usize) -> Option<i64> {
    let end = cur.checked_add(8)?;
    let arr: [u8; 8] = bytes.get(*cur..end)?.try_into().ok()?;
    *cur = end;
    Some(i64::from_le_bytes(arr))
}

fn read_u64(bytes: &[u8], cur: &mut usize) -> Option<u64> {
    let end = cur.checked_add(8)?;
    let arr: [u8; 8] = bytes.get(*cur..end)?.try_into().ok()?;
    *cur = end;
    Some(u64::from_le_bytes(arr))
}

fn read_child(bytes: &[u8], cur: &mut usize, count: usize) -> Option<u32> {
    let idx = read_u32(bytes, cur)?;
    ((idx as usize) < count).then_some(idx)
}

fn read_child_list(bytes: &[u8], cur: &mut usize, count: usize) -> Option<Vec<u32>> {
    let len = read_u32(bytes, cur)? as usize;
    if bytes.len().saturating_sub(*cur) < len.checked_mul(4)? {
        return None;
    }
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        out.push(read_child(bytes, cur, count)?);
    }
    Some(out)
}

fn decode_node(bytes: &[u8], cur: &mut usize, count: usize) -> Option<TypeTestNode> {
    match read_u8(bytes, cur)? {
        0 => Some(TypeTestNode::Carrier(TypeTestCarrier::from_u8(read_u8(
            bytes, cur,
        )?)?)),
        1 => Some(TypeTestNode::BoolLit(read_u8(bytes, cur)? != 0)),
        2 => {
            let flags = read_u8(bytes, cur)?;
            let lo = read_i64(bytes, cur)?;
            let hi = read_i64(bytes, cur)?;
            Some(TypeTestNode::IntBound {
                lo: ((flags & 1) != 0).then_some(lo),
                hi: ((flags & 2) != 0).then_some(hi),
            })
        }
        3 => {
            let modulus = read_i64(bytes, cur)?;
            let rem = read_i64(bytes, cur)?;
            (modulus > 0 && rem >= 0 && rem < modulus)
                .then_some(TypeTestNode::IntMod { modulus, rem })
        }
        4 => {
            let len = read_u32(bytes, cur)? as usize;
            if bytes.len().saturating_sub(*cur) < len.checked_mul(16)? {
                return None;
            }
            let mut ivs = Vec::with_capacity(len);
            for _ in 0..len {
                let lo = read_i64(bytes, cur)?;
                let hi = read_i64(bytes, cur)?;
                if lo > hi {
                    return None;
                }
                ivs.push((lo, hi));
            }
            Some(TypeTestNode::IntSet(ivs))
        }
        5 => {
            let flags = read_u8(bytes, cur)?;
            let lo = read_u64(bytes, cur)?;
            let hi = read_u64(bytes, cur)?;
            Some(TypeTestNode::FloatBound {
                lo_bits: ((flags & 1) != 0).then_some(lo),
                hi_bits: ((flags & 2) != 0).then_some(hi),
                may_nan: (flags & 4) != 0,
            })
        }
        6 => Some(TypeTestNode::AtomTag(read_u32(bytes, cur)?)),
        7 => Some(TypeTestNode::AtomBare(read_u32(bytes, cur)?)),
        8 => Some(TypeTestNode::AtomPayload {
            tag: read_u32(bytes, cur)?,
            payload: read_child(bytes, cur, count)?,
        }),
        9 => Some(TypeTestNode::Tuple(read_child_list(bytes, cur, count)?)),
        10 => {
            let open = read_u8(bytes, cur)? != 0;
            let len = read_u32(bytes, cur)? as usize;
            if bytes.len().saturating_sub(*cur) < len.checked_mul(8)? {
                return None;
            }
            let mut fields = Vec::with_capacity(len);
            for _ in 0..len {
                let k = read_u32(bytes, cur)?;
                let v = read_child(bytes, cur, count)?;
                fields.push((k, v));
            }
            Some(TypeTestNode::Record { fields, open })
        }
        11 => Some(TypeTestNode::Array(read_child(bytes, cur, count)?)),
        12 => Some(TypeTestNode::Union(read_child_list(bytes, cur, count)?)),
        13 => Some(TypeTestNode::Inter(read_child_list(bytes, cur, count)?)),
        14 => Some(TypeTestNode::Not(read_child(bytes, cur, count)?)),
        _ => None,
    }
}

/// Returns `true` when `bytes` begins with [`TYPE_TEST_SPEC_MAGIC`].
#[inline]
#[must_use]
pub fn is_type_test_spec_bytes(bytes: &[u8]) -> bool {
    bytes.len() >= TYPE_TEST_SPEC_MAGIC.len() && &bytes[..8] == TYPE_TEST_SPEC_MAGIC
}

/// Returns the raw `ZEDTY\x01\x00\x00` bytes if `vid` is a `Unit`-typed
/// `ConstVal::Bytes` dynamic type-test descriptor inside `module`.
#[must_use]
pub fn type_test_spec_bytes(module: &ZirModule, vid: ValueId) -> Option<&[u8]> {
    if module.edge_fact(vid)?.ty != ZirType::Unit {
        return None;
    }
    let ValueOrigin::NodeOutput { node, index: 0 } = module.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(node)?.kind else {
        return None;
    };
    let ConstVal::Bytes(raw) = module.const_val(cid)? else {
        return None;
    };
    is_type_test_spec_bytes(raw).then_some(raw.as_slice())
}

/// Decodes a `Unit`-typed `ConstVal::Bytes` value `vid` into a [`TypeTestSpec`].
#[must_use]
pub fn decode_type_test_spec_value(module: &ZirModule, vid: ValueId) -> Option<TypeTestSpec> {
    TypeTestSpec::decode(type_test_spec_bytes(module, vid)?)
}
