//! Fail-closed layout and ABI error definitions for [`super::layout`] and
//! [`super::classify`].

#![forbid(unsafe_code)]

use thiserror::Error;

use super::target::CAbiTarget;
use super::types::{CPrim, CTypeId};

/// Fail-closed layout or ABI error returned by the C ABI solver.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum CLayoutError {
    /// Referenced [`CTypeId`] does not exist in the arena.
    #[error("unknown C type id `{0}`")]
    UnknownTypeId(CTypeId),
    /// Direct value cycle detected among composite C types.
    #[error("cyclic C value type `{name}` ({type_id}) has infinite size")]
    CycleDetected {
        /// Cycle entry type handle.
        type_id: CTypeId,
        /// Type name for diagnostics.
        name: String,
    },
    /// Opaque handle type used by value instead of behind `Ptr(T)`.
    #[error(
        "opaque foreign struct `{name}` cannot be laid out by value; pass behind `Ptr({name})`"
    )]
    OpaqueByValue {
        /// Opaque struct name.
        name: String,
    },
    /// `void` used as a concrete value, field, array element, or parameter.
    #[error("`void` has no value representation in `{context}`")]
    VoidValue {
        /// Enclosing declaration context.
        context: String,
    },
    /// Primitive not supported on the selected target ABI (e.g. `__int128` on Win64/ILP32).
    #[error(
        "primitive `{}` is not supported on target `{}`",
        prim.c_name(),
        target.name()
    )]
    UnsupportedPrimitive {
        /// Selected target ABI.
        target: CAbiTarget,
        /// Unsupported primitive.
        prim: CPrim,
    },
    /// `@align(n)` or `_Alignas(n)` is zero or not a power of two.
    #[error(
        "invalid alignment `{align}` in `{context}`: alignment must be a non-zero power of two"
    )]
    InvalidAlignment {
        /// Enclosing context.
        context: String,
        /// Rejected alignment value.
        align: u32,
    },
    /// `@packed(n)` or `#pragma pack(n)` is zero or not a power of two.
    #[error("invalid pack value `{pack}` in `{context}`: pack must be a non-zero power of two")]
    InvalidPack {
        /// Enclosing context.
        context: String,
        /// Rejected pack value.
        pack: u32,
    },
    /// Checked `u64` byte-size overflow while computing array or aggregate size.
    #[error("C layout byte size overflow in `{context}`")]
    SizeOverflow {
        /// Overflowing type or field context.
        context: String,
    },
    /// Checked `u64` offset overflow while laying out a struct field.
    #[error("C layout offset overflow at field `{field}`")]
    OffsetOverflow {
        /// Field name.
        field: String,
    },
    /// Explicit `with at(requested)` offset overlaps previously laid-out bytes.
    #[error(
        "field `{field}` explicit offset `{requested}` overlaps prior bytes ending at `{min_offset}`"
    )]
    ExplicitOffsetOverlap {
        /// Field name.
        field: String,
        /// Requested offset.
        requested: u64,
        /// Minimum non-overlapping offset.
        min_offset: u64,
    },
    /// Explicit `with at(offset)` violates effective field alignment.
    #[error(
        "field `{field}` explicit offset `{offset}` is not aligned to `{required_align}` bytes"
    )]
    ExplicitOffsetMisaligned {
        /// Field name.
        field: String,
        /// Requested offset.
        offset: u64,
        /// Required alignment in bytes.
        required_align: u64,
    },
    /// Invalid bit-field declaration (non-integer base, width 0, or width > base bits).
    #[error("invalid bit-field `{field}`: {reason}")]
    InvalidBitField {
        /// Field name.
        field: String,
        /// Detailed reason.
        reason: String,
    },
    /// Fixed C array has length `0`.
    #[error("zero-length C array is not permitted in `{context}`")]
    ZeroLengthArray {
        /// Enclosing context.
        context: String,
    },
    /// C union or tagged union has zero variants/members.
    #[error("C union `{name}` must declare at least one member")]
    EmptyUnion {
        /// Union name.
        name: String,
    },
    /// Enum or tagged-union discriminant uses a non-integer or unsupported primitive.
    #[error(
        "enum `{name}` requires a supported integer representation, found `{}`",
        prim.c_name()
    )]
    InvalidEnumRepr {
        /// Enum or tagged-union name.
        name: String,
        /// Rejected primitive.
        prim: CPrim,
    },
    /// Enum or tagged-union discriminant value overflows its underlying integer representation.
    #[error("discriminant `{variant} = {value}` does not fit in `{enum_name}`")]
    EnumValueOutOfRange {
        /// Enum or tagged-union name.
        enum_name: String,
        /// Variant name.
        variant: String,
        /// Out-of-range discriminant value.
        value: i128,
    },
    /// Duplicate field or variant identifier in the same composite type.
    #[error("duplicate member `{member}` in `{owner}`")]
    DuplicateMember {
        /// Enclosing struct, union, or enum name.
        owner: String,
        /// Duplicate member name.
        member: String,
    },
    /// Duplicate discriminant tag value inside a tagged union.
    #[error("duplicate discriminant tag `{tag}` in tagged union `{owner}`")]
    DuplicateDiscriminant {
        /// Tagged union name.
        owner: String,
        /// Colliding tag value.
        tag: i128,
    },
}
