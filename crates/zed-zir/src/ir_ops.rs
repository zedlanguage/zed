//! Constant literals, primitive operations, and RVSDG node opcodes.

use zed_intern::SymId;
use zed_num::{CanonF32, CanonF64, Int, Rat};

use crate::ir::{ConstId, FuncId, IdSpan, RegionId};

/// Constant literal payload pooled in [`crate::ZirModule::consts`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstVal {
    /// Unit literal `()`.
    Unit,
    /// Boolean literal.
    Bool(bool),
    /// Exact arbitrary-precision integer literal.
    Int(Int),
    /// Exact canonical rational literal.
    Rat(Rat),
    /// Canonical IEEE 754 `f64` literal.
    F64(CanonF64),
    /// Canonical IEEE 754 `f32` literal.
    F32(CanonF32),
    /// UTF-8 string literal (`Utf8String`).
    Str(String),
    /// Raw byte sequence literal (`Bytes`).
    Bytes(Vec<u8>),
    /// Interned atom literal (`#name`).
    Atom(SymId),
}

/// Input arity specification for a [`PrimOp`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrimArity {
    /// Exact required number of inputs.
    Exact(usize),
    /// Minimum required number of inputs (variadic).
    AtLeast(usize),
}

impl PrimArity {
    /// Returns `true` when `got` satisfies this arity requirement.
    #[must_use]
    pub const fn matches(self, got: usize) -> bool {
        match self {
            Self::Exact(n) => got == n,
            Self::AtLeast(min) => got >= min,
        }
    }

    /// Returns the nominal expected input count for diagnostics.
    #[must_use]
    pub const fn expected_count(self) -> usize {
        match self {
            Self::Exact(n) | Self::AtLeast(n) => n,
        }
    }
}

/// Primitive scalar, aggregate, and atom-payload operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PrimOp {
    /// Addition (`a + b`).
    Add,
    /// Subtraction (`a - b`).
    Sub,
    /// Multiplication (`a * b`).
    Mul,
    /// Division (`a / b`).
    Div,
    /// Remainder / modulo (`a % b`).
    Mod,
    /// Unary negation (`-a`).
    Neg,
    /// Absolute value (`|a|`).
    Abs,
    /// Exponentiation (`a ^ b`).
    Pow,
    /// Equality comparison (`a == b`).
    Eq,
    /// Inequality comparison (`a != b`).
    Ne,
    /// Less-than comparison (`a < b`).
    Lt,
    /// Less-or-equal comparison (`a <= b`).
    Le,
    /// Greater-than comparison (`a > b`).
    Gt,
    /// Greater-or-equal comparison (`a >= b`).
    Ge,
    /// Logical conjunction (`a && b`).
    And,
    /// Logical disjunction (`a || b`).
    Or,
    /// Logical negation (`!a`).
    Not,
    /// Logical exclusive-or (`a xor b`).
    Xor,
    /// Bitwise AND (`a & b`).
    BitAnd,
    /// Bitwise OR (`a | b`).
    BitOr,
    /// Bitwise XOR (`a ^ b`).
    BitXor,
    /// Bitwise NOT (`~a`).
    BitNot,
    /// Bitwise left shift (`a << b`).
    Shl,
    /// Bitwise right shift (`a >> b`).
    Shr,
    /// Tuple construction from `0..` operands.
    TupleMake,
    /// Tuple projection at compile-time field index.
    TupleGet(u32),
    /// Array construction from `0..` elements.
    ArrayMake,
    /// Array element indexing `(array, index)`.
    ArrayGet,
    /// Array element count `(array)`.
    ArrayLen,
    /// Array slice `(array, start, end)`.
    ArraySlice,
    /// Attaches one or more payload values to failure/tag atom `#sym`.
    AtomWrap(SymId),
    /// Extracts the tag atom from an atom-wrapped value.
    AtomTag,
    /// Extracts the payload from an atom-wrapped value.
    AtomPayload,
    /// Tests whether a value carries atom `#sym`.
    AtomIs(SymId),
    /// Tests whether a value is any bare or payload-carrying atom (`#_`).
    IsAnyAtom,
    /// Structural record construction from alternating `(Const(Atom(field)), value)` pairs.
    RecordMake,
    /// Structural record field projection `(record) -> field_value`.
    RecordGet(SymId),
    /// Functional structural record update `(record, new_value) -> updated_record`.
    RecordWith(SymId),
}

impl PrimOp {
    /// Returns the input arity rule for this primitive operation.
    #[must_use]
    pub const fn arity(self) -> PrimArity {
        match self {
            Self::Neg
            | Self::Abs
            | Self::Not
            | Self::BitNot
            | Self::TupleGet(_)
            | Self::ArrayLen
            | Self::AtomTag
            | Self::AtomPayload
            | Self::AtomIs(_)
            | Self::IsAnyAtom
            | Self::RecordGet(_) => PrimArity::Exact(1),
            Self::Add
            | Self::Sub
            | Self::Mul
            | Self::Div
            | Self::Mod
            | Self::Pow
            | Self::Eq
            | Self::Ne
            | Self::Lt
            | Self::Le
            | Self::Gt
            | Self::Ge
            | Self::And
            | Self::Or
            | Self::Xor
            | Self::BitAnd
            | Self::BitOr
            | Self::BitXor
            | Self::Shl
            | Self::Shr
            | Self::ArrayGet
            | Self::RecordWith(_) => PrimArity::Exact(2),
            Self::ArraySlice => PrimArity::Exact(3),
            Self::TupleMake | Self::ArrayMake | Self::RecordMake => PrimArity::AtLeast(0),
            Self::AtomWrap(_) => PrimArity::AtLeast(1),
        }
    }
}

/// Port interaction kind on [`NodeKind::PortCall`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PortOp {
    /// Read one value from a port: `(state_in) -> (value, state_out)`.
    Read,
    /// Push one value to a port: `(state_in, value) -> (state_out)`.
    Push,
    /// Synchronize/exchange on a port: `(state_in, args...) -> (state_out, results...)`.
    Sync,
}

/// Call target for [`NodeKind::Apply`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ApplyTarget {
    /// Direct call to a statically known top-level [`FuncId`].
    Direct(FuncId),
    /// Indirect call through a closure value supplied as `inputs[0]`.
    Indirect,
}

/// Single failure-atom handler arm in an [`NodeKind::ElseHandle`] node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ElseArm {
    /// Failure atom matched by this arm (`#atom`).
    pub atom: SymId,
    /// Handler region executed when `atom` is raised.
    pub handler: RegionId,
}

/// RVSDG node opcode and compact `Copy` structural metadata.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NodeKind {
    /// Constant literal reference into [`crate::ZirModule::consts`].
    Const(ConstId),
    /// Primitive operation.
    Prim(PrimOp),
    /// Closure / nested function value owning `body`.
    Lambda {
        /// Body region (`RegionKind::Lambda`).
        body: RegionId,
        /// Number of call parameters (excluding captured environment inputs).
        param_count: u32,
        /// Number of return results produced by `body`.
        result_count: u32,
    },
    /// Function or closure application.
    Apply {
        /// Direct function handle or indirect closure dispatch.
        target: ApplyTarget,
    },
    /// Structured multi-way conditional/match branch owning regions in `region_pool[branches]`.
    Gamma {
        /// Slice of branch [`RegionId`]s in [`crate::ZirModule::region_pool`].
        branches: IdSpan,
    },
    /// Structured tail-controlled loop owning `body` (`RegionKind::ThetaBody`).
    Theta {
        /// Loop body region whose results are `(continue_pred, next_carried...)`.
        body: RegionId,
    },
    /// Failure-atom handler (`body else #atom -> handler | _ -> default`).
    ElseHandle {
        /// Guarded body region (`RegionKind::ElseBody`).
        body: RegionId,
        /// Slice of [`ElseArm`]s in [`crate::ZirModule::else_arm_pool`].
        arms: IdSpan,
        /// Optional fallback handler region (`RegionKind::ElseHandler`).
        default_arm: Option<RegionId>,
    },
    /// Ordered effectful call on a named port.
    PortCall {
        /// Interned port name.
        port: SymId,
        /// Port operation kind (`Read`, `Push`, `Sync`).
        op: PortOp,
    },
    /// Explicit parameter load referencing `enclosing_region.params[index]`.
    LoadParam {
        /// Zero-based parameter slot in the enclosing region.
        index: u32,
    },
    /// Explicit region return node forwarding region results.
    Return,
}
