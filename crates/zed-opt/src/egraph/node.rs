//! Flat-arena e-graph identifiers, canonical e-nodes, limits, and errors
//! (`R7-02a/egraph-core`).
//!
//! Associative-commutative operators are represented natively as flat
//! [`ENode::AcMulti`] multisets sorted by canonical [`EClassId`], preventing
//! exponential binary tree re-association blowups.

#![forbid(unsafe_code)]

use std::fmt;

use thiserror::Error;
use zed_ds::{DsError, Id};
use zed_num::{CanonF32, CanonF64, Int, Rat};

/// Compact `Copy` handle to an equivalence class inside an e-graph.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EClassId(pub u32);

impl Id for EClassId {
    #[inline]
    fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    #[inline]
    fn to_u32(self) -> u32 {
        self.0
    }
}

impl fmt::Display for EClassId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "e{}", self.0)
    }
}

/// Compact `Copy` handle to an interned e-node inside an e-graph arena.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ENodeId(pub u32);

impl Id for ENodeId {
    #[inline]
    fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    #[inline]
    fn to_u32(self) -> u32 {
        self.0
    }
}

impl fmt::Display for ENodeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "n{}", self.0)
    }
}

/// Unary operator tag for [`ENode::Unary`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum EUnaryOp {
    /// Arithmetic negation (`-x`).
    Neg = 1,
    /// Logical negation (`!x`).
    Not = 2,
    /// Bitwise complement (`~x`).
    BitNot = 3,
    /// Absolute value (`abs(x)`).
    Abs = 4,
    /// Natural exponential (`exp(x)`).
    Exp = 5,
    /// Natural logarithm (`log(x)`).
    Log = 6,
    /// Sine (`sin(x)`).
    Sin = 7,
    /// Cosine (`cos(x)`).
    Cos = 8,
    /// `@cryptosafe` return-wiping barrier that optimizer rewrites must never delete.
    Wipe = 9,
}

impl EUnaryOp {
    /// Returns the stable discriminant byte used for framed BLAKE3 hashing.
    #[must_use]
    pub const fn tag(self) -> u8 {
        self as u8
    }
}

/// Non-AC binary operator tag for [`ENode::Binary`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum EBinOp {
    /// Subtraction (`a - b`).
    Sub = 1,
    /// Division (`a / b` or `a div b`).
    Div = 2,
    /// Remainder / modulo (`a mod b`).
    Mod = 3,
    /// Exponentiation (`a ^ b`).
    Pow = 4,
    /// Bitwise left shift (`a << b`).
    Shl = 5,
    /// Bitwise right shift (`a >> b`).
    Shr = 6,
    /// Structural equality (`a == b`).
    Eq = 7,
    /// Structural inequality (`a != b`).
    Ne = 8,
    /// Strict less-than (`a < b`).
    Lt = 9,
    /// Less-than-or-equal (`a <= b`).
    Le = 10,
    /// Strict greater-than (`a > b`).
    Gt = 11,
    /// Greater-than-or-equal (`a >= b`).
    Ge = 12,
}

impl EBinOp {
    /// Returns the stable discriminant byte used for framed BLAKE3 hashing.
    #[must_use]
    pub const fn tag(self) -> u8 {
        self as u8
    }
}

/// Associative-commutative n-ary operator stored as a sorted multiset
/// ([`ENode::AcMulti`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum EAcOp {
    /// Addition (`+`).
    Add = 1,
    /// Multiplication (`*`).
    Mul = 2,
    /// Bitwise AND (`&`).
    BitAnd = 3,
    /// Bitwise OR (`|`).
    BitOr = 4,
    /// Bitwise XOR (`^`).
    BitXor = 5,
    /// Minimum (`min`).
    Min = 6,
    /// Maximum (`max`).
    Max = 7,
    /// Logical conjunction (`&&`).
    And = 8,
    /// Logical disjunction (`||`).
    Or = 9,
    /// Set union.
    SetUnion = 10,
    /// Set intersection.
    SetInter = 11,
}

impl EAcOp {
    /// Returns the stable discriminant byte used for framed BLAKE3 hashing.
    #[must_use]
    pub const fn tag(self) -> u8 {
        self as u8
    }
}

/// Canonical structural node stored inside a flat-arena e-graph.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ENode {
    /// Exact unbounded integer constant.
    ConstInt(Int),
    /// Exact canonical rational constant.
    ConstRat(Rat),
    /// Canonical IEEE 754 `f64` constant.
    ConstF64(CanonF64),
    /// Canonical IEEE 754 `f32` constant.
    ConstF32(CanonF32),
    /// Boolean literal constant.
    ConstBool(bool),
    /// Positional binder / variable index.
    Var(u32),
    /// Unary operator applied to one child e-class.
    Unary(EUnaryOp, EClassId),
    /// Non-AC binary operator applied to two ordered child e-classes.
    Binary(EBinOp, EClassId, EClassId),
    /// Associative-commutative operator over a canonically sorted multiset of children.
    AcMulti(EAcOp, Vec<EClassId>),
    /// `@cryptosafe` constant-time selection (`ctselect(cond, then_val, else_val)`).
    CtSelect {
        /// Selector condition e-class.
        cond: EClassId,
        /// Value chosen when `cond` holds.
        then_val: EClassId,
        /// Value chosen when `cond` does not hold.
        else_val: EClassId,
    },
    /// Extensible tagged n-ary operator for ZIR/domain-specific rewrites.
    Op {
        /// Stable operator discriminant.
        tag: u32,
        /// Ordered operand e-classes.
        args: Vec<EClassId>,
    },
}

impl ENode {
    /// Returns the stable variant tag used in framed BLAKE3 digests.
    #[must_use]
    pub const fn tag(&self) -> u8 {
        match self {
            Self::ConstInt(_) => 1,
            Self::ConstRat(_) => 2,
            Self::ConstF64(_) => 3,
            Self::ConstF32(_) => 4,
            Self::ConstBool(_) => 5,
            Self::Var(_) => 6,
            Self::Unary(_, _) => 7,
            Self::Binary(_, _, _) => 8,
            Self::AcMulti(_, _) => 9,
            Self::CtSelect { .. } => 10,
            Self::Op { .. } => 11,
        }
    }

    /// Returns `true` when this e-node is a `@cryptosafe` [`EUnaryOp::Wipe`] barrier.
    #[must_use]
    pub const fn is_wipe(&self) -> bool {
        matches!(self, Self::Unary(EUnaryOp::Wipe, _))
    }

    /// Returns the number of child e-class references held by this e-node.
    #[must_use]
    pub fn arity(&self) -> usize {
        match self {
            Self::ConstInt(_)
            | Self::ConstRat(_)
            | Self::ConstF64(_)
            | Self::ConstF32(_)
            | Self::ConstBool(_)
            | Self::Var(_) => 0,
            Self::Unary(_, _) => 1,
            Self::Binary(_, _, _) => 2,
            Self::CtSelect { .. } => 3,
            Self::AcMulti(_, args) | Self::Op { args, .. } => args.len(),
        }
    }

    /// Invokes `visit` once for every child [`EClassId`] in left-to-right order
    /// without allocating.
    pub fn for_each_child(&self, mut visit: impl FnMut(EClassId)) {
        match self {
            Self::ConstInt(_)
            | Self::ConstRat(_)
            | Self::ConstF64(_)
            | Self::ConstF32(_)
            | Self::ConstBool(_)
            | Self::Var(_) => {}
            Self::Unary(_, a) => visit(*a),
            Self::Binary(_, a, b) => {
                visit(*a);
                visit(*b);
            }
            Self::CtSelect {
                cond,
                then_val,
                else_val,
            } => {
                visit(*cond);
                visit(*then_val);
                visit(*else_val);
            }
            Self::AcMulti(_, args) | Self::Op { args, .. } => {
                for &arg in args {
                    visit(arg);
                }
            }
        }
    }

    /// Canonicalizes all child [`EClassId`]s in place through `resolve` and
    /// sorts [`ENode::AcMulti`] operands into ascending canonical order.
    pub fn canonicalize_with(&mut self, mut resolve: impl FnMut(EClassId) -> EClassId) {
        match self {
            Self::ConstInt(_)
            | Self::ConstRat(_)
            | Self::ConstF64(_)
            | Self::ConstF32(_)
            | Self::ConstBool(_)
            | Self::Var(_) => {}
            Self::Unary(_, a) => *a = resolve(*a),
            Self::Binary(_, a, b) => {
                *a = resolve(*a);
                *b = resolve(*b);
            }
            Self::CtSelect {
                cond,
                then_val,
                else_val,
            } => {
                *cond = resolve(*cond);
                *then_val = resolve(*then_val);
                *else_val = resolve(*else_val);
            }
            Self::AcMulti(_, args) => {
                for arg in args.iter_mut() {
                    *arg = resolve(*arg);
                }
                args.sort_unstable();
            }
            Self::Op { args, .. } => {
                for arg in args.iter_mut() {
                    *arg = resolve(*arg);
                }
            }
        }
    }

    /// Verifies that every child [`EClassId`] falls strictly inside `0..class_count`.
    pub(crate) fn validate_children(&self, class_count: usize) -> Result<(), EGraphError> {
        let mut bad: Option<EClassId> = None;
        self.for_each_child(|id| {
            if bad.is_none() && (id.0 as usize) >= class_count {
                bad = Some(id);
            }
        });
        if let Some(id) = bad {
            return Err(EGraphError::InvalidClassId { id, class_count });
        }
        Ok(())
    }
}

/// Explicit anti-OOM and bounded-work configuration for an e-graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct EGraphLimits {
    /// Maximum total e-nodes that may be interned in the arena.
    pub max_nodes: usize,
    /// Maximum total e-classes that may be allocated in the arena.
    pub max_classes: usize,
    /// Maximum congruence-repair work steps allowed in a single `rebuild` call.
    pub max_rebuild_steps: usize,
    /// Maximum operand arity allowed in any single [`ENode::AcMulti`] multiset.
    pub max_ac_arity: usize,
}

impl Default for EGraphLimits {
    fn default() -> Self {
        Self {
            max_nodes: 1_000_000,
            max_classes: 1_000_000,
            max_rebuild_steps: 2_000_000,
            max_ac_arity: 4_096,
        }
    }
}

impl EGraphLimits {
    /// Validates that every limit field is strictly positive.
    pub fn validate(&self) -> Result<(), EGraphError> {
        if self.max_nodes == 0 {
            return Err(EGraphError::InvalidLimits { field: "max_nodes" });
        }
        if self.max_classes == 0 {
            return Err(EGraphError::InvalidLimits {
                field: "max_classes",
            });
        }
        if self.max_rebuild_steps == 0 {
            return Err(EGraphError::InvalidLimits {
                field: "max_rebuild_steps",
            });
        }
        if self.max_ac_arity == 0 {
            return Err(EGraphError::InvalidLimits {
                field: "max_ac_arity",
            });
        }
        Ok(())
    }
}

/// Specific `@cryptosafe` constant-time invariant violation refused by the e-graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SecretViolationKind {
    /// Attempted a public-only rewrite (branch/lookup/short-circuit/non-DIT) on a secret class.
    UnsafeRewriteOnSecret,
    /// Attempted a rewrite that eliminates a `@cryptosafe` `Wipe` barrier node.
    WipeElisionOnSecret,
}

/// Errors returned by e-graph construction, lookup, union, and congruence closure.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum EGraphError {
    /// Configured e-graph resource limit was zero.
    #[error("e-graph limit `{field}` must be at least 1")]
    InvalidLimits {
        /// Name of the invalid limit field.
        field: &'static str,
    },
    /// Supplied [`EClassId`] is outside the allocated e-class range.
    #[error("invalid e-class id {id} (allocated classes: {class_count})")]
    InvalidClassId {
        /// Out-of-bounds e-class handle.
        id: EClassId,
        /// Number of allocated e-classes in the arena.
        class_count: usize,
    },
    /// Supplied [`ENodeId`] is outside the allocated e-node range.
    #[error("invalid e-node id {id} (allocated nodes: {node_count})")]
    InvalidNodeId {
        /// Out-of-bounds e-node handle.
        id: ENodeId,
        /// Number of allocated e-nodes in the arena.
        node_count: usize,
    },
    /// Interning a new e-node would exceed `max_nodes`.
    #[error("e-graph node limit exceeded (limit: {limit})")]
    NodeLimitExceeded {
        /// Configured maximum e-node count.
        limit: usize,
    },
    /// Allocating a new e-class would exceed `max_classes`.
    #[error("e-graph class limit exceeded (limit: {limit})")]
    ClassLimitExceeded {
        /// Configured maximum e-class count.
        limit: usize,
    },
    /// Deferred congruence closure exceeded `max_rebuild_steps`.
    #[error("e-graph rebuild step limit exceeded (limit: {limit})")]
    RebuildLimitExceeded {
        /// Configured maximum rebuild work steps.
        limit: usize,
    },
    /// Flattened AC multiset exceeded `max_ac_arity`.
    #[error("e-graph AC multiset arity {arity} exceeds limit {limit}")]
    AcArityLimitExceeded {
        /// Attempted AC operand count.
        arity: usize,
        /// Configured maximum AC arity.
        limit: usize,
    },
    /// Normative `@cryptosafe` secret-bit invariant refused an unsafe merge.
    #[error("cryptosafe secret invariant violation merging {lhs} and {rhs}: {reason:?}")]
    SecretInvariantViolation {
        /// Left-hand e-class in the refused merge.
        lhs: EClassId,
        /// Right-hand e-class in the refused merge.
        rhs: EClassId,
        /// Specific constant-time invariant violated.
        reason: SecretViolationKind,
    },
    /// Underlying `zed_ds::UnionFind` hit its `u32` capacity sentinel.
    #[error("e-graph union-find capacity exhausted: {0}")]
    UnionFindCapacity(#[from] DsError),
}
