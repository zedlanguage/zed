#![forbid(unsafe_code)]

//! Post-ordered certificate term DAG types for [`super`] (`R7-02a/egraph-cert`).

use std::fmt;

use zed_ds::Id;
use zed_num::{CanonF32, CanonF64, Int, Rat};

/// Carrier sort attached to every node and variable in an [`super::EGraphCert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum CertSort {
    /// Exact unbounded integer carrier.
    Int = 1,
    /// Exact canonical rational carrier.
    Rat = 2,
    /// IEEE 754 `f64` carrier.
    F64 = 3,
    /// IEEE 754 `f32` carrier.
    F32 = 4,
    /// Boolean carrier.
    Bool = 5,
    /// Unconstrained or custom-operator carrier (compatible with one concrete sort).
    Opaque = 6,
}

impl CertSort {
    /// Decodes a canonical tag byte into [`CertSort`].
    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::Int),
            2 => Some(Self::Rat),
            3 => Some(Self::F64),
            4 => Some(Self::F32),
            5 => Some(Self::Bool),
            6 => Some(Self::Opaque),
            _ => None,
        }
    }

    /// Returns `true` iff this sort is an IEEE floating-point carrier (`F64` or `F32`).
    #[must_use]
    pub const fn is_float(self) -> bool {
        matches!(self, Self::F64 | Self::F32)
    }

    /// Returns `true` iff this sort is a numeric carrier (`Int`, `Rat`, `F64`, `F32`).
    #[must_use]
    pub const fn is_numeric(self) -> bool {
        matches!(self, Self::Int | Self::Rat | Self::F64 | Self::F32)
    }
}

/// Static fault/trap totality classification for a [`CertNode`] term.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum TotalityFact {
    /// Guaranteed total (cannot produce a runtime failure atom such as `#divByZero`).
    Total = 0,
    /// May produce a failure atom; cannot be silently discarded by annihilating laws.
    MayFault = 1,
}

impl TotalityFact {
    /// Monotone join of two totality facts (`MayFault` dominates `Total`).
    #[must_use]
    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Total, Self::Total) => Self::Total,
            _ => Self::MayFault,
        }
    }
}

/// Monotone `@cryptosafe` secret-taint lattice value for a term or e-class.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum SecretTaint {
    /// Public data (eligible for `PublicOnly` rewrites).
    Public = 0,
    /// Secret-tainted data (restricted to `SecretSafe` DIT-preserving rewrites).
    Secret = 1,
}

impl SecretTaint {
    /// Monotone join of two secret-taint facts (`Secret` dominates `Public`).
    #[must_use]
    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Public, Self::Public) => Self::Public,
            _ => Self::Secret,
        }
    }

    /// Returns `true` iff this taint is [`Self::Secret`].
    #[must_use]
    pub const fn is_secret(self) -> bool {
        matches!(self, Self::Secret)
    }
}

/// Compact `Copy` handle into [`super::EGraphCert::terms`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CertTermId(pub u32);

impl Id for CertTermId {
    #[inline]
    fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    #[inline]
    fn to_u32(self) -> u32 {
        self.0
    }
}

impl fmt::Display for CertTermId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "t{}", self.0)
    }
}

/// Unary operator discriminant inside a certificate term DAG.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum CertUnaryOp {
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
    /// `@cryptosafe` return-wiping barrier that rewrites must never elide.
    Wipe = 9,
}

impl CertUnaryOp {
    /// Decodes a canonical tag byte into [`CertUnaryOp`].
    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::Neg),
            2 => Some(Self::Not),
            3 => Some(Self::BitNot),
            4 => Some(Self::Abs),
            5 => Some(Self::Exp),
            6 => Some(Self::Log),
            7 => Some(Self::Sin),
            8 => Some(Self::Cos),
            9 => Some(Self::Wipe),
            _ => None,
        }
    }
}

/// Non-AC binary operator discriminant inside a certificate term DAG.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum CertBinOp {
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

impl CertBinOp {
    /// Decodes a canonical tag byte into [`CertBinOp`].
    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::Sub),
            2 => Some(Self::Div),
            3 => Some(Self::Mod),
            4 => Some(Self::Pow),
            5 => Some(Self::Shl),
            6 => Some(Self::Shr),
            7 => Some(Self::Eq),
            8 => Some(Self::Ne),
            9 => Some(Self::Lt),
            10 => Some(Self::Le),
            11 => Some(Self::Gt),
            12 => Some(Self::Ge),
            _ => None,
        }
    }
}

/// Associative-commutative n-ary operator discriminant inside a certificate term DAG.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum CertAcOp {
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

impl CertAcOp {
    /// Decodes a canonical tag byte into [`CertAcOp`].
    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::Add),
            2 => Some(Self::Mul),
            3 => Some(Self::BitAnd),
            4 => Some(Self::BitOr),
            5 => Some(Self::BitXor),
            6 => Some(Self::Min),
            7 => Some(Self::Max),
            8 => Some(Self::And),
            9 => Some(Self::Or),
            10 => Some(Self::SetUnion),
            11 => Some(Self::SetInter),
            _ => None,
        }
    }
}

/// One node inside a strictly post-ordered certificate term DAG (`c.0 < i`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CertNode {
    /// Exact unbounded integer literal.
    ConstInt(Int),
    /// Exact canonical rational literal.
    ConstRat(Rat),
    /// Canonical IEEE 754 `f64` literal.
    ConstF64(CanonF64),
    /// Canonical IEEE 754 `f32` literal.
    ConstF32(CanonF32),
    /// Boolean literal.
    ConstBool(bool),
    /// Positional binder / variable index.
    Var(u32),
    /// Unary operator.
    Unary(CertUnaryOp, CertTermId),
    /// Non-AC binary operator.
    Binary(CertBinOp, CertTermId, CertTermId),
    /// Associative-commutative n-ary operator (`args.len() >= 1`).
    AcMulti(CertAcOp, Vec<CertTermId>),
    /// `@cryptosafe` constant-time selection (`ctselect(cond, then_val, else_val)`).
    CtSelect {
        /// Selector condition term.
        cond: CertTermId,
        /// Value selected when `cond` holds.
        then_val: CertTermId,
        /// Value selected when `cond` does not hold.
        else_val: CertTermId,
    },
    /// Extensible tagged n-ary operator.
    Op {
        /// Stable operator discriminant.
        tag: u32,
        /// Ordered operand terms.
        args: Vec<CertTermId>,
    },
}

impl CertNode {
    /// Invokes `visit` once for every direct child [`CertTermId`] in left-to-right order.
    pub fn for_each_child(&self, mut visit: impl FnMut(CertTermId)) {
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

    /// Returns the number of direct child terms.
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
}
