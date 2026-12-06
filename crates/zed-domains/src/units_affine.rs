//! Lossless argument rescaling, explicit `.to(t)` conversions, affine point
//! units, exact cross-unit comparisons (including FMA error-free float
//! comparisons), logarithmic unit algebra, and canonical `$O(d \log d)$`
//! shortest-form printing (`R6-01a/affine-log`,
//! `design/04-type-system-and-verification/04-facets-units-and-security.md §4.7, §4.9–§4.13`).

mod bigfloat;
pub mod cmp;
pub mod convert;
mod convert_log;
pub mod float_exact;
pub mod log_ops;
pub mod point_ops;
pub mod print;
pub mod shortest;
mod treap;

use std::cmp::Ordering;

use thiserror::Error;
use zed_num::{CanonF32, CanonF64, Int, Rat};

pub use cmp::{CmpStrategy, CrossUnitCmpPlan, eval_cross_unit_cmp, plan_cross_unit_cmp};
pub use convert::{
    AffineTransform, ConversionPlan, ConversionTransform, LogTransform, RescalePlan,
    apply_conversion, plan_explicit_conversion, plan_implicit_rescale,
};
pub use float_exact::{
    cmp_float_affine_f32, cmp_float_affine_f64, cmp_float_scaled_f32, cmp_float_scaled_f64,
    eval_expansion_factor_f32, eval_expansion_factor_f64, rat_to_f32_exact, rat_to_f64_exact,
};
pub use log_ops::{LogUnitOp, check_log_op};
pub use point_ops::{AffinePointOp, PointOpOutcome, check_point_op, check_point_shift};
pub use print::{
    format_diagnostic_bytes, format_diagnostic_unit, format_interpolated_unit,
    print_canonical_base_form,
};
pub use shortest::{ShortestForm, ShortestUnitIndex};

/// Scalar numeric representation carrying a unit (`§4.7`, `§4.9`, `§4.11`, `§4.12`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NumericKind {
    /// Exact unbounded integer (`int`).
    Int,
    /// Exact rational (`rat`).
    Rat,
    /// IEEE 754 binary64 (`f64`).
    F64,
    /// IEEE 754 binary32 (`f32`).
    F32,
}

impl NumericKind {
    /// Returns `true` iff this numeric kind is floating-point (`f64` or `f32`).
    #[must_use]
    pub const fn is_float(self) -> bool {
        matches!(self, Self::F64 | Self::F32)
    }

    /// Surface Zed type name for diagnostics.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Int => "int",
            Self::Rat => "rat",
            Self::F64 => "f64",
            Self::F32 => "f32",
        }
    }
}

/// Compile-time or runtime scalar value paired with a unit (`§4.7`, `§4.9`, `§4.11`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstNumericVal {
    /// Exact integer value.
    Int(Int),
    /// Exact rational value.
    Rat(Rat),
    /// Canonical IEEE 754 `f64` value.
    F64(CanonF64),
    /// Canonical IEEE 754 `f32` value.
    F32(CanonF32),
}

impl ConstNumericVal {
    /// Wraps an `f64` into a canonical [`ConstNumericVal::F64`].
    #[must_use]
    pub fn from_f64(v: f64) -> Self {
        Self::F64(CanonF64::new(v))
    }

    /// Wraps an `f32` into a canonical [`ConstNumericVal::F32`].
    #[must_use]
    pub fn from_f32(v: f32) -> Self {
        Self::F32(CanonF32::new(v))
    }

    /// Returns the [`NumericKind`] of this scalar value.
    #[must_use]
    pub const fn kind(&self) -> NumericKind {
        match self {
            Self::Int(_) => NumericKind::Int,
            Self::Rat(_) => NumericKind::Rat,
            Self::F64(_) => NumericKind::F64,
            Self::F32(_) => NumericKind::F32,
        }
    }
}

/// Relational comparison operator (`§4.10`, `§4.11`, `§4.12`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CmpKind {
    /// Equality `==`.
    Eq,
    /// Inequality `!=`.
    Ne,
    /// Strict less-than `<`.
    Lt,
    /// Less-than-or-equal `<=`.
    Le,
    /// Strict greater-than `>`.
    Gt,
    /// Greater-than-or-equal `>=`.
    Ge,
}

impl CmpKind {
    /// Surface Zed operator spelling.
    #[must_use]
    pub const fn symbol(self) -> &'static str {
        match self {
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
        }
    }

    /// Evaluates this comparison against an IEEE-aware `Option<Ordering>` (`None` = NaN).
    #[must_use]
    pub const fn apply_ord(self, ord: Option<Ordering>) -> bool {
        match (self, ord) {
            (Self::Ne, None) => true,
            (_, None) => false,
            (Self::Eq, Some(Ordering::Equal)) => true,
            (Self::Ne, Some(Ordering::Less | Ordering::Greater)) => true,
            (Self::Lt, Some(Ordering::Less)) => true,
            (Self::Le, Some(Ordering::Less | Ordering::Equal)) => true,
            (Self::Gt, Some(Ordering::Greater)) => true,
            (Self::Ge, Some(Ordering::Greater | Ordering::Equal)) => true,
            _ => false,
        }
    }
}

/// Structured errors and closed repair menus for `§4.7` and `§4.9`–`§4.13`.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum UnitsAffineError {
    /// Base-expanded physical dimensions differ between source and destination (`§4.9`).
    #[error(
        "incompatible physical dimensions `{src}` -> `{dst}` (missing ratio `{missing_ratio}`)"
    )]
    IncompatibleDimensions {
        /// Source unit description.
        src: String,
        /// Destination unit description.
        dst: String,
        /// Missing base-unit ratio `dst / src`.
        missing_ratio: String,
    },
    /// Implicit argument rescaling would lose precision or require rounding (`§4.7`).
    #[error("implicit rescaling `{src}` -> `{dst}` is lossy; write an explicit conversion")]
    LossyImplicitRescale {
        /// Source unit.
        src: String,
        /// Destination unit.
        dst: String,
        /// Closed repair suggestions.
        repairs: Vec<String>,
    },
    /// Implicit argument rescaling cannot introduce, drop, or change kinds (`§4.7`).
    #[error("implicit rescaling `{src}` -> `{dst}` cannot cross unit kinds")]
    ImplicitKindChange {
        /// Source unit.
        src: String,
        /// Destination unit.
        dst: String,
        /// Closed repair suggestions.
        repairs: Vec<String>,
    },
    /// Implicit rescaling from a non-point unit into a point unit is forbidden (`§4.7`).
    #[error("cannot implicitly rescale non-point unit `{src}` into point unit `{dst}`")]
    ImplicitIntoPointUnit {
        /// Source unit.
        src: String,
        /// Destination point unit.
        dst: String,
        /// Closed repair suggestions.
        repairs: Vec<String>,
    },
    /// Unitless argument passed to strict `units(u)` parameter (`§4.7`).
    #[error("unitless argument cannot satisfy strict `units(\"{dst}\")` parameter")]
    UnitlessToStrictUnits {
        /// Destination unit.
        dst: String,
        /// Closed repair suggestions.
        repairs: Vec<String>,
    },
    /// A parameter whose unit is a polymorphic unit variable never rescales (`§4.7`).
    #[error("cannot implicitly rescale into a polymorphic unit variable")]
    UnitVariableRescaleForbidden,
    /// Conversion factor is irrational on an exact numeric type (`§4.9`, `§4.11`, `§4.12`).
    #[error("irrational conversion factor `{factor_desc}` from `{src}` to `{dst}`")]
    IrrationalConversion {
        /// Source unit.
        src: String,
        /// Destination unit.
        dst: String,
        /// Symbolic description of the irrational factor.
        factor_desc: String,
        /// Closed repair suggestions.
        repairs: Vec<String>,
    },
    /// Exact rational conversion factor is not an integer on `int` (`§4.9`).
    #[error("non-integer conversion ratio `{ratio}` from `{src}` to `{dst}` on `int`")]
    NonIntegerConversion {
        /// Source unit.
        src: String,
        /// Destination unit.
        dst: String,
        /// Exact rational ratio.
        ratio: Rat,
        /// Closed repair suggestions.
        repairs: Vec<String>,
    },
    /// Invalid operation involving an affine point unit (`§4.10`).
    #[error("point unit operation `{op}` rejected: {reason}")]
    PointUnitError {
        /// Operation name.
        op: &'static str,
        /// Detailed explanation.
        reason: String,
        /// Closed repair suggestions.
        repairs: Vec<String>,
    },
    /// Invalid cross-unit comparison (`§4.10`, `§4.11`).
    #[error("cross-unit comparison rejected: {reason}")]
    CrossUnitCmpError {
        /// Detailed explanation.
        reason: String,
        /// Closed repair suggestions.
        repairs: Vec<String>,
    },
    /// Mismatched numeric types in a cross-unit comparison (`§4.11`).
    #[error("cross-unit comparison rejects mismatched numeric types `{lhs:?}` vs `{rhs:?}`")]
    NumericTypeMismatch {
        /// Left numeric kind.
        lhs: NumericKind,
        /// Right numeric kind.
        rhs: NumericKind,
        /// Closed repair suggestions.
        repairs: Vec<String>,
    },
    /// Invalid operation or conversion on a logarithmic unit (`§4.12`).
    #[error("logarithmic unit operation `{op}` rejected: {reason}")]
    LogUnitError {
        /// Operation name.
        op: &'static str,
        /// Detailed explanation.
        reason: String,
        /// Closed repair suggestions.
        repairs: Vec<String>,
    },
}
