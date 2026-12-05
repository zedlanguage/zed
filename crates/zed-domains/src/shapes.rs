//! Canonical dependent tensor shape algebra (`[T; d1, ..., dk]`), affine size
//! unification backed by `zed-domains` (`UTVPI` / `AcyclicLinearSolver` /
//! `Interval`), and exact domain-level shape rules (`R6-02a/tensor-shape`,
//! `design/04-05 §8.4`).

#![forbid(unsafe_code)]

use std::fmt;

use thiserror::Error;
use zed_ds::Id;
use zed_num::Int;

use crate::refusal::DomainRefusal;

pub mod expr;
mod offset_uf;
pub mod ops;
pub mod unify;
mod unify_solve;

pub use expr::{AffineSize, NonLinearSize, SizeExpr};
pub use ops::{
    ShapeAxis, TensorShape, check_cross_shapes, check_dot_shapes, check_entrywise_shapes,
    check_inv_shape, check_matmul_shapes, check_norm_shape, check_solve_shapes, unify_exact_shapes,
};
pub use unify::{ShapeSolution, ShapeUnifier};

/// Compact zero-based identifier for a symbolic or wildcard tensor size variable.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SizeVarId(pub u32);

impl Id for SizeVarId {
    #[inline]
    fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    #[inline]
    fn to_u32(self) -> u32 {
        self.0
    }
}

impl fmt::Display for SizeVarId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "s{}", self.0)
    }
}

/// Concrete witness explaining a shape mismatch or unsatisfiable size constraint.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ShapeWitness {
    /// Concrete integer assignments or conflicting values observed.
    pub assignments: Vec<(SizeVarId, Int)>,
    /// Human-readable summary of the contradiction.
    pub detail: String,
}

impl ShapeWitness {
    /// Constructs a witness with no variable assignments (constant contradiction).
    #[must_use]
    pub fn constant(detail: impl Into<String>) -> Self {
        Self {
            assignments: Vec::new(),
            detail: detail.into(),
        }
    }

    /// Constructs a witness citing specific variable assignments.
    #[must_use]
    pub fn with_assignments(assignments: Vec<(SizeVarId, Int)>, detail: impl Into<String>) -> Self {
        Self {
            assignments,
            detail: detail.into(),
        }
    }
}

/// Structured proof obligation emitted when a shape constraint leaves the
/// exact `O((V + E) log V)` affine fragment (e.g. nonlinear `n * m == p` or
/// a coupled dense cyclic linear core).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ShapeProofObligation {
    /// Left-hand size expression (if originating from a binary size equality).
    pub lhs: Option<SizeExpr>,
    /// Right-hand size expression (if originating from a binary size equality).
    pub rhs: Option<SizeExpr>,
    /// Underlying deterministic domain refusal.
    pub refusal: DomainRefusal,
    /// Human-readable proof obligation statement.
    pub obligation: String,
}

impl ShapeProofObligation {
    /// Constructs a proof obligation for a nonlinear size equality `lhs == rhs`.
    #[must_use]
    pub fn nonlinear_eq(lhs: SizeExpr, rhs: SizeExpr, detail: impl Into<String>) -> Self {
        let obligation = format!("prove `{lhs} == {rhs}`");
        Self {
            lhs: Some(lhs),
            rhs: Some(rhs),
            refusal: DomainRefusal::non_linear(detail),
            obligation,
        }
    }

    /// Constructs a proof obligation wrapping a deterministic [`DomainRefusal`].
    #[must_use]
    pub fn from_refusal(refusal: DomainRefusal, obligation: impl Into<String>) -> Self {
        Self {
            lhs: None,
            rhs: None,
            refusal,
            obligation: obligation.into(),
        }
    }
}

/// Errors produced by dependent tensor shape validation, unification, and
/// linear-algebra shape rules (`§8.4`).
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ShapeError {
    /// Static or folded axis extent is negative (`< 0`).
    #[error("axis {axis} has negative extent `{value}` (tensor extents must satisfy `int[0..]`)")]
    NegativeExtent {
        /// Zero-based axis index.
        axis: usize,
        /// Negative constant value.
        value: Int,
    },
    /// Axis extent is not an integer expression.
    #[error("axis {axis} has non-integer extent: {detail}")]
    NonIntegerExtent {
        /// Zero-based axis index.
        axis: usize,
        /// Explanation of the invalid extent.
        detail: String,
    },
    /// Two tensors have incompatible ranks for an exact-shape operation.
    #[error("{context}: rank mismatch (expected {expected}, found {actual})")]
    RankMismatch {
        /// Expected tensor rank.
        expected: usize,
        /// Actual tensor rank.
        actual: usize,
        /// Operation context.
        context: &'static str,
    },
    /// Exact invariant dimension mismatch on a single axis.
    #[error(
        "axis {axis} dimension mismatch: `{lhs}` != `{rhs}` (exact morphism domains are invariant)"
    )]
    DimensionMismatch {
        /// Zero-based axis index.
        axis: usize,
        /// Left-hand size description.
        lhs: String,
        /// Right-hand size description.
        rhs: String,
        /// Optional concrete counterexample witness.
        witness: Option<ShapeWitness>,
    },
    /// Collected affine size constraints are unsatisfiable over `int[0..]`.
    #[error("unsatisfiable shape constraints: {detail}")]
    UnsatConstraints {
        /// Concrete contradiction witness.
        witness: ShapeWitness,
        /// Human-readable explanation.
        detail: String,
    },
    /// `cross` requires strictly dimension 3 or 7 by Hurwitz's theorem (`§8.4`).
    #[error(
        "`cross` is defined strictly in dimensions 3 and 7 (Hurwitz's theorem), found `{actual}`"
    )]
    CrossDimensionInvalid {
        /// Description of the invalid dimension.
        actual: String,
    },
    /// Operator requires a strictly positive tensor rank (`matmul`, `dot`, `cross`).
    #[error("`{op}` requires at least rank {min_rank}, found rank {actual}")]
    RankTooLow {
        /// Operator name.
        op: &'static str,
        /// Minimum required rank.
        min_rank: usize,
        /// Actual rank.
        actual: usize,
    },
    /// `inv` / `solve` require an even `2m`-level operator tensor (`rank >= 2`).
    #[error("`{op}` requires an even 2m-level operator tensor (rank >= 2), found rank {rank}")]
    NonInvertibleRank {
        /// Operator name.
        op: &'static str,
        /// Actual rank.
        rank: usize,
    },
    /// Deterministic structural refusal emitting a structured proof obligation.
    #[error("structural refusal ({}): {}", obligation.refusal.kind.kind_name(), obligation.obligation)]
    StructuralRefusal {
        /// Structured proof obligation for the caller / discharge ladder.
        obligation: Box<ShapeProofObligation>,
    },
}

impl crate::refusal::RefusalKind {
    /// Short human-readable label for refusal diagnostics.
    #[must_use]
    pub const fn kind_name(self) -> &'static str {
        match self {
            Self::NonLinearTerm => "nonlinear-size",
            Self::CoupledDenseSystem => "coupled-dense-system",
            Self::ModulusOverflow => "modulus-overflow",
            Self::UnboundedSplit => "unbounded-split",
            Self::VarOutOfBounds => "var-out-of-bounds",
            Self::InvalidConstraint => "invalid-constraint",
        }
    }
}
