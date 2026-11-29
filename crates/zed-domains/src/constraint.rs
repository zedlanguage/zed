//! Canonical relational constraint IR shared by difference-constraint, UTVPI,
//! acyclic linear, and backward preimage solvers.

use std::fmt;

use zed_ds::Id;
use zed_num::{Int, Rat};

/// Compact zero-based variable identifier for relational domain constraints.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VarId(pub u32);

impl Id for VarId {
    #[inline]
    fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    #[inline]
    fn to_u32(self) -> u32 {
        self.0
    }
}

impl fmt::Display for VarId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "v{}", self.0)
    }
}

/// Comparison operator for scalar and linear constraints.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CmpOp {
    /// Strict less-than (`<`).
    Lt,
    /// Less-than-or-equal (`<=`).
    Le,
    /// Exact equality (`==`).
    Eq,
    /// Disequality (`!=`).
    Ne,
    /// Greater-than-or-equal (`>=`).
    Ge,
    /// Strict greater-than (`>`).
    Gt,
}

impl CmpOp {
    /// Flips operand direction (`a op b` iff `b op.flip() a`).
    #[must_use]
    pub const fn flip(self) -> Self {
        match self {
            Self::Lt => Self::Gt,
            Self::Le => Self::Ge,
            Self::Eq => Self::Eq,
            Self::Ne => Self::Ne,
            Self::Ge => Self::Le,
            Self::Gt => Self::Lt,
        }
    }

    /// Logical negation (`!(a op b)` iff `a op.negate() b`).
    #[must_use]
    pub const fn negate(self) -> Self {
        match self {
            Self::Lt => Self::Ge,
            Self::Le => Self::Gt,
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
            Self::Ge => Self::Lt,
            Self::Gt => Self::Le,
        }
    }
}

/// Difference constraint `to - from <= bound` or unary bound (`x <= c` / `x >= c`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum DiffConstraint {
    /// Binary difference `to - from <= bound`.
    Diff {
        /// Left-hand variable.
        to: VarId,
        /// Subtracted variable.
        from: VarId,
        /// Inclusive upper bound on `to - from`.
        bound: Int,
    },
    /// Unary upper bound `var <= bound`.
    Upper {
        /// Constrained variable.
        var: VarId,
        /// Inclusive upper bound.
        bound: Int,
    },
    /// Unary lower bound `var >= bound`.
    Lower {
        /// Constrained variable.
        var: VarId,
        /// Inclusive lower bound.
        bound: Int,
    },
}

impl DiffConstraint {
    /// Constructs `to - from <= bound`.
    #[must_use]
    pub const fn diff(to: VarId, from: VarId, bound: Int) -> Self {
        Self::Diff { to, from, bound }
    }

    /// Constructs `var <= bound`.
    #[must_use]
    pub const fn upper(var: VarId, bound: Int) -> Self {
        Self::Upper { var, bound }
    }

    /// Constructs `var >= bound`.
    #[must_use]
    pub const fn lower(var: VarId, bound: Int) -> Self {
        Self::Lower { var, bound }
    }
}

/// Unit Two-Variable Per Inequality (UTVPI) constraint over integers (`±x ± y <= c`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum UtvpiConstraint {
    /// `x - y <= bound`.
    Diff {
        /// Positive variable `x`.
        x: VarId,
        /// Negative variable `y`.
        y: VarId,
        /// Inclusive integer upper bound.
        bound: Int,
    },
    /// `x + y <= bound` (canonicalized with `x <= y`).
    Sum {
        /// First variable (`x <= y`).
        x: VarId,
        /// Second variable.
        y: VarId,
        /// Inclusive integer upper bound.
        bound: Int,
    },
    /// `-x - y <= bound` (equivalently `x + y >= -bound`, canonicalized with `x <= y`).
    NegSum {
        /// First variable (`x <= y`).
        x: VarId,
        /// Second variable.
        y: VarId,
        /// Inclusive integer upper bound on `-x - y`.
        bound: Int,
    },
    /// Unary upper bound `var <= bound`.
    Upper {
        /// Constrained variable.
        var: VarId,
        /// Inclusive upper bound.
        bound: Int,
    },
    /// Unary lower bound `-var <= bound` (equivalently `var >= -bound`).
    Lower {
        /// Constrained variable.
        var: VarId,
        /// Inclusive lower bound (`var >= bound`).
        bound: Int,
    },
}

impl UtvpiConstraint {
    /// Canonical `x - y <= bound`.
    #[must_use]
    pub const fn diff(x: VarId, y: VarId, bound: Int) -> Self {
        Self::Diff { x, y, bound }
    }

    /// Canonical `x + y <= bound` (orders `x <= y` deterministically).
    #[must_use]
    pub fn sum(x: VarId, y: VarId, bound: Int) -> Self {
        let (a, b) = if x <= y { (x, y) } else { (y, x) };
        Self::Sum { x: a, y: b, bound }
    }

    /// Canonical `-x - y <= bound` (orders `x <= y` deterministically).
    #[must_use]
    pub fn neg_sum(x: VarId, y: VarId, bound: Int) -> Self {
        let (a, b) = if x <= y { (x, y) } else { (y, x) };
        Self::NegSum { x: a, y: b, bound }
    }

    /// Canonical `var <= bound`.
    #[must_use]
    pub const fn upper(var: VarId, bound: Int) -> Self {
        Self::Upper { var, bound }
    }

    /// Canonical `var >= bound`.
    #[must_use]
    pub const fn lower(var: VarId, bound: Int) -> Self {
        Self::Lower { var, bound }
    }

    /// Evaluates whether integer assignment `model` satisfies this constraint.
    #[must_use]
    pub fn satisfied_by(&self, model: &[Int]) -> bool {
        match self {
            Self::Diff { x, y, bound } => model[x.index()].sub(&model[y.index()]) <= *bound,
            Self::Sum { x, y, bound } => model[x.index()].add(&model[y.index()]) <= *bound,
            Self::NegSum { x, y, bound } => model[x.index()].neg().sub(&model[y.index()]) <= *bound,
            Self::Upper { var, bound } => model[var.index()] <= *bound,
            Self::Lower { var, bound } => model[var.index()] >= *bound,
        }
    }
}

/// Single linear term `coeff * var` with exact rational coefficient.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LinearTerm {
    /// Variable identifier.
    pub var: VarId,
    /// Exact nonzero rational coefficient.
    pub coeff: Rat,
}

/// Canonical linear constraint `Σ (coeff_i * var_i) op rhs`.
///
/// Invariant: `terms` are strictly sorted by `var` with no duplicate variables
/// and no zero coefficients.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LinearConstraint {
    /// Canonical sorted nonzero terms.
    pub terms: Vec<LinearTerm>,
    /// Comparison operator.
    pub op: CmpOp,
    /// Exact rational right-hand side.
    pub rhs: Rat,
}

impl LinearConstraint {
    /// Constructs a canonical linear constraint by sorting terms by [`VarId`],
    /// merging duplicate variables, and dropping zero coefficients.
    #[must_use]
    pub fn new(mut raw_terms: Vec<LinearTerm>, op: CmpOp, rhs: Rat) -> Self {
        raw_terms.sort_by_key(|t| t.var);
        let mut terms: Vec<LinearTerm> = Vec::with_capacity(raw_terms.len());
        for term in raw_terms {
            if let Some(last) = terms.last_mut()
                && last.var == term.var
            {
                last.coeff = last.coeff.add(&term.coeff);
            } else {
                terms.push(term);
            }
        }
        terms.retain(|t| !t.coeff.is_zero());
        Self { terms, op, rhs }
    }
}
