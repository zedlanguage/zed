//! Exact unbounded integer interval endpoints (`-∞`, finite [`Int`], `+∞`).

use std::cmp::Ordering;
use std::fmt;

use zed_num::Int;

/// Lower or upper bound of an exact integer [`crate::Interval`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Bound {
    /// Negative infinity (`-∞`).
    NegInf,
    /// Exact inclusive integer endpoint.
    Finite(Int),
    /// Positive infinity (`+∞`).
    PosInf,
}

impl Bound {
    /// Returns the finite integer value if this endpoint is [`Self::Finite`].
    #[must_use]
    pub const fn as_finite(&self) -> Option<&Int> {
        match self {
            Self::Finite(n) => Some(n),
            Self::NegInf | Self::PosInf => None,
        }
    }

    /// Returns `true` when this endpoint is finite.
    #[must_use]
    pub const fn is_finite(&self) -> bool {
        matches!(self, Self::Finite(_))
    }

    /// Exact negation (`-(-∞) = +∞`, `-(+∞) = -∞`, `-n = -n`).
    #[must_use]
    pub fn neg(&self) -> Self {
        match self {
            Self::NegInf => Self::PosInf,
            Self::Finite(n) => Self::Finite(n.neg()),
            Self::PosInf => Self::NegInf,
        }
    }

    /// Exact addition of two lower bounds (unbounded if either is `-∞`).
    #[must_use]
    pub fn add_lower(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Finite(a), Self::Finite(b)) => Self::Finite(a.add(b)),
            _ => Self::NegInf,
        }
    }

    /// Exact addition of two upper bounds (unbounded if either is `+∞`).
    #[must_use]
    pub fn add_upper(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Finite(a), Self::Finite(b)) => Self::Finite(a.add(b)),
            _ => Self::PosInf,
        }
    }

    /// Exact multiplication of two endpoints for interval corner evaluation.
    ///
    /// Convention: `0 * ±∞ = 0` so multiplying `[0, 0]` by `[-∞, +∞]` yields `[0, 0]`.
    #[must_use]
    pub fn mul_endpoint(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Finite(a), Self::Finite(b)) => Self::Finite(a.mul(b)),
            (Self::Finite(a), inf) | (inf, Self::Finite(a)) => match a.signum() {
                0 => Self::Finite(Int::zero()),
                1 => inf.clone(),
                _ => inf.neg(),
            },
            (Self::NegInf, Self::NegInf) | (Self::PosInf, Self::PosInf) => Self::PosInf,
            (Self::NegInf, Self::PosInf) | (Self::PosInf, Self::NegInf) => Self::NegInf,
        }
    }

    /// Exact floor division of an endpoint by a strictly nonzero finite integer `d`.
    #[must_use]
    pub fn div_floor_by_nonzero(&self, d: &Int) -> Self {
        match self {
            Self::Finite(a) => Self::Finite(a.div_floor(d).unwrap_or_else(|_| Int::zero())),
            Self::NegInf => {
                if d.is_positive() {
                    Self::NegInf
                } else {
                    Self::PosInf
                }
            }
            Self::PosInf => {
                if d.is_positive() {
                    Self::PosInf
                } else {
                    Self::NegInf
                }
            }
        }
    }
}

impl Ord for Bound {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::NegInf, Self::NegInf) | (Self::PosInf, Self::PosInf) => Ordering::Equal,
            (Self::NegInf, _) | (_, Self::PosInf) => Ordering::Less,
            (Self::PosInf, _) | (_, Self::NegInf) => Ordering::Greater,
            (Self::Finite(a), Self::Finite(b)) => a.cmp(b),
        }
    }
}

impl PartialOrd for Bound {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Bound {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NegInf => write!(f, "-inf"),
            Self::Finite(n) => write!(f, "{n}"),
            Self::PosInf => write!(f, "+inf"),
        }
    }
}
