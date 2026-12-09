//! Commutative idempotent and selective-superior semiring traits and concrete
//! built-ins (`R7-02a/cost-extract`, `[Newton]` / `[KnuthDijkstra]` / `[Khamis]`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::fmt;

/// Commutative, idempotent, ω-continuous closed semiring `(S, ⊕, ⊗, 0, 1, *)`.
///
/// Laws:
/// - `(S, ⊕, 0)` is a commutative idempotent monoid (`a ⊕ a = a`), inducing the
///   natural order `a ⊑ b  <=>  a ⊕ b == b`.
/// - `(S, ⊗, 1)` is a commutative monoid with `0` as annihilator (`0 ⊗ a = 0`).
/// - `⊗` distributes over `⊕`.
/// - `a.star()` returns the Kleene closure `a* = 1 ⊕ a ⊕ a^2 ⊕ ...`.
pub trait IdempotentSemiring: Clone + Eq + fmt::Debug {
    /// Additive identity (`0`, bottom element under `⊑`).
    fn zero() -> Self;

    /// Multiplicative identity (`1`).
    fn one() -> Self;

    /// Semiring addition (`self ⊕ other`).
    fn add(&self, other: &Self) -> Self;

    /// Semiring multiplication (`self ⊗ other`).
    fn mul(&self, other: &Self) -> Self;

    /// Kleene star closure `a* = 1 ⊕ a ⊕ a^2 ⊕ ...`.
    fn star(&self) -> Self;

    /// Returns `true` when `self == Self::zero()`.
    #[inline]
    fn is_zero(&self) -> bool {
        *self == Self::zero()
    }

    /// Returns `true` iff `self ⊑ other` (`self ⊕ other == other`).
    #[inline]
    fn leq(&self, other: &Self) -> bool {
        self.add(other) == *other
    }

    /// Optional exact signed-tropical `i128` decoding hook (`TropicalI64` only).
    ///
    /// Returns `Some(None)` for `NegInf`, `Some(Some(w))` for `Finite(w)`, or
    /// `None` for unsupported carriers or weights. For signed carriers only
    /// `zero()` denotes positive infinity when decoding returns `None`.
    #[inline]
    fn tropical_signed_i128(&self) -> Option<Option<i128>> {
        None
    }

    /// Optional signed-tropical encoder from exact `i128` (`None` encodes `NegInf`).
    #[inline]
    fn from_tropical_signed_i128(_val: Option<i128>) -> Option<Self> {
        None
    }
}

/// Selective (`a ⊕ b ∈ {a, b}`) and superior (`a ⊗ b ⊑ a, b`) idempotent semiring
/// eligible for single-settle `O((V + E) log V)` Knuth–Dijkstra solving.
pub trait SelectiveSuperiorSemiring: IdempotentSemiring {
    /// Total priority ordering where `Ordering::Less` means `self` is strictly
    /// *better* (higher priority in the best-first min-heap, i.e., `self ⊕ other == self`
    /// and `self != other`). `Self::zero()` must compare strictly greater than
    /// every non-zero element.
    fn cmp_better(&self, other: &Self) -> Ordering;
}

/// Boolean reachability semiring `(bool, ||, &&, false, true)`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct BoolSemiring(pub bool);

impl IdempotentSemiring for BoolSemiring {
    #[inline]
    fn zero() -> Self {
        Self(false)
    }

    #[inline]
    fn one() -> Self {
        Self(true)
    }

    #[inline]
    fn add(&self, other: &Self) -> Self {
        Self(self.0 || other.0)
    }

    #[inline]
    fn mul(&self, other: &Self) -> Self {
        Self(self.0 && other.0)
    }

    #[inline]
    fn star(&self) -> Self {
        Self(true)
    }
}

impl SelectiveSuperiorSemiring for BoolSemiring {
    #[inline]
    fn cmp_better(&self, other: &Self) -> Ordering {
        other.0.cmp(&self.0)
    }
}

/// Non-negative tropical min-plus semiring `(u64 ∪ {+∞}, min, +, +∞, 0)`.
///
/// Selective and superior (`a + b >= a, b`), eligible for Knuth–Dijkstra and Newton.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum TropicalU64 {
    /// Finite non-negative cost.
    Finite(u64),
    /// Additive identity (`+∞`, unreachable / infinite cost).
    #[default]
    Inf,
}

impl IdempotentSemiring for TropicalU64 {
    #[inline]
    fn zero() -> Self {
        Self::Inf
    }

    #[inline]
    fn one() -> Self {
        Self::Finite(0)
    }

    #[inline]
    fn add(&self, other: &Self) -> Self {
        match (*self, *other) {
            (Self::Inf, b) => b,
            (a, Self::Inf) => a,
            (Self::Finite(a), Self::Finite(b)) => Self::Finite(a.min(b)),
        }
    }

    #[inline]
    fn mul(&self, other: &Self) -> Self {
        match (*self, *other) {
            (Self::Finite(a), Self::Finite(b)) => Self::Finite(a.saturating_add(b)),
            _ => Self::Inf,
        }
    }

    #[inline]
    fn star(&self) -> Self {
        Self::Finite(0)
    }
}

impl SelectiveSuperiorSemiring for TropicalU64 {
    #[inline]
    fn cmp_better(&self, other: &Self) -> Ordering {
        match (*self, *other) {
            (Self::Finite(a), Self::Finite(b)) => a.cmp(&b),
            (Self::Finite(_), Self::Inf) => Ordering::Less,
            (Self::Inf, Self::Finite(_)) => Ordering::Greater,
            (Self::Inf, Self::Inf) => Ordering::Equal,
        }
    }
}

/// Signed extended tropical min-plus semiring `(i64 ∪ {-∞, +∞}, min, +, +∞, 0)`.
///
/// Idempotent and closed with non-trivial Kleene star (`w < 0 => w* = -∞`),
/// handling negative weights and negative cycles via Newtonian Kleene closure.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum TropicalI64 {
    /// Unbounded negative-cycle limit (`-∞`).
    NegInf,
    /// Finite signed weight.
    Finite(i64),
    /// Finite path weight outside the signed 64-bit output range.
    Overflow,
    /// Additive identity (`+∞`).
    #[default]
    Inf,
}

impl IdempotentSemiring for TropicalI64 {
    #[inline]
    fn zero() -> Self {
        Self::Inf
    }

    #[inline]
    fn one() -> Self {
        Self::Finite(0)
    }

    #[inline]
    fn add(&self, other: &Self) -> Self {
        match (*self, *other) {
            (Self::Overflow, _) | (_, Self::Overflow) => Self::Overflow,
            (Self::NegInf, _) | (_, Self::NegInf) => Self::NegInf,
            (Self::Inf, b) => b,
            (a, Self::Inf) => a,
            (Self::Finite(a), Self::Finite(b)) => Self::Finite(a.min(b)),
        }
    }

    #[inline]
    fn mul(&self, other: &Self) -> Self {
        match (*self, *other) {
            (Self::Inf, _) | (_, Self::Inf) => Self::Inf,
            (Self::Overflow, _) | (_, Self::Overflow) => Self::Overflow,
            (Self::NegInf, _) | (_, Self::NegInf) => Self::NegInf,
            (Self::Finite(a), Self::Finite(b)) => match a.checked_add(b) {
                Some(sum) => Self::Finite(sum),
                None => Self::Overflow,
            },
        }
    }

    #[inline]
    fn star(&self) -> Self {
        match *self {
            Self::Overflow => Self::Overflow,
            Self::NegInf => Self::NegInf,
            Self::Finite(w) if w < 0 => Self::NegInf,
            Self::Finite(_) | Self::Inf => Self::Finite(0),
        }
    }

    #[inline]
    fn tropical_signed_i128(&self) -> Option<Option<i128>> {
        match *self {
            Self::NegInf => Some(None),
            Self::Finite(w) => Some(Some(i128::from(w))),
            Self::Inf | Self::Overflow => None,
        }
    }

    #[inline]
    fn from_tropical_signed_i128(val: Option<i128>) -> Option<Self> {
        Some(match val {
            None => Self::NegInf,
            Some(w) => i64::try_from(w).map_or(Self::Overflow, Self::Finite),
        })
    }
}

/// Widest-path / bottleneck capacity semiring `(u64, max, min, 0, u64::MAX)`.
///
/// Selective and superior (`min(a, b) <= a, b`), eligible for Knuth–Dijkstra and Newton.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct MinMaxBottleneck(pub u64);

impl IdempotentSemiring for MinMaxBottleneck {
    #[inline]
    fn zero() -> Self {
        Self(0)
    }

    #[inline]
    fn one() -> Self {
        Self(u64::MAX)
    }

    #[inline]
    fn add(&self, other: &Self) -> Self {
        Self(self.0.max(other.0))
    }

    #[inline]
    fn mul(&self, other: &Self) -> Self {
        Self(self.0.min(other.0))
    }

    #[inline]
    fn star(&self) -> Self {
        Self(u64::MAX)
    }
}

impl SelectiveSuperiorSemiring for MinMaxBottleneck {
    #[inline]
    fn cmp_better(&self, other: &Self) -> Ordering {
        other.0.cmp(&self.0)
    }
}

/// Lexicographic weighted tropical semiring `((cost, weight) ∪ {+∞}, min, +, +∞, (0, 0))`
/// for multi-objective cost + tie-breaker optimization.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum TropicalWeighted {
    /// Finite lexicographic `(primary_cost, secondary_weight)`.
    Finite(u64, u64),
    /// Additive identity (`+∞`).
    #[default]
    Inf,
}

impl IdempotentSemiring for TropicalWeighted {
    #[inline]
    fn zero() -> Self {
        Self::Inf
    }

    #[inline]
    fn one() -> Self {
        Self::Finite(0, 0)
    }

    #[inline]
    fn add(&self, other: &Self) -> Self {
        match (*self, *other) {
            (Self::Inf, b) => b,
            (a, Self::Inf) => a,
            (Self::Finite(c1, w1), Self::Finite(c2, w2)) => {
                if (c1, w1) <= (c2, w2) {
                    Self::Finite(c1, w1)
                } else {
                    Self::Finite(c2, w2)
                }
            }
        }
    }

    #[inline]
    fn mul(&self, other: &Self) -> Self {
        match (*self, *other) {
            (Self::Finite(c1, w1), Self::Finite(c2, w2)) => c1
                .checked_add(c2)
                .map_or(Self::Inf, |cost| Self::Finite(cost, w1.saturating_add(w2))),
            _ => Self::Inf,
        }
    }

    #[inline]
    fn star(&self) -> Self {
        Self::Finite(0, 0)
    }
}

impl SelectiveSuperiorSemiring for TropicalWeighted {
    #[inline]
    fn cmp_better(&self, other: &Self) -> Ordering {
        match (*self, *other) {
            (Self::Finite(c1, w1), Self::Finite(c2, w2)) => (c1, w1).cmp(&(c2, w2)),
            (Self::Finite(_, _), Self::Inf) => Ordering::Less,
            (Self::Inf, Self::Finite(_, _)) => Ordering::Greater,
            (Self::Inf, Self::Inf) => Ordering::Equal,
        }
    }
}

/// Non-selective 64-lane provenance/capability bitset semiring `(u64, |, &, 0, u64::MAX)`.
///
/// Commutative and idempotent (`a | a = a`), solved via Newtonian SCC closure.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct BitsetSemiring(pub u64);

impl IdempotentSemiring for BitsetSemiring {
    #[inline]
    fn zero() -> Self {
        Self(0)
    }

    #[inline]
    fn one() -> Self {
        Self(u64::MAX)
    }

    #[inline]
    fn add(&self, other: &Self) -> Self {
        Self(self.0 | other.0)
    }

    #[inline]
    fn mul(&self, other: &Self) -> Self {
        Self(self.0 & other.0)
    }

    #[inline]
    fn star(&self) -> Self {
        Self(u64::MAX)
    }
}
