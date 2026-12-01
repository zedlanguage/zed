//! Granger reduced product domains: legacy [`DomainProduct`] (`Interval × Congruence`)
//! and full [`ScalarDomain`] (`IntInterval × Congruence × FiniteSet` + `FloatInterval`).

use zed_num::Int;

use crate::bound::Bound;
use crate::congruence::Congruence;
use crate::finite_set::FiniteSet;
use crate::float_interval::{FloatInterval16, FloatInterval32, FloatInterval64, FloatIntervalBf16};
use crate::interval::Interval;
use crate::product_ops::{congruences_disjoint, lattice_subset_of_finite, rem_euclid_congruence};
use crate::refusal::DomainRefusal;

/// Reduced product of an exact [`Interval`] and [`Congruence`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DomainProduct {
    /// Interval component.
    pub interval: Interval,
    /// Congruence component.
    pub congruence: Congruence,
}

impl DomainProduct {
    /// Tightens finite interval endpoints to the nearest integers satisfying `congruence`.
    #[must_use]
    pub fn reduce(interval: Interval, congruence: Congruence) -> Self {
        let Interval::Range { lo, hi } = interval else {
            return Self {
                interval: Interval::Empty,
                congruence,
            };
        };
        if congruence.modulus.is_zero() {
            let single = Interval::singleton(congruence.residue.clone());
            let tight = Interval::Range { lo, hi }.meet(&single);
            return Self {
                interval: tight,
                congruence,
            };
        }
        let m = &congruence.modulus;
        let r = &congruence.residue;
        let new_lo = match lo {
            Bound::Finite(a) => {
                let rem = a.sub(r).rem_positive(m).unwrap_or_default();
                if rem.is_zero() {
                    Bound::Finite(a)
                } else {
                    Bound::Finite(a.add(&m.sub(&rem)))
                }
            }
            other => other,
        };
        let new_hi = match hi {
            Bound::Finite(b) => {
                let rem = b.sub(r).rem_positive(m).unwrap_or_default();
                Bound::Finite(b.sub(&rem))
            }
            other => other,
        };
        let tight = Interval::closed(new_lo, new_hi);
        let tight_cong = match tight.as_singleton() {
            Some(v) => Congruence::singleton(v.clone()),
            None => congruence,
        };
        Self {
            interval: tight,
            congruence: tight_cong,
        }
    }
}

/// Mutually tightened integer domain combining [`Interval`], [`Congruence`],
/// and an optional exact [`FiniteSet<Int>`].
///
/// Invariant: never empty (`IntDomain` only exists for non-empty sets; empty
/// sets normalize to [`ScalarDomain::Bottom`]). Zero arbitrary cardinality
/// thresholds are applied — `finite` is carried strictly when explicitly
/// constructed or intersected with a finite set.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct IntDomain {
    interval: Interval,
    congruence: Congruence,
    finite: Option<FiniteSet<Int>>,
}

impl IntDomain {
    /// Top integer domain `ℤ`.
    #[must_use]
    pub const fn top() -> Self {
        Self {
            interval: Interval::top(),
            congruence: Congruence::top(),
            finite: None,
        }
    }

    /// Exact singleton integer `{n}`.
    #[must_use]
    pub fn singleton(n: Int) -> Self {
        Self {
            interval: Interval::singleton(n.clone()),
            congruence: Congruence::singleton(n.clone()),
            finite: Some(FiniteSet::singleton(n)),
        }
    }

    /// Mutually tightens `interval`, `congruence`, and optional `finite`,
    /// returning `None` when the intersection is empty.
    #[must_use]
    pub fn reduce(
        interval: Interval,
        congruence: Congruence,
        finite: Option<FiniteSet<Int>>,
    ) -> Option<Self> {
        let reduced_ic = DomainProduct::reduce(interval, congruence);
        if reduced_ic.interval.is_empty() {
            return None;
        }
        let Some(set) = finite else {
            let finite = reduced_ic
                .interval
                .as_singleton()
                .map(|v| FiniteSet::singleton(v.clone()));
            return Some(Self {
                interval: reduced_ic.interval,
                congruence: reduced_ic.congruence,
                finite,
            });
        };
        let filtered =
            set.filter(|x| reduced_ic.interval.contains(x) && reduced_ic.congruence.contains(x));
        let (Some(min), Some(max)) = (filtered.min(), filtered.max()) else {
            return None;
        };
        let tight_iv = Interval::closed(Bound::Finite(min.clone()), Bound::Finite(max.clone()));
        let mut tight_cong = Congruence::singleton(min.clone());
        for elem in filtered.iter().skip(1) {
            tight_cong = tight_cong.join(&Congruence::singleton(elem.clone()));
        }
        Some(Self {
            interval: tight_iv,
            congruence: tight_cong,
            finite: Some(filtered),
        })
    }

    /// Returns the tightened interval component.
    #[must_use]
    pub const fn interval(&self) -> &Interval {
        &self.interval
    }

    /// Returns the tightened congruence component.
    #[must_use]
    pub const fn congruence(&self) -> &Congruence {
        &self.congruence
    }

    /// Returns the exact finite set component when present.
    #[must_use]
    pub const fn finite_set(&self) -> Option<&FiniteSet<Int>> {
        self.finite.as_ref()
    }

    /// Returns `true` when `value` belongs to this integer domain.
    #[must_use]
    pub fn contains(&self, value: &Int) -> bool {
        if let Some(set) = &self.finite {
            set.contains(value)
        } else {
            self.interval.contains(value) && self.congruence.contains(value)
        }
    }

    /// Returns `true` when `self ⊆ other`.
    #[must_use]
    pub fn is_subset_of(&self, other: &Self) -> bool {
        match (&self.finite, &other.finite) {
            (Some(s1), Some(s2)) => s1.is_subset_of(s2),
            (Some(s1), None) => {
                self.interval.is_subset_of(&other.interval)
                    && self.congruence.is_subset_of(&other.congruence)
                    && s1
                        .iter()
                        .all(|x| other.interval.contains(x) && other.congruence.contains(x))
            }
            (None, Some(s2)) => lattice_subset_of_finite(&self.interval, &self.congruence, s2),
            (None, None) => {
                self.interval.is_subset_of(&other.interval)
                    && self.congruence.is_subset_of(&other.congruence)
            }
        }
    }

    /// Least upper bound `self ⊔ other`.
    #[must_use]
    pub fn join(&self, other: &Self) -> Self {
        let interval = self.interval.join(&other.interval);
        let congruence = self.congruence.join(&other.congruence);
        let finite = match (&self.finite, &other.finite) {
            (Some(a), Some(b)) => Some(a.union(b)),
            _ => None,
        };
        Self {
            interval,
            congruence,
            finite,
        }
    }

    /// Greatest lower bound `self ⊓ other`, returning `Ok(None)` when empty or
    /// `Err(DomainRefusal)` on congruence modulus overflow.
    pub fn meet(&self, other: &Self, max_bits: u64) -> Result<Option<Self>, DomainRefusal> {
        let interval = self.interval.meet(&other.interval);
        if interval.is_empty() {
            return Ok(None);
        }
        let Some(congruence) = self.congruence.meet(&other.congruence, max_bits)? else {
            return Ok(None);
        };
        let finite = match (&self.finite, &other.finite) {
            (Some(a), Some(b)) => Some(a.intersect(b)),
            (Some(a), None) => Some(a.clone()),
            (None, Some(b)) => Some(b.clone()),
            (None, None) => None,
        };
        Ok(Self::reduce(interval, congruence, finite))
    }

    /// Widening `self ∇ next` dropping finite-set tracking on growth so loops terminate.
    #[must_use]
    pub fn widen(&self, next: &Self) -> Self {
        if next.is_subset_of(self) {
            return self.clone();
        }
        let interval = self.interval.widen(&next.interval);
        let congruence = self.congruence.join(&next.congruence);
        Self::reduce(interval, congruence, None).unwrap_or_else(Self::top)
    }

    /// Narrowing `self Δ next` satisfying `(self ⊓ next) ⊑ (self Δ next) ⊑ self`
    /// with strictly finite descending chains (height `<= 5`) for zero-budget WTO narrowing.
    #[must_use]
    pub fn narrow(&self, next: &Self) -> Option<Self> {
        let interval = self.interval.narrow(&next.interval);
        if interval.is_empty() {
            return None;
        }
        let congruence = if self.congruence.is_top() {
            next.congruence.clone()
        } else if congruences_disjoint(&self.congruence, &next.congruence) {
            return None;
        } else {
            self.congruence.clone()
        };
        let finite = if self.finite.is_none() {
            next.finite.clone()
        } else {
            self.finite.clone()
        };
        Self::reduce(interval, congruence, finite)
    }

    /// Exact forward negation `-self`.
    #[must_use]
    pub fn neg(&self) -> Self {
        let interval = self.interval.neg();
        let congruence = Congruence::new(
            self.congruence.modulus.clone(),
            self.congruence.residue.neg(),
        );
        let finite = self
            .finite
            .as_ref()
            .map(|s| FiniteSet::from_elements(s.iter().map(Int::neg)));
        Self {
            interval,
            congruence,
            finite,
        }
    }

    /// Exact forward addition `self + other`.
    #[must_use]
    pub fn add(&self, other: &Self) -> Self {
        let interval = self.interval.add(&other.interval);
        let congruence = self.congruence.add(&other.congruence);
        Self::reduce(interval, congruence, None).unwrap_or_else(Self::top)
    }

    /// Exact forward subtraction `self - other`.
    #[must_use]
    pub fn sub(&self, other: &Self) -> Self {
        let interval = self.interval.sub(&other.interval);
        let congruence = self.congruence.sub(&other.congruence);
        Self::reduce(interval, congruence, None).unwrap_or_else(Self::top)
    }

    /// Exact forward multiplication `self * other`.
    #[must_use]
    pub fn mul(&self, other: &Self) -> Self {
        let interval = self.interval.mul(&other.interval);
        let congruence = self.congruence.mul(&other.congruence);
        Self::reduce(interval, congruence, None).unwrap_or_else(Self::top)
    }

    /// Sound forward Euclidean division `self div_euclid other` over nonzero divisors.
    ///
    /// Returns `None` when `other` contains only `0`.
    #[must_use]
    pub fn div_euclid(&self, other: &Self) -> Option<Self> {
        let interval = self.interval.div_euclid(&other.interval);
        if interval.is_empty() {
            return None;
        }
        Self::reduce(interval, Congruence::top(), None)
    }

    /// Sound forward Euclidean remainder `self rem_euclid other` (`0 <= r < |d|`),
    /// preserving modular congruence when divisor residues share a common step.
    ///
    /// Returns `None` when `other` contains only `0`.
    #[must_use]
    pub fn rem_euclid(&self, other: &Self) -> Option<Self> {
        let interval = self.interval.rem_euclid(&other.interval);
        if interval.is_empty() {
            return None;
        }
        let congruence = rem_euclid_congruence(&self.congruence, &other.congruence);
        Self::reduce(interval, congruence, None)
    }
}

/// Unified scalar refinement domain combining reduced-product integers and
/// exact IEEE 754 `totalOrder` floating-point intervals.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub enum ScalarDomain {
    /// Bottom element (`∅`).
    #[default]
    Bottom,
    /// Non-empty mutually tightened integer domain.
    Int(IntDomain),
    /// Non-empty IEEE 754 `f64` interval.
    Float64(FloatInterval64),
    /// Non-empty IEEE 754 `f32` interval.
    Float32(FloatInterval32),
    /// Non-empty IEEE 754 `f16` interval.
    Float16(FloatInterval16),
    /// Non-empty IEEE bfloat16 interval.
    Bf16(FloatIntervalBf16),
    /// Top element representing any scalar value.
    Top,
}

impl ScalarDomain {
    /// Constructs a canonical integer domain from interval, congruence, and optional finite set.
    #[must_use]
    pub fn int_reduced(
        interval: Interval,
        congruence: Congruence,
        finite: Option<FiniteSet<Int>>,
    ) -> Self {
        IntDomain::reduce(interval, congruence, finite).map_or(Self::Bottom, Self::Int)
    }

    /// Constructs a canonical integer interval scalar domain.
    #[must_use]
    pub fn int_interval(interval: Interval) -> Self {
        Self::int_reduced(interval, Congruence::top(), None)
    }

    /// Constructs a canonical finite-set integer scalar domain.
    #[must_use]
    pub fn int_set(set: FiniteSet<Int>) -> Self {
        Self::int_reduced(Interval::top(), Congruence::top(), Some(set))
    }

    /// Constructs a canonical `f64` interval domain (normalizing empty to [`Self::Bottom`]).
    #[must_use]
    pub const fn float64(iv: FloatInterval64) -> Self {
        if iv.is_empty() {
            Self::Bottom
        } else {
            Self::Float64(iv)
        }
    }

    /// Constructs a canonical `f32` interval domain (normalizing empty to [`Self::Bottom`]).
    #[must_use]
    pub const fn float32(iv: FloatInterval32) -> Self {
        if iv.is_empty() {
            Self::Bottom
        } else {
            Self::Float32(iv)
        }
    }

    /// Constructs a canonical `f16` interval domain (normalizing empty to [`Self::Bottom`]).
    #[must_use]
    pub const fn float16(iv: FloatInterval16) -> Self {
        if iv.is_empty() {
            Self::Bottom
        } else {
            Self::Float16(iv)
        }
    }

    /// Constructs a canonical `bf16` interval domain (normalizing empty to [`Self::Bottom`]).
    #[must_use]
    pub const fn bf16(iv: FloatIntervalBf16) -> Self {
        if iv.is_empty() {
            Self::Bottom
        } else {
            Self::Bf16(iv)
        }
    }

    /// Returns `true` when this scalar domain is [`Self::Bottom`].
    #[must_use]
    pub const fn is_bottom(&self) -> bool {
        matches!(self, Self::Bottom)
    }

    /// Returns `true` when `self ⊆ other`.
    #[must_use]
    pub fn is_subset_of(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Bottom, _) | (_, Self::Top) => true,
            (Self::Int(a), Self::Int(b)) => a.is_subset_of(b),
            (Self::Float64(a), Self::Float64(b)) => a.is_subset_of(*b),
            (Self::Float32(a), Self::Float32(b)) => a.is_subset_of(*b),
            (Self::Float16(a), Self::Float16(b)) => a.is_subset_of(*b),
            (Self::Bf16(a), Self::Bf16(b)) => a.is_subset_of(*b),
            _ => false,
        }
    }

    /// Least upper bound `self ⊔ other`.
    #[must_use]
    pub fn join(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Bottom, x) | (x, Self::Bottom) => x.clone(),
            (Self::Top, _) | (_, Self::Top) => Self::Top,
            (Self::Int(a), Self::Int(b)) => Self::Int(a.join(b)),
            (Self::Float64(a), Self::Float64(b)) => Self::float64(a.join(*b)),
            (Self::Float32(a), Self::Float32(b)) => Self::float32(a.join(*b)),
            (Self::Float16(a), Self::Float16(b)) => Self::float16(a.join(*b)),
            (Self::Bf16(a), Self::Bf16(b)) => Self::bf16(a.join(*b)),
            _ => Self::Top,
        }
    }

    /// Greatest lower bound `self ⊓ other`.
    pub fn meet(&self, other: &Self, max_bits: u64) -> Result<Self, DomainRefusal> {
        match (self, other) {
            (Self::Bottom, _) | (_, Self::Bottom) => Ok(Self::Bottom),
            (Self::Top, x) | (x, Self::Top) => Ok(x.clone()),
            (Self::Int(a), Self::Int(b)) => {
                Ok(a.meet(b, max_bits)?.map_or(Self::Bottom, Self::Int))
            }
            (Self::Float64(a), Self::Float64(b)) => Ok(Self::float64(a.meet(*b))),
            (Self::Float32(a), Self::Float32(b)) => Ok(Self::float32(a.meet(*b))),
            (Self::Float16(a), Self::Float16(b)) => Ok(Self::float16(a.meet(*b))),
            (Self::Bf16(a), Self::Bf16(b)) => Ok(Self::bf16(a.meet(*b))),
            _ => Ok(Self::Bottom),
        }
    }

    /// Widening `self ∇ next`.
    #[must_use]
    pub fn widen(&self, next: &Self) -> Self {
        match (self, next) {
            (Self::Bottom, x) => x.clone(),
            (x, Self::Bottom) => x.clone(),
            (Self::Top, _) | (_, Self::Top) => Self::Top,
            (Self::Int(a), Self::Int(b)) => Self::Int(a.widen(b)),
            (Self::Float64(a), Self::Float64(b)) => Self::float64(a.widen(*b)),
            (Self::Float32(a), Self::Float32(b)) => Self::float32(a.widen(*b)),
            (Self::Float16(a), Self::Float16(b)) => Self::float16(a.widen(*b)),
            (Self::Bf16(a), Self::Bf16(b)) => Self::bf16(a.widen(*b)),
            _ => Self::Top,
        }
    }

    /// Narrowing `self Δ next`.
    #[must_use]
    pub fn narrow(&self, next: &Self) -> Self {
        match (self, next) {
            (Self::Bottom, _) | (_, Self::Bottom) => Self::Bottom,
            (Self::Top, x) => x.clone(),
            (Self::Int(a), Self::Int(b)) => a.narrow(b).map_or(Self::Bottom, Self::Int),
            (Self::Float64(a), Self::Float64(b)) => Self::float64(a.narrow(*b)),
            (Self::Float32(a), Self::Float32(b)) => Self::float32(a.narrow(*b)),
            (Self::Float16(a), Self::Float16(b)) => Self::float16(a.narrow(*b)),
            (Self::Bf16(a), Self::Bf16(b)) => Self::bf16(a.narrow(*b)),
            (x, _) => x.clone(),
        }
    }
}
