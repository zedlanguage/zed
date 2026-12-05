//! Exact canonical sparse rational exponent vectors over `Q^n` (`§4.1`).
//!
//! Invariant: entries are stored in strictly ascending [`UnitAxisId`] order
//! with strictly non-zero [`Rat`] exponents. Dimensionless `1` is the empty
//! vector (`entries.is_empty()`).

use std::cmp::Ordering;

use zed_num::{Int, Rat};

use crate::units::UnitAxisId;

/// Canonical sorted sparse exponent vector mapping [`UnitAxisId`] -> non-zero [`Rat`].
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct UnitVec {
    entries: Vec<(UnitAxisId, Rat)>,
}

impl UnitVec {
    /// Dimensionless zero vector `0 in Q^n` (printed as `1`).
    #[must_use]
    pub const fn one() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    /// Unit vector with exponent `1` on a single coordinate `axis`.
    #[must_use]
    pub fn from_axis(axis: UnitAxisId) -> Self {
        Self {
            entries: vec![(axis, Rat::one())],
        }
    }

    /// Constructs a canonical vector from arbitrary `(axis, exp)` pairs,
    /// summing duplicate axes and dropping zero exponents.
    #[must_use]
    pub fn from_entries(mut raw: Vec<(UnitAxisId, Rat)>) -> Self {
        raw.sort_by_key(|(axis, _)| *axis);
        let mut entries: Vec<(UnitAxisId, Rat)> = Vec::with_capacity(raw.len());
        for (axis, exp) in raw {
            if exp.is_zero() {
                continue;
            }
            if let Some(last) = entries.last_mut()
                && last.0 == axis
            {
                let summed = last.1.add(&exp);
                if summed.is_zero() {
                    entries.pop();
                } else {
                    last.1 = summed;
                }
            } else {
                entries.push((axis, exp));
            }
        }
        Self { entries }
    }

    /// Returns `true` iff this vector is dimensionless `1` (the zero vector).
    #[must_use]
    pub fn is_one(&self) -> bool {
        self.entries.is_empty()
    }

    /// Returns the number of non-zero coordinate axes.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` iff `self.len() == 0` (alias for [`Self::is_one`]).
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Borrows the canonical strictly-sorted non-zero `(axis, exponent)` slice.
    #[must_use]
    pub fn entries(&self) -> &[(UnitAxisId, Rat)] {
        &self.entries
    }

    /// Looks up the exact exponent on `axis` (`0` if absent) in `O(log d)` time.
    #[must_use]
    pub fn exponent(&self, axis: UnitAxisId) -> Rat {
        match self.entries.binary_search_by_key(&axis, |(a, _)| *a) {
            Ok(idx) => self.entries[idx].1.clone(),
            Err(_) => Rat::zero(),
        }
    }

    /// If this vector has exactly one non-zero axis, returns `(axis, exponent)`.
    #[must_use]
    pub fn as_single_axis(&self) -> Option<(UnitAxisId, &Rat)> {
        if self.entries.len() == 1 {
            let (axis, exp) = &self.entries[0];
            Some((*axis, exp))
        } else {
            None
        }
    }

    /// Product `u * v`, i.e. vector addition `u + v` in `Q^n` (`O(|u| + |v|)`).
    #[must_use]
    pub fn mul(&self, rhs: &Self) -> Self {
        self.combine_linear(rhs, &Rat::one())
    }

    /// Quotient `u / v`, i.e. vector subtraction `u - v` in `Q^n` (`O(|u| + |v|)`).
    #[must_use]
    pub fn div(&self, rhs: &Self) -> Self {
        self.combine_linear(rhs, &Rat::from_int(Int::from(-1)))
    }

    /// Exact affine combination `self + scale * rhs` in `Q^n` (`O(|u| + |v|)`).
    #[must_use]
    pub fn add_scaled(&self, rhs: &Self, scale: &Rat) -> Self {
        if scale.is_zero() || rhs.is_one() {
            return self.clone();
        }
        if self.is_one() {
            return rhs.pow(scale);
        }
        self.combine_linear(rhs, scale)
    }

    /// Power `u ^ exp`, i.e. scalar multiplication `exp * u` in `Q^n` (`O(|u|)`).
    #[must_use]
    pub fn pow(&self, exp: &Rat) -> Self {
        if exp.is_zero() || self.is_one() {
            return Self::one();
        }
        if *exp == Rat::one() {
            return self.clone();
        }
        let entries = self
            .entries
            .iter()
            .map(|(axis, e)| (*axis, e.mul(exp)))
            .collect();
        Self { entries }
    }

    /// Square root `sqrt(u) = u ^ (1/2)` in `Q^n` (`O(|u|)`).
    #[must_use]
    pub fn sqrt(&self) -> Self {
        let half = Rat::new(Int::one(), Int::from(2)).unwrap_or_else(|_| Rat::zero());
        self.pow(&half)
    }

    /// Multiplicative inverse `1 / u = -u` in `Q^n` (`O(|u|)`).
    #[must_use]
    pub fn inv(&self) -> Self {
        if self.is_one() {
            return Self::one();
        }
        let entries = self
            .entries
            .iter()
            .map(|(axis, e)| (*axis, e.neg()))
            .collect();
        Self { entries }
    }

    fn combine_linear(&self, rhs: &Self, rhs_scale: &Rat) -> Self {
        let mut out = Vec::with_capacity(self.entries.len() + rhs.entries.len());
        let (mut i, mut j) = (0usize, 0usize);
        while i < self.entries.len() && j < rhs.entries.len() {
            let (la, le) = &self.entries[i];
            let (ra, re) = &rhs.entries[j];
            match la.cmp(ra) {
                Ordering::Less => {
                    out.push((*la, le.clone()));
                    i += 1;
                }
                Ordering::Greater => {
                    out.push((*ra, re.mul(rhs_scale)));
                    j += 1;
                }
                Ordering::Equal => {
                    let sum = le.add(&re.mul(rhs_scale));
                    if !sum.is_zero() {
                        out.push((*la, sum));
                    }
                    i += 1;
                    j += 1;
                }
            }
        }
        while i < self.entries.len() {
            let (la, le) = &self.entries[i];
            out.push((*la, le.clone()));
            i += 1;
        }
        while j < rhs.entries.len() {
            let (ra, re) = &rhs.entries[j];
            out.push((*ra, re.mul(rhs_scale)));
            j += 1;
        }
        Self { entries: out }
    }
}
