//! Canonical power-product [`Monomial`] ordered in descending graded
//! lexicographic order by positional binder index (`§9.1` Rule 4).

#![forbid(unsafe_code)]

use std::cmp::Ordering;

/// Canonical power-product monomial `v_{i_0}^{e_0} * ... * v_{i_k}^{e_k}`.
///
/// Invariant: `factors` is strictly ascending by positional variable index
/// `i_0 < i_1 < ...` with every exponent `e_j >= 1`, and `total_degree` equals
/// the exact sum of exponents.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Monomial {
    pub(crate) factors: Vec<(u32, u32)>,
    pub(crate) total_degree: u64,
}

impl Monomial {
    /// Constant monomial `1` (degree `0`).
    #[must_use]
    pub const fn one() -> Self {
        Self {
            factors: Vec::new(),
            total_degree: 0,
        }
    }

    /// Single variable monomial `v_{var}^1`.
    #[must_use]
    pub fn var(var: u32) -> Self {
        Self {
            factors: vec![(var, 1)],
            total_degree: 1,
        }
    }

    /// Borrows the canonical `(var_index, exponent)` slice.
    #[must_use]
    pub fn factors(&self) -> &[(u32, u32)] {
        &self.factors
    }

    /// Total degree (sum of all exponents).
    #[must_use]
    pub const fn total_degree(&self) -> u64 {
        self.total_degree
    }

    /// Returns `true` for the constant monomial `1`.
    #[must_use]
    pub const fn is_one(&self) -> bool {
        self.total_degree == 0
    }

    /// Multiplies two monomials in `O(|self| + |other|)` time, returning `None`
    /// if any variable exponent overflows `u32`.
    #[must_use]
    pub fn checked_mul(&self, other: &Self) -> Option<Self> {
        self.merge(other, u32::checked_add)
    }

    fn merge(&self, other: &Self, add: impl Fn(u32, u32) -> Option<u32>) -> Option<Self> {
        if self.is_one() {
            return Some(other.clone());
        }
        if other.is_one() {
            return Some(self.clone());
        }
        let mut factors = Vec::with_capacity(self.factors.len() + other.factors.len());
        let (mut i, mut j) = (0usize, 0usize);
        while i < self.factors.len() && j < other.factors.len() {
            let (va, ea) = self.factors[i];
            let (vb, eb) = other.factors[j];
            match va.cmp(&vb) {
                Ordering::Less => {
                    factors.push((va, ea));
                    i += 1;
                }
                Ordering::Greater => {
                    factors.push((vb, eb));
                    j += 1;
                }
                Ordering::Equal => {
                    factors.push((va, add(ea, eb)?));
                    i += 1;
                    j += 1;
                }
            }
        }
        factors.extend_from_slice(&self.factors[i..]);
        factors.extend_from_slice(&other.factors[j..]);
        Some(Self {
            total_degree: factors.iter().map(|&(_, e)| u64::from(e)).sum(),
            factors,
        })
    }

    /// Multiplies two monomials in `O(|self| + |other|)` time (saturating on
    /// `u32` exponent overflow).
    #[must_use]
    pub fn mul(&self, other: &Self) -> Self {
        self.merge(other, |a, b| Some(a.saturating_add(b)))
            .unwrap_or_default()
    }

    /// Raises this monomial to `exp`, returning `None` if any exponent overflows `u32`.
    #[must_use]
    pub(crate) fn checked_pow(&self, exp: u32) -> Option<Self> {
        let mut factors = Vec::with_capacity(self.factors.len());
        let mut total_degree = 0u64;
        for &(v, e) in &self.factors {
            let ne = e.checked_mul(exp)?;
            total_degree = total_degree.saturating_add(u64::from(ne));
            factors.push((v, ne));
        }
        Some(Self {
            factors,
            total_degree,
        })
    }

    /// Compares two monomials in **descending graded lexicographic order**
    /// (`v0 > v1 > v2 > ...`, highest total degree first).
    #[must_use]
    pub fn cmp_grlex_desc(&self, other: &Self) -> Ordering {
        let deg_ord = other.total_degree.cmp(&self.total_degree);
        if deg_ord != Ordering::Equal {
            return deg_ord;
        }
        let (mut i, mut j) = (0usize, 0usize);
        while i < self.factors.len() && j < other.factors.len() {
            let (va, ea) = self.factors[i];
            let (vb, eb) = other.factors[j];
            match va.cmp(&vb) {
                Ordering::Less => return Ordering::Less,
                Ordering::Greater => return Ordering::Greater,
                Ordering::Equal => {
                    if ea != eb {
                        return eb.cmp(&ea);
                    }
                    i += 1;
                    j += 1;
                }
            }
        }
        other.factors.len().cmp(&self.factors.len())
    }
}

impl Ord for Monomial {
    fn cmp(&self, other: &Self) -> Ordering {
        self.cmp_grlex_desc(other)
    }
}

impl PartialOrd for Monomial {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
