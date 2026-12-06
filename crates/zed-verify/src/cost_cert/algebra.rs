//! Canonical algebraic operations (`add`, `mul`, `max_join`, `min_join`) over
//! [`CostMonomial`] and [`CostExpr`] (`design/04-02 §2.4, §5.3`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use super::expr::{
    CostExpr, CostMonomial, CostTerm, ExpFactor, MAX_COST_TERMS, MAX_EXP_BASE_BITS, MAX_LOG_EXP,
    MAX_MONO_FACTORS, MAX_POLY_EXP, SizeVar,
};

impl CostMonomial {
    /// Multiplies two canonical monomials, returning `None` if any cap is exceeded.
    #[must_use]
    pub fn mul(&self, other: &Self) -> Option<Self> {
        let poly = merge_factor_vecs(&self.poly, &other.poly, MAX_POLY_EXP)?;
        let logs = merge_factor_vecs(&self.logs, &other.logs, MAX_LOG_EXP)?;
        let exps = merge_exp_vecs(&self.exps, &other.exps)?;
        Some(Self { poly, logs, exps })
    }
}

fn merge_factor_vecs(
    a: &[(SizeVar, u16)],
    b: &[(SizeVar, u16)],
    max_exp: u16,
) -> Option<Vec<(SizeVar, u16)>> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        match a[i].0.cmp(&b[j].0) {
            Ordering::Less => {
                out.push(a[i]);
                i += 1;
            }
            Ordering::Greater => {
                out.push(b[j]);
                j += 1;
            }
            Ordering::Equal => {
                let sum = a[i].1.checked_add(b[j].1)?;
                if sum > max_exp {
                    return None;
                }
                out.push((a[i].0, sum));
                i += 1;
                j += 1;
            }
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    (out.len() <= MAX_MONO_FACTORS).then_some(out)
}

fn merge_exp_vecs(a: &[ExpFactor], b: &[ExpFactor]) -> Option<Vec<ExpFactor>> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        let ka = (a[i].var, a[i].var_power);
        let kb = (b[j].var, b[j].var_power);
        match ka.cmp(&kb) {
            Ordering::Less => {
                out.push(a[i].clone());
                i += 1;
            }
            Ordering::Greater => {
                out.push(b[j].clone());
                j += 1;
            }
            Ordering::Equal => {
                let prod = a[i].base.mul(&b[j].base);
                if prod.bit_len() > MAX_EXP_BASE_BITS {
                    return None;
                }
                out.push(ExpFactor {
                    var: a[i].var,
                    var_power: a[i].var_power,
                    base: prod,
                });
                i += 1;
                j += 1;
            }
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    (out.len() <= MAX_MONO_FACTORS).then_some(out)
}

impl CostExpr {
    /// Canonical sum `self + other`.
    #[must_use]
    pub fn add(&self, other: &Self) -> Self {
        let (Self::Sum(a), Self::Sum(b)) = (self, other) else {
            return Self::Unbounded;
        };
        let mut out = Vec::with_capacity(a.len() + b.len());
        let (mut i, mut j) = (0, 0);
        while i < a.len() && j < b.len() {
            match b[j].monomial.cmp(&a[i].monomial) {
                Ordering::Less => {
                    out.push(a[i].clone());
                    i += 1;
                }
                Ordering::Greater => {
                    out.push(b[j].clone());
                    j += 1;
                }
                Ordering::Equal => {
                    out.push(CostTerm {
                        coeff: a[i].coeff.add(&b[j].coeff),
                        monomial: a[i].monomial.clone(),
                    });
                    i += 1;
                    j += 1;
                }
            }
        }
        out.extend_from_slice(&a[i..]);
        out.extend_from_slice(&b[j..]);
        if out.len() > MAX_COST_TERMS {
            Self::Unbounded
        } else {
            Self::Sum(out)
        }
    }

    /// Canonical product `self * other`.
    #[must_use]
    pub fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let (Self::Sum(a), Self::Sum(b)) = (self, other) else {
            return Self::Unbounded;
        };
        let mut raw = Vec::with_capacity((a.len() * b.len()).min(MAX_COST_TERMS + 1));
        for ta in a {
            for tb in b {
                let Some(m) = ta.monomial.mul(&tb.monomial) else {
                    return Self::Unbounded;
                };
                raw.push(CostTerm {
                    coeff: ta.coeff.mul(&tb.coeff),
                    monomial: m,
                });
            }
        }
        Self::from_terms(raw)
    }

    /// Pointwise upper-bound join `max_join(a, b) >= max(a, b)` (idempotent).
    #[must_use]
    pub fn max_join(&self, other: &Self) -> Self {
        let (Self::Sum(a), Self::Sum(b)) = (self, other) else {
            return Self::Unbounded;
        };
        let mut out = Vec::with_capacity(a.len() + b.len());
        let (mut i, mut j) = (0, 0);
        while i < a.len() && j < b.len() {
            match b[j].monomial.cmp(&a[i].monomial) {
                Ordering::Less => {
                    out.push(a[i].clone());
                    i += 1;
                }
                Ordering::Greater => {
                    out.push(b[j].clone());
                    j += 1;
                }
                Ordering::Equal => {
                    let c = if a[i].coeff >= b[j].coeff {
                        a[i].coeff.clone()
                    } else {
                        b[j].coeff.clone()
                    };
                    out.push(CostTerm {
                        coeff: c,
                        monomial: a[i].monomial.clone(),
                    });
                    i += 1;
                    j += 1;
                }
            }
        }
        out.extend_from_slice(&a[i..]);
        out.extend_from_slice(&b[j..]);
        if out.len() > MAX_COST_TERMS {
            Self::Unbounded
        } else {
            Self::Sum(out)
        }
    }

    /// Pointwise lower-bound meet `min_join(a, b) <= min(a, b)` for `W_lb`.
    #[must_use]
    pub fn min_join(&self, other: &Self) -> Self {
        let (Self::Sum(a), Self::Sum(b)) = (self, other) else {
            return if self.is_unbounded() {
                other.clone()
            } else {
                self.clone()
            };
        };
        let mut out = Vec::new();
        let (mut i, mut j) = (0, 0);
        while i < a.len() && j < b.len() {
            match b[j].monomial.cmp(&a[i].monomial) {
                Ordering::Less => i += 1,
                Ordering::Greater => j += 1,
                Ordering::Equal => {
                    let c = if a[i].coeff <= b[j].coeff {
                        a[i].coeff.clone()
                    } else {
                        b[j].coeff.clone()
                    };
                    out.push(CostTerm {
                        coeff: c,
                        monomial: a[i].monomial.clone(),
                    });
                    i += 1;
                    j += 1;
                }
            }
        }
        Self::Sum(out)
    }
}
