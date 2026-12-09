//! Exact sparse multivariate polynomials over `zed_num::Rat` ordered in
//! graded lexicographic order by positional binder index (`§9.1` Rule 4).

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::fmt::Write as _;

use zed_hash::FastHashMap;
use zed_num::{Int, Rat};

use super::arena::SymArena;
use super::poly_expand::{emit_positive_term, emit_signed_term};
pub use super::poly_mono::Monomial;
use super::{MAX_EXACT_POW_BITS, SymCarrier, SymId, SymRefusal, WorkBudget};

/// Exact sparse multivariate polynomial over [`Rat`] in descending grlex order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Poly {
    pub(crate) carrier: SymCarrier,
    pub(crate) terms: Vec<(Monomial, Rat)>,
}

impl Poly {
    /// Zero polynomial for `carrier`.
    #[must_use]
    pub const fn zero(carrier: SymCarrier) -> Self {
        Self {
            carrier,
            terms: Vec::new(),
        }
    }

    /// Constant polynomial for `carrier`.
    #[must_use]
    pub fn constant(carrier: SymCarrier, coeff: Rat) -> Self {
        if coeff.is_zero() {
            Self::zero(carrier)
        } else {
            Self {
                carrier,
                terms: vec![(Monomial::one(), coeff)],
            }
        }
    }

    /// Single-variable polynomial `1 * v_{var_idx}`.
    #[must_use]
    pub fn var(carrier: SymCarrier, var_idx: u32) -> Self {
        Self {
            carrier,
            terms: vec![(Monomial::var(var_idx), Rat::one())],
        }
    }

    /// Scalar carrier of this polynomial.
    #[must_use]
    pub const fn carrier(&self) -> SymCarrier {
        self.carrier
    }

    /// Canonical terms sorted strictly in descending grlex order (`coeff != 0`).
    #[must_use]
    pub fn terms(&self) -> &[(Monomial, Rat)] {
        &self.terms
    }

    /// Returns `true` when this polynomial is identically zero.
    #[must_use]
    pub const fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// Returns the constant rational value if this polynomial has degree `0`.
    #[must_use]
    pub fn as_constant(&self) -> Option<Rat> {
        match self.terms.as_slice() {
            [] => Some(Rat::zero()),
            [(m, c)] if m.is_one() => Some(c.clone()),
            _ => None,
        }
    }

    /// Exact negation `-self`.
    #[must_use]
    pub fn neg(&self) -> Self {
        Self {
            carrier: self.carrier,
            terms: self
                .terms
                .iter()
                .map(|(m, c)| (m.clone(), c.neg()))
                .collect(),
        }
    }

    /// Exact addition `self + rhs` in `O(|self| + |rhs|)` respecting `budget`.
    pub fn poly_add(&self, rhs: &Self, budget: WorkBudget) -> Result<Self, SymRefusal> {
        check_same_carrier(self.carrier, rhs.carrier)?;
        merge_polys(self.carrier, &self.terms, &rhs.terms, false, budget)
    }

    /// Exact subtraction `self - rhs` in `O(|self| + |rhs|)` respecting `budget`.
    pub fn poly_sub(&self, rhs: &Self, budget: WorkBudget) -> Result<Self, SymRefusal> {
        check_same_carrier(self.carrier, rhs.carrier)?;
        merge_polys(self.carrier, &self.terms, &rhs.terms, true, budget)
    }

    /// Exact multiplication `self * rhs` with anti-blowup `WorkBudget` pre-check.
    pub fn poly_mul(&self, rhs: &Self, budget: WorkBudget) -> Result<Self, SymRefusal> {
        check_same_carrier(self.carrier, rhs.carrier)?;
        if self.is_zero() || rhs.is_zero() {
            return Ok(Self::zero(self.carrier));
        }
        let (m, n) = (self.terms.len(), rhs.terms.len());
        let min_out = m.saturating_add(n).saturating_sub(1);
        if min_out > budget.limit() {
            return Err(SymRefusal::BudgetExceeded {
                operation: "poly_mul",
                predicted: min_out,
                limit: budget.limit(),
            });
        }
        let mut acc: FastHashMap<Monomial, Rat> = FastHashMap::default();
        for (ma, ca) in &self.terms {
            for (mb, cb) in &rhs.terms {
                let mono = ma.checked_mul(mb).ok_or(SymRefusal::NumericOverflow {
                    max_bits: MAX_EXACT_POW_BITS,
                })?;
                let prod = ca.mul(cb);
                if prod.num_ref().bit_len() > MAX_EXACT_POW_BITS
                    || prod.den_ref().bit_len() > MAX_EXACT_POW_BITS
                {
                    return Err(SymRefusal::NumericOverflow {
                        max_bits: MAX_EXACT_POW_BITS,
                    });
                }
                if let Some(slot) = acc.get_mut(&mono) {
                    *slot = slot.add(&prod);
                } else {
                    if acc.len() >= budget.limit() {
                        return Err(SymRefusal::BudgetExceeded {
                            operation: "poly_mul",
                            predicted: acc.len().saturating_add(1),
                            limit: budget.limit(),
                        });
                    }
                    acc.insert(mono, prod);
                }
            }
        }
        Ok(finish_poly_map(self.carrier, acc))
    }

    /// Exact non-negative integer power `self ^ exp` with combinatorial
    /// pre-allocation refusal for `(x1 + ... + xk)^d`.
    pub fn poly_pow(&self, exp: u32, budget: WorkBudget) -> Result<Self, SymRefusal> {
        if exp == 0 {
            return Ok(Self::constant(self.carrier, Rat::one()));
        }
        if exp == 1 || self.is_zero() {
            return Ok(self.clone());
        }
        if let [(m, c)] = self.terms.as_slice() {
            let coeff = c
                .pow_checked(&Int::from(exp), MAX_EXACT_POW_BITS)
                .map_err(|_| SymRefusal::NumericOverflow {
                    max_bits: MAX_EXACT_POW_BITS,
                })?;
            let mono = m.checked_pow(exp).ok_or(SymRefusal::NumericOverflow {
                max_bits: MAX_EXACT_POW_BITS,
            })?;
            return Ok(Self {
                carrier: self.carrier,
                terms: vec![(mono, coeff)],
            });
        }
        let predicted = predict_pow_terms(self, exp);
        if predicted > budget.limit() {
            return Err(SymRefusal::BudgetExceeded {
                operation: "poly_pow",
                predicted,
                limit: budget.limit(),
            });
        }
        let mut acc = Self::constant(self.carrier, Rat::one());
        let mut base = self.clone();
        let mut e = exp;
        while e > 0 {
            if (e & 1) != 0 {
                acc = acc.poly_mul(&base, budget)?;
            }
            e >>= 1;
            if e > 0 {
                base = base.poly_mul(&base, budget)?;
            }
        }
        Ok(acc)
    }

    /// Exact partial derivative `d(self) / d(v_{var_idx})` in `O(|self|)` time.
    #[must_use]
    pub fn derivative(&self, var_idx: u32) -> Self {
        let mut out = Vec::with_capacity(self.terms.len());
        for (mono, coeff) in &self.terms {
            let Some(pos) = mono.factors.iter().position(|&(v, _)| v == var_idx) else {
                continue;
            };
            let (_, exp) = mono.factors[pos];
            let new_coeff = coeff.mul(&Rat::from_int(Int::from(exp)));
            let mut new_factors = Vec::with_capacity(mono.factors.len());
            for &(v, e) in &mono.factors {
                if v == var_idx {
                    if e > 1 {
                        new_factors.push((v, e - 1));
                    }
                } else {
                    new_factors.push((v, e));
                }
            }
            out.push((
                Monomial {
                    factors: new_factors,
                    total_degree: mono.total_degree.saturating_sub(1),
                },
                new_coeff,
            ));
        }
        out.sort_by(|a, b| a.0.cmp_grlex_desc(&b.0));
        Self {
            carrier: self.carrier,
            terms: out,
        }
    }

    /// Emits this canonical graded-lexicographic polynomial back into `arena`.
    pub fn to_sym_expr(&self, arena: &mut SymArena) -> Result<SymId, SymRefusal> {
        if !self.carrier.is_numeric() {
            return Err(SymRefusal::CarrierMismatch {
                expected: SymCarrier::Rat,
                found: self.carrier,
            });
        }
        let mut iter = self.terms.iter();
        let Some((first_m, first_c)) = iter.next() else {
            return Ok(arena.zero_of(self.carrier));
        };
        let mut acc = emit_signed_term(arena, self.carrier, first_m, first_c)?;
        for (m, c) in iter {
            if c.is_negative() {
                let pos_term = emit_positive_term(arena, self.carrier, m, &c.abs())?;
                acc = arena.sub(acc, pos_term);
            } else {
                let pos_term = emit_positive_term(arena, self.carrier, m, c)?;
                acc = arena.add(acc, pos_term);
            }
        }
        Ok(acc)
    }

    /// Formats this polynomial in canonical descending graded-lexicographic form.
    #[must_use]
    pub fn format_canonical(&self) -> String {
        if self.terms.is_empty() {
            return "0".to_owned();
        }
        let mut out = String::new();
        for (idx, (mono, coeff)) in self.terms.iter().enumerate() {
            let neg = coeff.is_negative();
            if idx == 0 {
                if neg {
                    out.push('-');
                }
            } else if neg {
                out.push_str(" - ");
            } else {
                out.push_str(" + ");
            }
            let mag = coeff.abs();
            if mono.is_one() || mag != Rat::one() {
                if self.carrier == SymCarrier::Int && mag.is_integer() {
                    let _ = write!(out, "{}", mag.num_ref());
                } else {
                    let _ = write!(out, "{mag}");
                }
                if !mono.is_one() {
                    out.push('*');
                }
            }
            for (fi, &(v, e)) in mono.factors.iter().enumerate() {
                if fi > 0 {
                    out.push('*');
                }
                if e == 1 {
                    let _ = write!(out, "v{v}");
                } else {
                    let _ = write!(out, "v{v}^{e}");
                }
            }
        }
        out
    }
}

pub(crate) fn check_same_carrier(a: SymCarrier, b: SymCarrier) -> Result<(), SymRefusal> {
    if a == b {
        Ok(())
    } else {
        Err(SymRefusal::CarrierMismatch {
            expected: a,
            found: b,
        })
    }
}

pub(crate) fn finish_poly_map(carrier: SymCarrier, acc: FastHashMap<Monomial, Rat>) -> Poly {
    let mut terms: Vec<(Monomial, Rat)> = acc.into_iter().filter(|(_, c)| !c.is_zero()).collect();
    terms.sort_by(|a, b| a.0.cmp_grlex_desc(&b.0));
    Poly { carrier, terms }
}

fn merge_polys(
    carrier: SymCarrier,
    lhs: &[(Monomial, Rat)],
    rhs: &[(Monomial, Rat)],
    sub: bool,
    budget: WorkBudget,
) -> Result<Poly, SymRefusal> {
    let operation = if sub { "poly_sub" } else { "poly_add" };
    let mut terms = Vec::with_capacity(lhs.len().max(rhs.len()));
    let (mut i, mut j) = (0usize, 0usize);
    while i < lhs.len() && j < rhs.len() {
        match lhs[i].0.cmp_grlex_desc(&rhs[j].0) {
            Ordering::Less => {
                push_term_checked(
                    &mut terms,
                    lhs[i].0.clone(),
                    lhs[i].1.clone(),
                    budget,
                    operation,
                )?;
                i += 1;
            }
            Ordering::Greater => {
                let c = if sub {
                    rhs[j].1.neg()
                } else {
                    rhs[j].1.clone()
                };
                push_term_checked(&mut terms, rhs[j].0.clone(), c, budget, operation)?;
                j += 1;
            }
            Ordering::Equal => {
                let c = if sub {
                    lhs[i].1.sub(&rhs[j].1)
                } else {
                    lhs[i].1.add(&rhs[j].1)
                };
                if !c.is_zero() {
                    push_term_checked(&mut terms, lhs[i].0.clone(), c, budget, operation)?;
                }
                i += 1;
                j += 1;
            }
        }
    }
    for (m, c) in &lhs[i..] {
        push_term_checked(&mut terms, m.clone(), c.clone(), budget, operation)?;
    }
    for (m, c) in &rhs[j..] {
        let coeff = if sub { c.neg() } else { c.clone() };
        push_term_checked(&mut terms, m.clone(), coeff, budget, operation)?;
    }
    Ok(Poly { carrier, terms })
}

fn push_term_checked(
    terms: &mut Vec<(Monomial, Rat)>,
    m: Monomial,
    c: Rat,
    budget: WorkBudget,
    operation: &'static str,
) -> Result<(), SymRefusal> {
    if terms.len() >= budget.limit() {
        return Err(SymRefusal::BudgetExceeded {
            operation,
            predicted: terms.len().saturating_add(1),
            limit: budget.limit(),
        });
    }
    terms.push((m, c));
    Ok(())
}

fn predict_pow_terms(poly: &Poly, exp: u32) -> usize {
    let k = poly.terms.len();
    let linear_bound = (exp as usize)
        .saturating_mul(k.saturating_sub(1))
        .saturating_add(1);
    let mut variables = zed_hash::FastHashSet::default();
    if !poly
        .terms
        .iter()
        .all(|(m, _)| m.factors.iter().all(|&(v, _)| variables.insert(v)))
    {
        return linear_bound;
    }
    let n = (exp as u128).saturating_add(k.saturating_sub(1) as u128);
    let r = (k.saturating_sub(1) as u128).min(exp as u128);
    let mut comb: u128 = 1;
    for i in 1..=r {
        let Some(prod) = comb.checked_mul(n - r + i) else {
            return usize::MAX;
        };
        comb = prod / i;
        if comb > usize::MAX as u128 {
            return usize::MAX;
        }
    }
    usize::try_from(comb)
        .unwrap_or(usize::MAX)
        .max(linear_bound)
}
