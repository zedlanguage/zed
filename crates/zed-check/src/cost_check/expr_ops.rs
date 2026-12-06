//! Canonical algebraic operations (`add`, `mul`, `pow_u16`, `max_join`, `min_join`,
//! `asymptotic_normal_form`, `substitute`, `log_upper`) and ZIR projection for
//! `zed-check::cost_check`.

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use zed_num::{Int, Rat};
use zed_zir::CostHint;

use super::expr::{CostExpr, CostTerm, ExpFactor, MAX_COST_TERMS, MAX_EXP_BASE_BITS, SizeVar};
use super::expr_dom::monomial_big_o_dominates;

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

    /// Raises `self` to a small integer power `exp` (iterative squaring).
    #[must_use]
    pub fn pow_u16(&self, mut exp: u16) -> Self {
        if exp == 0 {
            return Self::constant(1);
        }
        let mut acc = Self::constant(1);
        let mut base = self.clone();
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul(&base);
                if acc.is_unbounded() {
                    return Self::Unbounded;
                }
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base);
                if base.is_unbounded() {
                    return Self::Unbounded;
                }
            }
        }
        acc
    }

    /// Pointwise upper-bound join `max_join(a, b) >= max(a, b)`.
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

    /// Drops constant factors and asymptotically dominated monomials for `f::cost` / `f::depth`.
    #[must_use]
    pub fn asymptotic_normal_form(&self) -> Self {
        let Self::Sum(ts) = self else {
            return Self::Unbounded;
        };
        if ts.is_empty() {
            return Self::constant(1);
        }
        let mut kept: Vec<CostTerm> = Vec::new();
        for t in ts {
            if kept
                .iter()
                .any(|k| monomial_big_o_dominates(&k.monomial, &t.monomial))
            {
                continue;
            }
            kept.retain(|k| !monomial_big_o_dominates(&t.monomial, &k.monomial));
            kept.push(CostTerm {
                coeff: Rat::one(),
                monomial: t.monomial.clone(),
            });
        }
        Self::from_terms(kept)
    }

    /// Closed-world upper-bound substitution of caller argument size expressions
    /// for callee parameter size variables (any unmapped callee `SizeVar` fails
    /// closed to [`CostExpr::Unbounded`] so callee size variables never hijack
    /// caller parameters).
    #[must_use]
    pub fn substitute(&self, map: &[(SizeVar, CostExpr)]) -> Self {
        let Self::Sum(ts) = self else {
            return Self::Unbounded;
        };
        let mut acc = Self::zero();
        for t in ts {
            let mut term_val = Self::from_rat(t.coeff.clone());
            for &(v, p) in &t.monomial.poly {
                let rep = lookup_var_sub(map, v);
                term_val = term_val.mul(&rep.pow_u16(p));
            }
            for &(v, l) in &t.monomial.logs {
                let rep = lookup_var_log_sub(map, v);
                term_val = term_val.mul(&rep.pow_u16(l));
            }
            for ef in &t.monomial.exps {
                let rep = lookup_var_exp_sub(map, ef);
                term_val = term_val.mul(&rep);
            }
            acc = acc.add(&term_val);
        }
        acc
    }

    /// Closed-world lower-bound substitution for `W_lb`: maps any unmapped or
    /// `Unbounded` callee size variable to `0` (and never produces `Unbounded`).
    #[must_use]
    pub fn substitute_lower(&self, map: &[(SizeVar, CostExpr)]) -> Self {
        let Self::Sum(ts) = self else {
            return Self::zero();
        };
        let mut acc = Self::zero();
        for t in ts {
            if !t.monomial.logs.is_empty() {
                continue;
            }
            let mut term_val = Self::from_rat(t.coeff.clone());
            for &(v, p) in &t.monomial.poly {
                match map.iter().find(|(k, _)| *k == v) {
                    Some((_, e)) if !e.is_unbounded() => {
                        let pw = e.pow_u16(p);
                        if pw.is_unbounded() {
                            term_val = Self::zero();
                            break;
                        }
                        term_val = term_val.mul(&pw);
                    }
                    _ => {
                        term_val = Self::zero();
                        break;
                    }
                }
            }
            if term_val.is_zero() || term_val.is_unbounded() {
                continue;
            }
            let next = acc.add(&term_val);
            if !next.is_unbounded() {
                acc = next;
            }
        }
        acc
    }

    /// Ceiling sum of coefficients in `self.log_upper()` (at least `1`), used to
    /// ensure parallel work upper bounds always discharge multi-variable log spans.
    #[must_use]
    pub(super) fn log_upper_coeff_sum(&self) -> u64 {
        let Self::Sum(ts) = self.log_upper() else {
            return 1;
        };
        let sum: u64 = ts.iter().fold(0u64, |acc, t| {
            acc.saturating_add(t.coeff.ceil().to_u64().unwrap_or(1))
        });
        sum.max(1)
    }

    /// Computes a sound base-2 logarithm upper bound `log2(self)` for parallel depth and `@cost(log(...))`.
    #[must_use]
    pub fn log_upper(&self) -> Self {
        let Self::Sum(ts) = self else {
            return Self::Unbounded;
        };
        if ts.is_empty() {
            return Self::constant(1);
        }
        let mut acc = Self::zero();
        for t in ts {
            let mut term_log = Self::zero();
            for &(v, p) in &t.monomial.poly {
                term_log = term_log.add(&Self::constant(u64::from(p)).mul(&Self::log_var(v)));
            }
            for &(v, _) in &t.monomial.logs {
                term_log = term_log.max_join(&Self::log_var(v));
            }
            for ef in &t.monomial.exps {
                let bits = ef.base.bit_len().max(1);
                let exp_log = Self::constant(bits).mul(&Self::var(ef.var).pow_u16(ef.var_power));
                term_log = term_log.add(&exp_log);
            }
            if term_log.is_zero() {
                let c = t.coeff.ceil().to_u64().unwrap_or(u64::MAX);
                let l = if c <= 1 {
                    1
                } else {
                    u64::from(64 - (c - 1).leading_zeros())
                };
                term_log = Self::constant(l);
            }
            acc = acc.max_join(&term_log);
        }
        if acc.is_zero() {
            Self::constant(1)
        } else {
            acc
        }
    }
}

/// Computes `base^(coeff^var_power)` when `coeff` is a positive integer and the
/// resulting exponential base fits within [`MAX_EXP_BASE_BITS`].
pub(super) fn pow_exp_base(base: &Int, coeff: &Rat, var_power: u16) -> Option<Int> {
    if !coeff.is_integer() || !coeff.is_positive() {
        return None;
    }
    let c = coeff.num().to_u64()?;
    let exp = c.checked_pow(u32::from(var_power))?;
    if exp == 0 || base < &Int::from(2) || base.bit_len() > MAX_EXP_BASE_BITS {
        return None;
    }
    let mut acc = Int::one();
    let mut cur = base.clone();
    let mut rem = exp;
    while rem > 0 {
        if rem & 1 == 1 {
            acc = acc.mul(&cur);
            if acc.bit_len() > MAX_EXP_BASE_BITS {
                return None;
            }
        }
        rem >>= 1;
        if rem > 0 {
            cur = cur.mul(&cur);
            if cur.bit_len() > MAX_EXP_BASE_BITS {
                return None;
            }
        }
    }
    Some(acc)
}

fn lookup_var_sub(map: &[(SizeVar, CostExpr)], v: SizeVar) -> CostExpr {
    match map.iter().find(|(k, _)| *k == v) {
        Some((_, e)) => e.clone(),
        None => CostExpr::Unbounded,
    }
}

fn lookup_var_log_sub(map: &[(SizeVar, CostExpr)], v: SizeVar) -> CostExpr {
    match map.iter().find(|(k, _)| *k == v) {
        None => CostExpr::Unbounded,
        Some((_, e)) => e.log_upper(),
    }
}

fn lookup_var_exp_sub(map: &[(SizeVar, CostExpr)], ef: &ExpFactor) -> CostExpr {
    match map.iter().find(|(k, _)| *k == ef.var) {
        None => CostExpr::Unbounded,
        Some((_, CostExpr::Sum(ts))) if ts.is_empty() => CostExpr::constant(1),
        Some((_, CostExpr::Sum(ts))) if ts.len() == 1 && ts[0].monomial.is_const() => {
            let Some(k) = ts[0].coeff.ceil().to_u64() else {
                return CostExpr::Unbounded;
            };
            let Some(p) = k.checked_pow(u32::from(ef.var_power)) else {
                return CostExpr::Unbounded;
            };
            if p > 60 {
                return CostExpr::Unbounded;
            }
            let mut res = Int::one();
            for _ in 0..p {
                res = res.mul(&ef.base);
            }
            CostExpr::from_rat(Rat::from_int(res))
        }
        Some((_, CostExpr::Sum(ts)))
            if ts.len() == 1
                && ts[0].monomial.poly.len() == 1
                && ts[0].monomial.poly[0].1 == 1
                && ts[0].monomial.logs.is_empty()
                && ts[0].monomial.exps.is_empty() =>
        {
            match pow_exp_base(&ef.base, &ts[0].coeff, ef.var_power) {
                Some(eff_base) => {
                    CostExpr::exp_var(ts[0].monomial.poly[0].0, eff_base, ef.var_power)
                }
                None => CostExpr::Unbounded,
            }
        }
        _ => CostExpr::Unbounded,
    }
}

/// Projects `(W_lb, W_ub, D_ub, alloc_bytes_ub)` to ZIR `CostHint::WorkSpan`.
#[must_use]
pub fn to_zir_cost_hint(
    work_lb: &CostExpr,
    work_ub: &CostExpr,
    depth_ub: &CostExpr,
    alloc_bytes_ub: &CostExpr,
) -> CostHint {
    let w_lb = work_lb.constant_floor_u64();
    let w_ub = work_ub.eval_const_u64().unwrap_or(u64::MAX).max(w_lb);
    let d_ub = depth_ub.eval_const_u64().unwrap_or(u64::MAX).min(w_ub);
    let alloc = alloc_bytes_ub.eval_const_u64().unwrap_or(u64::MAX);
    CostHint::WorkSpan {
        work_lb: w_lb,
        work_ub: w_ub,
        depth_ub: d_ub,
        alloc_bytes_ub: alloc,
        super_constant: work_ub.is_super_constant(),
    }
}
