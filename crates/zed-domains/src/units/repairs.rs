//! Exact `BaseExpansion` symbolic scale arithmetic and closed repair suggestions
//! for undeclared unit spellings (`§4.2`, `§4.4`, `§4.6`, `§4.9`, `§4.11`).

use std::cmp::Ordering;

use zed_num::{Int, Rat};

use crate::units::parse::fold_unit_lookalikes;
use crate::units::registry::UnitRegistry;
use crate::units::{UnitAxisId, UnitVec};

const MAX_FACTOR_BITS: u64 = 4096;
const MAX_ROOT_DEGREE: u32 = 256;

/// Exact full base-expanded representation of a unit (`§4.9`, `§4.11`).
///
/// Represents `rational_factor * pi^pi_power * prod(b_i ^ q_i) * base_vec`, where
/// every axis in `base_vec` is a `#base` coordinate and `fractional_factors` holds
/// any remaining non-integer-exponent positive rational bases `(b_i, q_i)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BaseExpansion {
    /// Exponent vector strictly in `#base` coordinate axes.
    pub base_vec: UnitVec,
    /// Exact rational scale factor from integer-power contributions.
    pub rational_factor: Rat,
    /// Exact rational power of `pi`.
    pub pi_power: Rat,
    /// Remaining non-integer rational powers `(base, exp)` with `base != 1`.
    pub fractional_factors: Vec<(Rat, Rat)>,
}

impl BaseExpansion {
    /// Identity base expansion (`1`).
    #[must_use]
    pub const fn one() -> Self {
        Self {
            base_vec: UnitVec::one(),
            rational_factor: Rat::one(),
            pi_power: Rat::zero(),
            fractional_factors: Vec::new(),
        }
    }

    /// Base expansion of a single `#base` coordinate axis (`1 * axis^1`).
    #[must_use]
    pub fn from_base_axis(axis: UnitAxisId) -> Self {
        Self {
            base_vec: UnitVec::from_axis(axis),
            rational_factor: Rat::one(),
            pi_power: Rat::zero(),
            fractional_factors: Vec::new(),
        }
    }

    /// Multiplies this expansion by `factor * pi^pi_power`.
    #[must_use]
    pub fn scaled(&self, factor: &Rat, pi_power: i32) -> Self {
        Self {
            base_vec: self.base_vec.clone(),
            rational_factor: self.rational_factor.mul(factor),
            pi_power: self
                .pi_power
                .add(&Rat::from_int(Int::from(i64::from(pi_power)))),
            fractional_factors: self.fractional_factors.clone(),
        }
    }

    /// Computes `self * other^exp` exactly.
    #[must_use]
    pub fn mul_pow(&self, other: &Self, exp: &Rat) -> Self {
        if exp.is_zero() {
            return self.clone();
        }
        let mut out = self.clone();
        out.base_vec = out.base_vec.add_scaled(&other.base_vec, exp);
        out.pi_power = out.pi_power.add(&other.pi_power.mul(exp));
        apply_factor_pow(&mut out, &other.rational_factor, exp);
        for (base, q) in &other.fractional_factors {
            apply_factor_pow(&mut out, base, &q.mul(exp));
        }
        out
    }

    /// Returns `true` iff `self` and `other` share the exact same `#base` dimension
    /// and their conversion ratio is purely rational (`pi_power == 0`, zero radicals).
    #[must_use]
    pub fn has_rational_ratio_to(&self, other: &Self) -> bool {
        self.rational_ratio_to(other).is_some()
    }

    /// Returns `Some(r)` when `self / other == r` is an exact rational ratio with
    /// matching `#base` dimensions (`pi_power == 0` and exact rational root collapse).
    #[must_use]
    pub fn rational_ratio_to(&self, other: &Self) -> Option<Rat> {
        if self.base_vec != other.base_vec {
            return None;
        }
        let ratio = self.mul_pow(other, &Rat::from_int(Int::from(-1)));
        if !ratio.pi_power.is_zero() {
            return None;
        }
        let extra = resolve_fractional_factors(&ratio.fractional_factors)?;
        Some(ratio.rational_factor.mul(&extra))
    }
}

fn apply_factor_pow(out: &mut BaseExpansion, base: &Rat, exp: &Rat) {
    if exp.is_zero() || *base == Rat::one() {
        return;
    }
    if exp.is_integer()
        && let Ok(powered) = base.pow_checked(exp.num_ref(), MAX_FACTOR_BITS)
    {
        out.rational_factor = out.rational_factor.mul(&powered);
        return;
    }
    if let Some(pos) = out.fractional_factors.iter().position(|(b, _)| b == base) {
        let combined = out.fractional_factors[pos].1.add(exp);
        if combined.is_zero() {
            out.fractional_factors.swap_remove(pos);
        } else if combined.is_integer()
            && let Ok(powered) = base.pow_checked(combined.num_ref(), MAX_FACTOR_BITS)
        {
            out.fractional_factors.swap_remove(pos);
            out.rational_factor = out.rational_factor.mul(&powered);
        } else {
            out.fractional_factors[pos].1 = combined;
        }
    } else {
        out.fractional_factors.push((base.clone(), exp.clone()));
    }
}

fn resolve_fractional_factors(factors: &[(Rat, Rat)]) -> Option<Rat> {
    if factors.is_empty() {
        return Some(Rat::one());
    }
    let mut d_int = Int::one();
    for (_, exp) in factors {
        d_int = d_int.lcm(exp.den_ref());
        if d_int
            .as_small()
            .is_none_or(|v| v <= 0 || v > i64::from(MAX_ROOT_DEGREE))
        {
            return None;
        }
    }
    let degree = d_int.as_small().unwrap_or(1) as u32;
    let mut prod = Rat::one();
    for (base, exp) in factors {
        let mult = d_int.div_euclid(exp.den_ref()).unwrap_or(Int::one());
        let scaled_exp = exp.num_ref().mul(&mult);
        let term = base.pow_checked(&scaled_exp, MAX_FACTOR_BITS).ok()?;
        prod = prod.mul(&term);
        if prod.num_ref().bit_len() > MAX_FACTOR_BITS || prod.den_ref().bit_len() > MAX_FACTOR_BITS
        {
            return None;
        }
    }
    let u = exact_nth_root(prod.num_ref(), degree)?;
    let v = exact_nth_root(prod.den_ref(), degree)?;
    Some(Rat::new(u, v).unwrap_or(Rat::one()))
}

fn exact_nth_root(target: &Int, d: u32) -> Option<Int> {
    if d <= 1 || *target == Int::one() {
        return Some(target.clone());
    }
    let two = Int::from(2);
    let one = Int::one();
    let bits = target.bit_len();
    let lo_shift = (bits.saturating_sub(1) / u64::from(d)) as u16;
    let hi_shift = bits.div_ceil(u64::from(d)) as u16;
    let mut lo = Int::pow2(lo_shift);
    let mut hi = Int::pow2(hi_shift);
    while lo <= hi {
        let mid = lo.add(&hi).div_euclid(&two).unwrap_or(Int::zero());
        match cmp_pow(&mid, d, target) {
            Ordering::Equal => return Some(mid),
            Ordering::Less => lo = mid.add(&one),
            Ordering::Greater => hi = mid.sub(&one),
        }
    }
    None
}

fn cmp_pow(base: &Int, mut exp: u32, target: &Int) -> Ordering {
    let mut acc = Int::one();
    let mut p = base.clone();
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = acc.mul(&p);
            if acc > *target {
                return Ordering::Greater;
            }
        }
        exp >>= 1;
        if exp > 0 {
            p = p.mul(&p);
            if p > *target {
                return Ordering::Greater;
            }
        }
    }
    acc.cmp(target)
}

pub(crate) fn suggest_undeclared_repairs(registry: &UnitRegistry, name: &str) -> Vec<String> {
    let mut repairs = Vec::new();
    match name {
        "KB" => push_if_declared(registry, &mut repairs, &["kB", "KiB"]),
        "Kb" => push_if_declared(registry, &mut repairs, &["kbit", "Kibit"]),
        "Mb" => push_if_declared(registry, &mut repairs, &["Mbit", "MB"]),
        "Gb" => push_if_declared(registry, &mut repairs, &["Gbit", "GB"]),
        "Tb" => push_if_declared(registry, &mut repairs, &["Tbit", "TB"]),
        "char" | "chars" => push_if_declared(registry, &mut repairs, &["char16", "codepoint"]),
        _ => {}
    }
    if let Some((stem, digits)) = split_implicit_power(name)
        && registry.lookup_name(stem).is_some()
    {
        let sug = format!("{stem}^{digits}");
        if !repairs.contains(&sug) {
            repairs.push(sug);
        }
    }
    if let Some(singular) = name.strip_suffix('s')
        && !singular.is_empty()
        && registry.lookup_name(singular).is_some()
    {
        let sug = singular.to_owned();
        if !repairs.contains(&sug) {
            repairs.push(sug);
        }
    }
    let folded = fold_unit_lookalikes(name);
    if folded != name && registry.lookup_name(&folded).is_some() && !repairs.contains(&folded) {
        repairs.push(folded);
    }
    repairs
}

fn push_if_declared(registry: &UnitRegistry, repairs: &mut Vec<String>, candidates: &[&str]) {
    for &c in candidates {
        if registry.lookup_name(c).is_some() {
            repairs.push(c.to_owned());
        }
    }
}

fn split_implicit_power(name: &str) -> Option<(&str, &str)> {
    let digit_start = name
        .char_indices()
        .rev()
        .take_while(|(_, ch)| ch.is_ascii_digit())
        .last()
        .map(|(idx, _)| idx)?;
    if digit_start == 0 || name[digit_start..].starts_with('0') {
        return None;
    }
    Some((&name[..digit_start], &name[digit_start..]))
}
