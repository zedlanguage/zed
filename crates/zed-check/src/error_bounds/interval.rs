//! Outward-rounded rational interval arithmetic and fixed-point container
//! bit-width helpers for frontend `@approx` checking (`zed-check::error_bounds`).

#![forbid(unsafe_code)]

use zed_num::{Int, Rat};
use zed_span::Span;

use super::plan::FixedContainer;
use super::{BoundInterval, ErrorBoundRefusal, rat_inv_pow2, rat_pow2};

const MAX_RAT_BITS: u64 = 64;
const PREC_BITS: u32 = 56;
const MAX_SHIFT: u16 = 256;

pub(super) fn fixed_bounds(int_bits: u16, frac_bits: u16, signed: bool) -> (Rat, Rat) {
    let ulp = rat_inv_pow2(frac_bits);
    if signed {
        let lim = rat_pow2(int_bits.saturating_sub(1));
        (lim.neg(), lim.sub(&ulp))
    } else {
        (Rat::zero(), rat_pow2(int_bits).sub(&ulp))
    }
}

pub(super) fn req_int_bits(iv: &BoundInterval, frac_bits: u16, signed: bool) -> Option<u16> {
    if !signed && iv.lo.is_negative() {
        return None;
    }
    let scale = rat_pow2(frac_bits);
    let ql = iv.lo.mul(&scale).floor();
    let qh = iv.hi.mul(&scale).ceil();
    let start = if signed { 1u16 } else { 0u16 };
    for m in start..=128u16 {
        let tot = u32::from(m) + u32::from(frac_bits);
        if tot == 0 || tot > 128 {
            continue;
        }
        let (min_q, max_q) = if signed {
            let l = Int::pow2(m - 1 + frac_bits);
            (l.neg(), l.sub(&Int::one()))
        } else {
            let l = Int::pow2(m + frac_bits);
            (Int::zero(), l.sub(&Int::one()))
        };
        if ql >= min_q && qh <= max_q {
            return Some(m);
        }
    }
    None
}

pub(super) const fn container_for_total(bits: u16) -> Option<FixedContainer> {
    if bits == 0 || bits > 128 {
        None
    } else if bits <= 16 {
        Some(FixedContainer::I16)
    } else if bits <= 32 {
        Some(FixedContainer::I32)
    } else if bits <= 64 {
        Some(FixedContainer::I64)
    } else {
        Some(FixedContainer::I128)
    }
}

pub(super) fn iv_pt(v: Rat) -> BoundInterval {
    BoundInterval {
        lo: v.clone(),
        hi: v,
    }
}

pub(super) fn iv_neg(a: &BoundInterval) -> BoundInterval {
    BoundInterval {
        lo: a.hi.neg(),
        hi: a.lo.neg(),
    }
}

pub(super) fn iv_max_abs(a: &BoundInterval) -> Rat {
    let x = a.lo.abs();
    let y = a.hi.abs();
    if x >= y { x } else { y }
}

pub(super) fn iv_min_abs(a: &BoundInterval) -> Rat {
    if !a.lo.is_positive() && !a.hi.is_negative() {
        Rat::zero()
    } else if a.lo.is_positive() {
        a.lo.clone()
    } else {
        a.hi.neg()
    }
}

pub(super) fn iv_abs(a: &BoundInterval) -> BoundInterval {
    if !a.lo.is_negative() {
        a.clone()
    } else if !a.hi.is_positive() {
        iv_neg(a)
    } else {
        BoundInterval {
            lo: Rat::zero(),
            hi: iv_max_abs(a),
        }
    }
}

pub(super) fn iv_inflate(a: &BoundInterval, r: &Rat) -> BoundInterval {
    BoundInterval {
        lo: round_down(&a.lo.sub(r)),
        hi: round_up(&a.hi.add(r)),
    }
}

pub(super) fn iv_add(a: &BoundInterval, b: &BoundInterval) -> BoundInterval {
    BoundInterval {
        lo: round_down(&a.lo.add(&b.lo)),
        hi: round_up(&a.hi.add(&b.hi)),
    }
}

pub(super) fn iv_sub(a: &BoundInterval, b: &BoundInterval) -> BoundInterval {
    BoundInterval {
        lo: round_down(&a.lo.sub(&b.hi)),
        hi: round_up(&a.hi.sub(&b.lo)),
    }
}

pub(super) fn iv_mul(a: &BoundInterval, b: &BoundInterval) -> BoundInterval {
    let ps = [
        a.lo.mul(&b.lo),
        a.lo.mul(&b.hi),
        a.hi.mul(&b.lo),
        a.hi.mul(&b.hi),
    ];
    let mut lo = ps[0].clone();
    let mut hi = ps[0].clone();
    for p in &ps[1..] {
        if *p < lo {
            lo = p.clone();
        }
        if *p > hi {
            hi = p.clone();
        }
    }
    BoundInterval {
        lo: round_down(&lo),
        hi: round_up(&hi),
    }
}

pub(super) fn iv_recip(a: &BoundInterval, span: Span) -> Result<BoundInterval, ErrorBoundRefusal> {
    if !a.lo.is_positive() && !a.hi.is_negative() {
        return Err(ErrorBoundRefusal::Singularity {
            span,
            op: "/",
            interval: a.clone(),
        });
    }
    let lo = a.hi.recip().unwrap_or_default();
    let hi = a.lo.recip().unwrap_or_default();
    Ok(BoundInterval {
        lo: round_down(&lo),
        hi: round_up(&hi),
    })
}

pub(super) fn round_down(r: &Rat) -> Rat {
    let (nb, db) = (r.num_ref().bit_len(), r.den_ref().bit_len());
    if nb <= MAX_RAT_BITS && db <= u64::from(MAX_SHIFT) + MAX_RAT_BITS {
        return r.clone();
    }
    let mag_exp = nb as i64 - db as i64;
    let exp = mag_exp - i64::from(PREC_BITS);
    if exp >= 0 {
        let sc = Int::pow2(u16::try_from(exp).unwrap_or(u16::MAX));
        let q = r
            .num_ref()
            .div_floor(&r.den_ref().mul(&sc))
            .unwrap_or_default();
        Rat::from_int(q.mul(&sc))
    } else {
        if mag_exp < -i64::from(MAX_SHIFT) {
            return if r.is_negative() {
                rat_inv_pow2(MAX_SHIFT).neg()
            } else {
                Rat::zero()
            };
        }
        let sc = Int::pow2(exp.saturating_neg().min(i64::from(MAX_SHIFT)) as u16);
        let q = r
            .num_ref()
            .mul(&sc)
            .div_floor(r.den_ref())
            .unwrap_or_default();
        Rat::new(q, sc).unwrap_or_default()
    }
}

pub(super) fn add_nonneg_up(a: &Rat, b: &Rat) -> Rat {
    if a.is_zero() {
        return round_up(b);
    }
    if b.is_zero() {
        return round_up(a);
    }
    let ea = (a.num_ref().bit_len() as i64) - (a.den_ref().bit_len() as i64);
    let eb = (b.num_ref().bit_len() as i64) - (b.den_ref().bit_len() as i64);
    let gap = i64::from(PREC_BITS) + 4;
    if ea - eb >= gap {
        let factor = Rat::one().add(&rat_inv_pow2(PREC_BITS as u16));
        return round_up(&a.mul(&factor));
    }
    if eb - ea >= gap {
        let factor = Rat::one().add(&rat_inv_pow2(PREC_BITS as u16));
        return round_up(&b.mul(&factor));
    }
    round_up(&a.add(b))
}

pub(super) fn mul_nonneg_up(a: &Rat, b: &Rat) -> Rat {
    if a.is_zero() || b.is_zero() {
        return Rat::zero();
    }
    let ea = (a.num_ref().bit_len() as i64) - (a.den_ref().bit_len() as i64);
    let eb = (b.num_ref().bit_len() as i64) - (b.den_ref().bit_len() as i64);
    if ea + eb + 2 <= -i64::from(MAX_SHIFT) {
        return rat_inv_pow2(MAX_SHIFT);
    }
    round_up(&a.mul(b))
}

pub(super) fn round_up(r: &Rat) -> Rat {
    let (nb, db) = (r.num_ref().bit_len(), r.den_ref().bit_len());
    if nb <= MAX_RAT_BITS && db <= u64::from(MAX_SHIFT) + MAX_RAT_BITS {
        return r.clone();
    }
    round_down(&r.neg()).neg()
}
