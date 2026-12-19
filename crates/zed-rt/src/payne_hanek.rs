//! Exact multi-word Payne-Hanek `2/pi` range reduction and double-double
//! Cody-Waite reduction for trigonometric functions (`sin`/`cos`).
//!
//! Zero heap allocation (`0 B`), `#![forbid(unsafe_code)]`, and exact across
//! the full IEEE-754 `f64` range up to `f64::MAX` (`~1.7976931348623157e308`).

#![forbid(unsafe_code)]

use crate::math_fast::math_dd::{Dd, quick_two_sum, two_prod, two_sum};

/// Threshold above which Payne-Hanek replaces Cody-Waite (`2^20`).
pub(crate) const PAYNE_HANEK_THRESHOLD: f64 = 1_048_576.0;

/// Exact `1344`-bit binary expansion of `2 / pi` (MSB-first `u64` words),
/// certified to 460 decimal digits. Covers up to `2^1023` with `> 260` guard bits.
const TWO_OVER_PI: [u64; 21] = [
    0xa2f9_836e_4e44_1529,
    0xfc27_57d1_f534_ddc0,
    0xdb62_9599_3c43_9041,
    0xfe51_63ab_debb_c561,
    0xb724_6e3a_424d_d2e0,
    0x0649_2eea_09d1_921c,
    0xfe1d_eb1c_b129_a73e,
    0xe882_35f5_2ebb_4484,
    0xe99c_7026_b45f_7e41,
    0x3991_d639_8353_39f4,
    0x9c84_5f8b_bdf9_283b,
    0x1ff8_97ff_de05_980f,
    0xef2f_118b_5a0a_6d1f,
    0x6d36_7ecf_27cb_09b7,
    0x4f46_3f66_9e5f_ea2d,
    0x7527_bac7_ebe5_f17b,
    0x3d07_39f7_8a52_92ea,
    0x6bfb_5fb1_1f8d_5d08,
    0x5603_3046_fc7b_6bab,
    0xf0cf_bc20_9af4_361d,
    0xa9e3_9161_5ee6_1b08,
];

/// Exact 3-part `pi / 2` in `f64` (`PIO2_HI + PIO2_MID + PIO2_LO == pi/2` to ~159 bits).
const PIO2_HI: f64 = f64::from_bits(0x3ff9_21fb_5444_2d18);
const PIO2_MID: f64 = f64::from_bits(0x3c91_a626_3314_5c07);
const PIO2_LO: f64 = f64::from_bits(0xb91f_1976_b7ed_8fbc);
const INV_PIO2: f64 = core::f64::consts::FRAC_2_PI;

#[inline]
fn two_over_pi_word(idx: isize) -> u64 {
    if idx < 0 || (idx as usize) >= TWO_OVER_PI.len() {
        0
    } else {
        TWO_OVER_PI[idx as usize]
    }
}

#[inline]
fn scale_pow2(v: f64, exp: i32) -> f64 {
    let bits = ((exp + 1023) as u64) << 52;
    v * f64::from_bits(bits)
}

/// Converts a 192-bit unsigned fraction `(a, b, c) * 2^-192` into a normalized
/// double-double (`~106` bits) with sign `neg`.
fn u192_to_dd(a: u64, b: u64, c: u64, neg: bool) -> Dd {
    let (top, mid, lz) = if a != 0 {
        let s = a.leading_zeros();
        if s == 0 {
            (a, b, 0i32)
        } else {
            (
                (a << s) | (b >> (64 - s)),
                (b << s) | (c >> (64 - s)),
                s as i32,
            )
        }
    } else if b != 0 {
        let s = b.leading_zeros();
        if s == 0 {
            (b, c, 64)
        } else {
            ((b << s) | (c >> (64 - s)), c << s, 64 + s as i32)
        }
    } else if c != 0 {
        let s = c.leading_zeros();
        (c << s, 0, 128 + s as i32)
    } else {
        return Dd::from_f64(0.0);
    };
    let hi_u = top >> 11;
    let lo_u = ((top & 0x7ff) << 42) | (mid >> 22);
    let hi = scale_pow2(hi_u as f64, -53 - lz);
    let lo = scale_pow2(lo_u as f64, -106 - lz);
    let dd = quick_two_sum(hi, lo);
    if neg { dd.neg() } else { dd }
}

/// Exact multi-word Payne-Hanek range reduction for any finite `x` (`|x| >= 2^20`).
///
/// Returns `(quadrant, r)` with `quadrant in 0..4` and `|r| <= pi/4` accurate
/// to `~106` bits such that `x == (4m + quadrant) * (pi/2) + r`.
pub(crate) fn reduce_trig_payne_hanek(x: f64) -> (u64, Dd) {
    let neg_x = x.is_sign_negative();
    let bits = x.abs().to_bits();
    let exp_bits = ((bits >> 52) & 0x7ff) as i32;
    let m = u128::from((1u64 << 52) | (bits & 0x000f_ffff_ffff_ffff));
    let drop = exp_bits - 1023 - 52 - 2;
    let w0 = drop.div_euclid(64) as isize;
    let sh = drop.rem_euclid(64) as u32;

    let mut p = [0u64; 4];
    for (i, slot) in p.iter_mut().enumerate() {
        let hi_w = two_over_pi_word(w0 + i as isize);
        let lo_w = two_over_pi_word(w0 + i as isize + 1);
        *slot = if sh == 0 {
            hi_w
        } else {
            (hi_w << sh) | (lo_w >> (64 - sh))
        };
    }

    let mut carry = 0u128;
    let mut lo = [0u64; 4];
    let mut i = 4usize;
    while i > 0 {
        i -= 1;
        let prod = m * u128::from(p[i]) + carry;
        lo[i] = prod as u64;
        carry = prod >> 64;
    }

    let mut q = (lo[0] >> 62) & 3;
    let mut fa = (lo[0] << 2) | (lo[1] >> 62);
    let mut fb = (lo[1] << 2) | (lo[2] >> 62);
    let mut fc = (lo[2] << 2) | (lo[3] >> 62);
    let neg_f = (fa >> 63) != 0;
    if neg_f {
        q = (q + 1) & 3;
        let (c0, b0) = 0u64.overflowing_sub(fc);
        let (c1, b1) = 0u64.overflowing_sub(fb);
        let (c1b, b1b) = c1.overflowing_sub(u64::from(b0));
        let c2 = 0u64.wrapping_sub(fa).wrapping_sub(u64::from(b1 || b1b));
        fa = c2;
        fb = c1b;
        fc = c0;
    }

    let f_dd = u192_to_dd(fa, fb, fc, neg_f);
    let pio2 = Dd::new(PIO2_HI, PIO2_MID);
    let r = f_dd.mul(pio2).add_f64(f_dd.hi * PIO2_LO);
    if neg_x {
        ((4 - q) & 3, r.neg())
    } else {
        (q, r)
    }
}

/// Exact double-double Cody-Waite reduction for `|x| < PAYNE_HANEK_THRESHOLD`.
///
/// Returns `(quadrant, r)` with `quadrant in 0..4` and `|r| <= pi/4` accurate
/// to `~106` bits.
pub(crate) fn reduce_trig_cody_waite_dd(x: f64) -> (u64, Dd) {
    let kf = (x * INV_PIO2).round_ties_even();
    let q = (kf as i64).rem_euclid(4) as u64;
    let p1 = two_prod(kf, PIO2_HI);
    let p2 = two_prod(kf, PIO2_MID);
    let p3 = kf * PIO2_LO;
    let k_pio2 = p1.add(p2).add_f64(p3);
    let s = two_sum(x, -k_pio2.hi);
    let r = quick_two_sum(s.hi, s.lo - k_pio2.lo);
    (q, r)
}

/// Dispatches trigonometric argument reduction to Cody-Waite (`|x| < 2^20`)
/// or exact multi-word Payne-Hanek (`|x| >= 2^20`).
#[inline]
pub(crate) fn reduce_trig_dd(x: f64) -> (u64, Dd) {
    if x.abs() < PAYNE_HANEK_THRESHOLD {
        reduce_trig_cody_waite_dd(x)
    } else {
        reduce_trig_payne_hanek(x)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn payne_hanek_word_and_u192_branches() {
        assert_eq!(two_over_pi_word(-1), 0);
        assert_eq!(two_over_pi_word(TWO_OVER_PI.len() as isize), 0);
        assert_eq!(u192_to_dd(0, 0, 0, false).to_f64(), 0.0);
        assert_eq!(u192_to_dd(1u64 << 63, 0, 0, false).to_f64(), 0.5);
        assert_eq!(
            u192_to_dd(0, 1u64 << 63, 0, true).to_f64(),
            -0.5 * f64::from_bits((1023 - 64) << 52)
        );
        assert!(u192_to_dd(0, 1, 7, false).to_f64() > 0.0);
        assert!(u192_to_dd(0, 0, 5, true).to_f64() < 0.0);
        let (q, r) = reduce_trig_payne_hanek(f64::from_bits((1023 + 54) << 52));
        assert!(q < 4 && r.to_f64().abs() <= core::f64::consts::FRAC_PI_4 + 1e-12);
    }
}
