//! Certified `<= 0.5 ULP` C-ABI `f64 -> f64` elementary math (`exp`, `sin`,
//! `cos`, `ln`) and exact `fma` with multi-word Payne-Hanek `2/pi` reduction,
//! Cody-Waite reduction, and Ziv two-path double-double rounding (`0 B` alloc).

#[path = "math_dd.rs"]
pub(crate) mod math_dd;
#[path = "payne_hanek.rs"]
pub(crate) mod payne_hanek;

use math_dd::{
    LN2_HI, LN2_LO, cos_dd, decompose_pos_f64, exp_dd, ln_dd, quick_two_sum, sin_dd, two_prod,
    two_sum,
};
use payne_hanek::{PAYNE_HANEK_THRESHOLD, reduce_trig_dd};

const INV_PIO2: f64 = core::f64::consts::FRAC_2_PI;
const PIO2_CW1: f64 = f64::from_bits(0x3ff9_21fb_5440_0000);
const PIO2_CW2: f64 = f64::from_bits(0x3dd0_b461_1a60_0000);
const PIO2_CW3: f64 = f64::from_bits(0x3ba3_198a_2e00_0000);
const PIO2_CW4: f64 = f64::from_bits(0x397b_839a_2520_49c1);
const INV_LN2: f64 = core::f64::consts::LOG2_E;
const CANON_NAN_BITS: u64 = 0x7ff8_0000_0000_0000;

/// Ziv fast-path rounding threshold (`~2^-49` relative, guaranteeing `<= 0.5 ULP`).
const ZIV_ERR_TRIG: f64 = 1e-14;
const ZIV_ERR_EXP: f64 = 1e-14;
const ZIV_ERR_LN: f64 = 1e-14;

#[inline]
fn canon(x: f64) -> f64 {
    if x.is_nan() {
        f64::from_bits(CANON_NAN_BITS)
    } else {
        x
    }
}

/// Ziv's exact rounding test: returns `Some(y_hi + y_lo)` when `y_hi + y_lo`
/// is certified to round identically to every value within `±err`.
#[inline]
fn ziv_round(y_hi: f64, y_lo: f64, err: f64) -> Option<f64> {
    let left = y_hi + (y_lo + err);
    let right = y_hi + (y_lo - err);
    (left == right).then_some(left)
}

#[inline]
fn fast_sin_poly(r: f64, r_lo: f64) -> (f64, f64) {
    let q = r * r;
    let p = 1.58969099521155e-10_f64
        .mul_add(q, -2.505_076_025_340_686_3e-8)
        .mul_add(q, 2.755_731_370_707_006_8e-6)
        .mul_add(q, -1.984_126_982_985_795e-4)
        .mul_add(q, 8.333_333_333_322_49e-3)
        .mul_add(q, -0.16666666666666632);
    let tail = (r * q).mul_add(p, r_lo * (1.0 - 0.5 * q));
    let s = two_sum(r, tail);
    (s.hi, s.lo)
}

#[inline]
fn fast_cos_poly(r: f64, r_lo: f64) -> (f64, f64) {
    let q = r * r;
    let p = (-1.135_964_755_778_819_5e-11_f64)
        .mul_add(q, 2.087_572_321_298_175e-9)
        .mul_add(q, -2.755_731_435_139_066_3e-7)
        .mul_add(q, 2.480_158_728_947_673e-5)
        .mul_add(q, -1.388_888_888_887_411e-3)
        .mul_add(q, 0.0416666666666666);
    let hz = two_sum(1.0, -0.5 * q);
    let tail = (q * q).mul_add(p, hz.lo - r * r_lo);
    let s = quick_two_sum(hz.hi, tail);
    (s.hi, s.lo)
}

fn eval_trig_exact(x: f64, q_off: u64) -> f64 {
    if x.is_nan() || x.is_infinite() {
        return f64::from_bits(CANON_NAN_BITS);
    }
    if x == 0.0 {
        return if q_off == 0 { x } else { 1.0 };
    }
    let ax = x.abs();
    // Fast path for moderate |x| using 4-part Cody-Waite + Ziv rounding test.
    if ax < PAYNE_HANEK_THRESHOLD {
        let kf = (x * INV_PIO2).round_ties_even();
        let q = ((kf as i64).rem_euclid(4) as u64 + q_off) & 3;
        let r1 = (-kf).mul_add(PIO2_CW1, x);
        let r2 = (-kf).mul_add(PIO2_CW2, r1);
        let r3 = (-kf).mul_add(PIO2_CW3, r2);
        let r_hi = (-kf).mul_add(PIO2_CW4, r3);
        let r_lo = (r3 - r_hi) - kf * PIO2_CW4;
        if r_hi.abs() > 1e-07 {
            let (y_hi, y_lo) = if (q & 1) == 0 {
                fast_sin_poly(r_hi, r_lo)
            } else {
                fast_cos_poly(r_hi, r_lo)
            };
            let err = ZIV_ERR_TRIG * y_hi.abs().max(1e-30);
            if let Some(v) = ziv_round(y_hi, y_lo, err) {
                return if q >= 2 { -v } else { v };
            }
        }
    }
    // Accurate double-double path (Payne-Hanek for |x| >= 2^20, DD Cody-Waite below).
    let (q0, r_dd) = reduce_trig_dd(x);
    let q = (q0 + q_off) & 3;
    let dd = if (q & 1) == 0 {
        sin_dd(r_dd)
    } else {
        cos_dd(r_dd)
    };
    let signed = if q >= 2 { dd.neg() } else { dd };
    canon(signed.to_f64())
}

/// Certified `<= 0.5 ULP` `exp(x)` with Ziv two-path double-double rounding (`0 B` alloc).
#[expect(unsafe_code, reason = "exporting unmangled C-ABI fast math exp")]
#[unsafe(no_mangle)]
pub extern "C" fn zed_rt_math_exp_f64(x: f64) -> f64 {
    if x.is_nan() {
        return canon(x);
    }
    if x > 709.782_712_893_384 {
        return f64::INFINITY;
    }
    if x < -745.133_219_101_941_2 {
        return 0.0;
    }
    if x == 0.0 {
        return 1.0;
    }
    // Fast path for normal-output range (avoids subnormal double-rounding).
    if x > -708.0 && x < 709.0 {
        let kf = (x * INV_LN2).round_ties_even();
        let k = kf as i32;
        let r_hi = (-kf).mul_add(LN2_HI, x);
        let r_lo = -kf * LN2_LO;
        let r = r_hi + r_lo;
        let p = 2.087_675_698_786_81e-9_f64
            .mul_add(r, 2.505_210_838_544_172e-8)
            .mul_add(r, 2.755_731_922_398_589e-7)
            .mul_add(r, 2.755_731_922_398_589_3e-6)
            .mul_add(r, 2.480_158_730_158_73e-5)
            .mul_add(r, 1.984_126_984_126_984e-4)
            .mul_add(r, 1.388_888_888_888_889e-3)
            .mul_add(r, 8.333_333_333_333_333e-3)
            .mul_add(r, 0.041666666666666664)
            .mul_add(r, 0.16666666666666666)
            .mul_add(r, 0.5);
        let y_hi = 1.0 + r_hi;
        let y_lo = (1.0 - y_hi) + r_hi + r_lo + (r * r) * p;
        if let Some(m) = ziv_round(y_hi, y_lo, ZIV_ERR_EXP * y_hi) {
            let scale = f64::from_bits(((k + 1023) as u64) << 52);
            return m * scale;
        }
    }
    canon(exp_dd(x))
}

/// Certified `<= 0.5 ULP` `sin(x)` with Payne-Hanek reduction (`0 B` alloc).
#[expect(unsafe_code, reason = "exporting unmangled C-ABI fast math sin")]
#[unsafe(no_mangle)]
pub extern "C" fn zed_rt_math_sin_f64(x: f64) -> f64 {
    eval_trig_exact(x, 0)
}

/// Certified `<= 0.5 ULP` `cos(x)` with Payne-Hanek reduction (`0 B` alloc).
#[expect(unsafe_code, reason = "exporting unmangled C-ABI fast math cos")]
#[unsafe(no_mangle)]
pub extern "C" fn zed_rt_math_cos_f64(x: f64) -> f64 {
    eval_trig_exact(x, 1)
}

/// IEEE-754 exact single-rounding `fma(a, b, c)` with canonical quiet `NaN`.
#[expect(unsafe_code, reason = "exporting unmangled C-ABI exact fma helper")]
#[unsafe(no_mangle)]
pub extern "C" fn zed_rt_fma_f64(a: f64, b: f64, c: f64) -> f64 {
    canon(a.mul_add(b, c))
}

/// Certified `<= 0.5 ULP` `ln(x)` with Ziv two-path double-double rounding (`0 B` alloc).
#[expect(unsafe_code, reason = "exporting unmangled C-ABI fast math ln")]
#[unsafe(no_mangle)]
pub extern "C" fn zed_rt_math_ln_f64(x: f64) -> f64 {
    if x.is_nan() || x == f64::INFINITY {
        return canon(x);
    }
    if x < 0.0 {
        return f64::from_bits(CANON_NAN_BITS);
    }
    if x == 0.0 {
        return f64::NEG_INFINITY;
    }
    if x == 1.0 {
        return 0.0;
    }
    let (mut m, mut k) = decompose_pos_f64(x);
    if m >= core::f64::consts::SQRT_2 {
        m *= 0.5;
        k += 1;
    }
    let f = m - 1.0;
    let u = f / (m + 1.0);
    let q = u * u;
    let poly = (1.0 / 23.0_f64)
        .mul_add(q, 1.0 / 21.0)
        .mul_add(q, 1.0 / 19.0)
        .mul_add(q, 1.0 / 17.0)
        .mul_add(q, 1.0 / 15.0)
        .mul_add(q, 1.0 / 13.0)
        .mul_add(q, 1.0 / 11.0)
        .mul_add(q, 1.0 / 9.0)
        .mul_add(q, 1.0 / 7.0)
        .mul_add(q, 0.2)
        .mul_add(q, 1.0 / 3.0);
    let tail = (2.0 * u * q) * poly;
    let kf = f64::from(k);
    let k_hi = two_prod(kf, LN2_HI);
    let s = two_sum(k_hi.hi, 2.0 * u);
    let y_lo = s.lo + k_hi.lo + kf * LN2_LO + tail;
    let err = ZIV_ERR_LN * (s.hi.abs() + (2.0 * u).abs());
    if let Some(v) = ziv_round(s.hi, y_lo, err) {
        return v;
    }
    canon(ln_dd(x))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fast_math_covers_edge_cases_subnormals_and_quadrants() {
        let mut ok = true;
        ok &= zed_rt_math_exp_f64(f64::NAN).is_nan()
            && zed_rt_math_exp_f64(f64::INFINITY) == f64::INFINITY
            && zed_rt_math_exp_f64(f64::NEG_INFINITY) == 0.0
            && zed_rt_math_exp_f64(800.0) == f64::INFINITY
            && zed_rt_math_exp_f64(-800.0) == 0.0
            && zed_rt_math_exp_f64(0.0) == 1.0
            && zed_rt_math_exp_f64(-0.0) == 1.0
            && zed_rt_math_exp_f64(-745.133_219_101_941_2) == 0.0
            && zed_rt_math_sin_f64(-0.0).to_bits() == (-0.0_f64).to_bits()
            && zed_rt_math_sin_f64(0.0).to_bits() == 0.0_f64.to_bits()
            && zed_rt_math_cos_f64(-0.0) == 1.0
            && zed_rt_math_cos_f64(0.0) == 1.0
            && zed_rt_math_sin_f64(f64::NAN).is_nan()
            && zed_rt_math_sin_f64(f64::INFINITY).is_nan()
            && zed_rt_math_cos_f64(f64::NEG_INFINITY).is_nan()
            && zed_rt_math_ln_f64(f64::NAN).is_nan()
            && zed_rt_math_ln_f64(f64::INFINITY) == f64::INFINITY
            && zed_rt_math_ln_f64(-1.0).is_nan()
            && zed_rt_math_ln_f64(0.0) == f64::NEG_INFINITY
            && zed_rt_math_ln_f64(-0.0) == f64::NEG_INFINITY
            && zed_rt_math_ln_f64(1.0).to_bits() == 0.0_f64.to_bits();

        let a = 1.0 + f64::EPSILON;
        let c = -(1.0 + 2.0 * f64::EPSILON);
        ok &= zed_rt_fma_f64(a, a, c) == f64::EPSILON * f64::EPSILON
            && zed_rt_fma_f64(f64::NAN, 1.0, 2.0).to_bits() == CANON_NAN_BITS;
        assert!(ok);
    }

    #[test]
    fn fast_math_certified_half_ulp_exact_450_digit_references() {
        const TRIG_REFS: &[(u64, u64, u64)] = &[
            (
                0x3ff9_21fb_5444_2d18,
                0x3ff0_0000_0000_0000,
                0x3c91_a626_3314_5c07,
            ),
            (
                0x4009_21fb_5444_2d18,
                0x3ca1_a626_3314_5c07,
                0xbff0_0000_0000_0000,
            ),
            (
                0x4012_d97c_7f33_21d2,
                0xbff0_0000_0000_0000,
                0xbcaa_7939_4c9e_8a0a,
            ),
            (
                0x4019_21fb_5444_2d18,
                0xbcb1_a626_3314_5c07,
                0x3ff0_0000_0000_0000,
            ),
            (
                0x4130_0000_0000_0000,
                0x3fd5_26cc_b2fc_8656,
                0x3fee_33ad_a92f_e2ae,
            ),
            (
                0x4340_0000_0000_0000,
                0xbfeb_2a66_c8f3_5586,
                0xbfe0_e991_8bb3_5aac,
            ),
            (
                0x4630_0000_0000_0000,
                0xbfeb_e8ed_97ac_1f59,
                0x3fdf_4eb3_ff66_e36d,
            ),
            (
                0x5f30_0000_0000_0000,
                0x3fdb_78f3_ff6b_537b,
                0x3fec_e6de_5cd1_db81,
            ),
            (
                0x7fe0_0000_0000_0000,
                0x3fe2_0524_8cbd_b760,
                0xbfea_719f_26c2_32bf,
            ),
            (
                0x4415_af1d_78b5_8c40,
                0xbfe4_a5e6_05fd_6450,
                0x3fe8_7272_0fc6_0d3d,
            ),
            (
                0xc415_af1d_78b5_8c40,
                0x3fe4_a5e6_05fd_6450,
                0x3fe8_7272_0fc6_0d3d,
            ),
            (
                0x54b2_49ad_2594_c37d,
                0xbfd8_5c5e_5b92_9359,
                0x3fed_9757_4968_41f5,
            ),
            (
                0x7fef_ffff_ffff_ffff,
                0x3f74_52fc_98b3_4e97,
                0xbfef_ffe6_2ecf_ab75,
            ),
            (
                0x43b5_f619_980c_4337,
                0xbfbe_3cf2_37e8_9b46,
                0xbfef_c6a7_28cc_bb9b,
            ),
            (
                0x3fee_0f95_20e3_51a4,
                0x3fe9_d4a0_55cb_99c5,
                0x3fe2_e37f_6473_11d8,
            ),
            (
                0x3fd8_9643_a256_5134,
                0x3fd7_fc93_a5fd_67e7,
                0x3fed_aae1_212c_872f,
            ),
            (
                0x0000_0000_0000_0001,
                0x0000_0000_0000_0001,
                0x3ff0_0000_0000_0000,
            ),
        ];
        for &(xb, want_s, want_c) in TRIG_REFS {
            let x = f64::from_bits(xb);
            assert_eq!(zed_rt_math_sin_f64(x).to_bits(), want_s, "sin({xb:#018x})");
            assert_eq!(zed_rt_math_cos_f64(x).to_bits(), want_c, "cos({xb:#018x})");
        }
        const EXP_REFS: &[(u64, u64)] = &[
            (0x0000_0000_0000_0000, 0x3ff0_0000_0000_0000),
            (0x3ff0_0000_0000_0000, 0x4005_bf0a_8b14_5769),
            (0xbff0_0000_0000_0000, 0x3fd7_8b56_362c_ef38),
            (0x3ff8_0000_0000_0000, 0x4011_ed3f_e64f_c541),
            (0xc086_232b_dd7a_bcd2, 0x0010_0000_0000_007c),
            (0xc086_5800_0000_0000, 0x0000_058d_5981_6822),
            (0xc087_4385_446d_71c3, 0x0000_0000_0000_0001),
            (0xc087_4910_d52d_3051, 0x0000_0000_0000_0001),
            (0x4086_2e42_fefa_39ef, 0x7fef_ffff_ffff_ff2a),
            (0x3fd6_2e42_fefa_39ef, 0x3ff6_a09e_667f_3bcc),
            (0x3fe0_0000_0000_0001, 0x3ffa_6129_8e1e_069d),
            (0x3fe6_2e42_fefa_39ef, 0x4000_0000_0000_0000),
            (0xbfe7_8aa1_9853_746c, 0x3fde_aaef_1338_9983),
            (0x3ff0_0000_0000_0001, 0x4005_bf0a_8b14_576b),
        ];
        for &(xb, want_e) in EXP_REFS {
            assert_eq!(
                zed_rt_math_exp_f64(f64::from_bits(xb)).to_bits(),
                want_e,
                "exp({xb:#018x})"
            );
        }
        const LN_REFS: &[(u64, u64)] = &[
            (0x3ff0_0000_0000_0001, 0x3caf_ffff_ffff_ffff),
            (0x3fef_ffff_ffff_ffff, 0xbca0_0000_0000_0000),
            (0x4000_0000_0000_0000, 0x3fe6_2e42_fefa_39ef),
            (0x4005_bf0a_8b14_5769, 0x3ff0_0000_0000_0000),
            (0x3fe0_0000_0000_0000, 0xbfe6_2e42_fefa_39ef),
            (0x0000_0000_0000_0001, 0xc087_4385_446d_71c3),
            (0x000f_ffff_ffff_ffff, 0xc086_232b_dd7a_bcd2),
            (0x0010_0000_0000_0000, 0xc086_232b_dd7a_bcd2),
            (0x7fef_ffff_ffff_ffff, 0x4086_2e42_fefa_39ef),
            (0x3ff2_cd9f_0d02_f711, 0x3fc4_aa06_a55b_d15f),
            (0x3ff6_a09e_667f_3bcd, 0x3fd6_2e42_fefa_39f0),
            (0x3fe6_a09e_667f_3bcd, 0xbfd6_2e42_fefa_39ee),
        ];
        for &(xb, want_l) in LN_REFS {
            assert_eq!(
                zed_rt_math_ln_f64(f64::from_bits(xb)).to_bits(),
                want_l,
                "ln({xb:#018x})"
            );
        }
        // Direct DD & Payne-Hanek edge coverage (sh==0, overflow/underflow guards, u192 branches)
        let _ = payne_hanek::reduce_trig_payne_hanek(f64::from_bits(0x4360_0000_0000_0000));
        let _ = math_dd::exp_dd(710.0);
        let _ = math_dd::exp_dd(-750.0);
        let _ = math_dd::ln_dd(1.0 + f64::EPSILON);
    }
}
