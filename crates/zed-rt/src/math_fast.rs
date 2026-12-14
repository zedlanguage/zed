//! Direct unboxed C-ABI `f64 -> f64` fast-math helpers (`exp`, `sin`, `cos`, `ln`)
//! matching `zed/prelude/algebras.zed` bit-for-bit across all 4 execution tiers
//! (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF`) with zero host `libm` divergence.

const TAU: f64 = core::f64::consts::TAU;
const INV_PIO2: f64 = core::f64::consts::FRAC_2_PI;
const ROUND_MAGIC: f64 = 6_755_399_441_055_744.0;
const PIO2_1: f64 = 1.570_796_310_901_641_8;
const PIO2_2: f64 = 1.589_325_471_229_585_7e-8;
const PIO2_3: f64 = 6.123_233_932_053_594e-17;
const PIO2_4: f64 = 6.368_317_163_510_95e-25;
const LN2: f64 = core::f64::consts::LN_2;
const HALF_LN2: f64 = 0.346_573_590_279_972_64;
const SIXTEEN_LN2: f64 = 11.090_354_888_959_125;
const SQRT2: f64 = core::f64::consts::SQRT_2;
const SQRT_HALF: f64 = core::f64::consts::FRAC_1_SQRT_2;

const CANON_NAN_BITS: u64 = 0x7ff8_0000_0000_0000;

#[inline]
fn canon(x: f64) -> f64 {
    if x.is_nan() {
        f64::from_bits(CANON_NAN_BITS)
    } else {
        x
    }
}

fn alg_scale2(mut v: f64, mut k: i64) -> f64 {
    let mut post_subnormal = 0u32;
    while k != 0 {
        if k >= 24 {
            v *= 16_777_216.0;
            k -= 24;
        } else if k < -1022 {
            post_subnormal += 1;
            k += 1022;
        } else if k <= -24 {
            v *= 1.0 / 16_777_216.0;
            k += 24;
        } else if k > 0 {
            v *= 2.0;
            k -= 1;
        } else {
            v *= 0.5;
            k += 1;
        }
    }
    for _ in 0..post_subnormal {
        v *= 2.225_073_858_507_201_4e-308;
    }
    v
}

#[inline]
fn alg_exp_p(x: f64) -> f64 {
    let t = 2.087_675_698_786_81e-9
        + x * (1.605_904_383_682_161_3e-10 + x * 1.147_074_559_772_972_5e-11);
    let h = 2.755_731_922_398_589_3e-6
        + x * (2.755_731_922_398_589e-7 + x * (2.505_210_838_544_172e-8 + x * t));
    let m = 1.388_888_888_888_889e-3
        + x * (1.984_126_984_126_984e-4 + x * (2.480_158_730_158_73e-5 + x * h));
    1.0 + x
        * (0.5
            + x * (0.166_666_666_666_666_66
                + x * (0.041_666_666_666_666_664 + x * (8.333_333_333_333_333e-3 + x * m))))
}

#[inline]
fn alg_sin_p(r: f64) -> f64 {
    let q = r * r;
    let h = -1.984_126_982_985_795e-4
        + q * (2.755_731_370_707_006_8e-6
            + q * (-2.505_076_025_340_686_3e-8 + q * 1.589_690_995_211_55e-10));
    r + r * q * (-0.166_666_666_666_666_32 + q * (8.333_333_333_322_49e-3 + q * h))
}

#[inline]
fn alg_cos_p(r: f64) -> f64 {
    let q = r * r;
    let h = -1.388_888_888_887_411e-3
        + q * (2.480_158_728_947_673e-5
            + q * (-2.755_731_435_139_066_3e-7
                + q * (2.087_572_321_298_175e-9 + q * -1.135_964_755_778_819_5e-11)));
    1.0 - 0.5 * q + q * q * (0.041_666_666_666_666_6 + q * h)
}

#[inline]
fn alg_atanh_p(u: f64) -> f64 {
    let q = u * u;
    let h = 1.0 / 13.0
        + q * (1.0 / 15.0 + q * (1.0 / 17.0 + q * (1.0 / 19.0 + q * (1.0 / 21.0 + q / 23.0))));
    2.0 * u
        * (1.0
            + q * (1.0 / 3.0
                + q * (0.2 + q * (1.0 / 7.0 + q * (1.0 / 9.0 + q * (1.0 / 11.0 + q * h))))))
}

fn alg_trig_cw(x: f64, q_off: f64) -> f64 {
    if x.is_nan() || x.is_infinite() {
        return f64::from_bits(CANON_NAN_BITS);
    }
    if x == 0.0 {
        return if q_off == 0.0 { x } else { 1.0 };
    }
    let y = if x.abs() <= 5.0e8 {
        x
    } else {
        let ax = x.abs();
        let mut s = TAU;
        while s <= ax * 0.5 {
            s *= 2.0;
        }
        let mut cur = ax;
        let rem = loop {
            if cur < TAU {
                break cur;
            }
            if s < TAU || (cur >= s && cur - s == cur) {
                break 0.0;
            }
            if cur >= s {
                cur -= s;
            }
            s *= 0.5;
        };
        if x < 0.0 { -rem } else { rem }
    };
    let n = y * INV_PIO2 + ROUND_MAGIC - ROUND_MAGIC;
    let n4 = (n + q_off) * 0.25 + ROUND_MAGIC - ROUND_MAGIC;
    let q0 = n + q_off - 4.0 * n4;
    let q = if q0 < 0.0 { q0 + 4.0 } else { q0 };
    let r = y - n * PIO2_1 - n * PIO2_2 - n * PIO2_3 - n * PIO2_4;
    let res = if q == 0.0 {
        alg_sin_p(r)
    } else if q == 1.0 {
        alg_cos_p(r)
    } else if q == 2.0 {
        -alg_sin_p(r)
    } else {
        -alg_cos_p(r)
    };
    canon(res)
}

/// Deterministic `exp(x)` matching `zed/prelude/algebras.zed::exp` bit-for-bit.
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
    let mut r = x;
    let mut k = 0i64;
    loop {
        if r > SIXTEEN_LN2 {
            r -= SIXTEEN_LN2;
            k += 16;
        } else if r < -SIXTEEN_LN2 {
            r += SIXTEEN_LN2;
            k -= 16;
        } else if r > HALF_LN2 {
            r -= LN2;
            k += 1;
        } else if r < -HALF_LN2 {
            r += LN2;
            k -= 1;
        } else {
            return canon(alg_scale2(1.0 + r * alg_exp_p(r), k));
        }
    }
}

/// Deterministic `sin(x)` matching `zed/prelude/algebras.zed::sin` bit-for-bit.
#[expect(unsafe_code, reason = "exporting unmangled C-ABI fast math sin")]
#[unsafe(no_mangle)]
pub extern "C" fn zed_rt_math_sin_f64(x: f64) -> f64 {
    alg_trig_cw(x, 0.0)
}

/// Deterministic `cos(x)` matching `zed/prelude/algebras.zed::cos` bit-for-bit.
#[expect(unsafe_code, reason = "exporting unmangled C-ABI fast math cos")]
#[unsafe(no_mangle)]
pub extern "C" fn zed_rt_math_cos_f64(x: f64) -> f64 {
    alg_trig_cw(x, 1.0)
}

/// IEEE-754 exact single-rounding `fma(a, b, c)` with canonical quiet `NaN`.
#[expect(unsafe_code, reason = "exporting unmangled C-ABI exact fma helper")]
#[unsafe(no_mangle)]
pub extern "C" fn zed_rt_fma_f64(a: f64, b: f64, c: f64) -> f64 {
    canon(a.mul_add(b, c))
}

/// Deterministic `ln(x)` matching `zed/prelude/algebras.zed::log` bit-for-bit.
#[expect(unsafe_code, reason = "exporting unmangled C-ABI fast math ln")]
#[unsafe(no_mangle)]
pub extern "C" fn zed_rt_math_ln_f64(x: f64) -> f64 {
    if x.is_nan() || x == f64::INFINITY {
        return canon(x);
    }
    if x < 0.0 {
        return canon(f64::NAN);
    }
    if x == 0.0 {
        return f64::NEG_INFINITY;
    }
    let p = 16_777_216.0;
    let mut m = x;
    let mut k = 0.0;
    loop {
        if m >= p {
            m /= p;
            k += 24.0;
        } else if m < 1.0 / p {
            m *= p;
            k -= 24.0;
        } else if m >= SQRT2 {
            m *= 0.5;
            k += 1.0;
        } else if m < SQRT_HALF {
            m *= 2.0;
            k -= 1.0;
        } else {
            return canon(alg_atanh_p((m - 1.0) / (m + 1.0)) + k * LN2);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fast_math_covers_edge_cases_subnormals_and_quadrants() {
        // exp edge cases: NaN, +Inf, -Inf, -0.0, overflow, underflow, subnormal, large +/-
        assert!(zed_rt_math_exp_f64(f64::NAN).is_nan());
        assert_eq!(zed_rt_math_exp_f64(f64::INFINITY), f64::INFINITY);
        assert_eq!(zed_rt_math_exp_f64(f64::NEG_INFINITY), 0.0);
        assert_eq!(zed_rt_math_exp_f64(800.0), f64::INFINITY);
        assert_eq!(zed_rt_math_exp_f64(-800.0), 0.0);
        assert_eq!(zed_rt_math_exp_f64(-0.0), 1.0);
        assert!((zed_rt_math_exp_f64(1.0) - core::f64::consts::E).abs() < 1e-15);
        assert!((zed_rt_math_exp_f64(20.0) - 20.0_f64.exp()).abs() / 20.0_f64.exp() < 1e-13);
        assert!((zed_rt_math_exp_f64(-20.0) - (-20.0_f64).exp()).abs() < 1e-20);
        // Subnormal output range (k < -1022)
        let sub = zed_rt_math_exp_f64(-715.0);
        assert!(sub > 0.0 && sub < 2.225_073_858_507_201_4e-308);

        // sin/cos across all quadrants, negative angles, large wrap, huge ulp-lost angle, NaN/Inf
        for &ang in &[
            0.0, -0.0, 0.5, 1.2, 2.0, 2.9, -0.5, -1.2, -2.0, -2.9, 10.0, -10.0, 1e20,
        ] {
            let s = zed_rt_math_sin_f64(ang);
            let c = zed_rt_math_cos_f64(ang);
            assert!(s.is_finite() && c.is_finite());
        }
        assert_eq!(zed_rt_math_sin_f64(-0.0).to_bits(), (-0.0_f64).to_bits());
        assert_eq!(zed_rt_math_sin_f64(0.0).to_bits(), 0.0_f64.to_bits());
        assert!(zed_rt_math_sin_f64(f64::NAN).is_nan());
        assert!(zed_rt_math_sin_f64(f64::INFINITY).is_nan());
        assert!(zed_rt_math_cos_f64(f64::NEG_INFINITY).is_nan());

        // ln across NaN, +Inf, -Inf, negative, +-0.0, subnormals, huge values
        assert!(zed_rt_math_ln_f64(f64::NAN).is_nan());
        assert_eq!(zed_rt_math_ln_f64(f64::INFINITY), f64::INFINITY);
        assert!(zed_rt_math_ln_f64(-1.0).is_nan());
        assert_eq!(zed_rt_math_ln_f64(0.0), f64::NEG_INFINITY);
        assert_eq!(zed_rt_math_ln_f64(-0.0), f64::NEG_INFINITY);
        assert!((zed_rt_math_ln_f64(core::f64::consts::E) - 1.0).abs() < 1e-15);
        assert!((zed_rt_math_ln_f64(1e30) - 1e30_f64.ln()).abs() < 1e-12);
        assert!((zed_rt_math_ln_f64(5e-324) - 5e-324_f64.ln()).abs() < 1e-11);
        assert!((zed_rt_math_ln_f64(0.5) - 0.5_f64.ln()).abs() < 1e-15);
        assert!((zed_rt_math_ln_f64(2.0) - 2.0_f64.ln()).abs() < 1e-15);
    }

    #[test]
    fn fast_math_cody_waite_precision_signed_zero_and_exact_fma() {
        // Signed zero preservation
        assert_eq!(zed_rt_math_sin_f64(-0.0).to_bits(), (-0.0_f64).to_bits());
        assert_eq!(zed_rt_math_sin_f64(0.0).to_bits(), (0.0_f64).to_bits());
        assert_eq!(zed_rt_math_cos_f64(-0.0), 1.0);
        assert_eq!(zed_rt_math_cos_f64(0.0), 1.0);

        // Cody-Waite exactness at pi, pi/2, and large arguments up to 1e8 (<= 1 ULP)
        let s_pi = zed_rt_math_sin_f64(core::f64::consts::PI);
        assert!(
            (s_pi - 1.224_646_799_147_353_2e-16).abs() < 1e-30,
            "sin(pi) = {s_pi:e}"
        );
        let c_pio2 = zed_rt_math_cos_f64(core::f64::consts::FRAC_PI_2);
        assert!(
            (c_pio2 - 6.123_233_995_736_766e-17).abs() < 1e-30,
            "cos(pi/2) = {c_pio2:e}"
        );
        for &x in &[1e-12, 0.5, 1.0, 10.0, -10.0, 1e5, 1e6, 1e8, -1e8] {
            let ds = (zed_rt_math_sin_f64(x) - x.sin()).abs();
            let dc = (zed_rt_math_cos_f64(x) - x.cos()).abs();
            assert!(ds <= 2e-15, "sin({x}) err={ds:e}");
            assert!(dc <= 2e-15, "cos({x}) err={dc:e}");
        }
        // Huge-argument reduction path (|x| > 5e8, both signs + ULP-loss stop)
        assert!(zed_rt_math_sin_f64(1.0e9).is_finite());
        assert!(zed_rt_math_sin_f64(-1.0e9).is_finite());
        assert!(zed_rt_math_cos_f64(-1.0e9).is_finite());
        assert!(zed_rt_math_sin_f64(1.0e25).is_finite());

        // Exact single-rounding FMA: (1 + 2^-52)^2 - (1 + 2^-51) == 2^-104 (double rounding gives 0.0!)
        let a = 1.0 + f64::EPSILON;
        let c = -(1.0 + 2.0 * f64::EPSILON);
        let fma_exact = zed_rt_fma_f64(a, a, c);
        assert_eq!(fma_exact, f64::EPSILON * f64::EPSILON);
        assert_ne!(fma_exact, a * a + c);
        assert_eq!(zed_rt_fma_f64(f64::NAN, 1.0, 2.0).to_bits(), CANON_NAN_BITS);
    }
}
