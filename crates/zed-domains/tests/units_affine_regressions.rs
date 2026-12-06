//! Targeted `#1077` regression tests for extreme exponents, large rational roots,
//! overflow/underflow short-circuiting, log-space evaluation, and bit-cap guards
//! in `zed_domains::units_affine::{bigfloat, convert_log, float_exact}`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_domains::units::{Unit, UnitDef, UnitRegistry, build_prelude_registry};
use zed_domains::units_affine::{
    AffinePointOp, AffineTransform, CmpKind, ConversionTransform, LogTransform, NumericKind,
    PointOpOutcome, UnitsAffineError, check_point_op, plan_explicit_conversion, rat_to_f32_exact,
    rat_to_f64_exact,
};
use zed_intern::Interner;
use zed_num::{Int, Rat};

type TestRes = Result<(), Box<dyn Error>>;

struct RegEnv {
    reg: UnitRegistry,
    int: Interner,
}

impl RegEnv {
    fn new() -> Result<Self, Box<dyn Error>> {
        let mut int = Interner::new();
        let (reg, _) = build_prelude_registry(&mut int)?;
        Ok(Self { reg, int })
    }

    fn u(&mut self, text: &str) -> Result<Unit, Box<dyn Error>> {
        Ok(self.reg.resolve_text(text, &mut self.int)?)
    }

    fn float_linear_scale(
        &mut self,
        src: &str,
        dst: &str,
        kind: NumericKind,
    ) -> Result<(f64, f32), Box<dyn Error>> {
        let s = self.u(src)?;
        let d = self.u(dst)?;
        let plan = plan_explicit_conversion(&self.reg, &self.int, &s, &d, kind)?;
        match plan.transform {
            ConversionTransform::Identity => Ok((1.0, 1.0)),
            ConversionTransform::Linear(AffineTransform::FloatSingleRounded {
                scale_f64_bits,
                scale_f32_bits,
                ..
            }) => Ok((
                f64::from_bits(scale_f64_bits),
                f32::from_bits(scale_f32_bits),
            )),
            other => Err(format!("unexpected linear transform: {other:?}").into()),
        }
    }

    fn float_log_shift(
        &mut self,
        src: &str,
        dst: &str,
        kind: NumericKind,
    ) -> Result<(f64, f32), Box<dyn Error>> {
        let s = self.u(src)?;
        let d = self.u(dst)?;
        let plan = plan_explicit_conversion(&self.reg, &self.int, &s, &d, kind)?;
        match plan.transform {
            ConversionTransform::Identity => Ok((0.0, 0.0)),
            ConversionTransform::Log(LogTransform::FloatSingleRounded {
                shift_f64_bits,
                shift_f32_bits,
                ..
            }) => Ok((
                f64::from_bits(shift_f64_bits),
                f32::from_bits(shift_f32_bits),
            )),
            other => Err(format!("unexpected log transform: {other:?}").into()),
        }
    }
}

fn assert_within_1_ulp_f64(actual: f64, expected: f64) {
    assert!(
        actual.is_finite() && expected.is_finite(),
        "expected finite values, got actual={actual}, expected={expected}"
    );
    let diff = actual.to_bits().abs_diff(expected.to_bits());
    assert!(
        diff <= 1,
        "f64 mismatch > 1 ULP: actual={actual} ({:#x}), expected={expected} ({:#x}), ulp_diff={diff}",
        actual.to_bits(),
        expected.to_bits()
    );
}

#[test]
fn bigfloat_large_root_denominators_no_panic_no_oom() -> TestRes {
    let mut env = RegEnv::new()?;

    // Regression: d = 2^32 previously truncated `4294967296i64 as u32 == 0` -> div_euclid(0) panic.
    let (s64, s32) =
        env.float_linear_scale("km^(1/4294967296)", "m^(1/4294967296)", NumericKind::F64)?;
    // Exact 100-digit decimal -> RNTE f64: 1000^(1/2^32) = 0x3ff0_0000_006e_862a.
    assert!(s64 > 1.0 && s64.is_finite(), "s64={s64}");
    assert_eq!(s64.to_bits(), 0x3ff0_0000_006e_862a);
    assert!(s32.is_finite() && (s32 - 1.0).abs() <= 1e-6);

    // Regression: d = 100_000 previously shifted mantissa by 16M bits and hung/OOM'd.
    let (r64, r32) = env.float_linear_scale("km^(1/100000)", "m^(1/100000)", NumericKind::F64)?;
    // Exact 100-digit decimal -> RNTE f64: 1000^(1/100000) = 0x3ff0_0048_6f81_3d87.
    let expected_100k = f64::from_bits(0x3ff0_0048_6f81_3d87);
    assert_eq!(r64.to_bits(), expected_100k.to_bits());
    assert!(r32.to_bits().abs_diff((expected_100k as f32).to_bits()) <= 1);
    Ok(())
}

#[test]
fn bigfloat_huge_exponents_overflow_underflow_and_cancel_exact() -> TestRes {
    let mut env = RegEnv::new()?;

    // Regression: |p| = 10^20 > i64::MAX previously silently fell back to p = 1 (1000.0 / 0.001).
    let (hi64, hi32) = env.float_linear_scale(
        "km^100000000000000000000",
        "m^100000000000000000000",
        NumericKind::F64,
    )?;
    assert_eq!(hi64, f64::INFINITY);
    assert_eq!(hi32, f32::INFINITY);

    let (lo64, lo32) = env.float_linear_scale(
        "mm^100000000000000000000",
        "m^100000000000000000000",
        NumericKind::F64,
    )?;
    assert_eq!(lo64, 0.0);
    assert_eq!(lo32, 0.0);

    // Regression: p = 10^18 previously overflowed `self.exp + rhs.exp` in i64.
    let (e18_64, e18_32) = env.float_linear_scale(
        "km^1000000000000000000",
        "m^1000000000000000000",
        NumericKind::F64,
    )?;
    assert_eq!(e18_64, f64::INFINITY);
    assert_eq!(e18_32, f32::INFINITY);

    // Regression: p = 500_000_000 previously truncated `self.exp as u32` and OOM'd to_exact_rat.
    let (p5e8_64, p5e8_32) =
        env.float_linear_scale("km^500000000", "m^500000000", NumericKind::F64)?;
    assert_eq!(p5e8_64, f64::INFINITY);
    assert_eq!(p5e8_32, f32::INFINITY);

    let (m5e8_64, m5e8_32) =
        env.float_linear_scale("mm^500000000", "m^500000000", NumericKind::F32)?;
    assert_eq!(m5e8_64, 0.0);
    assert_eq!(m5e8_32, 0.0);

    let (m5e5_64, m5e5_32) = env.float_linear_scale("mm^500000", "m^500000", NumericKind::F64)?;
    assert_eq!(m5e5_64, 0.0);
    assert_eq!(m5e5_32, 0.0);

    // Cancelling huge factors in log-space yield exact 1.0 via antisymmetric ln_rat.
    let (cancel64, cancel32) = env.float_linear_scale(
        "km^100000000000000000000 mm^100000000000000000000",
        "m^200000000000000000000",
        NumericKind::F64,
    )?;
    assert_eq!(cancel64, 1.0);
    assert_eq!(cancel32, 1.0);

    // Pi factor combined with huge exponent in log-space.
    let (pi_big64, _) = env.float_linear_scale(
        "km^100000000000000000000 deg^100000000000000000000",
        "m^100000000000000000000 rad^100000000000000000000",
        NumericKind::F64,
    )?;
    assert_eq!(pi_big64, f64::INFINITY);
    Ok(())
}

#[test]
fn bigfloat_exp_range_reduction_and_ieee_short_circuit_bounds() -> TestRes {
    let mut env = RegEnv::new()?;

    // Non-zero positive & negative k in BigFloat::exp: finite in f64 (~10^±181.82), inf/0 in f32.
    // Single-rounded symbolic factor beats naive `10.0_f64.powf(6000.0/33.0)` (off by 106 ULPs)
    // and matches exact 100-digit decimal RNTE bit-for-bit.
    let (mid_pos64, mid_pos32) =
        env.float_linear_scale("km^(2000/33)", "m^(2000/33)", NumericKind::F64)?;
    assert_eq!(mid_pos64.to_bits(), 0x65af_b619_860f_1ecd);
    assert_eq!(mid_pos32, f32::INFINITY);

    let (mid_neg64, mid_neg32) =
        env.float_linear_scale("mm^(2000/33)", "m^(2000/33)", NumericKind::F64)?;
    assert_eq!(mid_neg64.to_bits(), 0x1a30_2549_58d8_62d3);
    assert_eq!(mid_neg32, 0.0);

    // Exponent inside BigFloat::exp range (|x| < 2^20) yet exceeding f64 range (> 2^1024 / < 2^-1075).
    let (ov64, ov32) = env.float_linear_scale("km^(50000/33)", "m^(50000/33)", NumericKind::F64)?;
    assert_eq!(ov64, f64::INFINITY);
    assert_eq!(ov32, f32::INFINITY);

    let (un64, un32) = env.float_linear_scale("mm^(50000/33)", "m^(50000/33)", NumericKind::F64)?;
    assert_eq!(un64, 0.0);
    assert_eq!(un32, 0.0);

    // Direct `rat_to_f64_exact` / `rat_to_f32_exact` huge-bitlen short-circuit checks.
    let huge = Rat::from_int(Int::pow2(2000));
    let tiny = Rat::new(Int::one(), Int::pow2(2000))?;
    assert_eq!(rat_to_f64_exact(&huge), f64::INFINITY);
    assert_eq!(rat_to_f32_exact(&huge), f32::INFINITY);
    assert_eq!(rat_to_f64_exact(&tiny), 0.0);
    assert_eq!(rat_to_f32_exact(&tiny), 0.0);
    Ok(())
}

#[test]
fn log_space_conversion_and_bit_cap_hardening() -> TestRes {
    let mut env = RegEnv::new()?;

    // Regression: log10(km^(10^20)) -> log10(m^(10^20)) evaluates directly in log-space = 3e20.
    let (sh64, sh32) = env.float_log_shift(
        "log10(km^100000000000000000000)",
        "log10(m^100000000000000000000)",
        NumericKind::F64,
    )?;
    assert_within_1_ulp_f64(sh64, 3e20_f64);
    assert!((sh32 - 3e20_f32).abs() <= 3e14_f32);

    let (neg_sh64, neg_sh32) = env.float_log_shift(
        "log10(mm^100000000000000000000)",
        "log10(m^100000000000000000000)",
        NumericKind::F64,
    )?;
    assert_within_1_ulp_f64(neg_sh64, -3e20_f64);
    assert!((neg_sh32 + 3e20_f32).abs() <= 3e14_f32);

    // Signed negative overflow & negative underflow in `to_f64` / `to_f32`.
    let p310 = format!("1{}", "0".repeat(310));
    let (ninf64, ninf32) = env.float_log_shift(
        &format!("log10(mm^{p310})"),
        &format!("log10(m^{p310})"),
        NumericKind::F64,
    )?;
    assert_eq!(ninf64, f64::NEG_INFINITY);
    assert_eq!(ninf32, f32::NEG_INFINITY);

    let p330 = format!("1{}", "0".repeat(330));
    let (nzero64, nzero32) = env.float_log_shift(
        &format!("log10(mm^(1/{p330}))"),
        &format!("log10(m^(1/{p330}))"),
        NumericKind::F64,
    )?;
    assert_eq!(nzero64, 0.0);
    assert!(nzero64.is_sign_negative());
    assert_eq!(nzero32, 0.0);
    assert!(nzero32.is_sign_negative());

    // Multi-factor bit-cap guard inside `exact_log_base_rat`: distinct bases 1000 and 1/100 each
    // stay under 4096 bits individually (`1000^400` = 3987 bits, `100^500` = 3322 bits), while
    // their product (`10^2200` = 7309 bits) exceeds 4096 -> Rat refuses cleanly, F64 gives 2200/3.
    let s_cap = env.u("log10(km^(400/3) cm^(-500/3))")?;
    let d_cap = env.u("log10(m^(-100/3))")?;
    let rat_res = plan_explicit_conversion(&env.reg, &env.int, &s_cap, &d_cap, NumericKind::Rat);
    assert!(matches!(
        rat_res,
        Err(UnitsAffineError::IrrationalConversion { .. })
    ));

    let (cap64, cap32) = env.float_log_shift(
        "log10(km^(400/3) cm^(-500/3))",
        "log10(m^(-100/3))",
        NumericKind::F64,
    )?;
    assert_within_1_ulp_f64(cap64, 2200.0 / 3.0);
    assert!((cap32 - (2200.0_f32 / 3.0_f32)).abs() <= 1e-4);
    Ok(())
}

#[test]
fn r6_r1_u4_affine_point_op_preserves_exact_scale_factors() -> TestRes {
    let mut env = RegEnv::new()?;
    let mut def_f = UnitDef::derived("°F", "K");
    def_f.factor = Rat::new(Int::from(5), Int::from(9))?;
    def_f.offset = Rat::new(Int::from(45_967), Int::from(180))?;
    env.reg.register_def(def_f)?;
    env.reg.ensure_expanded(&mut env.int)?;

    let deg_f = env.u("°F")?;
    let deg_c = env.u("°C")?;
    let kelvin = env.u("K")?;
    let nine_fifths = Rat::new(Int::from(9), Int::from(5))?;
    let five_ninths = Rat::new(Int::from(5), Int::from(9))?;

    assert_eq!(
        check_point_op(
            &env.reg,
            &env.int,
            AffinePointOp::Add,
            &deg_f,
            Some(&kelvin)
        )?,
        PointOpOutcome {
            result_unit: deg_f.clone(),
            scale: nine_fifths.clone(),
        }
    );
    assert_eq!(
        check_point_op(
            &env.reg,
            &env.int,
            AffinePointOp::Add,
            &kelvin,
            Some(&deg_f)
        )?,
        PointOpOutcome {
            result_unit: deg_f.clone(),
            scale: nine_fifths.clone(),
        }
    );
    assert_eq!(
        check_point_op(
            &env.reg,
            &env.int,
            AffinePointOp::Sub,
            &deg_f,
            Some(&kelvin)
        )?,
        PointOpOutcome {
            result_unit: deg_f.clone(),
            scale: nine_fifths,
        }
    );
    assert_eq!(
        check_point_op(&env.reg, &env.int, AffinePointOp::Sub, &deg_f, Some(&deg_f))?,
        PointOpOutcome {
            result_unit: kelvin.clone(),
            scale: five_ninths,
        }
    );
    assert_eq!(
        check_point_op(
            &env.reg,
            &env.int,
            AffinePointOp::MinMax,
            &deg_f,
            Some(&deg_f)
        )?,
        PointOpOutcome {
            result_unit: deg_f.clone(),
            scale: Rat::one(),
        }
    );
    assert_eq!(
        check_point_op(
            &env.reg,
            &env.int,
            AffinePointOp::Cmp(CmpKind::Eq),
            &deg_c,
            Some(&deg_f),
        )?,
        PointOpOutcome {
            result_unit: Unit::one(),
            scale: Rat::one(),
        }
    );
    assert_eq!(
        check_point_op(&env.reg, &env.int, AffinePointOp::Sub, &deg_c, Some(&deg_c))?,
        PointOpOutcome {
            result_unit: kelvin.clone(),
            scale: Rat::one(),
        }
    );

    // Additional fail-closed checks on asymmetric MinMax, scaled shift Add/Sub, and incompatible point Cmp.
    let milli_k = env.u("mK")?;
    let mut def_len_pt = UnitDef::derived("°L", "m");
    def_len_pt.offset = Rat::one();
    env.reg.register_def(def_len_pt)?;
    env.reg.ensure_expanded(&mut env.int)?;
    let deg_l = env.u("°L")?;
    assert!(
        check_point_op(
            &env.reg,
            &env.int,
            AffinePointOp::MinMax,
            &kelvin,
            Some(&deg_c)
        )
        .is_err()
    );
    assert!(
        check_point_op(
            &env.reg,
            &env.int,
            AffinePointOp::Add,
            &milli_k,
            Some(&deg_c)
        )
        .is_err()
    );
    assert!(
        check_point_op(
            &env.reg,
            &env.int,
            AffinePointOp::Sub,
            &deg_c,
            Some(&milli_k)
        )
        .is_err()
    );
    assert!(
        check_point_op(
            &env.reg,
            &env.int,
            AffinePointOp::Cmp(CmpKind::Lt),
            &deg_c,
            Some(&deg_l),
        )
        .is_err()
    );
    Ok(())
}
