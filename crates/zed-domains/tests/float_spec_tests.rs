//! Tests for `zed_domains::float_spec`: 15-format `FormatFloatInterval`,
//! `CanonFloat` impls (`f128`, `tf32`, `f8e4m3`, `f8e5m2`), `FloatErrorModel`,
//! and zero-impedance `IntWidth <-> IntDomain` bridges.

#![forbid(unsafe_code)]

use zed_domains::{
    CanonFloat, FloatInterval64, FloatInterval128, FloatIntervalF8E4M3, FloatIntervalF8E5M2,
    FloatIntervalTf32, FormatFloatInterval, IntDomain, float_error_model, infer_int_width,
    int_width_domain,
};
use zed_num::{
    CanonF8E4M3, CanonF8E5M2, CanonF64, CanonF128, CanonTf32, FloatFormat, Int, IntWidth,
    OverflowMode,
};

#[test]
fn canon_float_intervals_work_for_f128_tf32_f8e4m3_f8e5m2() {
    let a128 = FloatInterval128::closed(CanonF128::from_f64(1.0), CanonF128::from_f64(2.0), false);
    let b128 = FloatInterval128::closed(CanonF128::from_f64(3.0), CanonF128::from_f64(4.0), false);
    let s128 = a128.add(&b128);
    assert!(s128.contains(CanonF128::from_f64(4.0)));
    assert!(s128.contains(CanonF128::from_f64(6.0)));
    assert!(a128.neg().contains(CanonF128::from_f64(-1.5)));
    assert!(a128.neg().abs().contains(CanonF128::from_f64(1.5)));
    assert!(FloatInterval128::top().may_nan());
    assert!(FloatInterval128::top().may_neg_inf());
    assert!(FloatInterval128::top().may_pos_inf());
    assert!(FloatInterval128::top().may_neg_zero());
    assert!(FloatInterval128::top().may_pos_zero());

    let atf = FloatIntervalTf32::closed(CanonTf32::from_f32(1.0), CanonTf32::from_f32(2.0), false);
    let btf = FloatIntervalTf32::closed(CanonTf32::from_f32(0.5), CanonTf32::from_f32(1.5), false);
    assert!(atf.mul(&btf).contains(CanonTf32::from_f32(3.0)));
    assert!(atf.div(&btf).contains(CanonTf32::from_f32(2.0)));
    assert!(atf.neg().abs().contains(CanonTf32::from_f32(1.0)));
    assert!(FloatIntervalTf32::top().may_nan());

    let ae4 = FloatIntervalF8E4M3::closed(
        CanonF8E4M3::from_f64(1.0),
        CanonF8E4M3::from_f64(4.0),
        false,
    );
    let be4 = FloatIntervalF8E4M3::closed(
        CanonF8E4M3::from_f64(2.0),
        CanonF8E4M3::from_f64(3.0),
        false,
    );
    assert!(ae4.add(&be4).contains(CanonF8E4M3::from_f64(7.0)));
    assert!(ae4.neg().abs().contains(CanonF8E4M3::from_f64(2.0)));
    assert!(FloatIntervalF8E4M3::top().may_pos_inf());
    assert!(FloatIntervalF8E4M3::top().may_nan());

    let ae5 = FloatIntervalF8E5M2::closed(
        CanonF8E5M2::from_f64(-2.0),
        CanonF8E5M2::from_f64(2.0),
        false,
    );
    let be5 = FloatIntervalF8E5M2::closed(
        CanonF8E5M2::from_f64(1.0),
        CanonF8E5M2::from_f64(4.0),
        false,
    );
    assert!(ae5.mul(&be5).contains(CanonF8E5M2::from_f64(-8.0)));
    assert!(ae5.neg().contains(CanonF8E5M2::from_f64(1.5)));
    assert!(ae5.abs().contains(CanonF8E5M2::from_f64(2.0)));
    assert!(FloatIntervalF8E5M2::top().may_neg_inf());
    assert!(FloatIntervalF8E5M2::top().may_nan());

    // Direct CanonFloat directed rounding (NaN, down, up) & special predicates across all 4 carriers
    fn check_cf<F: CanonFloat>() {
        assert!(F::canon_nan().is_nan());
        assert!(F::pos_inf().is_infinite());
        assert!(F::neg_inf().is_infinite());
        assert!(F::from_f64_down(f64::NAN).is_nan());
        assert!(F::from_f64_up(f64::NAN).is_nan());
        // Values between representable grid points trigger both next_down and next_up branches
        let d_lo = F::from_f64_down(1.1234567);
        let d_hi = F::from_f64_up(1.1234567);
        assert!(d_lo.to_f64() <= 1.1234567 + 1e-15);
        assert!(d_hi.to_f64() >= 1.1234567 - 1e-15);
        let d_lo2 = F::from_f64_down(1.9991234);
        let d_hi2 = F::from_f64_up(1.9991234);
        assert!(d_lo2.to_f64() <= 1.9991234 + 1e-15);
        assert!(d_hi2.to_f64() >= 1.9991234 - 1e-15);
    }
    check_cf::<CanonF128>();
    check_cf::<CanonTf32>();
    check_cf::<CanonF8E4M3>();
    check_cf::<CanonF8E5M2>();
}

#[test]
fn format_float_interval_and_error_models_cover_all_15_formats() {
    for fmt in FloatFormat::ALL {
        let model = float_error_model(fmt);
        assert_eq!(model.format, fmt);
        assert!(model.unit_roundoff.is_positive());
        assert!(model.machine_epsilon.is_positive());
        assert!(model.abs_floor.is_positive());
        assert!(model.max_finite.is_positive());

        let top = FormatFloatInterval::top(fmt);
        let empty = FormatFloatInterval::empty(fmt);
        assert!(empty.is_empty());
        assert!(!top.is_empty());
        assert!(empty.is_subset_of(top));
        assert!(!top.is_subset_of(empty));
        assert_eq!(top.may_nan, fmt.spec().has_nan);

        let iv = FormatFloatInterval::from_f64_closed(fmt, 1.0, 4.0, OverflowMode::Saturate, false);
        let one_bits = fmt.encode_f64_bits(1.0, OverflowMode::Saturate);
        let two_bits = fmt.encode_f64_bits(2.0, OverflowMode::Saturate);
        let four_bits = fmt.encode_f64_bits(4.0, OverflowMode::Saturate);
        assert!(iv.contains_bits(one_bits));
        assert!(iv.contains_bits(two_bits));
        assert!(iv.contains_bits(four_bits));
        assert!(iv.is_subset_of(top));

        let s1 = FormatFloatInterval::singleton_bits(fmt, one_bits);
        let s4 = FormatFloatInterval::singleton_bits(fmt, four_bits);
        assert_eq!(s1.join(s4), Some(iv));
        assert_eq!(iv.meet(s1), Some(s1));
        assert_eq!(s1.meet(s4), Some(empty));
        let widened = s1.widen(s4);
        assert!(widened.is_some_and(|w| w.is_subset_of(top) && s4.is_subset_of(w)));
        assert_eq!(empty.join(s1), Some(s1));
        assert_eq!(empty.widen(s1), Some(s1));

        if fmt.spec().has_nan {
            let nan_iv = FormatFloatInterval::singleton_bits(fmt, fmt.spec().canon_nan_bits);
            assert!(nan_iv.contains_bits(fmt.spec().canon_nan_bits));
            assert!(!iv.contains_bits(fmt.spec().canon_nan_bits));
            assert!(!nan_iv.is_subset_of(iv));
        }
    }
    // Cross-format operations fail closed cleanly.
    let a = FormatFloatInterval::top(FloatFormat::F4E2M1);
    let b = FormatFloatInterval::top(FloatFormat::F8E4M3Fn);
    assert!(!a.is_subset_of(b));
    assert_eq!(a.join(b), None);
    assert_eq!(a.meet(b), None);
    assert_eq!(a.widen(b), None);
    // Inverted / NaN closed bounds collapse to empty or NaN-only.
    let inv = FormatFloatInterval::from_f64_closed(
        FloatFormat::F8E4M3Fn,
        5.0,
        1.0,
        OverflowMode::NonSaturate,
        true,
    );
    assert_eq!(inv.key_bounds, None);
    assert!(inv.may_nan);
    // Non-saturating overflow in FN format retains finite image [1.0, 448.0] alongside NaN.
    let ovf = FormatFloatInterval::from_f64_closed(
        FloatFormat::F8E4M3Fn,
        1.0,
        1000.0,
        OverflowMode::NonSaturate,
        false,
    );
    assert!(
        ovf.contains_bits(FloatFormat::F8E4M3Fn.encode_f64_bits(1.0, OverflowMode::NonSaturate))
    );
    assert!(
        ovf.contains_bits(FloatFormat::F8E4M3Fn.encode_f64_bits(448.0, OverflowMode::NonSaturate))
    );
    assert!(ovf.may_nan);
    // Outward rounding widens non-exact values outward (exercises both lo_k -= 1 and hi_k += 1).
    let outward = FormatFloatInterval::from_f64_closed(
        FloatFormat::F4E2M1,
        1.4,
        1.6,
        OverflowMode::Saturate,
        false,
    );
    assert!(
        outward.contains_bits(FloatFormat::F4E2M1.encode_f64_bits(1.0, OverflowMode::Saturate))
    );
    assert!(
        outward.contains_bits(FloatFormat::F4E2M1.encode_f64_bits(2.0, OverflowMode::Saturate))
    );
    assert_eq!(
        FormatFloatInterval::empty(FloatFormat::F4E2M1)
            .meet(FormatFloatInterval::top(FloatFormat::F4E2M1)),
        Some(FormatFloatInterval::empty(FloatFormat::F4E2M1))
    );
}

#[test]
fn int_width_domain_bridge_matches_int_lattice_zero_impedance() {
    for w in IntWidth::NAMED_STANDARD {
        let dom = int_width_domain(w);
        let (lo, hi) = w.bounds();
        assert!(dom.contains(&lo));
        assert!(dom.contains(&hi));
        assert!(!dom.contains(&lo.sub(&Int::one())));
        assert!(!dom.contains(&hi.add(&Int::one())));
        assert_eq!(infer_int_width(&dom), Some(w));
    }
    assert_eq!(infer_int_width(&IntDomain::top()), None);
}

#[test]
fn float_interval_128_soundness_beyond_f64_precision_and_range() {
    let one = CanonF128::from_f64(1.0);
    let two = CanonF128::from_f64(2.0);
    let neg_two = CanonF128::from_f64(-2.0);
    let half = CanonF128::from_f64(0.5);
    let tiny = CanonF128::from_f64(2.0_f64.powi(-60));
    let sub_min = CanonF128::from_bits(1);
    let zero = CanonF128::POS_ZERO;

    // 1 + 2^-60 is exact in f128, but to_f64() rounds it down to 1.0.
    let a = one.add_rne(tiny);
    let sum = FloatInterval128::singleton(a).add(&FloatInterval128::singleton(zero));
    assert!(
        sum.contains(a),
        "interval {sum:?} must contain exact f128 value {a:?}"
    );

    // Nonzero Dekker FastTwoSum residuals (both positive -> next_up and negative -> next_down,
    // plus swapped operand magnitudes small + big).
    let eps_pos = CanonF128::from_f64(2.0_f64.powi(-120));
    let eps_neg = eps_pos.neg();
    let add_pos_err = FloatInterval128::singleton(eps_pos).add(&FloatInterval128::singleton(one));
    assert_eq!(add_pos_err.bounds(), Some((one, one.next_up())));
    let add_neg_err = FloatInterval128::singleton(one).add(&FloatInterval128::singleton(eps_neg));
    assert_eq!(add_neg_err.bounds(), Some((one.next_down(), one)));

    // 1e318 is finite in f128, but to_f64() overflows to +Inf.
    let big = CanonF128::from_f64(1e308).mul_rne(CanonF128::from_f64(1e10));
    assert!(!big.is_infinite() && !big.is_nan());

    let prod_zero = FloatInterval128::singleton(big).mul(&FloatInterval128::singleton(zero));
    assert!(!prod_zero.may_nan() && prod_zero.contains(zero));

    let diff_self = FloatInterval128::singleton(big).sub(&FloatInterval128::singleton(big));
    assert!(!diff_self.may_nan() && diff_self.contains(zero));

    let quot_self = FloatInterval128::singleton(big).div(&FloatInterval128::singleton(big));
    assert!(!quot_self.may_nan() && quot_self.contains(one));

    // Addition infinities & finite overflow (positive & negative).
    assert_eq!(
        FloatInterval128::singleton(CanonF128::MAX)
            .add(&FloatInterval128::singleton(CanonF128::MAX))
            .bounds(),
        Some((CanonF128::MAX, CanonF128::POS_INF))
    );
    assert_eq!(
        FloatInterval128::singleton(CanonF128::MIN)
            .add(&FloatInterval128::singleton(CanonF128::MIN))
            .bounds(),
        Some((CanonF128::NEG_INF, CanonF128::MIN))
    );
    assert_eq!(
        FloatInterval128::singleton(CanonF128::POS_INF)
            .add(&FloatInterval128::singleton(one))
            .bounds(),
        Some((CanonF128::POS_INF, CanonF128::POS_INF))
    );
    assert_eq!(
        FloatInterval128::singleton(CanonF128::NEG_INF)
            .add(&FloatInterval128::singleton(one))
            .bounds(),
        Some((CanonF128::NEG_INF, CanonF128::NEG_INF))
    );

    // Multiplication overflow, underflow, Inf, and 0*Inf=NaN.
    assert_eq!(
        FloatInterval128::singleton(CanonF128::MAX)
            .mul(&FloatInterval128::singleton(two))
            .bounds(),
        Some((CanonF128::MAX, CanonF128::POS_INF))
    );
    assert_eq!(
        FloatInterval128::singleton(CanonF128::MAX)
            .mul(&FloatInterval128::singleton(neg_two))
            .bounds(),
        Some((CanonF128::NEG_INF, CanonF128::MIN))
    );
    assert_eq!(
        FloatInterval128::singleton(sub_min)
            .mul(&FloatInterval128::singleton(half))
            .bounds(),
        Some((CanonF128::POS_ZERO, sub_min))
    );
    assert_eq!(
        FloatInterval128::singleton(sub_min)
            .mul(&FloatInterval128::singleton(half.neg()))
            .bounds(),
        Some((CanonF128::NEG_ZERO.next_down(), CanonF128::NEG_ZERO))
    );
    assert_eq!(
        FloatInterval128::singleton(CanonF128::POS_INF)
            .mul(&FloatInterval128::singleton(two))
            .bounds(),
        Some((CanonF128::POS_INF, CanonF128::POS_INF))
    );
    assert!(
        FloatInterval128::singleton(CanonF128::POS_INF)
            .mul(&FloatInterval128::singleton(zero))
            .may_nan()
    );

    // Division overflow, underflow, /0, /Inf, and 0/0=NaN.
    assert_eq!(
        FloatInterval128::singleton(CanonF128::MAX)
            .div(&FloatInterval128::singleton(half))
            .bounds(),
        Some((CanonF128::MAX, CanonF128::POS_INF))
    );
    assert_eq!(
        FloatInterval128::singleton(CanonF128::MAX)
            .div(&FloatInterval128::singleton(half.neg()))
            .bounds(),
        Some((CanonF128::NEG_INF, CanonF128::MIN))
    );
    assert_eq!(
        FloatInterval128::singleton(sub_min)
            .div(&FloatInterval128::singleton(two))
            .bounds(),
        Some((CanonF128::POS_ZERO, sub_min))
    );
    assert_eq!(
        FloatInterval128::singleton(sub_min)
            .div(&FloatInterval128::singleton(neg_two))
            .bounds(),
        Some((CanonF128::NEG_ZERO.next_down(), CanonF128::NEG_ZERO))
    );
    assert_eq!(
        FloatInterval128::singleton(one)
            .div(&FloatInterval128::singleton(zero))
            .bounds(),
        Some((CanonF128::POS_INF, CanonF128::POS_INF))
    );
    assert_eq!(
        FloatInterval128::singleton(one)
            .div(&FloatInterval128::singleton(CanonF128::POS_INF))
            .bounds(),
        Some((CanonF128::POS_ZERO, CanonF128::POS_ZERO))
    );
    assert!(
        FloatInterval128::singleton(zero)
            .div(&FloatInterval128::singleton(zero))
            .may_nan()
    );

    // f64 outward-rounded subnormal division where `et < ex + ey` (`shift == -1`), plus Inf/zero paths.
    let sub_q = FloatInterval64::singleton(CanonF64::new(1.5 * f64::MIN_POSITIVE))
        .div(&FloatInterval64::singleton(CanonF64::new(2.0_f64.powi(53))));
    assert_eq!(
        sub_q.bounds(),
        Some((CanonF64::new(0.0), CanonF64::new(f64::from_bits(1))))
    );
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(f64::INFINITY))
            .add(&FloatInterval64::singleton(CanonF64::new(1.0)))
            .bounds(),
        Some((CanonF64::new(f64::INFINITY), CanonF64::new(f64::INFINITY)))
    );
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(f64::NEG_INFINITY))
            .add(&FloatInterval64::singleton(CanonF64::new(1.0)))
            .bounds(),
        Some((
            CanonF64::new(f64::NEG_INFINITY),
            CanonF64::new(f64::NEG_INFINITY)
        ))
    );
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(0.0))
            .div(&FloatInterval64::singleton(CanonF64::new(2.0)))
            .bounds(),
        Some((CanonF64::new(0.0), CanonF64::new(0.0)))
    );
}

#[test]
fn z3_regression_from_f64_closed_straddling_overflow_retains_finite_members() {
    // Z3 counterexample: F8E4M3Fn, [0.0, 500.0], NonSaturate.
    // 0.0 and 448.0 encode to finite bits, while 500.0 overflows to NaN.
    let iv = FormatFloatInterval::from_f64_closed(
        FloatFormat::F8E4M3Fn,
        0.0,
        500.0,
        OverflowMode::NonSaturate,
        false,
    );
    assert!(iv.may_nan);
    assert!(
        iv.contains_bits(FloatFormat::F8E4M3Fn.encode_f64_bits(0.0, OverflowMode::NonSaturate))
    );
    assert!(
        iv.contains_bits(FloatFormat::F8E4M3Fn.encode_f64_bits(448.0, OverflowMode::NonSaturate))
    );
    // Straddling both overflow sides [-1000.0, 1000.0] retains the full finite domain + NaN.
    let both = FormatFloatInterval::from_f64_closed(
        FloatFormat::F8E4M3Fn,
        -1000.0,
        1000.0,
        OverflowMode::NonSaturate,
        false,
    );
    assert!(both.may_nan);
    assert_eq!(
        both.key_bounds,
        Some(FloatFormat::F8E4M3Fn.non_nan_key_bounds())
    );
    // Entirely outside representable finite domain [500.0, 1000.0] is genuinely NaN-only.
    let only_nan = FormatFloatInterval::from_f64_closed(
        FloatFormat::F8E4M3Fn,
        500.0,
        1000.0,
        OverflowMode::NonSaturate,
        false,
    );
    assert_eq!(only_nan.key_bounds, None);
    assert!(only_nan.may_nan);
    // E8M0 straddling negative and valid positive retains [2^-127, 4.0] + NaN.
    let e8 = FormatFloatInterval::from_f64_closed(
        FloatFormat::E8M0,
        -1.0,
        4.0,
        OverflowMode::NonSaturate,
        false,
    );
    assert!(e8.may_nan);
    assert!(e8.contains_bits(FloatFormat::E8M0.encode_f64_bits(1.0, OverflowMode::NonSaturate)));
    assert!(e8.contains_bits(FloatFormat::E8M0.encode_f64_bits(4.0, OverflowMode::NonSaturate)));
}
