//! Tests for `zed_domains::float_spec`: 15-format `FormatFloatInterval`,
//! `CanonFloat` impls (`f128`, `tf32`, `f8e4m3`, `f8e5m2`), `FloatErrorModel`,
//! and zero-impedance `IntWidth <-> IntDomain` bridges.

#![forbid(unsafe_code)]

use zed_domains::{
    CanonFloat, FloatInterval128, FloatIntervalF8E4M3, FloatIntervalF8E5M2, FloatIntervalTf32,
    FormatFloatInterval, IntDomain, float_error_model, infer_int_width, int_width_domain,
};
use zed_num::{
    CanonF8E4M3, CanonF8E5M2, CanonF128, CanonTf32, FloatFormat, Int, IntWidth, OverflowMode,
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
    // Non-saturating overflow to NaN in FN format produces NaN-only interval.
    let ovf = FormatFloatInterval::from_f64_closed(
        FloatFormat::F8E4M3Fn,
        1.0,
        1000.0,
        OverflowMode::NonSaturate,
        false,
    );
    assert_eq!(ovf.key_bounds, None);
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
