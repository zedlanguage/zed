//! Foundation audit regression tests for `zed-domains`.

use zed_domains::FormatFloatInterval;
use zed_num::{FloatFormat, OverflowMode};

#[test]
fn format_float_interval_from_f64_closed_preserves_finite_range_when_endpoint_overflows_to_nan() {
    let fmt = FloatFormat::F8E4M3Fn;
    let one_bits = fmt.encode_f64_bits(1.0, OverflowMode::NonSaturate);
    let max_bits = fmt.encode_f64_bits(448.0, OverflowMode::NonSaturate);
    let neg_max_bits = fmt.encode_f64_bits(-448.0, OverflowMode::NonSaturate);

    // Upper endpoint overflows to NaN: [1.0, 500.0] still contains finite [1.0, 448.0] plus NaN.
    let hi_ov =
        FormatFloatInterval::from_f64_closed(fmt, 1.0, 500.0, OverflowMode::NonSaturate, false);
    assert!(hi_ov.may_nan);
    assert!(
        hi_ov.contains_bits(one_bits),
        "1.0 must remain in [1.0, 500.0] for f8e4m3fn"
    );
    assert!(
        hi_ov.contains_bits(max_bits),
        "448.0 must remain in [1.0, 500.0] for f8e4m3fn"
    );

    // Lower endpoint overflows to NaN: [-500.0, 1.0] still contains finite [-448.0, 1.0] plus NaN.
    let lo_ov =
        FormatFloatInterval::from_f64_closed(fmt, -500.0, 1.0, OverflowMode::NonSaturate, false);
    assert!(lo_ov.may_nan);
    assert!(
        lo_ov.contains_bits(one_bits),
        "1.0 must remain in [-500.0, 1.0] for f8e4m3fn"
    );
    assert!(
        lo_ov.contains_bits(neg_max_bits),
        "-448.0 must remain in [-500.0, 1.0] for f8e4m3fn"
    );

    // Both endpoints overflow on opposite sides: [-500.0, 500.0] covers all finite values plus NaN.
    let straddle =
        FormatFloatInterval::from_f64_closed(fmt, -500.0, 500.0, OverflowMode::NonSaturate, false);
    assert!(straddle.may_nan);
    assert!(straddle.contains_bits(neg_max_bits));
    assert!(straddle.contains_bits(one_bits));
    assert!(straddle.contains_bits(max_bits));

    // Both endpoints strictly above max_finite: [500.0, 600.0] has no finite values, only NaN.
    let pure_ov =
        FormatFloatInterval::from_f64_closed(fmt, 500.0, 600.0, OverflowMode::NonSaturate, false);
    assert!(pure_ov.may_nan);
    assert_eq!(pure_ov.key_bounds, None);

    // E8M0 unsigned pure-exponent format: [0.0, 1.0] underflows lo to NaN but includes [2^-127, 1.0].
    let e8m0 = FloatFormat::E8M0;
    let e8m0_one = e8m0.encode_f64_bits(1.0, OverflowMode::NonSaturate);
    let e8m0_iv =
        FormatFloatInterval::from_f64_closed(e8m0, 0.0, 1.0, OverflowMode::NonSaturate, false);
    assert!(e8m0_iv.may_nan);
    assert!(
        e8m0_iv.contains_bits(e8m0_one),
        "1.0 must remain in [0.0, 1.0] for e8m0"
    );

    // E8M0 strictly non-positive: [-2.0, 0.0] has no representable values, only NaN.
    let e8m0_neg =
        FormatFloatInterval::from_f64_closed(e8m0, -2.0, 0.0, OverflowMode::NonSaturate, false);
    assert!(e8m0_neg.may_nan);
    assert_eq!(e8m0_neg.key_bounds, None);
}
