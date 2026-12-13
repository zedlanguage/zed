//! Foundation audit regression tests for `zed-num`.

use zed_num::FloatFormat;

#[test]
fn f128_ulp_exp_at_handles_f64_subnormal_inputs_exactly() {
    // f64::from_bits(1) == 2^-1074, which is a normal value in f128 (emin = -16382, mant_bits = 112).
    let min_f64_subnormal = f64::from_bits(1);
    assert_eq!(
        FloatFormat::F128.ulp_exp_at(min_f64_subnormal),
        Some(-1074 - 112),
        "ulp_exp_at(2^-1074) for f128 must be -1186, not -1135"
    );

    // f64::from_bits(1 << 50) == 2^-1024.
    let sub_1024 = f64::from_bits(1u64 << 50);
    assert_eq!(
        FloatFormat::F128.ulp_exp_at(sub_1024),
        Some(-1024 - 112),
        "ulp_exp_at(2^-1024) for f128 must be -1136"
    );

    // Negative subnormal must match positive subnormal.
    assert_eq!(
        FloatFormat::F128.ulp_exp_at(-min_f64_subnormal),
        Some(-1074 - 112)
    );

    // Top subnormal binade 2^-1023 and smallest normal 2^-1022.
    assert_eq!(
        FloatFormat::F128.ulp_exp_at(f64::from_bits(1u64 << 51)),
        Some(-1023 - 112)
    );
    assert_eq!(
        FloatFormat::F128.ulp_exp_at(f64::from_bits(1u64 << 52)),
        Some(-1022 - 112)
    );
}
