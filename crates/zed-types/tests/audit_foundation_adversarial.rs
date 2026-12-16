//! Adversarial soundness & edge-case regression suite for `zed-types`.

use zed_domains::{FloatInterval16, FloatInterval32, FloatInterval64, FloatIntervalBf16};
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int, Rat};
use zed_types::float_domain::{FloatDomain, FloatKind, float_diff_is_empty, merge_float_domains};
use zed_types::interval_set::{CanonicalIntervalSet, ClosedInterval};
use zed_types::quant::{
    FixedSpec, QuantElem, QuantRounding, QuantScale, QuantSpec, ScaleCarrier, fixed_add_exact,
    fixed_mul_round_ties_to_even, shift_round_ties_to_even,
};
use zed_types::{TypeArena, is_disjoint, is_subtype};

#[test]
fn float_diff_never_coerces_across_precisions() {
    let f16_top = FloatDomain::top(FloatKind::F16);
    let bf16_top = FloatDomain::top(FloatKind::Bf16);
    let f32_top = FloatDomain::top(FloatKind::F32);
    let f64_top = FloatDomain::top(FloatKind::F64);

    // Regression: F16 and Bf16 share 16-bit key ranges, yet are disjoint carriers.
    assert!(!float_diff_is_empty(&[f16_top], &[bf16_top]));
    assert!(!float_diff_is_empty(&[bf16_top], &[f16_top]));
    assert!(!float_diff_is_empty(&[f16_top], &[f32_top]));
    assert!(!float_diff_is_empty(&[f32_top], &[f64_top]));
    assert!(!float_diff_is_empty(&[f64_top], &[f32_top]));

    // Regression: NaN-only intervals must not cancel across precisions.
    let f16_nan = FloatDomain::F16(FloatInterval16::nan_only());
    let bf16_nan = FloatDomain::Bf16(FloatIntervalBf16::nan_only());
    let f32_nan = FloatDomain::F32(FloatInterval32::nan_only());
    let f64_nan = FloatDomain::F64(FloatInterval64::nan_only());
    assert!(!float_diff_is_empty(&[f16_nan], &[f64_nan]));
    assert!(!float_diff_is_empty(&[bf16_nan], &[f32_nan]));
    assert!(float_diff_is_empty(&[f16_nan], &[f16_nan]));

    // Mixed-precision pos/neg sets partition cleanly by FloatKind.
    assert!(float_diff_is_empty(
        &[f16_top, f64_nan],
        &[bf16_top, f16_top, f64_nan],
    ));
    assert!(!float_diff_is_empty(&[f16_top, f64_nan], &[f16_top]));
    assert!(!float_diff_is_empty(&[f16_top, f64_nan], &[f64_nan]));
    assert!(float_diff_is_empty(
        &[FloatDomain::empty(FloatKind::F16)],
        &[],
    ));
}

#[test]
fn float_diff_preserves_signed_zero_and_all_four_precisions() {
    let f16_neg0 = FloatDomain::F16(FloatInterval16::singleton(CanonF16::from_f32(-0.0)));
    let f16_pos0 = FloatDomain::F16(FloatInterval16::singleton(CanonF16::from_f32(0.0)));
    let bf16_pos0 = FloatDomain::Bf16(FloatIntervalBf16::singleton(CanonBf16::from_f32(0.0)));
    let f32_pos0 = FloatDomain::F32(FloatInterval32::singleton(CanonF32::new(0.0)));
    let f64_pos0 = FloatDomain::F64(FloatInterval64::singleton(CanonF64::new(0.0)));

    assert!(!float_diff_is_empty(&[f16_neg0], &[f16_pos0]));
    assert!(!float_diff_is_empty(&[f16_pos0], &[bf16_pos0]));
    assert!(!float_diff_is_empty(&[f32_pos0], &[f64_pos0]));

    let merged_f16 = merge_float_domains(FloatKind::F16, &[f16_neg0, f16_pos0, bf16_pos0]);
    assert_eq!(merged_f16.len(), 1);
    assert!(float_diff_is_empty(&[f16_neg0, f16_pos0], &merged_f16));
}

#[test]
fn subtype_keeps_all_four_float_carriers_pairwise_disjoint() {
    let arena = TypeArena::new();
    let floats = [arena.f16_ty, arena.bf16_ty, arena.f32_ty, arena.f64_ty];
    for (i, &a) in floats.iter().enumerate() {
        assert_eq!(is_subtype(&arena, a, a), Ok(true));
        for (j, &b) in floats.iter().enumerate() {
            if i != j {
                assert_eq!(is_subtype(&arena, a, b), Ok(false));
                assert_eq!(is_disjoint(&arena, a, b), Ok(true));
            }
        }
    }
}

#[test]
fn interval_set_handles_i64_extremes_without_overflow() {
    assert_eq!(ClosedInterval::from_half_open(i64::MIN, i64::MIN), None);
    assert_eq!(
        ClosedInterval::from_half_open(i64::MIN, i64::MIN + 1),
        Some(ClosedInterval::singleton(i64::MIN))
    );

    let full = CanonicalIntervalSet::universal();
    let edges = CanonicalIntervalSet::from_raw_pairs(&[(i64::MIN, i64::MIN), (i64::MAX, i64::MAX)]);
    let interior = full.diff(&edges);
    assert!(!interior.contains(i64::MIN));
    assert!(!interior.contains(i64::MAX));
    assert!(interior.contains(i64::MIN + 1));
    assert!(interior.contains(i64::MAX - 1));
    assert_eq!(interior.union(&edges), full);
    assert_eq!(full.total_len(), 1u128 << 64);
}

#[test]
fn fixed_and_quant_specs_enforce_exact_bounds_and_rounding() {
    // Signed Q4.4 spans [-8, 7.9375] (raw [-128, 127]).
    let q4_4 = FixedSpec::signed(4, 4).expect("valid Q4.4");
    assert_eq!(q4_4.min_raw(), Int::from(-128));
    assert_eq!(q4_4.max_raw(), Int::from(127));
    assert!(FixedSpec::signed(0, 8).is_err());
    assert!(FixedSpec::unsigned(0, 0).is_err());
    assert!(FixedSpec::unsigned(129, 0).is_err());

    // Ties-to-even rounding on half-way shifts: 1.5 -> 2, 2.5 -> 2, -1.5 -> -2, -2.5 -> -2.
    assert_eq!(shift_round_ties_to_even(&Int::from(3), 1), Int::from(2));
    assert_eq!(shift_round_ties_to_even(&Int::from(5), 1), Int::from(2));
    assert_eq!(shift_round_ties_to_even(&Int::from(-3), 1), Int::from(-2));
    assert_eq!(shift_round_ties_to_even(&Int::from(-5), 1), Int::from(-2));

    // Overflow rejected cleanly.
    assert!(fixed_add_exact(&Int::from(127), q4_4, &Int::from(1), q4_4, q4_4).is_err());
    assert!(
        fixed_mul_round_ties_to_even(&Int::from(127), q4_4, &Int::from(127), q4_4, q4_4).is_err()
    );

    // QuantSpec rejects nested scale on E8M0 and invalid MX/NVFP4 parameters.
    assert!(
        QuantSpec::new(
            QuantElem::E8M0,
            QuantScale::PerTensor {
                scale_type: ScaleCarrier::F32,
                zero_point: Default::default(),
            },
            QuantRounding::NearestEven,
        )
        .is_err()
    );
    assert!(
        QuantSpec::new(
            QuantElem::Fp4E2M1,
            QuantScale::Mx {
                block_size: 16,
                scale_type: ScaleCarrier::E8M0,
            },
            QuantRounding::NearestEven,
        )
        .is_err()
    );
    let mx_ok = QuantSpec::new(
        QuantElem::Fp4E2M1,
        QuantScale::Mx {
            block_size: 32,
            scale_type: ScaleCarrier::E8M0,
        },
        QuantRounding::NearestEven,
    )
    .expect("valid MXFP4");
    assert_eq!(
        mx_ok.effective_bits_per_elem(),
        Rat::new(Int::from(17), Int::from(4)).expect("4.25 bits/elem")
    );
}
