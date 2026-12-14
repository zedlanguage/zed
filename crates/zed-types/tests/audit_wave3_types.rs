//! Adversarial soundness tests for `zed-types` (IEEE-754 totalOrder domains,
//! Q-format fixed-point widening/rounding, numeric family rules, and semantic subtyping).

#![forbid(unsafe_code)]

use zed_domains::FloatInterval64;
use zed_intern::Interner;
use zed_num::{CanonF64, FloatFormat, Int};
use zed_types::TypeArena;
use zed_types::float_domain::{FloatDomain, FloatKind, float_diff_is_empty, merge_float_domains};
use zed_types::numeric_family::{
    FloatConversionKind, NumericFamilyError, check_direct_float_arith, classify_float_conversion,
    promote_mixed_accumulator,
};
use zed_types::quant::{FixedSpec, shift_round_ties_to_even};

#[test]
fn float_domain_signed_zero_and_nan_exactness() {
    let neg_zero = FloatDomain::F64(FloatInterval64::closed(
        CanonF64::new(-0.0),
        CanonF64::new(-0.0),
        false,
    ));
    let pos_zero = FloatDomain::F64(FloatInterval64::closed(
        CanonF64::new(0.0),
        CanonF64::new(0.0),
        false,
    ));
    let nan_only = FloatDomain::from_key_range(FloatKind::F64, None, true);

    assert!(!float_diff_is_empty(&[neg_zero], &[pos_zero]));
    assert!(!float_diff_is_empty(&[pos_zero], &[neg_zero]));
    assert!(!float_diff_is_empty(&[nan_only], &[neg_zero, pos_zero]));
    assert!(float_diff_is_empty(
        &[neg_zero, pos_zero],
        &[neg_zero, pos_zero]
    ));

    let merged = merge_float_domains(FloatKind::F64, &[pos_zero, neg_zero, nan_only]);
    assert_eq!(merged.len(), 1);
    assert!(merged[0].may_nan());
    assert!(float_diff_is_empty(
        &[neg_zero, pos_zero, nan_only],
        &merged
    ));
}

#[test]
fn fixed_spec_widening_and_ties_to_even_signed_edge_cases() {
    let q1_0 = FixedSpec::signed(1, 0).expect("Q1.0");
    let prod = q1_0.mul_widened(q1_0).expect("Q2.0");
    assert_eq!(prod, FixedSpec::signed(2, 0).expect("Q2.0"));
    assert!(prod.contains_raw(&Int::from(1i64)));

    // Unbiased round-to-nearest ties-to-even for both positive and negative half-way points.
    assert_eq!(
        shift_round_ties_to_even(&Int::from(1i64), 1),
        Int::from(0i64)
    );
    assert_eq!(
        shift_round_ties_to_even(&Int::from(3i64), 1),
        Int::from(2i64)
    );
    assert_eq!(
        shift_round_ties_to_even(&Int::from(-1i64), 1),
        Int::from(0i64)
    );
    assert_eq!(
        shift_round_ties_to_even(&Int::from(-3i64), 1),
        Int::from(-2i64)
    );
}

#[test]
fn numeric_family_fnuz_and_storage_only_soundness() {
    assert_eq!(
        classify_float_conversion(FloatFormat::F8E4M3Fnuz, FloatFormat::F8E4M3Fn),
        FloatConversionKind::FnuzNonAliasing
    );
    assert_eq!(
        classify_float_conversion(FloatFormat::F8E4M3Fn, FloatFormat::F16),
        FloatConversionKind::LosslessWidening
    );
    assert!(matches!(
        check_direct_float_arith(FloatFormat::F4E2M1, FloatFormat::F4E2M1),
        Err(NumericFamilyError::StorageOnlyScalarArith { .. })
    ));
    assert!(matches!(
        promote_mixed_accumulator(FloatFormat::F8E5M2Fnuz, FloatFormat::F8E5M2),
        Err(NumericFamilyError::FnuzAliasingForbidden { .. })
    ));
}

#[test]
fn open_closed_record_and_arrow_subtyping_laws() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let a = interner.intern("a");
    let b = interner.intern("b");
    let closed_ab = arena.closed_record([(a, arena.int_ty), (b, arena.bool_ty)]);
    let open_a = arena.record([(a, arena.int_ty)]);
    assert!(arena.is_subtype(closed_ab, open_a));
    assert!(!arena.is_subtype(open_a, closed_ab));

    let fn_any_to_int = arena.func([arena.any], arena.int_ty);
    let fn_int_to_any = arena.func([arena.int_ty], arena.any);
    assert!(arena.is_subtype(fn_any_to_int, fn_int_to_any));
    assert!(!arena.is_subtype(fn_int_to_any, fn_any_to_int));
}
