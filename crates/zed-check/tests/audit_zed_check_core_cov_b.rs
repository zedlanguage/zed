//! Coverage tests (part B) for `unit_check/convert.rs`
//! (disjoint `zed-check` core soundness audit).

#![forbid(unsafe_code)]

use zed_check::unit_check::{
    LogBase, QuantityType, RescaleSite, Unit, UnitCheckEnv, UnitOrigin, UnitVec, check_arg_rescale,
    check_explicit_to, check_unit_comparison,
};
use zed_domains::ConstNumericVal;
use zed_domains::units::GradedUnit;
use zed_domains::units_affine::{CmpKind, NumericKind};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::{BytePos, FileId, Span};

fn dummy_span() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(1))
}

fn qty(num: NumericKind, unit: Option<GradedUnit>, c: Option<ConstNumericVal>) -> QuantityType {
    QuantityType {
        numeric: num,
        unit,
        origin: UnitOrigin::Written,
        written: None,
        const_val: c,
        int_bounds: None,
    }
}

#[test]
fn cov_unit_check_convert_all_branches() {
    let mut interner = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut interner).unwrap();
    let sp = dummy_span();

    let m = env.resolve_unit_text("m", &mut interner, sp).unwrap();
    let km = env.resolve_unit_text("km", &mut interner, sp).unwrap();
    let s = env.resolve_unit_text("s", &mut interner, sp).unwrap();
    let rad_base = env.resolve_unit_text("rad", &mut interner, sp).unwrap();
    let rad = Unit::linear(rad_base.vec, Some(interner.intern("angle")));
    let deg = env.resolve_unit_text("deg", &mut interner, sp).unwrap();
    let deg_c = env.resolve_unit_text("degC", &mut interner, sp).unwrap();
    let k = env.resolve_unit_text("K", &mut interner, sp).unwrap();
    let db = Unit::log(LogBase::Natural, m.vec.clone());

    let q_f64_m = qty(NumericKind::F64, Some(GradedUnit::strict(m.clone())), None);
    let q_unitless = qty(
        NumericKind::Int,
        None,
        Some(ConstNumericVal::Int(Int::from(7i64))),
    );
    let q_rad = qty(NumericKind::F64, Some(GradedUnit::strict(rad)), None);
    let q_k = qty(NumericKind::F64, Some(GradedUnit::strict(k)), None);
    let q_db = qty(NumericKind::F64, Some(GradedUnit::strict(db)), None);
    let mut q_km_int = qty(NumericKind::Int, Some(GradedUnit::strict(km.clone())), None);
    q_km_int.int_bounds = Some((Int::from(1i64), Int::from(5i64)));
    let mut q_m_int = qty(NumericKind::Int, Some(GradedUnit::strict(m.clone())), None);
    q_m_int.int_bounds = Some((Int::from(2i64), Int::from(4i64)));

    // 1. Numeric mismatch & rescale into unitless (ok, kinded dimless, dimensioned)
    assert!(
        check_arg_rescale(
            &env,
            &q_f64_m,
            Some(&GradedUnit::strict(m.clone())),
            NumericKind::Int,
            false,
            RescaleSite::Parameter,
            &interner,
            sp
        )
        .is_err()
    );
    assert!(
        check_arg_rescale(
            &env,
            &q_unitless,
            None,
            NumericKind::Int,
            false,
            RescaleSite::Parameter,
            &interner,
            sp
        )
        .is_ok()
    );
    assert!(
        check_arg_rescale(
            &env,
            &q_rad,
            None,
            NumericKind::F64,
            false,
            RescaleSite::Parameter,
            &interner,
            sp
        )
        .is_err()
    );
    assert!(
        check_arg_rescale(
            &env,
            &q_f64_m,
            None,
            NumericKind::F64,
            false,
            RescaleSite::StructField,
            &interner,
            sp
        )
        .is_err()
    );

    // 2. Exact int bounds rescaling (Identity + ExactInt + assumed adoption)
    let resc_exact = check_arg_rescale(
        &env,
        &q_km_int,
        Some(&GradedUnit::strict(m.clone())),
        NumericKind::Int,
        false,
        RescaleSite::Parameter,
        &interner,
        sp,
    )
    .unwrap();
    assert_eq!(
        resc_exact.result.int_bounds,
        Some((Int::from(1000i64), Int::from(5000i64)))
    );
    let resc_id = check_arg_rescale(
        &env,
        &q_m_int,
        Some(&GradedUnit::strict(m.clone())),
        NumericKind::Int,
        false,
        RescaleSite::Parameter,
        &interner,
        sp,
    )
    .unwrap();
    assert_eq!(
        resc_id.result.int_bounds,
        Some((Int::from(2i64), Int::from(4i64)))
    );
    let resc_ass = check_arg_rescale(
        &env,
        &q_unitless,
        Some(&GradedUnit::assumed(m.clone())),
        NumericKind::Int,
        false,
        RescaleSite::Parameter,
        &interner,
        sp,
    )
    .unwrap();
    assert_eq!(
        resc_ass.result.const_val,
        Some(ConstNumericVal::Int(Int::from(7i64)))
    );

    // 3. affine_error_to_diag error variants
    assert!(
        check_arg_rescale(
            &env,
            &q_f64_m,
            Some(&GradedUnit::strict(s)),
            NumericKind::F64,
            false,
            RescaleSite::Parameter,
            &interner,
            sp
        )
        .is_err()
    );
    assert!(
        check_arg_rescale(
            &env,
            &q_m_int,
            Some(&GradedUnit::strict(km.clone())),
            NumericKind::Int,
            false,
            RescaleSite::Parameter,
            &interner,
            sp
        )
        .is_err()
    );
    assert!(
        check_arg_rescale(
            &env,
            &q_unitless,
            Some(&GradedUnit::strict(m.clone())),
            NumericKind::Int,
            false,
            RescaleSite::Parameter,
            &interner,
            sp
        )
        .is_err()
    );
    assert!(
        check_arg_rescale(
            &env,
            &q_km_int,
            Some(&GradedUnit::strict(m.clone())),
            NumericKind::Int,
            true,
            RescaleSite::Parameter,
            &interner,
            sp
        )
        .is_err()
    );
    assert!(
        check_arg_rescale(
            &env,
            &q_k,
            Some(&GradedUnit::strict(deg_c)),
            NumericKind::F64,
            false,
            RescaleSite::Parameter,
            &interner,
            sp
        )
        .is_err()
    );
    let q_deg_rat = qty(NumericKind::Rat, Some(GradedUnit::strict(deg)), None);
    assert!(check_explicit_to(&mut env, &q_deg_rat, "rad", &mut interner, sp).is_err());
    assert!(check_explicit_to(&mut env, &q_m_int, "km", &mut interner, sp).is_err());
    assert!(check_explicit_to(&mut env, &q_db, "m", &mut interner, sp).is_err());

    // 4. Explicit .to ok (with and without const_val) & check_unit_comparison
    let q_km_c = qty(
        NumericKind::Int,
        Some(GradedUnit::strict(km)),
        Some(ConstNumericVal::Int(Int::from(2i64))),
    );
    let conv_ok = check_explicit_to(&mut env, &q_km_c, "m", &mut interner, sp).unwrap();
    assert_eq!(
        conv_ok.result.const_val,
        Some(ConstNumericVal::Int(Int::from(2000i64)))
    );
    assert!(check_explicit_to(&mut env, &q_f64_m, "km", &mut interner, sp).is_ok());

    let q_ass_m = qty(
        NumericKind::Int,
        Some(GradedUnit::assumed(m)),
        Some(ConstNumericVal::Int(Int::from(5i64))),
    );
    assert_eq!(
        check_unit_comparison(&env, &q_ass_m, &q_unitless, CmpKind::Lt, &interner, sp)
            .unwrap()
            .folded_bool,
        Some(true)
    );
    assert_eq!(
        check_unit_comparison(&env, &q_unitless, &q_ass_m, CmpKind::Gt, &interner, sp)
            .unwrap()
            .folded_bool,
        Some(true)
    );
    assert!(
        check_unit_comparison(&env, &q_f64_m, &q_f64_m, CmpKind::Eq, &interner, sp)
            .unwrap()
            .folded_bool
            .is_none()
    );
    assert!(check_unit_comparison(&env, &q_f64_m, &q_k, CmpKind::Lt, &interner, sp).is_err());
    // Hit unitless kinded dimless repair (line 171), non-ExactInt rescale_int_bounds (line 145),
    // bounds_pair in check_unit_comparison (line 279), and apply_conversion / eval_cross_unit_cmp Err (243, 301).
    let dimless_kinded = Unit::linear(UnitVec::one(), Some(interner.intern("ratio")));
    let q_dk = qty(
        NumericKind::F64,
        Some(GradedUnit::strict(dimless_kinded)),
        None,
    );
    assert!(
        check_arg_rescale(
            &env,
            &q_dk,
            None,
            NumericKind::F64,
            false,
            RescaleSite::Parameter,
            &interner,
            sp
        )
        .is_err()
    );
    let mut q_f64_km_b = qty(
        NumericKind::F64,
        Some(GradedUnit::strict(
            env.resolve_unit_text("km", &mut interner, sp).unwrap(),
        )),
        None,
    );
    q_f64_km_b.int_bounds = Some((Int::from(1i64), Int::from(2i64)));
    let m2 = env.resolve_unit_text("m", &mut interner, sp).unwrap();
    assert!(
        check_arg_rescale(
            &env,
            &q_f64_km_b,
            Some(&GradedUnit::strict(m2)),
            NumericKind::F64,
            false,
            RescaleSite::Parameter,
            &interner,
            sp
        )
        .is_ok()
    );
    assert!(check_unit_comparison(&env, &q_m_int, &q_m_int, CmpKind::Le, &interner, sp).is_ok());
    let q_bad_const = qty(
        NumericKind::Int,
        Some(GradedUnit::strict(
            env.resolve_unit_text("km", &mut interner, sp).unwrap(),
        )),
        Some(ConstNumericVal::F64(CanonF64::new(1.5_f64))),
    );
    assert!(check_explicit_to(&mut env, &q_bad_const, "m", &mut interner, sp).is_err());
    assert!(
        check_unit_comparison(&env, &q_bad_const, &q_bad_const, CmpKind::Eq, &interner, sp)
            .is_err()
    );
}
