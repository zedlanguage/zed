//! Adversarial soundness and coverage closure tests for `zed-domains`
//! (`units_affine::convert::plan_implicit_rescale`, `Congruence` bitwise laws,
//! and `FloatInterval` signed-zero/infinity division soundness).

#![forbid(unsafe_code)]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "integration test assertions"
)]

use zed_domains::units::{Unit, UnitDef, UnitRegistry, build_prelude_registry};
use zed_domains::units_affine::{
    ConstNumericVal, ConversionTransform, NumericKind, UnitsAffineError, plan_explicit_conversion,
    plan_implicit_rescale,
};
use zed_domains::{Congruence, FloatInterval, Interval};
use zed_intern::Interner;
use zed_num::{CanonF64, Int, Rat};

fn parse_u(reg: &mut UnitRegistry, interner: &mut Interner, text: &str) -> Unit {
    reg.resolve_text(text, interner)
        .unwrap_or_else(|e| panic!("resolve_text({text}) failed: {e}"))
}

fn prelude_with_fahrenheit() -> (UnitRegistry, Interner) {
    let mut interner = Interner::new();
    let (mut reg, _) = build_prelude_registry(&mut interner).expect("prelude registry");
    let mut def_f = UnitDef::derived("°F", "K");
    def_f.factor = Rat::new(Int::from(5), Int::from(9)).expect("5/9");
    def_f.offset = Rat::new(Int::from(45_967), Int::from(180)).expect("45967/180");
    let _ = reg.register_def(def_f).expect("register °F");
    (reg, interner)
}

#[test]
fn plan_implicit_rescale_identity_vars_assumed_kinds_and_points() {
    let (mut reg, mut interner) = prelude_with_fahrenheit();
    let m = parse_u(&mut reg, &mut interner, "m");
    let km = parse_u(&mut reg, &mut interner, "km");

    // Unit variable destination: same unit is zero-cost, different unit forbidden.
    let same_var =
        plan_implicit_rescale(&reg, &interner, &m, &m, NumericKind::Int, None, false, true)
            .expect("identical unit var rescale");
    assert!(same_var.is_zero_cost());
    assert_eq!(
        plan_implicit_rescale(
            &reg,
            &interner,
            &km,
            &m,
            NumericKind::Int,
            None,
            false,
            true
        ),
        Err(UnitsAffineError::UnitVariableRescaleForbidden)
    );

    // Identical concrete units -> zero-cost identity preserving folded_const.
    let c5 = ConstNumericVal::Int(Int::from(5));
    let id = plan_implicit_rescale(
        &reg,
        &interner,
        &m,
        &m,
        NumericKind::Int,
        Some(&c5),
        false,
        false,
    )
    .expect("identity");
    assert!(id.is_zero_cost());
    assert_eq!(id.folded_const, Some(c5));
}

#[test]
fn plan_implicit_rescale_assumed_kinds_and_points() {
    let (mut reg, mut interner) = prelude_with_fahrenheit();
    let m = parse_u(&mut reg, &mut interner, "m");
    let deg_c = parse_u(&mut reg, &mut interner, "°C");
    let kelvin = parse_u(&mut reg, &mut interner, "K");
    let unitless = Unit::one();

    // Dimensionless -> strict unit rejected; assumedUnits accepted.
    assert!(matches!(
        plan_implicit_rescale(
            &reg,
            &interner,
            &unitless,
            &m,
            NumericKind::F64,
            None,
            false,
            false,
        ),
        Err(UnitsAffineError::UnitlessToStrictUnits { .. })
    ));
    let assumed = plan_implicit_rescale(
        &reg,
        &interner,
        &unitless,
        &m,
        NumericKind::F64,
        None,
        true,
        false,
    )
    .expect("assumedUnits");
    assert!(assumed.is_zero_cost());

    // Kind change and linear delta into affine point unit rejected implicitly.
    let kind_a = interner.intern("Fuel");
    let kind_b = interner.intern("Altitude");
    let m_fuel = Unit::linear(m.vec.clone(), Some(kind_a));
    let m_alt = Unit::linear(m.vec.clone(), Some(kind_b));
    assert!(matches!(
        plan_implicit_rescale(
            &reg,
            &interner,
            &m_fuel,
            &m_alt,
            NumericKind::F64,
            None,
            false,
            false,
        ),
        Err(UnitsAffineError::ImplicitKindChange { .. })
    ));
    assert!(matches!(
        plan_implicit_rescale(
            &reg,
            &interner,
            &kelvin,
            &deg_c,
            NumericKind::F64,
            None,
            false,
            false,
        ),
        Err(UnitsAffineError::ImplicitIntoPointUnit { .. })
    ));
}

#[test]
fn plan_implicit_rescale_compile_time_int_const_folding() {
    let (mut reg, mut interner) = prelude_with_fahrenheit();
    let m = parse_u(&mut reg, &mut interner, "m");
    let mm = parse_u(&mut reg, &mut interner, "mm");
    let rad = parse_u(&mut reg, &mut interner, "rad");
    let deg = parse_u(&mut reg, &mut interner, "deg");

    let c1000 = ConstNumericVal::Int(Int::from(1000));
    let folded = plan_implicit_rescale(
        &reg,
        &interner,
        &mm,
        &m,
        NumericKind::Int,
        Some(&c1000),
        false,
        false,
    )
    .expect("1000 mm -> 1 m exact");
    assert!(folded.is_zero_cost());
    assert_eq!(
        folded.folded_const,
        Some(ConstNumericVal::Int(Int::from(1)))
    );

    let c500 = ConstNumericVal::Int(Int::from(500));
    assert!(matches!(
        plan_implicit_rescale(
            &reg,
            &interner,
            &mm,
            &m,
            NumericKind::Int,
            Some(&c500),
            false,
            false,
        ),
        Err(UnitsAffineError::LossyImplicitRescale { .. })
    ));

    let c1 = ConstNumericVal::Int(Int::from(1));
    assert!(matches!(
        plan_implicit_rescale(
            &reg,
            &interner,
            &rad,
            &deg,
            NumericKind::Int,
            Some(&c1),
            false,
            false,
        ),
        Err(UnitsAffineError::IrrationalConversion { .. })
    ));
}

#[test]
fn plan_implicit_rescale_via_explicit_and_bit_to_byte_edges() {
    let (mut reg, mut interner) = prelude_with_fahrenheit();
    let m = parse_u(&mut reg, &mut interner, "m");
    let km = parse_u(&mut reg, &mut interner, "km");
    let mm = parse_u(&mut reg, &mut interner, "mm");
    let s = parse_u(&mut reg, &mut interner, "s");
    let bit = parse_u(&mut reg, &mut interner, "bit");
    let byte = parse_u(&mut reg, &mut interner, "B");

    assert!(matches!(
        plan_implicit_rescale(
            &reg,
            &interner,
            &bit,
            &byte,
            NumericKind::Int,
            None,
            false,
            false
        ),
        Err(UnitsAffineError::LossyImplicitRescale { .. })
    ));
    assert!(matches!(
        plan_implicit_rescale(
            &reg,
            &interner,
            &mm,
            &m,
            NumericKind::Int,
            None,
            false,
            false
        ),
        Err(UnitsAffineError::LossyImplicitRescale { .. })
    ));
    let incompat = plan_implicit_rescale(
        &reg,
        &interner,
        &m,
        &s,
        NumericKind::Int,
        None,
        false,
        false,
    );
    assert!(incompat.is_err());
    assert!(!matches!(
        incompat,
        Err(UnitsAffineError::LossyImplicitRescale { .. })
    ));

    let runtime_km = plan_implicit_rescale(
        &reg,
        &interner,
        &km,
        &m,
        NumericKind::Int,
        None,
        false,
        false,
    )
    .expect("km -> m runtime exact int");
    assert!(!runtime_km.is_zero_cost());
    assert!(!matches!(
        runtime_km.conversion.transform,
        ConversionTransform::Identity
    ));
}

#[test]
fn plan_implicit_rescale_float_rat_folding_and_bit_to_byte() {
    let (mut reg, mut interner) = prelude_with_fahrenheit();
    let m = parse_u(&mut reg, &mut interner, "m");
    let km = parse_u(&mut reg, &mut interner, "km");
    let deg_c = parse_u(&mut reg, &mut interner, "°C");
    let deg_f = parse_u(&mut reg, &mut interner, "°F");

    let f64_const = ConstNumericVal::F64(CanonF64::new(2.5));
    let f64_folded = plan_implicit_rescale(
        &reg,
        &interner,
        &km,
        &m,
        NumericKind::F64,
        Some(&f64_const),
        false,
        false,
    )
    .expect("2.5 km -> 2500.0 m");
    assert!(f64_folded.is_zero_cost());
    assert_eq!(
        f64_folded.folded_const,
        Some(ConstNumericVal::F64(CanonF64::new(2500.0)))
    );

    let rat_const = ConstNumericVal::Rat(Rat::from_int(Int::from(3)));
    let rat_folded = plan_implicit_rescale(
        &reg,
        &interner,
        &km,
        &m,
        NumericKind::Rat,
        Some(&rat_const),
        false,
        false,
    )
    .expect("3 km -> 3000 m rat");
    assert_eq!(
        rat_folded.folded_const,
        Some(ConstNumericVal::Rat(Rat::from_int(Int::from(3000))))
    );

    // Exercise is_bit_to_byte false paths via explicit int conversion on compound and point units.
    let m_per_s = parse_u(&mut reg, &mut interner, "m/s");
    let km_per_h = parse_u(&mut reg, &mut interner, "km/h");
    assert!(matches!(
        plan_explicit_conversion(&reg, &interner, &m_per_s, &km_per_h, NumericKind::Int),
        Err(UnitsAffineError::NonIntegerConversion { .. })
    ));
    assert!(matches!(
        plan_explicit_conversion(&reg, &interner, &deg_c, &deg_f, NumericKind::Int),
        Err(UnitsAffineError::NonIntegerConversion { .. })
    ));
}

#[test]
fn congruence_bitwise_and_float_interval_div_adversarial_soundness() {
    // Exhaustive soundness check on Congruence::bit_and/bit_or/bit_xor for singleton + modular pairs.
    let cases = [
        (Congruence::singleton(Int::from(4)), Congruence::top()),
        (Congruence::singleton(Int::from(-4)), Congruence::top()),
        (
            Congruence::new(Int::from(8), Int::from(4)),
            Congruence::new(Int::from(2), Int::from(1)),
        ),
        (
            Congruence::singleton(Int::from(3)),
            Congruence::new(Int::from(4), Int::from(0)),
        ),
        (
            Congruence::singleton(Int::from(-5)),
            Congruence::new(Int::from(4), Int::from(2)),
        ),
    ];
    for (a, b) in cases {
        let c_and = a.bit_and(&b);
        let c_or = a.bit_or(&b);
        let c_xor = a.bit_xor(&b);
        for x in -16i64..=16 {
            let ix = Int::from(x);
            if !a.contains(&ix) {
                continue;
            }
            for y in -16i64..=16 {
                let iy = Int::from(y);
                if !b.contains(&iy) {
                    continue;
                }
                assert!(c_and.contains(&Int::from(x & y)));
                assert!(c_or.contains(&Int::from(x | y)));
                assert!(c_xor.contains(&Int::from(x ^ y)));
            }
        }
    }

    // FloatInterval division with [-Inf, +Inf]/[-Inf, -Inf] must include -0.0, +0.0, and NaN.
    let all = FloatInterval::closed(
        CanonF64::new(f64::NEG_INFINITY),
        CanonF64::new(f64::INFINITY),
        false,
    );
    let neg_inf = FloatInterval::singleton(CanonF64::new(f64::NEG_INFINITY));
    let q = all.div(&neg_inf);
    assert!(q.may_nan());
    assert!(q.may_neg_zero());
    assert!(q.may_pos_zero());

    // Interval div_euclid/rem_euclid with negative divisors and i64::MIN boundary.
    let min_iv = Interval::singleton(Int::from(i64::MIN));
    let div_m1 = Interval::singleton(Int::from(-1));
    let expected = Int::from(i64::MIN).neg();
    assert_eq!(min_iv.div_euclid(&div_m1), Interval::singleton(expected));
    assert_eq!(min_iv.rem_euclid(&div_m1), Interval::singleton(Int::zero()));
}
