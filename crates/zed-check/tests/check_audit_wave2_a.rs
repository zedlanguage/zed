//! Wave 2 adversarial audit & coverage closure for `unit_check/{poly,ops,ops_bin,convert}`.

#![forbid(unsafe_code)]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "integration test assertions"
)]

use zed_check::unit_check::{
    BinaryUnitOp, CmpKind, ConstNumericVal, LogBase, NumericKind, PolyParamSpec, PolyUnitType,
    PolyUnitUnifier, QuantityType, RescaleSite, TernaryUnitOp, UnaryUnitOp, Unit, UnitCheckEnv,
    UnitOrigin, UnitTerm, UnitVec, check_arg_rescale, check_binary_op, check_explicit_to,
    check_len_refinement, check_range_bounds, check_ternary_op, check_unary_op,
    check_unit_comparison,
};
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;

fn sp() -> Span {
    Span::synthetic()
}

fn env_and_interner() -> (UnitCheckEnv, Interner) {
    let mut it = Interner::new();
    let env = UnitCheckEnv::with_prelude(&mut it).unwrap();
    (env, it)
}

fn qty_u(env: &mut UnitCheckEnv, it: &mut Interner, num: NumericKind, s: &str) -> QuantityType {
    let u = env.resolve_unit_text(s, it, sp()).unwrap();
    QuantityType::strict(num, u, UnitOrigin::Written)
}

fn qty_assumed(
    env: &mut UnitCheckEnv,
    it: &mut Interner,
    num: NumericKind,
    s: &str,
) -> QuantityType {
    let u = env.resolve_unit_text(s, it, sp()).unwrap();
    QuantityType::assumed(num, u, UnitOrigin::Written)
}

#[test]
fn poly_unifier_constraints_and_generalization() {
    let (env, mut it) = env_and_interner();
    let mut u = PolyUnitUnifier::new();
    let (v0, v1, v2, v3, v4, v5) = (
        u.fresh_var(),
        u.fresh_var(),
        u.fresh_var(),
        u.fresh_var(),
        u.fresh_var(),
        u.fresh_var(),
    );
    assert!(PolyUnitType::var(v0).has_vars());
    assert!(!PolyUnitType::concrete(Unit::one()).has_vars());

    let (t0, t1, t2) = (UnitTerm::var(v0), UnitTerm::var(v1), UnitTerm::var(v2));
    let (t3, t4, t5) = (UnitTerm::var(v3), UnitTerm::var(v4), UnitTerm::var(v5));
    u.constrain_eq(t0.clone(), t1.clone());
    u.constrain_mul(t2.clone(), &t0, &t1);
    u.constrain_div(t3, &t2, &t0);
    u.constrain_pow(t4.clone(), &t0, &Rat::from_int(Int::from(2)));
    u.constrain_sqrt(t5.clone(), &t4);

    let p = |name, unit| PolyParamSpec {
        name,
        numeric: NumericKind::F64,
        unit,
        assumed: false,
    };
    let (fn_name, pa, pb, pc) = (
        it.intern("f"),
        it.intern("a"),
        it.intern("b"),
        it.intern("c"),
    );
    let scheme = u
        .generalize_scheme(
            &env,
            fn_name,
            vec![
                p(pa, PolyUnitType::var(v0)),
                p(pb, PolyUnitType::concrete(Unit::one())),
                p(pc, PolyUnitType::term(t2, None)),
            ],
            NumericKind::F64,
            PolyUnitType::term(t5, None),
            false,
            &it,
            sp(),
        )
        .unwrap();
    assert!(!scheme.quantified_vars.is_empty());
    assert!(!scheme.product_vars.is_empty());
}

#[test]
fn poly_unifier_product_vars_and_unsat_error() {
    let (mut env, mut it) = env_and_interner();
    let mut u_pow = PolyUnitUnifier::new();
    let (vx, vy) = (u_pow.fresh_var(), u_pow.fresh_var());
    let m_u = env.resolve_unit_text("m", &mut it, sp()).unwrap();
    let s_u = env.resolve_unit_text("s", &mut it, sp()).unwrap();
    let scaled = UnitTerm {
        vars: vec![(vx, Rat::from_int(Int::from(2)))],
        known: UnitVec::one(),
    };
    let shifted = UnitTerm {
        vars: vec![(vy, Rat::one())],
        known: m_u.vec.clone(),
    };
    let (fn_name, pa, pb) = (it.intern("g"), it.intern("a"), it.intern("b"));
    let sc2 = u_pow
        .generalize_scheme(
            &env,
            fn_name,
            vec![
                PolyParamSpec {
                    name: pa,
                    numeric: NumericKind::F64,
                    unit: PolyUnitType::term(scaled, None),
                    assumed: false,
                },
                PolyParamSpec {
                    name: pb,
                    numeric: NumericKind::F64,
                    unit: PolyUnitType::term(shifted, None),
                    assumed: false,
                },
            ],
            NumericKind::F64,
            PolyUnitType::var(vx),
            false,
            &it,
            sp(),
        )
        .unwrap();
    assert!(sc2.product_vars.contains(&vx) && sc2.product_vars.contains(&vy));

    let mut bad = PolyUnitUnifier::new();
    let vb = bad.fresh_var();
    bad.constrain_eq(UnitTerm::var(vb), UnitTerm::known(m_u.vec));
    bad.constrain_eq(UnitTerm::var(vb), UnitTerm::known(s_u.vec));
    let err = bad
        .generalize_scheme(
            &env,
            fn_name,
            vec![],
            NumericKind::F64,
            PolyUnitType::var(vb),
            false,
            &it,
            sp(),
        )
        .unwrap_err();
    assert_eq!(err.code, zed_check::unit_check::E_UNIT_POLYMORPHIC_ERROR);
}

#[test]
fn unary_unit_ops_unitless_and_linear() {
    let (mut env, mut it) = env_and_interner();
    let ul = QuantityType::unitless(NumericKind::F64);
    let m = qty_u(&mut env, &mut it, NumericKind::F64, "m");
    let m_ass = qty_assumed(&mut env, &mut it, NumericKind::F64, "m");
    let rad = qty_u(&mut env, &mut it, NumericKind::F64, "rad");
    let deg = qty_u(&mut env, &mut it, NumericKind::F64, "deg");
    let one = qty_u(&mut env, &mut it, NumericKind::F64, "1");
    let log_m = check_unary_op(&env, &UnaryUnitOp::Log(LogBase::Natural), &m, &it, sp()).unwrap();

    let cast = check_unary_op(
        &env,
        &UnaryUnitOp::NumericCast(NumericKind::F32),
        &m_ass,
        &it,
        sp(),
    )
    .unwrap();
    assert_eq!(cast.numeric, NumericKind::F32);
    assert!(!cast.is_assumed());

    for op in [
        UnaryUnitOp::Neg,
        UnaryUnitOp::Abs,
        UnaryUnitOp::Round,
        UnaryUnitOp::Sqrt,
        UnaryUnitOp::Trig,
        UnaryUnitOp::InvTrig,
        UnaryUnitOp::Exp,
        UnaryUnitOp::Hyperbolic,
        UnaryUnitOp::Log(LogBase::Base2),
        UnaryUnitOp::SumReduce,
        UnaryUnitOp::ProdReduce {
            const_len: Some(Int::from(3)),
        },
        UnaryUnitOp::Bitwise,
    ] {
        assert!(check_unary_op(&env, &op, &ul, &it, sp()).is_ok());
    }

    for (op, q, ok) in [
        (UnaryUnitOp::Neg, &m_ass, true),
        (UnaryUnitOp::Abs, &m_ass, true),
        (UnaryUnitOp::Round, &m, true),
        (UnaryUnitOp::Sqrt, &m, true),
        (UnaryUnitOp::Trig, &rad, true),
        (UnaryUnitOp::Trig, &deg, false),
        (UnaryUnitOp::Trig, &m, false),
        (UnaryUnitOp::InvTrig, &one, true),
        (UnaryUnitOp::InvTrig, &m, false),
        (UnaryUnitOp::Exp, &one, true),
        (UnaryUnitOp::Exp, &log_m, true),
        (UnaryUnitOp::Exp, &m, false),
        (UnaryUnitOp::Hyperbolic, &one, true),
        (UnaryUnitOp::Hyperbolic, &m, false),
        (UnaryUnitOp::Log(LogBase::Base10), &m, true),
        (UnaryUnitOp::SumReduce, &m, true),
        (
            UnaryUnitOp::ProdReduce {
                const_len: Some(Int::from(2)),
            },
            &m,
            true,
        ),
        (UnaryUnitOp::ProdReduce { const_len: None }, &m, false),
        (UnaryUnitOp::Bitwise, &one, true),
        (UnaryUnitOp::Bitwise, &m, false),
    ] {
        assert_eq!(check_unary_op(&env, &op, q, &it, sp()).is_ok(), ok);
    }
}

#[test]
fn unary_point_log_and_ternary_ops() {
    let (mut env, mut it) = env_and_interner();
    let ul = QuantityType::unitless(NumericKind::F64);
    let m = qty_u(&mut env, &mut it, NumericKind::F64, "m");
    let m_ass = qty_assumed(&mut env, &mut it, NumericKind::F64, "m");
    let s = qty_u(&mut env, &mut it, NumericKind::F64, "s");
    let ms = qty_u(&mut env, &mut it, NumericKind::F64, "m*s");
    let degc = qty_u(&mut env, &mut it, NumericKind::F64, "degC");
    let log_m = check_unary_op(&env, &UnaryUnitOp::Log(LogBase::Natural), &m, &it, sp()).unwrap();
    let kind_qty = QuantityType::strict(
        NumericKind::F64,
        Unit::linear(UnitVec::one(), Some(it.intern("prob"))),
        UnitOrigin::Written,
    );

    for (op, q, ok) in [
        (UnaryUnitOp::Neg, &degc, false),
        (UnaryUnitOp::Abs, &degc, false),
        (UnaryUnitOp::Sqrt, &degc, false),
        (UnaryUnitOp::Neg, &log_m, true),
        (UnaryUnitOp::Abs, &log_m, false),
        (UnaryUnitOp::Sqrt, &log_m, false),
        (UnaryUnitOp::Round, &log_m, true),
        (UnaryUnitOp::Log(LogBase::Natural), &log_m, false),
        (UnaryUnitOp::Bitwise, &log_m, false),
        (UnaryUnitOp::Trig, &kind_qty, false),
    ] {
        assert_eq!(check_unary_op(&env, &op, q, &it, sp()).is_ok(), ok);
    }

    assert!(check_ternary_op(&env, TernaryUnitOp::Fma, &m, &s, &ms, &it, sp()).is_ok());
    assert!(check_ternary_op(&env, TernaryUnitOp::Clamp, &m_ass, &ul, &m_ass, &it, sp()).is_ok());
    assert!(check_range_bounds(&env, &ul, &m_ass, &it, sp()).is_ok());
    assert!(check_len_refinement(&env, &m_ass, &ul, &it, sp()).is_ok());
}

#[test]
fn binary_unit_ops_full_matrix() {
    let (mut env, mut it) = env_and_interner();
    let ul = QuantityType::unitless(NumericKind::F64);
    let m = qty_u(&mut env, &mut it, NumericKind::F64, "m");
    let m_int = qty_u(&mut env, &mut it, NumericKind::Int, "m");
    let km = qty_u(&mut env, &mut it, NumericKind::F64, "km");
    let s = qty_u(&mut env, &mut it, NumericKind::F64, "s");
    let one = qty_u(&mut env, &mut it, NumericKind::F64, "1");
    let degc = qty_u(&mut env, &mut it, NumericKind::F64, "degC");
    let dk = qty_u(&mut env, &mut it, NumericKind::F64, "K");
    let m_ass = qty_assumed(&mut env, &mut it, NumericKind::F64, "m");
    let log2_m = check_unary_op(&env, &UnaryUnitOp::Log(LogBase::Base2), &m, &it, sp()).unwrap();
    let log10_m = check_unary_op(&env, &UnaryUnitOp::Log(LogBase::Base10), &m, &it, sp()).unwrap();
    let mut c2 = QuantityType::unitless(NumericKind::F64);
    c2.const_val = Some(ConstNumericVal::F64(CanonF64::new(2.0)));
    let mut c_half = QuantityType::unitless(NumericKind::F64);
    c_half.const_val = Some(ConstNumericVal::F64(CanonF64::new(0.5)));
    let mut c10 = QuantityType::unitless(NumericKind::F32);
    c10.const_val = Some(ConstNumericVal::F32(CanonF32::new(10.0)));
    let mut c_int = QuantityType::unitless(NumericKind::Int);
    c_int.const_val = Some(ConstNumericVal::Int(Int::from(2)));
    let mut c_rat = QuantityType::unitless(NumericKind::Rat);
    c_rat.const_val = Some(ConstNumericVal::Rat(
        Rat::new(Int::from(1), Int::from(2)).unwrap(),
    ));

    let cases: &[(BinaryUnitOp, &QuantityType, &QuantityType, bool)] = &[
        (BinaryUnitOp::Add, &m, &m, true),
        (BinaryUnitOp::Add, &m, &km, false),
        (BinaryUnitOp::Add, &m, &m_int, false),
        (BinaryUnitOp::Add, &m_ass, &ul, true),
        (BinaryUnitOp::Add, &ul, &m_ass, true),
        (BinaryUnitOp::Add, &ul, &ul, true),
        (BinaryUnitOp::Sub, &degc, &degc, true),
        (BinaryUnitOp::Add, &degc, &dk, true),
        (BinaryUnitOp::Add, &degc, &degc, false),
        (BinaryUnitOp::Div, &degc, &degc, false),
        (BinaryUnitOp::Pow, &degc, &c_half, false),
        (BinaryUnitOp::Mul, &degc, &m, false),
        (BinaryUnitOp::Mul, &m, &s, true),
        (BinaryUnitOp::Div, &m, &s, true),
        (BinaryUnitOp::IntDiv, &m, &s, true),
        (BinaryUnitOp::Pow, &m, &c_int, true),
        (BinaryUnitOp::Pow, &m, &c_rat, true),
        (BinaryUnitOp::Pow, &m, &c_half, true),
        (BinaryUnitOp::Pow, &c2, &log2_m, true),
        (BinaryUnitOp::Pow, &c10, &log10_m, true),
        (BinaryUnitOp::Pow, &m, &ul, false),
        (BinaryUnitOp::MinMax, &degc, &degc, true),
        (BinaryUnitOp::ModGcdHypot, &m, &m, true),
        (BinaryUnitOp::ModGcdHypot, &m, &s, false),
        (BinaryUnitOp::Shift, &m, &one, true),
        (BinaryUnitOp::Shift, &m, &s, false),
        (BinaryUnitOp::Bitwise, &one, &one, true),
        (BinaryUnitOp::Bitwise, &m, &one, false),
        (BinaryUnitOp::Atan2, &m, &m, true),
        (BinaryUnitOp::Atan2, &ul, &ul, true),
        (BinaryUnitOp::Atan2, &m, &s, false),
        (BinaryUnitOp::Add, &log2_m, &log2_m, true),
        (BinaryUnitOp::Sub, &log2_m, &log2_m, true),
        (BinaryUnitOp::MinMax, &log2_m, &log2_m, true),
        (BinaryUnitOp::Shift, &log2_m, &one, false),
        (BinaryUnitOp::Mul, &log2_m, &c2, true),
        (BinaryUnitOp::Mul, &c_half, &log2_m, true),
        (BinaryUnitOp::Div, &log2_m, &c2, true),
        (BinaryUnitOp::Div, &log2_m, &log2_m, false),
        (BinaryUnitOp::Mul, &log2_m, &m, false),
    ];
    for &(op, a, b, ok) in cases {
        assert_eq!(check_binary_op(&env, op, a, b, &it, sp()).is_ok(), ok);
    }
}

#[test]
fn conversions_and_comparisons_full_matrix() {
    let (mut env, mut it) = env_and_interner();
    let ul = QuantityType::unitless(NumericKind::F64);
    let m = qty_u(&mut env, &mut it, NumericKind::F64, "m");
    let km = qty_u(&mut env, &mut it, NumericKind::F64, "km");
    let s = qty_u(&mut env, &mut it, NumericKind::F64, "s");
    let one = qty_u(&mut env, &mut it, NumericKind::F64, "1");
    let k = qty_u(&mut env, &mut it, NumericKind::F64, "K");
    let degc = qty_u(&mut env, &mut it, NumericKind::F64, "degC");
    let m_ass = qty_assumed(&mut env, &mut it, NumericKind::F64, "m");
    let m_int = qty_u(&mut env, &mut it, NumericKind::Int, "m");
    let km_int = qty_u(&mut env, &mut it, NumericKind::Int, "km");
    let mm_int = qty_u(&mut env, &mut it, NumericKind::Int, "mm");
    let log_m = check_unary_op(&env, &UnaryUnitOp::Log(LogBase::Natural), &m, &it, sp()).unwrap();
    let kind_qty = QuantityType::strict(
        NumericKind::F64,
        Unit::linear(UnitVec::one(), Some(it.intern("prob"))),
        UnitOrigin::Written,
    );
    let mut km_c = km;
    km_c.const_val = Some(ConstNumericVal::F64(CanonF64::new(1.5)));
    let mut m_c = m.clone();
    m_c.const_val = Some(ConstNumericVal::F64(CanonF64::new(1500.0)));
    let site = RescaleSite::Parameter;

    for (arg, dst, num, poly, ok) in [
        (&km_int, m_int.unit.as_ref(), NumericKind::Int, false, true),
        (&mm_int, m_int.unit.as_ref(), NumericKind::Int, false, false),
        (&km_int, m_int.unit.as_ref(), NumericKind::Int, true, false),
        (&ul, m_ass.unit.as_ref(), NumericKind::F64, false, true),
        (&ul, m.unit.as_ref(), NumericKind::F64, false, false),
        (&m, s.unit.as_ref(), NumericKind::F64, false, false),
        (&k, degc.unit.as_ref(), NumericKind::F64, false, false),
        (&kind_qty, one.unit.as_ref(), NumericKind::F64, false, false),
    ] {
        let r = check_arg_rescale(&env, arg, dst, num, poly, site, &it, sp());
        assert_eq!(r.is_ok(), ok);
    }

    let conv = check_explicit_to(&mut env, &km_c, "m", &mut it, sp()).unwrap();
    assert!(conv.result.const_val.is_some());
    assert!(check_explicit_to(&mut env, &mm_int, "m", &mut it, sp()).is_err());
    assert!(check_explicit_to(&mut env, &m, "???", &mut it, sp()).is_err());
    assert!(check_explicit_to(&mut env, &log_m, "m", &mut it, sp()).is_err());
    let rad_q = qty_u(&mut env, &mut it, NumericKind::F64, "rad");
    assert!(check_explicit_to(&mut env, &rad_q, "deg", &mut it, sp()).is_ok());
    let rad_rat = qty_u(&mut env, &mut it, NumericKind::Rat, "rad");
    assert!(check_explicit_to(&mut env, &rad_rat, "deg", &mut it, sp()).is_err());

    let cmp = check_unit_comparison(&env, &km_c, &m_c, CmpKind::Eq, &it, sp()).unwrap();
    assert_eq!(cmp.folded_bool, Some(true));
    assert!(check_unit_comparison(&env, &m_ass, &ul, CmpKind::Lt, &it, sp()).is_ok());
    assert!(check_unit_comparison(&env, &ul, &m_ass, CmpKind::Le, &it, sp()).is_ok());
    assert!(check_unit_comparison(&env, &m, &s, CmpKind::Eq, &it, sp()).is_err());
    assert!(check_unit_comparison(&env, &degc, &k, CmpKind::Lt, &it, sp()).is_err());
}
