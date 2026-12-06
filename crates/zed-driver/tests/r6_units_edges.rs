//! Exhaustive edge-case and error-path tests for `zed_check::unit_check`
//! operators, rescaling, conversions, comparisons, subtyping, and polymorphic
//! unification (`R6-01a/unit-check`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::unit_check::{
    AssumedFlagOp, AssumedUnitPosition, BinaryUnitOp, CmpKind, ConstNumericVal,
    E_UNIT_COMPARISON_REJECTED, E_UNIT_CONVERSION_REJECTED, E_UNIT_DUPLICATE_CONFLICT,
    E_UNIT_INVALID_TEXT, E_UNIT_LOSSY_INT_SCALE, E_UNIT_MISMATCH, E_UNIT_POLYMORPHIC_ERROR,
    E_UNIT_RESCALE_REJECTED, GradedUnit, LogBase, NumericKind, PolyParamSpec, PolyUnitType,
    PolyUnitUnifier, QuantityType, RescaleSite, TernaryUnitOp, UnaryUnitOp, UnitArena,
    UnitCheckContext, UnitCheckEnv, UnitCheckMode, UnitDeclAnnotation, UnitDef, UnitExpr,
    UnitFnParam, UnitFnSig, UnitOrigin, UnitSpelling, UnitTerm, check_arg_rescale, check_binary_op,
    check_binary_op_plan, check_decl_unit_spec, check_explicit_to, check_fn_sig_subtype,
    check_ternary_op, check_unary_op, check_unit_comparison, check_unit_expr, check_with_units,
    check_without_units, fn_param_subtype_ok, fn_return_subtype_ok, instantiate_poly_call,
    propagate_assumed_flag,
};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;

type TestRes = Result<(), Box<dyn Error>>;

fn mk_env() -> Result<(UnitCheckEnv, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let env = UnitCheckEnv::with_prelude(&mut interner)?;
    Ok((env, interner))
}

fn qty(
    env: &mut UnitCheckEnv,
    int: &mut Interner,
    num: NumericKind,
    text: &str,
) -> Result<QuantityType, Box<dyn Error>> {
    let u = env
        .resolve_unit_text(text, int, Span::synthetic())
        .map_err(|d| d.headline)?;
    Ok(QuantityType::strict(num, u, UnitOrigin::Written))
}

#[test]
fn ops_all_unary_binary_ternary_point_log_and_numeric_edges() -> TestRes {
    let (mut env, mut int) = mk_env()?;
    let sp = Span::synthetic();

    // UnitCheckEnv accessors & lookup:
    assert!(env.lookup_unit_name("km"));
    assert!(!env.lookup_unit_name("KB"));
    assert!(env.shortest_index().alias_count() > 10);
    assert_eq!(env.prelude_ids().meter, env.prelude_ids().meter);
    assert!(env.facets().facet_count() >= 24);
    assert!(env.facets_mut().facet_count() >= 24);

    // Unary unitless branches (`InvTrig`, `ProdReduce` valid & negative, `Neg`, `Round`, `Bitwise`):
    let u_f64 = QuantityType::unitless(NumericKind::F64);
    let u_int = QuantityType::unitless(NumericKind::Int);
    assert_eq!(
        env.format_unit_base(
            &check_unary_op(&env, &UnaryUnitOp::InvTrig, &u_f64, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "rad"
    );
    assert!(
        check_unary_op(
            &env,
            &UnaryUnitOp::ProdReduce {
                const_len: Some(Int::from(3))
            },
            &u_int,
            &int,
            sp
        )
        .is_ok()
    );
    assert!(
        check_unary_op(
            &env,
            &UnaryUnitOp::ProdReduce {
                const_len: Some(Int::from(-1))
            },
            &u_int,
            &int,
            sp
        )
        .is_err()
    );
    assert!(check_unary_op(&env, &UnaryUnitOp::Bitwise, &u_int, &int, sp).is_ok());

    // Unary point rejections (`Abs`, `Sqrt`, `Round`, `Exp`):
    let q_c = qty(&mut env, &mut int, NumericKind::F64, "°C")?;
    for op in [
        UnaryUnitOp::Abs,
        UnaryUnitOp::Sqrt,
        UnaryUnitOp::Round,
        UnaryUnitOp::Exp,
    ] {
        assert_eq!(
            check_unary_op(&env, &op, &q_c, &int, sp)
                .err()
                .map(|d| d.code.0),
            Some(E_UNIT_MISMATCH)
        );
    }

    // Unary log branches (`Neg`, `Abs`, `Round`, `Sqrt`, `Log` nested, `Trig` forbidden):
    let q_lm = qty(&mut env, &mut int, NumericKind::F64, "log(m)")?;
    assert_eq!(
        env.format_unit_base(
            &check_unary_op(&env, &UnaryUnitOp::Neg, &q_lm, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "log(1/m)"
    );
    assert_eq!(
        env.format_unit_base(
            &check_unary_op(&env, &UnaryUnitOp::Round, &q_lm, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "log(m)"
    );
    for op in [
        UnaryUnitOp::Abs,
        UnaryUnitOp::Sqrt,
        UnaryUnitOp::Log(LogBase::Base2),
        UnaryUnitOp::Trig,
    ] {
        assert_eq!(
            check_unary_op(&env, &op, &q_lm, &int, sp)
                .err()
                .map(|d| d.code.0),
            Some(E_UNIT_MISMATCH)
        );
    }

    // Unary linear branches (`Sqrt`, `SumReduce`, `ProdReduce`, `Bitwise` error, `InvTrig` error):
    let q_m2 = qty(&mut env, &mut int, NumericKind::F64, "m^2")?;
    assert_eq!(
        env.format_unit_base(
            &check_unary_op(&env, &UnaryUnitOp::Sqrt, &q_m2, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "m"
    );
    assert_eq!(
        env.format_unit_base(
            &check_unary_op(&env, &UnaryUnitOp::SumReduce, &q_m2, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "m^2"
    );
    assert_eq!(
        env.format_unit_base(
            &check_unary_op(
                &env,
                &UnaryUnitOp::ProdReduce {
                    const_len: Some(Int::from(2))
                },
                &q_m2,
                &int,
                sp
            )
            .map_err(|d| d.headline)?
            .effective_unit(),
            &int
        ),
        "m^4"
    );
    assert!(check_unary_op(&env, &UnaryUnitOp::Bitwise, &q_m2, &int, sp).is_err());
    assert!(check_unary_op(&env, &UnaryUnitOp::InvTrig, &q_m2, &int, sp).is_err());

    // Binary numeric mismatch, unitless Atan2, Shift, Bitwise, ModGcdHypot, Pow with f32/f64/rat/int/NaN:
    assert_eq!(
        check_binary_op(&env, BinaryUnitOp::Add, &u_f64, &u_int, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_MISMATCH)
    );
    assert_eq!(
        env.format_unit_base(
            &check_binary_op(&env, BinaryUnitOp::Atan2, &u_f64, &u_f64, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "rad"
    );
    assert!(
        check_binary_op(&env, BinaryUnitOp::Add, &u_f64, &u_f64, &int, sp)
            .map_err(|d| d.headline)?
            .is_unitless()
    );
    let q_m_int = qty(&mut env, &mut int, NumericKind::Int, "m")?;
    assert_eq!(
        env.format_unit_base(
            &check_binary_op(&env, BinaryUnitOp::Shift, &q_m_int, &u_int, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "m"
    );
    assert!(check_binary_op(&env, BinaryUnitOp::Bitwise, &q_m_int, &u_int, &int, sp).is_err());
    assert!(
        check_binary_op(
            &env,
            BinaryUnitOp::ModGcdHypot,
            &q_m_int,
            &q_m_int,
            &int,
            sp
        )
        .is_ok()
    );
    assert!(check_binary_op(&env, BinaryUnitOp::Atan2, &q_m2, &q_m2, &int, sp).is_ok());

    // Pow exponents: decimal f64 (`0.5`), f32 (`2.0`), rat (`3/2`), non-finite (`NaN`), point & log ops:
    let half_f64 = QuantityType::unitless_const(ConstNumericVal::from_f64(0.5));
    let two_f32 = QuantityType::unitless_const(ConstNumericVal::from_f32(2.0));
    let rat32 = QuantityType::unitless_const(ConstNumericVal::Rat(
        Rat::new(Int::from(3), Int::from(2)).unwrap_or(Rat::zero()),
    ));
    let nan_f64 = QuantityType::unitless_const(ConstNumericVal::from_f64(f64::NAN));
    assert_eq!(
        env.format_unit_base(
            &check_binary_op(&env, BinaryUnitOp::Pow, &q_m2, &half_f64, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "m"
    );
    assert_eq!(
        env.format_unit_base(
            &check_binary_op(&env, BinaryUnitOp::Pow, &q_m2, &two_f32, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "m^4"
    );
    assert_eq!(
        env.format_unit_base(
            &check_binary_op(&env, BinaryUnitOp::Pow, &q_m2, &rat32, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "m^3"
    );
    assert!(check_binary_op(&env, BinaryUnitOp::Pow, &q_m2, &nan_f64, &int, sp).is_err());

    // Point binary edges (`MinMax`, `Mul`, `Div`, `Pow`, `ModGcdHypot`):
    assert!(check_binary_op(&env, BinaryUnitOp::MinMax, &q_c, &q_c, &int, sp).is_ok());
    for op in [
        BinaryUnitOp::Mul,
        BinaryUnitOp::Div,
        BinaryUnitOp::Pow,
        BinaryUnitOp::ModGcdHypot,
    ] {
        assert_eq!(
            check_binary_op(&env, op, &q_c, &q_c, &int, sp)
                .err()
                .map(|d| d.code.0),
            Some(E_UNIT_MISMATCH)
        );
    }

    // Log binary edges (`Add`, `Sub`, `MinMax`, `Mul` lhs/rhs/log*log, `Div` scalar/log, `Pow` bad base, `Mod`):
    let q_ls = qty(&mut env, &mut int, NumericKind::F64, "log(s)")?;
    let c2 = QuantityType::unitless_const(ConstNumericVal::from_f64(2.0));
    let c3 = QuantityType::unitless_const(ConstNumericVal::from_f64(3.0));
    assert_eq!(
        env.format_unit_base(
            &check_binary_op(&env, BinaryUnitOp::Add, &q_lm, &q_ls, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "log(m s)"
    );
    assert_eq!(
        env.format_unit_base(
            &check_binary_op(&env, BinaryUnitOp::Sub, &q_lm, &q_lm, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "1"
    );
    assert!(check_binary_op(&env, BinaryUnitOp::MinMax, &q_lm, &q_lm, &int, sp).is_ok());
    assert_eq!(
        env.format_unit_base(
            &check_binary_op(&env, BinaryUnitOp::Mul, &q_lm, &c2, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "log(m^2)"
    );
    assert_eq!(
        env.format_unit_base(
            &check_binary_op(&env, BinaryUnitOp::Div, &q_lm, &c2, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "log(m^(1/2))"
    );
    assert!(check_binary_op(&env, BinaryUnitOp::Mul, &q_lm, &q_ls, &int, sp).is_err());
    assert!(check_binary_op(&env, BinaryUnitOp::Div, &q_lm, &q_ls, &int, sp).is_err());
    assert!(check_binary_op(&env, BinaryUnitOp::Pow, &c3, &q_lm, &int, sp).is_err());
    assert!(check_binary_op(&env, BinaryUnitOp::ModGcdHypot, &q_lm, &q_lm, &int, sp).is_err());

    // Ternary `Fma` valid & mismatch:
    let q_m = qty(&mut env, &mut int, NumericKind::F64, "m")?;
    let q_s = qty(&mut env, &mut int, NumericKind::F64, "s")?;
    let q_ms = qty(&mut env, &mut int, NumericKind::F64, "m s")?;
    assert_eq!(
        env.format_unit_base(
            &check_ternary_op(&env, TernaryUnitOp::Fma, &q_m, &q_s, &q_ms, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "m s"
    );
    assert!(check_ternary_op(&env, TernaryUnitOp::Fma, &q_m, &q_s, &q_m, &int, sp).is_err());
    let mut bad_def = UnitDef::base("bad_zero");
    bad_def.factor = Rat::zero();
    assert!(env.register_unit_def(bad_def, &mut int).is_err());
    assert!(
        env.register_unit_spelling(
            UnitSpelling {
                spelling: "bad name".into(),
                means: "m".into()
            },
            &mut int
        )
        .is_err()
    );
    let bad_u_spec = UnitDeclAnnotation {
        units_text: Some("m2"),
        assumed_units_text: None,
        position: AssumedUnitPosition::ResultType,
        span: sp,
    };
    let bad_a_spec = UnitDeclAnnotation {
        units_text: None,
        assumed_units_text: Some("m2"),
        position: AssumedUnitPosition::ResultType,
        span: sp,
    };
    assert!(check_decl_unit_spec(&mut env, &bad_u_spec, &mut int).is_err());
    assert!(check_decl_unit_spec(&mut env, &bad_a_spec, &mut int).is_err());
    assert!(
        check_with_units(
            &mut env,
            &QuantityType::unitless(NumericKind::Int),
            "m2",
            &mut int,
            sp
        )
        .is_err()
    );
    assert!(
        check_without_units(
            &mut env,
            &QuantityType::unitless(NumericKind::Int),
            "m2",
            false,
            &mut int,
            sp
        )
        .is_err()
    );
    let derived_1 =
        check_binary_op(&env, BinaryUnitOp::Div, &q_m, &q_m, &int, sp).map_err(|d| d.headline)?;
    let with_1 =
        check_with_units(&mut env, &derived_1, "1", &mut int, sp).map_err(|d| d.headline)?;
    assert!(check_without_units(&mut env, &with_1, "1", false, &mut int, sp).is_ok());
    let q_km_nc = qty(&mut env, &mut int, NumericKind::F64, "km")?;
    assert!(
        check_explicit_to(&mut env, &q_km_nc, "m", &mut int, sp)
            .map_err(|d| d.headline)?
            .result
            .const_val
            .is_none()
    );
    let int_exp2 = QuantityType::unitless_const(ConstNumericVal::Int(Int::from(2)));
    assert_eq!(
        env.format_unit_base(
            &check_binary_op(&env, BinaryUnitOp::Pow, &q_m, &int_exp2, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "m^2"
    );
    Ok(())
}

#[test]
fn rescale_subtyping_and_comparison_all_error_paths() -> TestRes {
    let (mut env, mut int) = mk_env()?;
    let sp = Span::synthetic();

    // RescaleSite labels & numeric mismatch & rescale into unitless (`None`, kinded `%`, unit `m`):
    for site in [
        RescaleSite::Parameter,
        RescaleSite::StructField,
        RescaleSite::MorphismKey,
        RescaleSite::AnnotationArg,
    ] {
        assert!(!site.label().is_empty());
    }
    let q_m_f64 = qty(&mut env, &mut int, NumericKind::F64, "m")?;
    let q_m_int = qty(&mut env, &mut int, NumericKind::Int, "m")?;
    let q_ratio = qty(&mut env, &mut int, NumericKind::F64, "#ratio")?;
    let u_f64 = QuantityType::unitless(NumericKind::F64);

    assert_eq!(
        check_arg_rescale(
            &env,
            &q_m_f64,
            None,
            NumericKind::Int,
            false,
            RescaleSite::Parameter,
            &int,
            sp
        )
        .err()
        .map(|d| d.code.0),
        Some(E_UNIT_RESCALE_REJECTED)
    );
    let e_u = check_arg_rescale(
        &env,
        &q_m_f64,
        None,
        NumericKind::F64,
        false,
        RescaleSite::StructField,
        &int,
        sp,
    )
    .err()
    .ok_or("m->unitless")?;
    assert!(
        e_u.repairs
            .iter()
            .any(|r| r.edits[0].replacement == "without units(\"m\")")
    );
    let e_r = check_arg_rescale(
        &env,
        &q_ratio,
        None,
        NumericKind::F64,
        false,
        RescaleSite::MorphismKey,
        &int,
        sp,
    )
    .err()
    .ok_or("ratio->unitless")?;
    assert!(
        e_r.repairs
            .iter()
            .any(|r| r.edits[0].replacement == ".to(\"1\")")
    );
    assert!(
        check_arg_rescale(
            &env,
            &u_f64,
            None,
            NumericKind::F64,
            false,
            RescaleSite::AnnotationArg,
            &int,
            sp
        )
        .is_ok()
    );

    // Unit variable rescaling forbidden via check_arg_rescale:
    let u_m = env
        .resolve_unit_text("m", &mut int, sp)
        .map_err(|d| d.headline)?;
    let q_km_f64 = qty(&mut env, &mut int, NumericKind::F64, "km")?;
    assert_eq!(
        check_arg_rescale(
            &env,
            &q_km_f64,
            Some(&GradedUnit::strict(u_m.clone())),
            NumericKind::F64,
            true,
            RescaleSite::Parameter,
            &int,
            sp
        )
        .err()
        .map(|d| d.code.0),
        Some(E_UNIT_RESCALE_REJECTED)
    );

    // Explicit `.to` error on bad text & const mismatch:
    assert_eq!(
        check_explicit_to(&mut env, &q_m_f64, "m / s", &mut int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_INVALID_TEXT)
    );
    let mut bad_const = q_m_f64.clone();
    bad_const.const_val = Some(ConstNumericVal::Int(Int::from(1)));
    assert_eq!(
        check_explicit_to(&mut env, &bad_const, "km", &mut int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_CONVERSION_REJECTED)
    );

    // Comparison with assumedUnits on RHS + const mismatch error:
    let u_b = env
        .resolve_unit_text("B", &mut int, sp)
        .map_err(|d| d.headline)?;
    let rhs_ass = QuantityType::assumed(NumericKind::Int, u_b.clone(), UnitOrigin::Derived);
    let lhs_lit = QuantityType::unitless_const(ConstNumericVal::Int(Int::from(5)));
    assert!(check_unit_comparison(&env, &lhs_lit, &rhs_ass, CmpKind::Le, &int, sp).is_ok());
    let mut bad_cmp_rhs = q_m_int.clone();
    bad_cmp_rhs.const_val = Some(ConstNumericVal::from_f64(1.0));
    let lhs_int_c = q_m_int.with_const(ConstNumericVal::Int(Int::from(1)));
    assert_eq!(
        check_unit_comparison(&env, &lhs_int_c, &bad_cmp_rhs, CmpKind::Eq, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_COMPARISON_REJECTED)
    );

    // Function subtyping arity, return mismatch, and None/Some combinations:
    assert!(fn_param_subtype_ok(None, None));
    assert!(!fn_param_subtype_ok(
        None,
        Some(&GradedUnit::strict(u_b.clone()))
    ));
    assert!(fn_return_subtype_ok(None, None));
    assert!(!fn_return_subtype_ok(
        None,
        Some(&GradedUnit::strict(u_b.clone()))
    ));
    let f = int.intern("f");
    let x = int.intern("x");
    let sig0 = UnitFnSig {
        name: f,
        params: vec![],
        ret_numeric: NumericKind::Int,
        ret_unit: None,
    };
    let sig1 = UnitFnSig {
        name: f,
        params: vec![UnitFnParam {
            name: x,
            numeric: NumericKind::Int,
            unit: Some(GradedUnit::strict(u_b.clone())),
        }],
        ret_numeric: NumericKind::Int,
        ret_unit: Some(GradedUnit::strict(u_b.clone())),
    };
    let sig1_ass_ret = UnitFnSig {
        name: f,
        params: vec![UnitFnParam {
            name: x,
            numeric: NumericKind::Int,
            unit: Some(GradedUnit::strict(u_b.clone())),
        }],
        ret_numeric: NumericKind::Int,
        ret_unit: Some(GradedUnit::assumed(u_b)),
    };
    assert!(check_fn_sig_subtype(&env, &sig0, &sig1, &int, sp).is_err());
    assert!(check_fn_sig_subtype(&env, &sig1, &sig1_ass_ret, &int, sp).is_err());
    assert!(check_fn_sig_subtype(&env, &sig1_ass_ret, &sig1, &int, sp).is_ok());
    assert!(propagate_assumed_flag(
        AssumedFlagOp::NameBinding,
        Some(true),
        None
    ));

    // check_decl_unit_spec with None/None returns Ok(None); check_with_units on non-derived conflict:
    let empty_spec = UnitDeclAnnotation {
        units_text: None,
        assumed_units_text: None,
        position: AssumedUnitPosition::ResultType,
        span: sp,
    };
    assert_eq!(
        check_decl_unit_spec(&mut env, &empty_spec, &mut int).map_err(|d| d.headline)?,
        None
    );
    let written_conflict = check_with_units(&mut env, &q_m_f64, "s", &mut int, sp)
        .err()
        .ok_or("m with s")?;
    assert_eq!(written_conflict.code.0, E_UNIT_DUPLICATE_CONFLICT);
    let _ = u_m;
    Ok(())
}

#[test]
fn poly_unifier_and_call_edge_cases() -> TestRes {
    let (mut env, mut int) = mk_env()?;
    let sp = Span::synthetic();
    let f = int.intern("f");
    let x = int.intern("x");
    let y = int.intern("y");

    let u_m = env
        .resolve_unit_text("m", &mut int, sp)
        .map_err(|d| d.headline)?;
    let u_s = env
        .resolve_unit_text("s", &mut int, sp)
        .map_err(|d| d.headline)?;
    let u_c = env
        .resolve_unit_text("°C", &mut int, sp)
        .map_err(|d| d.headline)?;
    let u_j = env
        .resolve_unit_text("J", &mut int, sp)
        .map_err(|d| d.headline)?;
    let u_torq = env
        .resolve_unit_text("N m #torque", &mut int, sp)
        .map_err(|d| d.headline)?;

    assert!(!PolyUnitType::concrete(u_m.clone()).has_vars());

    // `div` + `pow` + concrete param + fixed-kind param + unsatisfiable constraints:
    let mut u_bad = PolyUnitUnifier::new();
    let vb = u_bad.fresh_var();
    u_bad.constrain_eq(UnitTerm::var(vb), UnitTerm::known(u_m.vec.clone()));
    u_bad.constrain_eq(UnitTerm::var(vb), UnitTerm::known(u_s.vec.clone()));
    let bad_gen = u_bad.generalize_scheme(
        &env,
        f,
        vec![],
        NumericKind::F64,
        PolyUnitType::concrete(u_m.clone()),
        false,
        &int,
        sp,
    );
    assert_eq!(
        bad_gen.err().map(|d| d.code.0),
        Some(E_UNIT_POLYMORPHIC_ERROR)
    );

    // `vel(d: u, t: concrete s) -> u / s` and `cube(x: u) -> u^3`:
    let mut u_div = PolyUnitUnifier::new();
    let vd = u_div.fresh_var();
    let vo = u_div.fresh_var();
    u_div.constrain_div(
        UnitTerm::var(vo),
        &UnitTerm::var(vd),
        &UnitTerm::known(u_s.vec.clone()),
    );
    let div_scheme = u_div
        .generalize_scheme(
            &env,
            f,
            vec![
                PolyParamSpec {
                    name: x,
                    numeric: NumericKind::F64,
                    unit: PolyUnitType::var(vd),
                    assumed: false,
                },
                PolyParamSpec {
                    name: y,
                    numeric: NumericKind::F64,
                    unit: PolyUnitType::concrete(u_s.clone()),
                    assumed: false,
                },
            ],
            NumericKind::F64,
            PolyUnitType::var(vo),
            false,
            &int,
            sp,
        )
        .map_err(|d| d.headline)?;
    assert!(div_scheme.params[0].unit.has_vars());
    let q_m = QuantityType::strict(NumericKind::F64, u_m.clone(), UnitOrigin::Written);
    let q_ms = qty(&mut env, &mut int, NumericKind::F64, "ms")?;
    let div_ok = instantiate_poly_call(&env, &div_scheme, &[q_m.clone(), q_ms], &int, sp)
        .map_err(|d| d.headline)?;
    assert_eq!(
        env.format_unit_base(&div_ok.result.effective_unit(), &int),
        "m/s"
    );
    // Arity & numeric mismatch:
    assert!(
        instantiate_poly_call(&env, &div_scheme, std::slice::from_ref(&q_m), &int, sp).is_err()
    );
    assert!(
        instantiate_poly_call(
            &env,
            &div_scheme,
            &[
                QuantityType::strict(NumericKind::Int, u_m.clone(), UnitOrigin::Written),
                QuantityType::strict(NumericKind::F64, u_s.clone(), UnitOrigin::Written)
            ],
            &int,
            sp
        )
        .is_err()
    );

    // `constrain_pow` + concrete `PolyUnitType::Term` parameter + fixed-kind mismatch + kind conflict + point/linear conflict + unconstrained var:
    let mut u_pow = PolyUnitUnifier::new();
    let vp = u_pow.fresh_var();
    let vpo = u_pow.fresh_var();
    u_pow.constrain_pow(
        UnitTerm::var(vpo),
        &UnitTerm::var(vp),
        &Rat::from_int(Int::from(3)),
    );
    let pow_scheme = u_pow
        .generalize_scheme(
            &env,
            f,
            vec![
                PolyParamSpec {
                    name: x,
                    numeric: NumericKind::F64,
                    unit: PolyUnitType::var(vp),
                    assumed: false,
                },
                PolyParamSpec {
                    name: y,
                    numeric: NumericKind::F64,
                    unit: PolyUnitType::term(UnitTerm::known(u_s.vec.clone()), None),
                    assumed: false,
                },
            ],
            NumericKind::F64,
            PolyUnitType::var(vpo),
            false,
            &int,
            sp,
        )
        .map_err(|d| d.headline)?;
    let pow_ok = instantiate_poly_call(
        &env,
        &pow_scheme,
        &[
            q_m.clone(),
            QuantityType::strict(NumericKind::F64, u_s, UnitOrigin::Written),
        ],
        &int,
        sp,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(
        env.format_unit_base(&pow_ok.result.effective_unit(), &int),
        "m^3"
    );

    // Fixed kind mismatch + pass-through kind conflict (`J` vs `N m #torque`) + point vs linear conflict + point vs point conflict:
    let mut u_pair = PolyUnitUnifier::new();
    let v0 = u_pair.fresh_var();
    let pair_scheme = u_pair
        .generalize_scheme(
            &env,
            f,
            vec![
                PolyParamSpec {
                    name: x,
                    numeric: NumericKind::F64,
                    unit: PolyUnitType::var(v0),
                    assumed: false,
                },
                PolyParamSpec {
                    name: y,
                    numeric: NumericKind::F64,
                    unit: PolyUnitType::var(v0),
                    assumed: false,
                },
            ],
            NumericKind::F64,
            PolyUnitType::var(v0),
            false,
            &int,
            sp,
        )
        .map_err(|d| d.headline)?;
    let q_j = QuantityType::strict(NumericKind::F64, u_j, UnitOrigin::Written);
    let q_torq = QuantityType::strict(NumericKind::F64, u_torq, UnitOrigin::Written);
    let q_c = QuantityType::strict(NumericKind::F64, u_c, UnitOrigin::Written);
    assert!(instantiate_poly_call(&env, &pair_scheme, &[q_j.clone(), q_j], &int, sp).is_ok());
    assert!(
        instantiate_poly_call(
            &env,
            &pair_scheme,
            &[
                q_torq.clone(),
                QuantityType::strict(NumericKind::F64, u_m.clone(), UnitOrigin::Written)
            ],
            &int,
            sp
        )
        .is_err()
    );
    assert!(
        instantiate_poly_call(&env, &pair_scheme, &[q_c.clone(), q_m.clone()], &int, sp).is_err()
    );

    let mut u_fk = PolyUnitUnifier::new();
    let vfk = u_fk.fresh_var();
    let torq_sym = int.intern("torque");
    let fk_scheme = u_fk
        .generalize_scheme(
            &env,
            f,
            vec![PolyParamSpec {
                name: x,
                numeric: NumericKind::F64,
                unit: PolyUnitType::term(UnitTerm::var(vfk), Some(torq_sym)),
                assumed: false,
            }],
            NumericKind::F64,
            PolyUnitType::term(UnitTerm::var(vfk), Some(torq_sym)),
            false,
            &int,
            sp,
        )
        .map_err(|d| d.headline)?;
    assert!(instantiate_poly_call(&env, &fk_scheme, &[q_torq], &int, sp).is_ok());
    assert!(instantiate_poly_call(&env, &fk_scheme, &[q_m], &int, sp).is_err());

    // Unconstrained return var rejected:
    let mut u_free = PolyUnitUnifier::new();
    let vf = u_free.fresh_var();
    let free_scheme = u_free
        .generalize_scheme(
            &env,
            f,
            vec![],
            NumericKind::F64,
            PolyUnitType::var(vf),
            false,
            &int,
            sp,
        )
        .map_err(|d| d.headline)?;
    assert!(instantiate_poly_call(&env, &free_scheme, &[], &int, sp).is_err());

    // Distinct point units bound to same pass-through var rejected:
    let mut def_f = zed_check::unit_check::UnitDef::derived("°F", "K");
    def_f.factor = Rat::new(Int::from(5), Int::from(9)).unwrap_or(Rat::one());
    def_f.offset = Rat::new(Int::from(45_967), Int::from(180)).unwrap_or(Rat::zero());
    let _ = env.register_unit_def(def_f, &mut int)?;
    let q_f = qty(&mut env, &mut int, NumericKind::F64, "°F")?;
    assert!(instantiate_poly_call(&env, &pair_scheme, &[q_c, q_f], &int, sp).is_err());
    Ok(())
}

#[test]
fn r6_r1_u4_point_binary_propagates_scale_and_rejects_lossy_int() -> TestRes {
    let (mut env, mut int) = mk_env()?;
    let sp = Span::synthetic();
    let mut def_f = UnitDef::derived("°F", "K");
    def_f.factor = Rat::new(Int::from(5), Int::from(9))?;
    def_f.offset = Rat::new(Int::from(45_967), Int::from(180))?;
    let _ = env.register_unit_def(def_f, &mut int)?;

    let nine_fifths = Rat::new(Int::from(9), Int::from(5))?;
    let five_ninths = Rat::new(Int::from(5), Int::from(9))?;

    for kind in [NumericKind::Rat, NumericKind::F64, NumericKind::F32] {
        let qf = qty(&mut env, &mut int, kind, "°F")?;
        let qk = qty(&mut env, &mut int, kind, "K")?;
        let p_add = check_binary_op_plan(&env, BinaryUnitOp::Add, &qf, &qk, &int, sp)
            .map_err(|d| d.headline)?;
        assert_eq!(p_add.point_scale, Some(nine_fifths.clone()));
        assert!(p_add.ty.effective_unit().is_point());

        let p_add_rev = check_binary_op_plan(&env, BinaryUnitOp::Add, &qk, &qf, &int, sp)
            .map_err(|d| d.headline)?;
        assert_eq!(p_add_rev.point_scale, Some(nine_fifths.clone()));

        let p_sub_k = check_binary_op_plan(&env, BinaryUnitOp::Sub, &qf, &qk, &int, sp)
            .map_err(|d| d.headline)?;
        assert_eq!(p_sub_k.point_scale, Some(nine_fifths.clone()));

        let p_sub_f = check_binary_op_plan(&env, BinaryUnitOp::Sub, &qf, &qf, &int, sp)
            .map_err(|d| d.headline)?;
        assert_eq!(p_sub_f.point_scale, Some(five_ninths.clone()));
        assert!(!p_sub_f.ty.effective_unit().is_point());
    }

    // `Int` with non-integer point scale (`9/5` or `5/9`) MUST fail with `E_UNIT_LOSSY_INT_SCALE` + repairs!
    let qi_f = qty(&mut env, &mut int, NumericKind::Int, "°F")?;
    let qi_c = qty(&mut env, &mut int, NumericKind::Int, "°C")?;
    let qi_k = qty(&mut env, &mut int, NumericKind::Int, "K")?;
    for (op, a, b) in [
        (BinaryUnitOp::Add, &qi_f, &qi_k),
        (BinaryUnitOp::Add, &qi_k, &qi_f),
        (BinaryUnitOp::Sub, &qi_f, &qi_k),
        (BinaryUnitOp::Sub, &qi_f, &qi_f),
    ] {
        let err = check_binary_op(&env, op, a, b, &int, sp)
            .err()
            .ok_or("expected lossy int point scale error")?;
        assert_eq!(err.code.as_str(), E_UNIT_LOSSY_INT_SCALE);
        assert!(err.repairs.len() >= 3, "repairs={:?}", err.repairs);
    }

    // `Int` with unit-scale `°C ± K`, `°C - °C`, and `min(°F, °F)` MUST remain valid (`scale = 1`).
    assert_eq!(
        check_binary_op_plan(&env, BinaryUnitOp::Add, &qi_c, &qi_k, &int, sp)
            .map_err(|d| d.headline)?
            .point_scale,
        Some(Rat::one())
    );
    assert_eq!(
        check_binary_op_plan(&env, BinaryUnitOp::Sub, &qi_c, &qi_c, &int, sp)
            .map_err(|d| d.headline)?
            .point_scale,
        Some(Rat::one())
    );
    assert_eq!(
        check_binary_op_plan(&env, BinaryUnitOp::MinMax, &qi_f, &qi_f, &int, sp)
            .map_err(|d| d.headline)?
            .point_scale,
        Some(Rat::one())
    );

    // Bidirectional `check_unit_expr` records `point_scales` in `CheckedUnitExpr`.
    let mut arena = UnitArena::new();
    let nf = arena.alloc(
        UnitExpr::Lit(qty(&mut env, &mut int, NumericKind::F64, "°F")?),
        sp,
    );
    let nk = arena.alloc(
        UnitExpr::Lit(qty(&mut env, &mut int, NumericKind::F64, "K")?),
        sp,
    );
    let add_e = arena.alloc(
        UnitExpr::Binary {
            op: BinaryUnitOp::Add,
            lhs: nf,
            rhs: nk,
        },
        sp,
    );
    let sub_e = arena.alloc(
        UnitExpr::Binary {
            op: BinaryUnitOp::Sub,
            lhs: add_e,
            rhs: nf,
        },
        sp,
    );
    let checked = check_unit_expr(
        &mut env,
        &arena,
        &UnitCheckContext::default(),
        sub_e,
        &UnitCheckMode::Synth,
        &mut int,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(
        checked.point_scales,
        vec![(add_e, nine_fifths), (sub_e, five_ninths)]
    );
    Ok(())
}
