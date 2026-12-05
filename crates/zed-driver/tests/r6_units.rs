//! End-to-end `R6-01a/unit-check` conformance suite (`design/04-04 §4.6–§4.13`):
//! `units(u)`, `assumedUnits(u)` 3 legal positions & 1-bit flag propagation,
//! `without units(u)`, function subtyping, strict arithmetic/angles/kinds,
//! exact lossless argument rescaling, explicit `.to(t)`, affine point units,
//! exact cross-unit comparisons, logarithmic units, and canonical printing.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::unit_check::{
    AffineTransform, AssumedFlagOp, AssumedUnitPosition, BinaryUnitOp, CmpKind, ConstNumericVal,
    ConversionTransform, E_UNIT_ASSUMED_POSITION, E_UNIT_COMPARISON_REJECTED,
    E_UNIT_CONVERSION_REJECTED, E_UNIT_DUPLICATE_CONFLICT, E_UNIT_INVALID_WITHOUT, E_UNIT_MISMATCH,
    E_UNIT_RESCALE_REJECTED, GradedUnit, LogBase, NumericKind, QuantityType, RescaleSite,
    TernaryUnitOp, UnaryUnitOp, UnitCheckEnv, UnitDeclAnnotation, UnitDef, UnitFnParam, UnitFnSig,
    UnitOrigin, UnitSpelling, check_arg_rescale, check_binary_op, check_decl_unit_spec,
    check_explicit_to, check_fn_sig_subtype, check_len_refinement, check_range_bounds,
    check_ternary_op, check_unary_op, check_unit_comparison, check_with_units, check_without_units,
    fn_param_subtype_ok, fn_return_subtype_ok, propagate_assumed_flag,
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

fn rat(n: i64, d: i64) -> Rat {
    Rat::new(Int::from(n), Int::from(d)).unwrap_or(Rat::zero())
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
    Ok(QuantityType::strict(num, u, UnitOrigin::Written).with_written(text))
}

fn qty_assumed(
    env: &mut UnitCheckEnv,
    int: &mut Interner,
    num: NumericKind,
    text: &str,
) -> Result<QuantityType, Box<dyn Error>> {
    let u = env
        .resolve_unit_text(text, int, Span::synthetic())
        .map_err(|d| d.headline)?;
    Ok(QuantityType::assumed(num, u, UnitOrigin::Derived))
}

#[test]
fn section_4_6_attachment_assumed_positions_flag_propagation_without_and_subtyping() -> TestRes {
    let (mut env, mut int) = mk_env()?;
    let sp = Span::synthetic();

    // 1. Exact 3 legal positions for assumedUnits(u); all 5 others rejected!
    for pos in [
        AssumedUnitPosition::ParamOrStructField,
        AssumedUnitPosition::ParenthesizedMorphismKey,
        AssumedUnitPosition::ResultType,
    ] {
        assert!(pos.is_legal());
        let spec = UnitDeclAnnotation {
            units_text: None,
            assumed_units_text: Some("B"),
            position: pos,
            span: sp,
        };
        let res = check_decl_unit_spec(&mut env, &spec, &mut int).map_err(|d| d.headline)?;
        assert!(res.as_ref().is_some_and(|g| g.assumed));
    }
    for pos in [
        AssumedUnitPosition::LocalBinding,
        AssumedUnitPosition::ValueExpr,
        AssumedUnitPosition::TypeAlias,
        AssumedUnitPosition::UnparenthesizedMorphismKey,
        AssumedUnitPosition::CompoundTypeArg,
    ] {
        assert!(!pos.is_legal());
        let spec = UnitDeclAnnotation {
            units_text: None,
            assumed_units_text: Some("B"),
            position: pos,
            span: sp,
        };
        let err = check_decl_unit_spec(&mut env, &spec, &mut int)
            .err()
            .ok_or("expected err")?;
        assert_eq!(err.code.0, E_UNIT_ASSUMED_POSITION);
        assert!(
            err.repairs
                .iter()
                .any(|r| r.edits[0].replacement.contains("with units(\"B\")"))
        );
    }

    // 2. Writing BOTH units(u) and assumedUnits(u) on one declaration is rejected!
    let both = UnitDeclAnnotation {
        units_text: Some("B"),
        assumed_units_text: Some("B"),
        position: AssumedUnitPosition::ParamOrStructField,
        span: sp,
    };
    let both_err = check_decl_unit_spec(&mut env, &both, &mut int)
        .err()
        .ok_or("expected err")?;
    assert_eq!(both_err.code.0, E_UNIT_DUPLICATE_CONFLICT);
    assert_eq!(both_err.repairs.len(), 2);

    // 3. `with units(u)` attaches on unitless, checks equality on existing/derived (incl. `d/d` = 1).
    let raw_50 = QuantityType::unitless_const(ConstNumericVal::Rat(rat(50, 1)));
    let pct = check_with_units(&mut env, &raw_50, "%", &mut int, sp).map_err(|d| d.headline)?;
    assert_eq!(env.format_unit_base(&pct.effective_unit(), &int), "%");
    let pct_idem = check_with_units(&mut env, &pct, "%", &mut int, sp).map_err(|d| d.headline)?;
    assert_eq!(pct_idem.effective_unit(), pct.effective_unit());

    let d_m = qty(&mut env, &mut int, NumericKind::F64, "m")?;
    let d_over_d =
        check_binary_op(&env, BinaryUnitOp::Div, &d_m, &d_m, &int, sp).map_err(|d| d.headline)?;
    assert_eq!(d_over_d.origin, UnitOrigin::Derived);
    let derived_overwrite = check_with_units(&mut env, &d_over_d, "%", &mut int, sp)
        .err()
        .ok_or("expected (d/d) with units(\"%\") rejection")?;
    assert_eq!(derived_overwrite.code.0, E_UNIT_DUPLICATE_CONFLICT);
    assert!(
        derived_overwrite
            .repairs
            .iter()
            .any(|r| r.edits[0].replacement == ".to(\"%\")")
    );

    // 4. `without units(u)` removes exact carried unit, rejects mismatch/absent/on-type.
    let stripped =
        check_without_units(&mut env, &d_m, "m", false, &mut int, sp).map_err(|d| d.headline)?;
    assert!(stripped.is_unitless());
    let wrong_wo = check_without_units(&mut env, &d_m, "km", false, &mut int, sp)
        .err()
        .ok_or("expected wrong without rejection")?;
    assert_eq!(wrong_wo.code.0, E_UNIT_INVALID_WITHOUT);
    assert!(
        wrong_wo
            .repairs
            .iter()
            .any(|r| r.edits[0].replacement == "without units(\"m\")")
    );
    assert_eq!(
        check_without_units(&mut env, &d_m, "m", true, &mut int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_INVALID_WITHOUT)
    );
    assert_eq!(
        check_without_units(&mut env, &stripped, "m", false, &mut int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_INVALID_WITHOUT)
    );

    // 5. 1-bit `assumed` flag persistence & strict interaction rules.
    let s_u8_len = qty_assumed(&mut env, &mut int, NumericKind::Int, "B")?;
    let s_cp_len = qty_assumed(&mut env, &mut int, NumericKind::Int, "codepoint")?;
    let lit_3 = QuantityType::unitless_const(ConstNumericVal::Int(Int::from(3)));
    let lit_0 = QuantityType::unitless_const(ConstNumericVal::Int(Int::from(0)));
    let lit_80 = QuantityType::unitless_const(ConstNumericVal::Int(Int::from(80)));

    assert!(
        check_binary_op(&env, BinaryUnitOp::Add, &s_u8_len, &lit_3, &int, sp)
            .map_err(|d| d.headline)?
            .is_assumed()
    );
    assert!(
        check_binary_op(&env, BinaryUnitOp::Sub, &lit_80, &s_u8_len, &int, sp)
            .map_err(|d| d.headline)?
            .is_assumed()
    );
    assert!(
        check_binary_op(&env, BinaryUnitOp::MinMax, &s_u8_len, &lit_80, &int, sp)
            .map_err(|d| d.headline)?
            .is_assumed()
    );
    assert!(
        check_ternary_op(
            &env,
            TernaryUnitOp::Clamp,
            &s_u8_len,
            &lit_0,
            &lit_80,
            &int,
            sp
        )
        .map_err(|d| d.headline)?
        .is_assumed()
    );
    assert!(
        check_unary_op(&env, &UnaryUnitOp::Neg, &s_u8_len, &int, sp)
            .map_err(|d| d.headline)?
            .is_assumed()
    );
    assert!(
        check_unary_op(&env, &UnaryUnitOp::Abs, &s_u8_len, &int, sp)
            .map_err(|d| d.headline)?
            .is_assumed()
    );
    assert!(
        check_range_bounds(&env, &lit_0, &s_u8_len, &int, sp)
            .map_err(|d| d.headline)?
            .is_assumed()
    );
    assert!(
        check_len_refinement(&env, &s_cp_len, &lit_80, &int, sp)
            .map_err(|d| d.headline)?
            .is_assumed()
    );
    assert!(
        check_binary_op(&env, BinaryUnitOp::Mul, &s_u8_len, &lit_3, &int, sp)
            .map_err(|d| d.headline)?
            .is_assumed()
    );
    assert!(
        check_binary_op(&env, BinaryUnitOp::Mul, &lit_3, &s_u8_len, &int, sp)
            .map_err(|d| d.headline)?
            .is_assumed()
    );
    assert!(
        check_binary_op(&env, BinaryUnitOp::IntDiv, &s_u8_len, &lit_3, &int, sp)
            .map_err(|d| d.headline)?
            .is_assumed()
    );
    // Dropping `assumed` on other operations:
    assert!(
        !check_binary_op(&env, BinaryUnitOp::IntDiv, &lit_3, &s_u8_len, &int, sp)
            .map_err(|d| d.headline)?
            .is_assumed()
    );
    assert!(
        !check_binary_op(&env, BinaryUnitOp::Mul, &s_u8_len, &s_u8_len, &int, sp)
            .map_err(|d| d.headline)?
            .is_assumed()
    );
    assert!(
        !check_unary_op(&env, &UnaryUnitOp::Round, &s_u8_len, &int, sp)
            .map_err(|d| d.headline)?
            .is_assumed()
    );
    assert!(
        !check_unary_op(
            &env,
            &UnaryUnitOp::NumericCast(NumericKind::F64),
            &s_u8_len,
            &int,
            sp
        )
        .map_err(|d| d.headline)?
        .is_assumed()
    );
    assert!(!propagate_assumed_flag(
        AssumedFlagOp::Other,
        Some(true),
        None
    ));

    // Strict interaction when both carry units: `s::len > (3 with units("B"))` & `s::u8::len + (1 with units("kB"))` REJECTED!
    let three_b = qty(&mut env, &mut int, NumericKind::Int, "B")?;
    let one_kb = qty(&mut env, &mut int, NumericKind::Int, "kB")?;
    assert_eq!(
        check_unit_comparison(&env, &s_cp_len, &three_b, CmpKind::Gt, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_COMPARISON_REJECTED)
    );
    assert_eq!(
        check_binary_op(&env, BinaryUnitOp::Add, &s_u8_len, &one_kb, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_MISMATCH)
    );
    assert!(check_unit_comparison(&env, &s_cp_len, &lit_3, CmpKind::Gt, &int, sp).is_ok());

    // 6. Function subtyping (`§4.6`): assumedUnits param accepts units | assumedUnits; units param accepts ONLY units.
    let ub = env
        .resolve_unit_text("B", &mut int, sp)
        .map_err(|d| d.headline)?;
    let g_strict = GradedUnit::strict(ub.clone());
    let g_assumed = GradedUnit::assumed(ub);
    assert!(fn_param_subtype_ok(Some(&g_assumed), Some(&g_strict)));
    assert!(fn_param_subtype_ok(Some(&g_assumed), Some(&g_assumed)));
    assert!(fn_param_subtype_ok(Some(&g_strict), Some(&g_strict)));
    assert!(!fn_param_subtype_ok(Some(&g_strict), Some(&g_assumed)));
    assert!(fn_return_subtype_ok(Some(&g_strict), Some(&g_assumed)));
    assert!(!fn_return_subtype_ok(Some(&g_assumed), Some(&g_strict)));

    let f_sym = int.intern("f");
    let x_sym = int.intern("x");
    let mk_sig = |p: GradedUnit, r: GradedUnit| UnitFnSig {
        name: f_sym,
        params: vec![UnitFnParam {
            name: x_sym,
            numeric: NumericKind::Int,
            unit: Some(p),
        }],
        ret_numeric: NumericKind::Int,
        ret_unit: Some(r),
    };
    let sig_strict_p = mk_sig(g_strict.clone(), g_strict.clone());
    let sig_assumed_p = mk_sig(g_assumed.clone(), g_strict.clone());
    assert!(check_fn_sig_subtype(&env, &sig_strict_p, &sig_assumed_p, &int, sp).is_ok());
    let bad_sub = check_fn_sig_subtype(&env, &sig_assumed_p, &sig_strict_p, &int, sp)
        .err()
        .ok_or("expected strict param rejecting assumedUnits fn")?;
    assert_eq!(bad_sub.code.0, E_UNIT_MISMATCH);
    assert!(!bad_sub.repairs.is_empty());
    Ok(())
}

#[test]
fn section_4_7_lossless_rescaling_and_section_4_8_angles_and_kinds() -> TestRes {
    let (mut env, mut int) = mk_env()?;
    let sp = Span::synthetic();

    let u_byte = env
        .resolve_unit_text("B", &mut int, sp)
        .map_err(|d| d.headline)?;
    let u_kel = env
        .resolve_unit_text("K", &mut int, sp)
        .map_err(|d| d.headline)?;
    let u_cel = env
        .resolve_unit_text("°C", &mut int, sp)
        .map_err(|d| d.headline)?;
    let u_torque = env
        .resolve_unit_text("N m #torque", &mut int, sp)
        .map_err(|d| d.headline)?;

    // Exact lossless rescaling ACCEPTED & zero-cost folded on constants:
    let bit16 = qty(&mut env, &mut int, NumericKind::Int, "bit")?
        .with_const(ConstNumericVal::Int(Int::from(16)));
    let r16 = check_arg_rescale(
        &env,
        &bit16,
        Some(&GradedUnit::assumed(u_byte.clone())),
        NumericKind::Int,
        false,
        RescaleSite::Parameter,
        &int,
        sp,
    )
    .map_err(|d| d.headline)?;
    assert!(r16.plan.is_zero_cost());
    assert_eq!(
        r16.result.const_val,
        Some(ConstNumericVal::Int(Int::from(2)))
    );

    let gbit1 = qty(&mut env, &mut int, NumericKind::Int, "Gbit")?
        .with_const(ConstNumericVal::Int(Int::from(1)));
    let rg = check_arg_rescale(
        &env,
        &gbit1,
        Some(&GradedUnit::assumed(u_byte.clone())),
        NumericKind::Int,
        false,
        RescaleSite::AnnotationArg,
        &int,
        sp,
    )
    .map_err(|d| d.headline)?;
    assert!(rg.plan.is_zero_cost());
    assert_eq!(
        rg.result.const_val,
        Some(ConstNumericVal::Int(Int::from(125_000_000)))
    );

    let c20 = qty(&mut env, &mut int, NumericKind::F64, "°C")?
        .with_const(ConstNumericVal::from_f64(20.0));
    let rk = check_arg_rescale(
        &env,
        &c20,
        Some(&GradedUnit::strict(u_kel.clone())),
        NumericKind::F64,
        false,
        RescaleSite::Parameter,
        &int,
        sp,
    )
    .map_err(|d| d.headline)?;
    assert!(rk.plan.is_zero_cost());
    assert_eq!(rk.result.const_val, Some(ConstNumericVal::from_f64(293.15)));

    // MUST REJECT lossy `3 bit -> B`, dynamic `bit -> B`, `J -> N m #torque`, `K -> °C`, unitless -> strict, unit-var!
    let bit3 = qty(&mut env, &mut int, NumericKind::Int, "bit")?
        .with_const(ConstNumericVal::Int(Int::from(3)));
    let e_lossy = check_arg_rescale(
        &env,
        &bit3,
        Some(&GradedUnit::assumed(u_byte.clone())),
        NumericKind::Int,
        false,
        RescaleSite::Parameter,
        &int,
        sp,
    )
    .err()
    .ok_or("expected lossy 3 bit -> B rejection")?;
    assert_eq!(e_lossy.code.0, E_UNIT_RESCALE_REJECTED);
    assert!(
        e_lossy
            .repairs
            .iter()
            .any(|r| r.edits[0].replacement == "(3 with units(\"bit\")).to(\"B\")")
    );

    let bit_dyn = qty(&mut env, &mut int, NumericKind::Int, "bit")?;
    assert_eq!(
        check_arg_rescale(
            &env,
            &bit_dyn,
            Some(&GradedUnit::assumed(u_byte.clone())),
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

    let q_j = qty(&mut env, &mut int, NumericKind::F64, "J")?;
    let e_kind = check_arg_rescale(
        &env,
        &q_j,
        Some(&GradedUnit::strict(u_torque)),
        NumericKind::F64,
        false,
        RescaleSite::Parameter,
        &int,
        sp,
    )
    .err()
    .ok_or("expected cross-kind rejection")?;
    assert_eq!(e_kind.code.0, E_UNIT_RESCALE_REJECTED);
    assert!(
        e_kind
            .repairs
            .iter()
            .any(|r| r.edits[0].replacement.contains(".to("))
    );

    let q_k = qty(&mut env, &mut int, NumericKind::F64, "K")?;
    let e_pt = check_arg_rescale(
        &env,
        &q_k,
        Some(&GradedUnit::strict(u_cel)),
        NumericKind::F64,
        false,
        RescaleSite::Parameter,
        &int,
        sp,
    )
    .err()
    .ok_or("expected K -> °C rejection")?;
    assert_eq!(e_pt.code.0, E_UNIT_RESCALE_REJECTED);
    assert!(
        e_pt.repairs
            .iter()
            .any(|r| r.edits[0].replacement == ".to(\"°C\")")
    );

    let bare_7 = QuantityType::unitless_const(ConstNumericVal::Int(Int::from(7)));
    let e_strict = check_arg_rescale(
        &env,
        &bare_7,
        Some(&GradedUnit::strict(u_byte.clone())),
        NumericKind::Int,
        false,
        RescaleSite::Parameter,
        &int,
        sp,
    )
    .err()
    .ok_or("expected unitless -> strict units rejection")?;
    assert_eq!(e_strict.code.0, E_UNIT_RESCALE_REJECTED);
    assert_eq!(e_strict.repairs.len(), 2);

    // Derived `1` (`d/d`) MUST NOT be adopted by `assumedUnits("B")`!
    let m1 = qty(&mut env, &mut int, NumericKind::Int, "m")?;
    let derived_one =
        check_binary_op(&env, BinaryUnitOp::IntDiv, &m1, &m1, &int, sp).map_err(|d| d.headline)?;
    assert_eq!(
        check_arg_rescale(
            &env,
            &derived_one,
            Some(&GradedUnit::assumed(u_byte)),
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

    // §4.8 Angles & kinds:
    let q_m = qty(&mut env, &mut int, NumericKind::F64, "m")?;
    let q_km = qty(&mut env, &mut int, NumericKind::F64, "km")?;
    let q_s = qty(&mut env, &mut int, NumericKind::F64, "s")?;
    let q_rad_s = qty(&mut env, &mut int, NumericKind::F64, "rad/s")?;
    let q_hz = qty(&mut env, &mut int, NumericKind::F64, "Hz")?;
    let q_gy = qty(&mut env, &mut int, NumericKind::F64, "Gy")?;
    let q_sv = qty(&mut env, &mut int, NumericKind::F64, "Sv")?;
    let q_torq = qty(&mut env, &mut int, NumericKind::F64, "N m #torque")?;
    let q_deg = qty(&mut env, &mut int, NumericKind::F64, "°")?;
    let q_rad = qty(&mut env, &mut int, NumericKind::F64, "rad")?;
    let q_ratio = qty(&mut env, &mut int, NumericKind::F64, "#ratio")?;
    let q_pct = qty(&mut env, &mut int, NumericKind::F64, "%")?;

    // Incompatible arithmetic & comparisons rejected with shortest-form diagnostics + repairs:
    assert_eq!(
        check_binary_op(&env, BinaryUnitOp::Add, &q_m, &q_s, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_MISMATCH)
    );
    let km_m_err = check_binary_op(&env, BinaryUnitOp::Add, &q_km, &q_m, &int, sp)
        .err()
        .ok_or("km+m")?;
    assert_eq!(km_m_err.repairs.len(), 2);
    assert_eq!(
        check_unit_comparison(&env, &q_rad_s, &q_hz, CmpKind::Eq, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_COMPARISON_REJECTED)
    );
    let j_torq_err = check_binary_op(&env, BinaryUnitOp::Add, &q_j, &q_torq, &int, sp)
        .err()
        .ok_or("J+torque")?;
    assert!(j_torq_err.headline.contains("(J)"));
    assert_eq!(
        check_binary_op(&env, BinaryUnitOp::Add, &q_gy, &q_sv, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_MISMATCH)
    );

    // Kind preservation on `*`/`/` with `1` or `#ratio`, dropped on other ops:
    let scaled_gy = check_binary_op(&env, BinaryUnitOp::Mul, &q_ratio, &q_gy, &int, sp)
        .map_err(|d| d.headline)?;
    assert_eq!(scaled_gy.effective_unit().kind, q_gy.effective_unit().kind);
    let gy_times_s =
        check_binary_op(&env, BinaryUnitOp::Mul, &q_gy, &q_s, &int, sp).map_err(|d| d.headline)?;
    assert!(gy_times_s.effective_unit().kind.is_none());

    // Trig accepts `rad`, rejects `°` with `.to("rad")` repair; `log`/`exp`/`trig`/`hyperbolic` reject non-empty kinds!
    assert!(check_unary_op(&env, &UnaryUnitOp::Trig, &q_rad, &int, sp).is_ok());
    let sin_deg = check_unary_op(&env, &UnaryUnitOp::Trig, &q_deg, &int, sp)
        .err()
        .ok_or("sin(deg)")?;
    assert!(
        sin_deg
            .repairs
            .iter()
            .any(|r| r.edits[0].replacement == "x.to(\"rad\")")
    );
    for op in [
        UnaryUnitOp::Exp,
        UnaryUnitOp::Hyperbolic,
        UnaryUnitOp::Trig,
        UnaryUnitOp::Log(LogBase::Natural),
    ] {
        let e = check_unary_op(&env, &op, &q_pct, &int, sp)
            .err()
            .ok_or("kinded transcendental")?;
        assert!(
            e.repairs
                .iter()
                .any(|r| r.edits[0].replacement == "x.to(\"1\")")
        );
    }
    Ok(())
}

#[test]
fn section_4_9_to_4_13_explicit_to_affine_cmp_log_and_printing() -> TestRes {
    let (mut env, mut int) = mk_env()?;
    let sp = Span::synthetic();

    // Custom °F point unit (`factor = 5/9`, `offset = 45967/180`).
    let mut def_f = UnitDef::derived("°F", "K");
    def_f.factor = rat(5, 9);
    def_f.offset = rat(45_967, 180);
    let _ = env.register_unit_def(def_f, &mut int)?;
    let _ = env.register_unit_spelling(
        UnitSpelling {
            spelling: "degF".into(),
            means: "°F".into(),
        },
        &mut int,
    )?;

    // §4.9 Explicit `.to(t)`:
    let bit3 = qty(&mut env, &mut int, NumericKind::Int, "bit")?
        .with_const(ConstNumericVal::Int(Int::from(3)));
    let b_ceil = check_explicit_to(&mut env, &bit3, "B", &mut int, sp).map_err(|d| d.headline)?;
    assert_eq!(
        b_ceil.plan.transform,
        ConversionTransform::Linear(AffineTransform::BitToByteCeil)
    );
    assert_eq!(
        b_ceil.result.const_val,
        Some(ConstNumericVal::Int(Int::from(1)))
    );

    let m_int = qty(&mut env, &mut int, NumericKind::Int, "m")?;
    let e_nonint = check_explicit_to(&mut env, &m_int, "km", &mut int, sp)
        .err()
        .ok_or("m->km int")?;
    assert_eq!(e_nonint.code.0, E_UNIT_CONVERSION_REJECTED);
    assert!(
        e_nonint
            .repairs
            .iter()
            .any(|r| r.edits[0].replacement.contains("rat"))
    );

    let pc_rat = qty(&mut env, &mut int, NumericKind::Rat, "pc")?;
    let e_irrat = check_explicit_to(&mut env, &pc_rat, "m", &mut int, sp)
        .err()
        .ok_or("pc->m rat")?;
    assert_eq!(e_irrat.code.0, E_UNIT_CONVERSION_REJECTED);
    assert!(e_irrat.headline.contains("irrational"));

    let rad_f64 = qty(&mut env, &mut int, NumericKind::F64, "rad")?;
    assert_eq!(
        check_explicit_to(&mut env, &rad_f64, "1", &mut int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_CONVERSION_REJECTED)
    );

    // §4.10 Affine point units:
    let q_c = qty(&mut env, &mut int, NumericKind::F64, "°C")?;
    let q_f = qty(&mut env, &mut int, NumericKind::F64, "degF")?;
    let q_k = qty(&mut env, &mut int, NumericKind::F64, "K")?;
    let q_mk = qty(&mut env, &mut int, NumericKind::F64, "mK")?;
    assert_eq!(
        env.format_unit_base(
            &check_binary_op(&env, BinaryUnitOp::Sub, &q_c, &q_c, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "K"
    );
    assert_eq!(
        env.format_unit_base(
            &check_binary_op(&env, BinaryUnitOp::Add, &q_c, &q_k, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "°C"
    );
    assert_eq!(
        env.format_unit_base(
            &check_binary_op(&env, BinaryUnitOp::Add, &q_k, &q_f, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "°F"
    );
    assert_eq!(
        check_binary_op(&env, BinaryUnitOp::Add, &q_c, &q_c, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_MISMATCH)
    );
    assert_eq!(
        check_binary_op(&env, BinaryUnitOp::Add, &q_c, &q_mk, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_MISMATCH)
    );
    assert_eq!(
        check_unary_op(&env, &UnaryUnitOp::Neg, &q_c, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_MISMATCH)
    );
    assert_eq!(
        check_unary_op(
            &env,
            &UnaryUnitOp::NumericCast(NumericKind::F32),
            &q_c,
            &int,
            sp
        )
        .map_err(|d| d.headline)?
        .numeric,
        NumericKind::F32
    );
    let cmp_ck = check_unit_comparison(&env, &q_c, &q_k, CmpKind::Gt, &int, sp)
        .err()
        .ok_or("°C > K")?;
    assert_eq!(cmp_ck.code.0, E_UNIT_COMPARISON_REJECTED);
    assert_eq!(cmp_ck.repairs.len(), 2);

    // §4.11 Exact cross-unit comparisons:
    let bit7 = qty(&mut env, &mut int, NumericKind::Int, "bit")?
        .with_const(ConstNumericVal::Int(Int::from(7)));
    let byte1 = qty(&mut env, &mut int, NumericKind::Int, "B")?
        .with_const(ConstNumericVal::Int(Int::from(1)));
    let cmp_7_1 = check_unit_comparison(&env, &bit7, &byte1, CmpKind::Lt, &int, sp)
        .map_err(|d| d.headline)?;
    assert_eq!(cmp_7_1.folded_bool, Some(true));
    let deg_f = qty(&mut env, &mut int, NumericKind::F64, "°")?;
    assert_eq!(
        check_unit_comparison(&env, &deg_f, &rad_f64, CmpKind::Eq, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_COMPARISON_REJECTED)
    );
    let m_small = qty(&mut env, &mut int, NumericKind::Int, "m")?
        .with_int_bounds(Int::from(0), Int::from(100));
    let m_f64 = qty(&mut env, &mut int, NumericKind::F64, "m")?;
    let e_num_small = check_unit_comparison(&env, &m_small, &m_f64, CmpKind::Lt, &int, sp)
        .err()
        .ok_or("int vs f64")?;
    assert!(
        e_num_small
            .repairs
            .iter()
            .any(|r| r.edits[0].replacement == "f64(x)")
    );
    let m_huge = qty(&mut env, &mut int, NumericKind::Int, "m")?
        .with_int_bounds(Int::from(0), Int::pow2(60));
    let e_num_huge = check_unit_comparison(&env, &m_huge, &m_f64, CmpKind::Lt, &int, sp)
        .err()
        .ok_or("huge int vs f64")?;
    assert!(
        !e_num_huge
            .repairs
            .iter()
            .any(|r| r.edits[0].replacement == "f64(x)")
    );

    // §4.12 Logarithmic units:
    let q_log_m = check_unary_op(&env, &UnaryUnitOp::Log(LogBase::Natural), &m_f64, &int, sp)
        .map_err(|d| d.headline)?;
    let q_log10_w = qty(&mut env, &mut int, NumericKind::F64, "log10(W)")?;
    let q_log2_b = qty(&mut env, &mut int, NumericKind::F64, "log2(B)")?;
    let c10 = QuantityType::unitless_const(ConstNumericVal::from_f64(10.0));
    let c2 = QuantityType::unitless_const(ConstNumericVal::from_f64(2.0));
    let rt_f64 = QuantityType::unitless(NumericKind::F64);
    assert_eq!(
        env.format_unit_base(
            &check_binary_op(&env, BinaryUnitOp::Mul, &c10, &q_log10_w, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "log10(kg^10 m^20/s^30)"
    );
    assert_eq!(
        check_binary_op(&env, BinaryUnitOp::Mul, &rt_f64, &q_log10_w, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_MISMATCH)
    );
    assert_eq!(
        env.format_unit_base(
            &check_unary_op(&env, &UnaryUnitOp::Exp, &q_log_m, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "m"
    );
    assert_eq!(
        env.format_unit_base(
            &check_binary_op(&env, BinaryUnitOp::Pow, &c2, &q_log2_b, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "B"
    );
    assert_eq!(
        env.format_unit_diag(
            &check_binary_op(&env, BinaryUnitOp::Pow, &c10, &q_log10_w, &int, sp)
                .map_err(|d| d.headline)?
                .effective_unit(),
            &int
        ),
        "kg m^2/s^3 (W)"
    );
    assert_eq!(
        check_unary_op(&env, &UnaryUnitOp::Exp, &q_log10_w, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_MISMATCH)
    );
    let e_log0 = check_unit_comparison(
        &env,
        &q_log_m,
        &QuantityType::unitless_const(ConstNumericVal::from_f64(0.0)),
        CmpKind::Gt,
        &int,
        sp,
    )
    .err()
    .ok_or("log(m) > 0")?;
    assert!(e_log0.repairs.iter().any(|r| {
        r.edits[0]
            .replacement
            .contains("log(1.0 with units(\"m\"))")
    }));

    // §4.13 Canonical printing, byte printing & string interpolation:
    let q_j = qty(&mut env, &mut int, NumericKind::F64, "kg m^2/s^2")?;
    assert_eq!(
        env.format_unit_diag(&q_j.effective_unit(), &int),
        "kg m^2/s^2 (J)"
    );
    assert_eq!(
        env.format_bytes_diag(&Int::from(8_388_608)),
        "8388608 B (8 MiB)"
    );
    assert_eq!(
        env.format_bytes_diag(&Int::from(125_000_000)),
        "125000000 B (125 MB)"
    );
    assert_eq!(env.format_bytes_diag(&Int::from(1_536)), "1536 B");
    let q_3m = qty(&mut env, &mut int, NumericKind::Int, "m")?;
    assert_eq!(env.format_interp_value("3", &q_3m, &int), "3 m");
    assert_eq!(env.format_interp_value("90", &deg_f, &int), "90°");
    assert_eq!(
        env.format_interp_value("42", &QuantityType::unitless(NumericKind::Int), &int),
        "42"
    );
    Ok(())
}
