//! Coverage suite for `unit_check.rs`, `unit_check/{model,attach}.rs`.

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::too_many_lines,
    clippy::cast_possible_truncation,
    clippy::similar_names,
    reason = "integration test assertions"
)]

use zed_check::unit_check::{
    AssumedFlagOp, AssumedUnitPosition, E_UNIT_ASSUMED_POSITION, E_UNIT_DUPLICATE_CONFLICT,
    E_UNIT_INVALID_WITHOUT, E_UNIT_MISMATCH, QuantityType, RescaleSite, UnitArena,
    UnitCheckContext, UnitCheckEnv, UnitDeclAnnotation, UnitExpr, UnitFnDecl, UnitFnParam,
    UnitFnParamDecl, UnitFnSig, UnitOrigin, check_decl_unit_spec, check_fn_sig_subtype,
    check_unit_fn_decl, check_with_units, check_without_units, fn_param_subtype_ok,
    fn_return_subtype_ok, propagate_assumed_flag,
};
use zed_domains::units::{GradedUnit, UnitDef, UnitSpelling};
use zed_domains::units_affine::{ConstNumericVal, NumericKind};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_types::FacetRegistry;

fn sp() -> Span {
    Span::synthetic()
}

#[test]
fn unit_check_env_model_and_attach_coverage() {
    let mut interner = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut interner).expect("prelude");
    let s = sp();

    let _ = env.shortest_index();
    let _ = env.facets_mut();
    assert!(env.lookup_unit_name("m"));
    assert!(!env.lookup_unit_name("not_a_real_unit_xyz"));
    assert!(
        env.format_bytes_diag(&Int::from(8_388_608_i64))
            .contains("MiB")
    );

    let u_m = env.resolve_unit_text("m", &mut interner, s).unwrap();
    let u_s = env.resolve_unit_text("s", &mut interner, s).unwrap();

    let def = UnitDef::derived("furlong_b1", "m/s");
    let _ = env.register_unit_def(def, &mut interner).expect("reg def");
    let _ = env
        .register_unit_spelling(
            UnitSpelling {
                spelling: "furlongs_b1".into(),
                means: "furlong_b1".into(),
            },
            &mut interner,
        )
        .expect("reg spelling");
    assert!(env.lookup_unit_name("furlong_b1"));

    let q_ul = QuantityType::unitless_const(ConstNumericVal::Int(Int::from(42_i64)))
        .with_const(ConstNumericVal::Int(Int::from(42_i64)))
        .with_int_bounds(Int::from(0_i64), Int::from(100_i64));
    assert!(q_ul.is_unitless() && !q_ul.is_assumed());
    assert_eq!(env.format_interp_value("42", &q_ul, &interner), "42");
    let q_m =
        QuantityType::strict(NumericKind::F64, u_m.clone(), UnitOrigin::Written).with_written("m");
    assert!(!q_m.is_unitless() && env.format_interp_value("3", &q_m, &interner).contains('m'));
    let q_ass = QuantityType::assumed(NumericKind::F64, u_m.clone(), UnitOrigin::Written);
    assert!(q_ass.is_assumed() && !q_ass.drop_assumed().is_assumed());

    for pos in [
        AssumedUnitPosition::ParamOrStructField,
        AssumedUnitPosition::ParenthesizedMorphismKey,
        AssumedUnitPosition::ResultType,
        AssumedUnitPosition::LocalBinding,
        AssumedUnitPosition::ValueExpr,
        AssumedUnitPosition::TypeAlias,
        AssumedUnitPosition::UnparenthesizedMorphismKey,
        AssumedUnitPosition::CompoundTypeArg,
    ] {
        assert!(!pos.label().is_empty());
        assert_eq!(
            pos.is_legal(),
            matches!(
                pos,
                AssumedUnitPosition::ParamOrStructField
                    | AssumedUnitPosition::ParenthesizedMorphismKey
                    | AssumedUnitPosition::ResultType
            )
        );
    }
    for site in [
        RescaleSite::Parameter,
        RescaleSite::StructField,
        RescaleSite::MorphismKey,
        RescaleSite::AnnotationArg,
    ] {
        assert!(!site.label().is_empty());
    }
    assert!(propagate_assumed_flag(
        AssumedFlagOp::AddSubMinMaxClamp,
        Some(true),
        Some(false)
    ));
    assert!(propagate_assumed_flag(
        AssumedFlagOp::NegOrAbs,
        Some(true),
        None
    ));
    assert!(propagate_assumed_flag(AssumedFlagOp::Mul, None, Some(true)));
    assert!(propagate_assumed_flag(AssumedFlagOp::Div, Some(true), None));
    assert!(!propagate_assumed_flag(
        AssumedFlagOp::Other,
        Some(true),
        Some(true)
    ));

    let (f_sym, x_sym) = (interner.intern("f"), interner.intern("x"));
    let g_strict = GradedUnit::strict(u_m.clone());
    let g_assumed = GradedUnit::assumed(u_m.clone());
    let g_sec = GradedUnit::strict(u_s);
    assert!(fn_param_subtype_ok(None, None) && !fn_param_subtype_ok(None, Some(&g_strict)));
    assert!(
        fn_return_subtype_ok(None, None)
            && !fn_return_subtype_ok(Some(&g_assumed), Some(&g_strict))
    );

    let sig_exp = UnitFnSig {
        name: f_sym,
        params: vec![UnitFnParam {
            name: x_sym,
            numeric: NumericKind::F64,
            unit: Some(g_strict.clone()),
        }],
        ret_numeric: NumericKind::F64,
        ret_unit: Some(g_assumed.clone()),
    };
    assert!(check_fn_sig_subtype(&env, &sig_exp, &sig_exp, &interner, s).is_ok());
    let sig_arity = UnitFnSig {
        name: f_sym,
        params: vec![],
        ret_numeric: NumericKind::F64,
        ret_unit: None,
    };
    assert_eq!(
        check_fn_sig_subtype(&env, &sig_arity, &sig_exp, &interner, s)
            .unwrap_err()
            .code,
        E_UNIT_MISMATCH
    );
    let sig_bad_p = UnitFnSig {
        name: f_sym,
        params: vec![UnitFnParam {
            name: x_sym,
            numeric: NumericKind::F64,
            unit: Some(g_assumed.clone()),
        }],
        ret_numeric: NumericKind::F64,
        ret_unit: Some(g_assumed),
    };
    assert_eq!(
        check_fn_sig_subtype(&env, &sig_bad_p, &sig_exp, &interner, s)
            .unwrap_err()
            .code,
        E_UNIT_MISMATCH
    );
    let sig_bad_r = UnitFnSig {
        name: f_sym,
        params: vec![UnitFnParam {
            name: x_sym,
            numeric: NumericKind::F64,
            unit: Some(g_strict),
        }],
        ret_numeric: NumericKind::F64,
        ret_unit: Some(g_sec),
    };
    assert_eq!(
        check_fn_sig_subtype(&env, &sig_bad_r, &sig_exp, &interner, s)
            .unwrap_err()
            .code,
        E_UNIT_MISMATCH
    );

    assert_eq!(
        check_decl_unit_spec(
            &mut env,
            &UnitDeclAnnotation {
                units_text: Some("m"),
                assumed_units_text: Some("m"),
                position: AssumedUnitPosition::ParamOrStructField,
                span: s
            },
            &mut interner
        )
        .unwrap_err()
        .code,
        E_UNIT_DUPLICATE_CONFLICT
    );
    assert_eq!(
        check_decl_unit_spec(
            &mut env,
            &UnitDeclAnnotation {
                units_text: None,
                assumed_units_text: Some("m"),
                position: AssumedUnitPosition::LocalBinding,
                span: s
            },
            &mut interner
        )
        .unwrap_err()
        .code,
        E_UNIT_ASSUMED_POSITION
    );
    assert!(
        check_decl_unit_spec(
            &mut env,
            &UnitDeclAnnotation {
                units_text: None,
                assumed_units_text: Some("m"),
                position: AssumedUnitPosition::ResultType,
                span: s
            },
            &mut interner
        )
        .unwrap()
        .is_some()
    );
    assert!(
        check_decl_unit_spec(
            &mut env,
            &UnitDeclAnnotation {
                units_text: None,
                assumed_units_text: None,
                position: AssumedUnitPosition::LocalBinding,
                span: s
            },
            &mut interner
        )
        .unwrap()
        .is_none()
    );

    let q_derived = QuantityType::strict(NumericKind::F64, u_m, UnitOrigin::Derived);
    assert_eq!(
        check_with_units(&mut env, &q_derived, "m", &mut interner, s)
            .unwrap()
            .written
            .as_deref(),
        Some("m")
    );
    assert_eq!(
        check_with_units(&mut env, &q_derived, "s", &mut interner, s)
            .unwrap_err()
            .code,
        E_UNIT_DUPLICATE_CONFLICT
    );
    let q_att = check_with_units(&mut env, &q_ul, "m", &mut interner, s).unwrap();
    assert!(
        check_without_units(&mut env, &q_att, "m", false, &mut interner, s)
            .unwrap()
            .is_unitless()
    );
    assert!(
        check_without_units(&mut env, &q_derived, "m", false, &mut interner, s)
            .unwrap()
            .is_unitless()
    );
    assert_eq!(
        check_without_units(&mut env, &q_att, "s", false, &mut interner, s)
            .unwrap_err()
            .code,
        E_UNIT_INVALID_WITHOUT
    );
    assert_eq!(
        check_without_units(&mut env, &q_att, "m", true, &mut interner, s)
            .unwrap_err()
            .code,
        E_UNIT_INVALID_WITHOUT
    );
    *env.facets_mut() = FacetRegistry::default();
    assert_eq!(
        check_without_units(&mut env, &q_att, "m", false, &mut interner, s)
            .unwrap_err()
            .code,
        E_UNIT_INVALID_WITHOUT
    );
}

#[test]
fn bidir_check_unit_fn_decl_cov() {
    let mut interner = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut interner).expect("prelude");
    let s = sp();
    let sym_f = interner.intern("f");
    let sym_x = interner.intern("x");
    let sym_y = interner.intern("y");
    let mut arena = UnitArena::default();
    let e_var = arena.alloc(UnitExpr::Var(sym_x), s);
    let ctx = UnitCheckContext::default();
    let fn_decl = UnitFnDecl {
        name: sym_f,
        params: vec![
            UnitFnParamDecl {
                name: sym_x,
                numeric: NumericKind::F64,
                units_text: Some("m"),
                assumed_units_text: None,
                span: s,
            },
            UnitFnParamDecl {
                name: sym_y,
                numeric: NumericKind::Int,
                units_text: None,
                assumed_units_text: None,
                span: s,
            },
        ],
        ret_numeric: NumericKind::F64,
        ret_units: Some("m"),
        ret_assumed: None,
        body: e_var,
        span: s,
    };
    let checked_fn =
        check_unit_fn_decl(&mut env, &arena, &ctx, &fn_decl, &mut interner).expect("valid fn decl");
    assert_eq!(checked_fn.sig.params.len(), 2);
}
