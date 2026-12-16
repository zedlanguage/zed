//! Coverage suite for `crates/zed-check/src/unit_check/{bidir,bidir_eval,bidir_finish}.rs`.
#![forbid(unsafe_code)]
#![allow(clippy::expect_used, clippy::unwrap_used, reason = "integration test")]
use zed_check::unit_check::{
    BinaryUnitOp, CmpKind, ConstNumericVal, E_UNIT_MISMATCH, GradedUnit, NumericKind,
    PolyParamSpec, PolyUnitScheme, PolyUnitType, QuantityType, RescaleSite, TernaryUnitOp,
    UnaryUnitOp, UnitArena, UnitCheckContext, UnitCheckEnv, UnitCheckMode, UnitExpr, UnitExprId,
    UnitFnParam, UnitFnSig, UnitOrigin, UnitStructField, UnitStructSig, UnitVarId, check_unit_expr,
};
use zed_domains::units::Unit;
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
#[test]
fn bidir_covers_all_expr_variants_modes_and_errors() {
    use UnitExpr as E;
    let mut interner = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut interner).expect("prelude");
    let s = Span::synthetic();
    let u_m = env.resolve_unit_text("m", &mut interner, s).unwrap();
    let u_s = env.resolve_unit_text("s", &mut interner, s).unwrap();
    let u_b = env.resolve_unit_text("B", &mut interner, s).unwrap();
    let u_degc = env.resolve_unit_text("degC", &mut interner, s).unwrap();
    let u_k = env.resolve_unit_text("K", &mut interner, s).unwrap();
    let (sym_x, sym_y, sym_f, sym_f_ul, sym_pf, sym_s, sym_fld, sym_bad) = (
        interner.intern("x"),
        interner.intern("y"),
        interner.intern("f"),
        interner.intern("f_ul"),
        interner.intern("pf"),
        interner.intern("S"),
        interner.intern("dist"),
        interner.intern("unknown"),
    );
    let mut ctx = UnitCheckContext::default();
    ctx.vars.insert(
        sym_x,
        QuantityType::strict(NumericKind::F64, u_m.clone(), UnitOrigin::Written)
            .with_const(ConstNumericVal::F64(CanonF64::new(3.0))),
    );
    ctx.fns.insert(
        sym_f,
        UnitFnSig {
            name: sym_f,
            params: vec![UnitFnParam {
                name: sym_x,
                numeric: NumericKind::F64,
                unit: Some(GradedUnit::strict(u_m.clone())),
            }],
            ret_numeric: NumericKind::F64,
            ret_unit: Some(GradedUnit::strict(u_m.clone())),
        },
    );
    ctx.fns.insert(
        sym_f_ul,
        UnitFnSig {
            name: sym_f_ul,
            params: vec![],
            ret_numeric: NumericKind::Int,
            ret_unit: None,
        },
    );
    ctx.poly_fns.insert(
        sym_pf,
        PolyUnitScheme {
            name: sym_pf,
            quantified_vars: vec![UnitVarId(0)],
            product_vars: FastHashSet::default(),
            params: vec![PolyParamSpec {
                name: sym_x,
                numeric: NumericKind::F64,
                unit: PolyUnitType::var(UnitVarId(0)),
                assumed: false,
            }],
            ret_numeric: NumericKind::F64,
            ret_unit: PolyUnitType::var(UnitVarId(0)),
            ret_assumed: false,
        },
    );
    ctx.structs.insert(
        sym_s,
        UnitStructSig {
            name: sym_s,
            fields: vec![UnitStructField {
                name: sym_fld,
                numeric: NumericKind::F64,
                unit: Some(GradedUnit::strict(u_m.clone())),
            }],
        },
    );
    let mut arena = UnitArena::new();
    let e_i = arena.alloc(
        E::Lit(QuantityType::unitless_const(ConstNumericVal::Int(
            Int::from(2_i64),
        ))),
        s,
    );
    let e_r = arena.alloc(
        E::Lit(QuantityType::unitless_const(ConstNumericVal::Rat(
            Rat::from_int(Int::from(3_i64)),
        ))),
        s,
    );
    let e_f32 = arena.alloc(
        E::Lit(QuantityType::unitless_const(ConstNumericVal::F32(
            CanonF32::new(1.5),
        ))),
        s,
    );
    let e_f64 = arena.alloc(
        E::Lit(QuantityType::unitless_const(ConstNumericVal::F64(
            CanonF64::new(4.0),
        ))),
        s,
    );
    let e_nc = arena.alloc(E::Lit(QuantityType::unitless(NumericKind::F64)), s);
    let e_var = arena.alloc(E::Var(sym_x), s);
    let e_with = arena.alloc(
        E::WithUnits {
            inner: e_f64,
            unit_text: "m".into(),
        },
        s,
    );
    let e_without = arena.alloc(
        E::WithoutUnits {
            inner: e_with,
            unit_text: "m".into(),
        },
        s,
    );
    let e_to = arena.alloc(
        E::To {
            inner: e_var,
            target_text: "km".into(),
        },
        s,
    );
    let e_un = arena.alloc(
        E::Unary {
            op: UnaryUnitOp::Neg,
            operand: e_var,
        },
        s,
    );
    let e_bin = arena.alloc(
        E::Binary {
            op: BinaryUnitOp::Add,
            lhs: e_var,
            rhs: e_with,
        },
        s,
    );
    let e_degc = arena.alloc(
        E::Lit(QuantityType::strict(
            NumericKind::F64,
            u_degc,
            UnitOrigin::Written,
        )),
        s,
    );
    let e_k = arena.alloc(
        E::Lit(QuantityType::strict(
            NumericKind::F64,
            u_k,
            UnitOrigin::Written,
        )),
        s,
    );
    let e_pt_sub = arena.alloc(
        E::Binary {
            op: BinaryUnitOp::Sub,
            lhs: e_degc,
            rhs: e_k,
        },
        s,
    );
    let e_cmp = arena.alloc(
        E::Cmp {
            op: CmpKind::Lt,
            lhs: e_var,
            rhs: e_to,
        },
        s,
    );
    let e_tern = arena.alloc(
        E::Ternary {
            op: TernaryUnitOp::Clamp,
            a: e_var,
            b: e_with,
            c: e_var,
        },
        s,
    );
    let e_rng = arena.alloc(
        E::Range {
            low: e_i,
            high: e_i,
        },
        s,
    );
    let e_len = arena.alloc(
        E::LenRefinement {
            len_expr: e_i,
            bound_expr: e_i,
        },
        s,
    );
    let e_call = arena.alloc(
        E::CallConcrete {
            callee: sym_f,
            args: vec![e_to],
        },
        s,
    );
    let e_call_ul = arena.alloc(
        E::CallConcrete {
            callee: sym_f_ul,
            args: vec![],
        },
        s,
    );
    let e_poly = arena.alloc(
        E::CallPoly {
            callee: sym_pf,
            args: vec![e_var],
        },
        s,
    );
    let e_struct = arena.alloc(
        E::StructInit {
            struct_name: sym_s,
            fields: vec![(sym_fld, e_to)],
        },
        s,
    );
    let e_morph = arena.alloc(
        E::MorphismIndex {
            key_numeric: NumericKind::Int,
            key_unit: GradedUnit::assumed(u_b.clone()),
            key_expr: e_i,
        },
        s,
    );
    let e_annot = arena.alloc(
        E::AnnotArg {
            expected_numeric: NumericKind::Int,
            expected_unit: GradedUnit::strict(u_b),
            arg_expr: e_i,
        },
        s,
    );
    let e_read = arena.alloc(E::ReadUnits(e_var), s);
    let e_int_i = arena.alloc(E::Interpolate(e_i), s);
    let e_int_r = arena.alloc(E::Interpolate(e_r), s);
    let e_int_f32 = arena.alloc(E::Interpolate(e_f32), s);
    let e_int_f64 = arena.alloc(E::Interpolate(e_var), s);
    let e_int_nc = arena.alloc(E::Interpolate(e_nc), s);
    let e_let_in = arena.alloc(
        E::Let {
            name: sym_y,
            declared_units: Some("m".into()),
            declared_assumed: None,
            init: e_var,
            body: e_bin,
        },
        s,
    );
    let e_let_sh = arena.alloc(
        E::Let {
            name: sym_x,
            declared_units: None,
            declared_assumed: None,
            init: e_var,
            body: e_let_in,
        },
        s,
    );
    let e_dimless = arena.alloc(
        E::Lit(QuantityType::strict(
            NumericKind::Int,
            Unit::one(),
            UnitOrigin::Derived,
        )),
        s,
    );
    let e_if_ul = arena.alloc(
        E::If {
            cond: e_cmp,
            then_br: e_i,
            else_br: e_i,
        },
        s,
    );
    let e_if_u = arena.alloc(
        E::If {
            cond: e_cmp,
            then_br: e_var,
            else_br: e_with,
        },
        s,
    );
    let e_if_dl = arena.alloc(
        E::If {
            cond: e_cmp,
            then_br: e_i,
            else_br: e_dimless,
        },
        s,
    );
    let e_all = arena.alloc(
        E::Opaque {
            result: QuantityType::strict(NumericKind::F64, u_m.clone(), UnitOrigin::Written),
            parts: vec![
                e_without, e_un, e_pt_sub, e_tern, e_rng, e_len, e_call, e_call_ul, e_poly,
                e_struct, e_morph, e_read, e_int_i, e_int_r, e_int_f32, e_int_f64, e_int_nc,
                e_let_sh, e_if_ul, e_if_u, e_if_dl,
            ],
        },
        s,
    );
    let res = check_unit_expr(
        &mut env,
        &arena,
        &ctx,
        e_all,
        &UnitCheckMode::Synth,
        &mut interner,
    )
    .expect("all expressions valid");
    assert!(!res.rescales.is_empty() && !res.conversions.is_empty());
    assert!(!res.comparisons.is_empty() && !res.point_scales.is_empty());
    assert!(!res.poly_calls.is_empty() && !res.unit_reads.is_empty());
    assert_eq!(res.interpolations.len(), 5);
    let mode_resc = UnitCheckMode::Check {
        expected_numeric: NumericKind::F64,
        expected_unit: Some(GradedUnit::strict(
            env.resolve_unit_text("km", &mut interner, s).unwrap(),
        )),
        rescale_site: Some(RescaleSite::Parameter),
    };
    assert!(check_unit_expr(&mut env, &arena, &ctx, e_var, &mode_resc, &mut interner).is_ok());
    for (eid, mode) in [
        (
            e_i,
            UnitCheckMode::Check {
                expected_numeric: NumericKind::Int,
                expected_unit: None,
                rescale_site: None,
            },
        ),
        (
            e_dimless,
            UnitCheckMode::Check {
                expected_numeric: NumericKind::Int,
                expected_unit: None,
                rescale_site: None,
            },
        ),
        (
            e_i,
            UnitCheckMode::Check {
                expected_numeric: NumericKind::Int,
                expected_unit: Some(GradedUnit::strict(Unit::one())),
                rescale_site: None,
            },
        ),
        (
            e_f64,
            UnitCheckMode::Check {
                expected_numeric: NumericKind::F64,
                expected_unit: Some(GradedUnit::assumed(u_m)),
                rescale_site: None,
            },
        ),
    ] {
        assert!(check_unit_expr(&mut env, &arena, &ctx, eid, &mode, &mut interner).is_ok());
    }
    assert_eq!(
        check_unit_expr(
            &mut env,
            &arena,
            &ctx,
            e_i,
            &UnitCheckMode::Check {
                expected_numeric: NumericKind::F32,
                expected_unit: None,
                rescale_site: None,
            },
            &mut interner
        )
        .unwrap_err()
        .code,
        E_UNIT_MISMATCH
    );
    assert_eq!(
        check_unit_expr(
            &mut env,
            &arena,
            &ctx,
            e_var,
            &UnitCheckMode::Check {
                expected_numeric: NumericKind::F64,
                expected_unit: Some(GradedUnit::strict(u_s)),
                rescale_site: None,
            },
            &mut interner
        )
        .unwrap_err()
        .code,
        E_UNIT_MISMATCH
    );
    let err_nodes = [
        e_annot,
        UnitExprId(99_999),
        arena.alloc(E::Var(sym_bad), s),
        arena.alloc(
            E::CallConcrete {
                callee: sym_bad,
                args: vec![],
            },
            s,
        ),
        arena.alloc(
            E::CallConcrete {
                callee: sym_f,
                args: vec![],
            },
            s,
        ),
        arena.alloc(
            E::CallPoly {
                callee: sym_bad,
                args: vec![],
            },
            s,
        ),
        arena.alloc(
            E::StructInit {
                struct_name: sym_bad,
                fields: vec![],
            },
            s,
        ),
        arena.alloc(
            E::StructInit {
                struct_name: sym_s,
                fields: vec![],
            },
            s,
        ),
        arena.alloc(
            E::StructInit {
                struct_name: sym_s,
                fields: vec![(sym_bad, e_var)],
            },
            s,
        ),
        arena.alloc(
            E::If {
                cond: e_cmp,
                then_br: e_i,
                else_br: e_f64,
            },
            s,
        ),
        arena.alloc(
            E::If {
                cond: e_cmp,
                then_br: e_var,
                else_br: e_f64,
            },
            s,
        ),
    ];
    for id in err_nodes {
        assert!(
            check_unit_expr(
                &mut env,
                &arena,
                &ctx,
                id,
                &UnitCheckMode::Synth,
                &mut interner
            )
            .is_err()
        );
    }
}
