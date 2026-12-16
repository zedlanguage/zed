//! Coverage suite for `crates/zed-check/src/tensor/{ops,units,units_entry}.rs`.

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::too_many_lines,
    clippy::cast_possible_truncation,
    clippy::similar_names,
    reason = "integration test assertions"
)]

use zed_check::tensor::{
    E_TENSOR_BINARY_MUL, E_TENSOR_CARRIER_ERROR, E_TENSOR_CROSS_DIM, E_TENSOR_INVALID_DIM,
    E_TENSOR_LEVEL_UNIT_ERROR, E_TENSOR_NONLINEAR_OBLIGATION, E_TENSOR_SHAPE_MISMATCH, EntrywiseOp,
    LevelUnitMap, ScalarScaleOp, ShapeAxis, ShapeError, ShapeProofObligation, ShapeUnifier,
    SizeExpr, TensorCarrier, TensorShape, TensorType, check_tensor_binary_mul_rejected,
    check_tensor_cross, check_tensor_dot, check_tensor_entrywise, check_tensor_inv,
    check_tensor_matmul, check_tensor_neg, check_tensor_norm, check_tensor_scalar_scale,
    check_tensor_solve, shape_error_to_diag,
};
use zed_check::unit_check::UnitCheckEnv;
use zed_domains::DomainRefusal;
use zed_domains::shapes::AffineSize;
use zed_domains::units::Unit;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;

fn sp() -> Span {
    Span::synthetic()
}

fn shape_static(extents: &[usize]) -> TensorShape {
    TensorShape {
        axes: extents
            .iter()
            .map(|&n| ShapeAxis {
                name: None,
                extent: SizeExpr::from_usize(n),
            })
            .collect(),
    }
}

fn map_from(env: &mut UnitCheckEnv, texts: &[&str], interner: &mut Interner) -> LevelUnitMap {
    LevelUnitMap::from_unit_texts(env, texts, None, Some(texts.len()), interner, sp())
        .expect("valid level unit map")
}

#[test]
fn tensor_ops_carriers_errors_and_unit_maps() {
    let mut interner = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut interner).expect("prelude");
    let s = sp();

    for c in [
        TensorCarrier::Int,
        TensorCarrier::Rat,
        TensorCarrier::F64,
        TensorCarrier::F32,
        TensorCarrier::F16,
        TensorCarrier::Bf16,
        TensorCarrier::Complex,
        TensorCarrier::Quat,
        TensorCarrier::Oct,
    ] {
        assert!(!c.as_str().is_empty());
        assert_eq!(
            c.is_non_commutative(),
            matches!(c, TensorCarrier::Quat | TensorCarrier::Oct)
        );
        assert_eq!(
            c.supports_inv_solve(),
            !matches!(c, TensorCarrier::Int | TensorCarrier::Oct)
        );
    }

    assert_eq!(
        shape_error_to_diag(
            ShapeError::NegativeExtent {
                axis: 0,
                value: Int::from(-1_i64)
            },
            s
        )
        .code,
        E_TENSOR_INVALID_DIM
    );
    assert_eq!(
        shape_error_to_diag(ShapeError::CrossDimensionInvalid { actual: "4".into() }, s).code,
        E_TENSOR_CROSS_DIM
    );
    assert_eq!(
        shape_error_to_diag(
            ShapeError::StructuralRefusal {
                obligation: Box::new(ShapeProofObligation {
                    lhs: None,
                    rhs: None,
                    obligation: "n^2 == 9".into(),
                    refusal: DomainRefusal::non_linear("nonlinear"),
                }),
            },
            s
        )
        .code,
        E_TENSOR_NONLINEAR_OBLIGATION
    );
    assert_eq!(
        shape_error_to_diag(
            ShapeError::RankMismatch {
                expected: 1,
                actual: 2,
                context: "test"
            },
            s
        )
        .code,
        E_TENSOR_SHAPE_MISMATCH
    );

    assert!(
        LevelUnitMap::from_unit_texts(&mut env, &["m"], None, Some(2), &mut interner, s).is_err()
    );
    assert!(LevelUnitMap::from_unit_texts(&mut env, &[], None, None, &mut interner, s).is_err());
    assert!(
        LevelUnitMap::from_unit_texts(&mut env, &["degC"], None, Some(1), &mut interner, s)
            .is_err()
    );

    let mut bad_t = TensorType::plain(TensorCarrier::F64, shape_static(&[2]));
    bad_t.level_units.clear();
    assert!(bad_t.validate_level_units(s).is_err());

    let empty_map = LevelUnitMap {
        axis_name: None,
        key_units: Vec::new(),
    };
    assert!(empty_map.is_empty());
    assert!(
        TensorType::with_units(
            TensorCarrier::F64,
            shape_static(&[2]),
            Unit::one(),
            vec![Some(empty_map)],
            s
        )
        .is_err()
    );

    let m2 = map_from(&mut env, &["m", "s"], &mut interner);
    let mut unifier = ShapeUnifier::new();
    let sym_shape = TensorShape {
        axes: vec![ShapeAxis {
            name: None,
            extent: SizeExpr::var(unifier.fresh_var()),
        }],
    };
    assert!(
        TensorType::with_units(
            TensorCarrier::F64,
            sym_shape,
            Unit::one(),
            vec![Some(m2.clone())],
            s
        )
        .is_err()
    );
    assert!(
        TensorType::with_units(
            TensorCarrier::F64,
            shape_static(&[3]),
            Unit::one(),
            vec![Some(m2.clone())],
            s
        )
        .is_err()
    );

    let t_u = TensorType::with_units(
        TensorCarrier::F64,
        shape_static(&[2]),
        env.resolve_unit_text("kg", &mut interner, s).unwrap(),
        vec![Some(m2.clone())],
        s,
    )
    .unwrap();
    assert!(t_u.entry_unit(&[0], &env, s).is_ok());
    assert!(t_u.entry_unit(&[], &env, s).is_err());
    assert!(t_u.entry_unit(&[2], &env, s).is_err());
    let mut short_map_t = TensorType::plain(TensorCarrier::F64, shape_static(&[3]));
    short_map_t.shape.axes[0].extent = SizeExpr::Affine(AffineSize::constant(Int::from(-1_i64)));
    short_map_t.level_units = vec![Some(m2.clone())];
    assert!(short_map_t.entry_unit(&[2], &env, s).is_err());

    assert!(check_tensor_neg(&t_u, s).is_ok());
    let degc = env.resolve_unit_text("degC", &mut interner, s).unwrap();
    let t_pt = TensorType::with_units(TensorCarrier::F64, shape_static(&[2]), degc, vec![None], s)
        .unwrap();
    assert_eq!(
        check_tensor_neg(&t_pt, s).unwrap_err().code,
        E_TENSOR_LEVEL_UNIT_ERROR
    );

    let s_u = env.resolve_unit_text("s", &mut interner, s).unwrap();
    for op in [
        ScalarScaleOp::LeftMul,
        ScalarScaleOp::RightMul,
        ScalarScaleOp::RightDiv,
    ] {
        assert!(check_tensor_scalar_scale(&env, op, &t_u, TensorCarrier::F64, &s_u, s).is_ok());
    }
    assert_eq!(
        check_tensor_scalar_scale(
            &env,
            ScalarScaleOp::LeftMul,
            &t_u,
            TensorCarrier::F32,
            &s_u,
            s
        )
        .unwrap_err()
        .code,
        E_TENSOR_CARRIER_ERROR
    );

    let d1 = check_tensor_binary_mul_rejected(&t_u, &t_u, s);
    assert_eq!(d1.code, E_TENSOR_BINARY_MUL);
    assert_eq!(d1.repairs.len(), 4);
    let t_mat = TensorType::plain(TensorCarrier::F64, shape_static(&[2, 2]));
    assert_eq!(
        check_tensor_binary_mul_rejected(&t_mat, &t_mat, s)
            .repairs
            .len(),
        3
    );

    let m3 = map_from(&mut env, &["m", "m", "m"], &mut interner);
    let v3_a = TensorType::with_units(
        TensorCarrier::F64,
        shape_static(&[3]),
        Unit::one(),
        vec![Some(m3.clone())],
        s,
    )
    .unwrap();
    let v3_b = TensorType::with_units(
        TensorCarrier::F64,
        shape_static(&[3]),
        Unit::one(),
        vec![Some(m3)],
        s,
    )
    .unwrap();
    let v3_plain = TensorType::plain(TensorCarrier::F64, shape_static(&[3]));
    assert!(check_tensor_cross(&mut unifier, &env, &v3_a, &v3_b, &interner, s).is_ok());
    assert!(check_tensor_cross(&mut unifier, &env, &v3_plain, &v3_plain, &interner, s).is_ok());
    let m3_bad = map_from(&mut env, &["m", "s", "m"], &mut interner);
    let v3_bad = TensorType::with_units(
        TensorCarrier::F64,
        shape_static(&[3]),
        Unit::one(),
        vec![Some(m3_bad)],
        s,
    )
    .unwrap();
    assert!(check_tensor_cross(&mut unifier, &env, &v3_bad, &v3_plain, &interner, s).is_err());
    assert!(check_tensor_norm(&env, &v3_a, &interner, s).is_ok());
    assert!(check_tensor_norm(&env, &v3_bad, &interner, s).is_err());

    let inv_m2 = m2.invert(&env, s).unwrap();
    let v2_a = TensorType::with_units(
        TensorCarrier::F64,
        shape_static(&[2]),
        Unit::one(),
        vec![Some(m2.clone())],
        s,
    )
    .unwrap();
    let v2_inv = TensorType::with_units(
        TensorCarrier::F64,
        shape_static(&[2]),
        Unit::one(),
        vec![Some(inv_m2.clone())],
        s,
    )
    .unwrap();
    let v2_plain = TensorType::plain(TensorCarrier::F64, shape_static(&[2]));
    assert!(check_tensor_dot(&mut unifier, &env, &v2_a, &v2_inv, &interner, s).is_ok());
    assert!(check_tensor_dot(&mut unifier, &env, &v2_a, &v2_a, &interner, s).is_err());
    assert!(check_tensor_dot(&mut unifier, &env, &v2_plain, &v2_a, &interner, s).is_err());

    let mat_mapped = TensorType::with_units(
        TensorCarrier::F64,
        shape_static(&[2, 2]),
        Unit::one(),
        vec![Some(m2), Some(inv_m2)],
        s,
    )
    .unwrap();
    assert!(check_tensor_matmul(&mut unifier, &env, &mat_mapped, &v2_a, &interner, s).is_ok());
    assert!(check_tensor_inv(&mut unifier, &env, &mat_mapped, s).is_ok());
    assert!(check_tensor_inv(&mut unifier, &env, &t_mat, s).is_ok());
    assert!(check_tensor_solve(&mut unifier, &env, &mat_mapped, &v2_a, &interner, s).is_ok());
    assert!(check_tensor_solve(&mut unifier, &env, &t_mat, &v2_plain, &interner, s).is_ok());
    let oct_mat = TensorType::plain(TensorCarrier::Oct, shape_static(&[2, 2]));
    assert_eq!(
        check_tensor_inv(&mut unifier, &env, &oct_mat, s)
            .unwrap_err()
            .code,
        E_TENSOR_CARRIER_ERROR
    );

    assert!(
        check_tensor_entrywise(
            &mut unifier,
            &env,
            EntrywiseOp::Add,
            &v2_a,
            &v2_a,
            &interner,
            s
        )
        .is_ok()
    );
    assert!(
        check_tensor_entrywise(
            &mut unifier,
            &env,
            EntrywiseOp::Sub,
            &v2_a,
            &v2_plain,
            &interner,
            s
        )
        .is_err()
    );
    let m_u = env.resolve_unit_text("m", &mut interner, s).unwrap();
    let v2_m =
        TensorType::with_units(TensorCarrier::F64, shape_static(&[2]), m_u, vec![None], s).unwrap();
    assert!(
        check_tensor_entrywise(
            &mut unifier,
            &env,
            EntrywiseOp::Add,
            &v2_m,
            &v2_plain,
            &interner,
            s
        )
        .is_err()
    );
    let m_sv = map_from(&mut env, &["1", "Sv"], &mut interner);
    let m_gy = map_from(&mut env, &["Gy", "1"], &mut interner);
    let m_gy2 = map_from(&mut env, &["1", "Gy"], &mut interner);
    let t_sv = TensorType::with_units(
        TensorCarrier::F64,
        shape_static(&[2, 2]),
        Unit::one(),
        vec![Some(m_sv), None],
        s,
    )
    .unwrap();
    let t_gy = TensorType::with_units(
        TensorCarrier::F64,
        shape_static(&[2, 2]),
        Unit::one(),
        vec![Some(m_gy2), None],
        s,
    )
    .unwrap();
    assert_eq!(
        check_tensor_entrywise(
            &mut unifier,
            &env,
            EntrywiseOp::Add,
            &t_sv,
            &t_gy,
            &interner,
            s
        )
        .unwrap_err()
        .code,
        E_TENSOR_LEVEL_UNIT_ERROR
    );
    let t_gy_shift = TensorType::with_units(
        TensorCarrier::F64,
        shape_static(&[2, 2]),
        Unit::one(),
        vec![Some(m_gy), None],
        s,
    )
    .unwrap();
    assert!(
        check_tensor_entrywise(
            &mut unifier,
            &env,
            EntrywiseOp::Add,
            &t_sv,
            &t_gy_shift,
            &interner,
            s
        )
        .is_err()
    );
}
