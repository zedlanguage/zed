//! Exhaustive error-path and edge-case matrix for `zed-check::tensor::{ops, units}`
//! (`R6-02a/tensor-shape`, `design/04-05 §8.4`).

#![forbid(unsafe_code)]

use zed_check::tensor::{
    AffineSize, E_TENSOR_LEVEL_UNIT_ERROR, EntrywiseOp, LevelUnitMap, ScalarScaleOp, ShapeAxis,
    ShapeUnifier, SizeExpr, TensorCarrier, TensorShape, TensorType, check_ast_tensor_shapes,
    check_tensor_cross, check_tensor_dot, check_tensor_entrywise, check_tensor_inv,
    check_tensor_matmul, check_tensor_neg, check_tensor_norm, check_tensor_scalar_scale,
    check_tensor_solve,
};
use zed_check::unit_check::{Unit, UnitCheckEnv};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{FileId, Span};
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn mk_env() -> Result<(UnitCheckEnv, Interner), Box<dyn std::error::Error>> {
    let mut int = Interner::new();
    let env = UnitCheckEnv::with_prelude(&mut int)?;
    Ok((env, int))
}

#[test]
fn tensor_ops_and_units_error_path_matrix() -> TestRes {
    let (mut env, mut int) = mk_env()?;
    let sp = Span::synthetic();
    let mut unif = ShapeUnifier::new();

    let v2_f64 = TensorType::plain(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(2)),
    );
    let v2_f32 = TensorType::plain(
        TensorCarrier::F32,
        TensorShape::vector(SizeExpr::from_usize(2)),
    );
    let v3_f64 = TensorType::plain(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(3)),
    );
    let m22_f64 = TensorType::plain(
        TensorCarrier::F64,
        TensorShape::matrix(SizeExpr::from_usize(2), SizeExpr::from_usize(2)),
    );
    let m22_f32 = TensorType::plain(
        TensorCarrier::F32,
        TensorShape::matrix(SizeExpr::from_usize(2), SizeExpr::from_usize(2)),
    );

    // Malformed TensorType (level_units.len() != shape.rank()) to exercise validate_level_units? on every op:
    let bad_lvl = TensorType {
        carrier: TensorCarrier::F64,
        shape: TensorShape::vector(SizeExpr::from_usize(2)),
        leaf_unit: Unit::one(),
        level_units: Vec::new(),
    };
    let bad_lvl_m22 = TensorType {
        carrier: TensorCarrier::F64,
        shape: TensorShape::matrix(SizeExpr::from_usize(2), SizeExpr::from_usize(2)),
        leaf_unit: Unit::one(),
        level_units: vec![None],
    };

    // Affine point unit `degC` triggers `eval_unit_op` errors on Mul/Div/Sqrt:
    let deg_c = env
        .resolve_unit_text("degC", &mut int, sp)
        .map_err(|d| d.headline)?;
    let deg_vec2 = TensorType {
        carrier: TensorCarrier::F64,
        shape: TensorShape::vector(SizeExpr::from_usize(2)),
        leaf_unit: deg_c.clone(),
        level_units: vec![None],
    };
    let deg_m22 = TensorType {
        carrier: TensorCarrier::F64,
        shape: TensorShape::matrix(SizeExpr::from_usize(2), SizeExpr::from_usize(2)),
        leaf_unit: deg_c.clone(),
        level_units: vec![None, None],
    };
    let deg_map2 = LevelUnitMap {
        axis_name: None,
        key_units: vec![deg_c.clone(), deg_c.clone()],
    };
    let deg_map_m22 = TensorType::with_units(
        TensorCarrier::F64,
        TensorShape::matrix(SizeExpr::from_usize(2), SizeExpr::from_usize(2)),
        Unit::one(),
        vec![Some(deg_map2.clone()), Some(deg_map2.clone())],
        sp,
    )
    .map_err(|d| d.headline)?;
    let deg_map_v3 = TensorType::with_units(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(3)),
        Unit::one(),
        vec![Some(LevelUnitMap {
            axis_name: None,
            key_units: vec![deg_c.clone(), deg_c.clone(), deg_c.clone()],
        })],
        sp,
    )
    .map_err(|d| d.headline)?;
    let hetero_v3 = TensorType::with_units(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(3)),
        Unit::one(),
        vec![Some(
            LevelUnitMap::from_unit_texts(&mut env, &["m", "s", "kg"], None, Some(3), &mut int, sp)
                .map_err(|d| d.headline)?,
        )],
        sp,
    )
    .map_err(|d| d.headline)?;
    let hetero_v2 = TensorType::with_units(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(2)),
        Unit::one(),
        vec![Some(
            LevelUnitMap::from_unit_texts(&mut env, &["m", "s"], None, Some(2), &mut int, sp)
                .map_err(|d| d.headline)?,
        )],
        sp,
    )
    .map_err(|d| d.headline)?;
    let neg_t = TensorType {
        carrier: TensorCarrier::F64,
        shape: TensorShape {
            axes: vec![ShapeAxis::unnamed(SizeExpr::Affine(AffineSize::constant(
                Int::from(-2),
            )))],
        },
        leaf_unit: Unit::one(),
        level_units: vec![None],
    };

    // Negative static extent on entry_unit hits static_usize negative branch:
    assert_eq!(
        neg_t.entry_unit(&[0], &env, sp).map_err(|d| d.headline)?,
        Unit::one()
    );

    // 1. entrywise errors: carrier mismatch, lhs/rhs validate_level_units, unit_mul/div with degC:
    assert!(
        check_tensor_entrywise(
            &mut unif,
            &env,
            EntrywiseOp::Add,
            &v2_f64,
            &v2_f32,
            &int,
            sp
        )
        .is_err()
    );
    assert!(
        check_tensor_entrywise(
            &mut unif,
            &env,
            EntrywiseOp::Add,
            &bad_lvl,
            &v2_f64,
            &int,
            sp
        )
        .is_err()
    );
    assert!(
        check_tensor_entrywise(
            &mut unif,
            &env,
            EntrywiseOp::Add,
            &v2_f64,
            &bad_lvl,
            &int,
            sp
        )
        .is_err()
    );
    assert!(
        check_tensor_entrywise(
            &mut unif,
            &env,
            EntrywiseOp::Add,
            &deg_vec2,
            &deg_vec2,
            &int,
            sp
        )
        .is_err()
    );
    assert!(
        check_tensor_entrywise(
            &mut unif,
            &env,
            EntrywiseOp::Add,
            &v2_f64,
            &deg_vec2,
            &int,
            sp
        )
        .is_err()
    );
    let deg_lvl_v2 = TensorType::with_units(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(2)),
        Unit::one(),
        vec![Some(deg_map2.clone())],
        sp,
    )
    .map_err(|d| d.headline)?;
    assert!(
        check_tensor_entrywise(
            &mut unif,
            &env,
            EntrywiseOp::Add,
            &deg_lvl_v2,
            &v2_f64,
            &int,
            sp
        )
        .is_err()
    );
    assert!(
        check_tensor_entrywise(
            &mut unif,
            &env,
            EntrywiseOp::Add,
            &v2_f64,
            &deg_lvl_v2,
            &int,
            sp
        )
        .is_err()
    );

    // 2. neg & scalar_scale errors:
    assert!(check_tensor_neg(&bad_lvl, sp).is_err());
    assert!(
        check_tensor_scalar_scale(
            &env,
            ScalarScaleOp::LeftMul,
            &v2_f64,
            TensorCarrier::F32,
            &Unit::one(),
            sp
        )
        .is_err()
    );
    assert!(
        check_tensor_scalar_scale(
            &env,
            ScalarScaleOp::LeftMul,
            &neg_t,
            TensorCarrier::F64,
            &Unit::one(),
            sp
        )
        .is_err()
    );
    assert!(
        check_tensor_scalar_scale(
            &env,
            ScalarScaleOp::LeftMul,
            &bad_lvl,
            TensorCarrier::F64,
            &Unit::one(),
            sp
        )
        .is_err()
    );
    assert!(
        check_tensor_scalar_scale(
            &env,
            ScalarScaleOp::RightMul,
            &v2_f64,
            TensorCarrier::F64,
            &deg_c,
            sp
        )
        .is_err()
    );
    assert!(
        check_tensor_scalar_scale(
            &env,
            ScalarScaleOp::RightDiv,
            &v2_f64,
            TensorCarrier::F64,
            &deg_c,
            sp
        )
        .is_err()
    );

    // 3. matmul errors (carrier, lhs/rhs validate, contracted units, degC leaf/contracted mul):
    assert!(check_tensor_matmul(&mut unif, &env, &v2_f64, &v2_f32, &int, sp).is_err());
    assert!(check_tensor_matmul(&mut unif, &env, &bad_lvl, &v2_f64, &int, sp).is_err());
    assert!(check_tensor_matmul(&mut unif, &env, &v2_f64, &bad_lvl, &int, sp).is_err());
    assert!(check_tensor_matmul(&mut unif, &env, &deg_vec2, &v2_f64, &int, sp).is_err());
    assert!(check_tensor_matmul(&mut unif, &env, &deg_lvl_v2, &deg_lvl_v2, &int, sp).is_err());
    assert!(check_tensor_matmul(&mut unif, &env, &v2_f64, &deg_lvl_v2, &int, sp).is_err());

    // 4. dot errors (carrier, lhs/rhs validate, contracted units, degC leaf/axis mul):
    assert!(check_tensor_dot(&mut unif, &env, &v2_f64, &v2_f32, &int, sp).is_err());
    assert!(check_tensor_dot(&mut unif, &env, &bad_lvl, &v2_f64, &int, sp).is_err());
    assert!(check_tensor_dot(&mut unif, &env, &v2_f64, &bad_lvl, &int, sp).is_err());
    assert!(check_tensor_dot(&mut unif, &env, &deg_vec2, &v2_f64, &int, sp).is_err());
    assert!(check_tensor_dot(&mut unif, &env, &v2_f64, &deg_lvl_v2, &int, sp).is_err());
    assert!(check_tensor_dot(&mut unif, &env, &hetero_v2, &v2_f64, &int, sp).is_err());

    // 5. norm errors (validate, shape, hetero level map, degC entry/sq/sqrt):
    assert!(check_tensor_norm(&env, &bad_lvl, &int, sp).is_err());
    assert!(check_tensor_norm(&env, &neg_t, &int, sp).is_err());
    assert!(check_tensor_norm(&env, &hetero_v2, &int, sp).is_err());
    assert!(check_tensor_norm(&env, &deg_vec2, &int, sp).is_err());
    assert!(check_tensor_norm(&env, &deg_lvl_v2, &int, sp).is_err());

    // 6. cross errors (carrier, lhs/rhs validate, lhs/rhs hetero map, degC leaf/level mul):
    assert!(check_tensor_cross(&mut unif, &env, &v3_f64, &v2_f32, &int, sp).is_err());
    assert!(check_tensor_cross(&mut unif, &env, &bad_lvl, &v3_f64, &int, sp).is_err());
    assert!(check_tensor_cross(&mut unif, &env, &v3_f64, &bad_lvl, &int, sp).is_err());
    assert!(check_tensor_cross(&mut unif, &env, &hetero_v3, &v3_f64, &int, sp).is_err());
    assert!(check_tensor_cross(&mut unif, &env, &v3_f64, &hetero_v3, &int, sp).is_err());
    assert!(check_tensor_cross(&mut unif, &env, &deg_map_v3, &v3_f64, &int, sp).is_err());
    assert!(check_tensor_cross(&mut unif, &env, &v3_f64, &deg_map_v3, &int, sp).is_err());
    let deg_v3 = TensorType {
        carrier: TensorCarrier::F64,
        shape: TensorShape::vector(SizeExpr::from_usize(3)),
        leaf_unit: deg_c,
        level_units: vec![None],
    };
    assert!(check_tensor_cross(&mut unif, &env, &deg_v3, &v3_f64, &int, sp).is_err());

    // 7. inv errors (validate, degC leaf div, degC level invert):
    assert!(check_tensor_inv(&mut unif, &env, &bad_lvl_m22, sp).is_err());
    assert!(check_tensor_inv(&mut unif, &env, &deg_m22, sp).is_err());
    assert!(check_tensor_inv(&mut unif, &env, &deg_map_m22, sp).is_err());

    // 8. solve errors (carrier, a/b validate, degC leaf div, row invert, row factor, col invert):
    assert!(check_tensor_solve(&mut unif, &env, &m22_f64, &m22_f32, &int, sp).is_err());
    assert!(check_tensor_solve(&mut unif, &env, &bad_lvl_m22, &v2_f64, &int, sp).is_err());
    assert!(check_tensor_solve(&mut unif, &env, &m22_f64, &bad_lvl, &int, sp).is_err());
    assert!(check_tensor_solve(&mut unif, &env, &deg_m22, &v2_f64, &int, sp).is_err());
    assert!(check_tensor_solve(&mut unif, &env, &deg_map_m22, &v2_f64, &int, sp).is_err());
    let deg_col_m22 = TensorType::with_units(
        TensorCarrier::F64,
        TensorShape::matrix(SizeExpr::from_usize(2), SizeExpr::from_usize(2)),
        Unit::one(),
        vec![None, Some(deg_map2)],
        sp,
    )
    .map_err(|d| d.headline)?;
    assert!(check_tensor_solve(&mut unif, &env, &deg_col_m22, &v2_f64, &int, sp).is_err());
    assert!(check_tensor_solve(&mut unif, &env, &m22_f64, &hetero_v2, &int, sp).is_err());
    assert!(check_tensor_solve(&mut unif, &env, &m22_f64, &deg_lvl_v2, &int, sp).is_err());

    // Also test `deg_lvl_v2` entry_unit error (unit_mul with degC) and empty level-unit map on [f64; 0]:
    assert!(deg_lvl_v2.entry_unit(&[0], &env, sp).is_err());
    let zero_empty_map = TensorType {
        carrier: TensorCarrier::F64,
        shape: TensorShape::vector(SizeExpr::from_usize(0)),
        leaf_unit: Unit::one(),
        level_units: vec![Some(LevelUnitMap {
            axis_name: None,
            key_units: Vec::new(),
        })],
    };
    assert!(zero_empty_map.validate_level_units(sp).is_err());
    assert!(
        check_tensor_entrywise(
            &mut unif,
            &env,
            EntrywiseOp::Add,
            &zero_empty_map,
            &zero_empty_map,
            &int,
            sp,
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn round2_semantic_unit_kinds_and_neg_point_log() -> TestRes {
    let (mut env, mut int) = mk_env()?;
    let sp = Span::synthetic();
    let mut unif = ShapeUnifier::new();

    // 2a. Semantic unit kind mismatches must NOT be erased by division against key 0:
    for (lhs_u, rhs_u) in [
        (["m", "Sv"], ["m", "Gy"]),
        (["s", "Bq"], ["s", "Hz"]),
        (["m", "N*m #torque"], ["m", "J"]),
    ] {
        let lm = LevelUnitMap::from_unit_texts(&mut env, &lhs_u, None, Some(2), &mut int, sp)
            .map_err(|d| d.headline)?;
        let rm = LevelUnitMap::from_unit_texts(&mut env, &rhs_u, None, Some(2), &mut int, sp)
            .map_err(|d| d.headline)?;
        let lt = TensorType::with_units(
            TensorCarrier::F64,
            TensorShape::vector(SizeExpr::from_usize(2)),
            Unit::one(),
            vec![Some(lm)],
            sp,
        )
        .map_err(|d| d.headline)?;
        let rt = TensorType::with_units(
            TensorCarrier::F64,
            TensorShape::vector(SizeExpr::from_usize(2)),
            Unit::one(),
            vec![Some(rm)],
            sp,
        )
        .map_err(|d| d.headline)?;
        let err = check_tensor_entrywise(&mut unif, &env, EntrywiseOp::Add, &lt, &rt, &int, sp)
            .err()
            .ok_or("expected semantic unit kind mismatch")?;
        assert_eq!(err.code.0, E_TENSOR_LEVEL_UNIT_ERROR);
        // Same-kind addition succeeds:
        assert!(
            check_tensor_entrywise(&mut unif, &env, EntrywiseOp::Add, &lt, &lt, &int, sp).is_ok()
        );
    }

    // Multi-axis kind mismatch: ["1", "m"] x ["m", "Sv"] vs ["1", "m"] x ["m", "Gy"],
    // ["m", "1"] x ["m", "Sv"] vs ["m", "1"] x ["m", "Gy"], and refactored leaf=m * ["1/m", "1"]:
    let a_1m = LevelUnitMap::from_unit_texts(&mut env, &["1", "m"], None, Some(2), &mut int, sp)
        .map_err(|d| d.headline)?;
    let a_m1 = LevelUnitMap::from_unit_texts(&mut env, &["m", "1"], None, Some(2), &mut int, sp)
        .map_err(|d| d.headline)?;
    let a_inv = LevelUnitMap::from_unit_texts(&mut env, &["1/m", "1"], None, Some(2), &mut int, sp)
        .map_err(|d| d.headline)?;
    let b_sv = LevelUnitMap::from_unit_texts(&mut env, &["m", "Sv"], None, Some(2), &mut int, sp)
        .map_err(|d| d.headline)?;
    let b_gy = LevelUnitMap::from_unit_texts(&mut env, &["m", "Gy"], None, Some(2), &mut int, sp)
        .map_err(|d| d.headline)?;
    let u_m = env
        .resolve_unit_text("m", &mut int, sp)
        .map_err(|d| d.headline)?;
    let s22 = TensorShape::matrix(SizeExpr::from_usize(2), SizeExpr::from_usize(2));

    let t_1m_sv = TensorType::with_units(
        TensorCarrier::F64,
        s22.clone(),
        Unit::one(),
        vec![Some(a_1m.clone()), Some(b_sv.clone())],
        sp,
    )
    .map_err(|d| d.headline)?;
    let t_1m_gy = TensorType::with_units(
        TensorCarrier::F64,
        s22.clone(),
        Unit::one(),
        vec![Some(a_1m), Some(b_gy.clone())],
        sp,
    )
    .map_err(|d| d.headline)?;
    let t_m1_sv = TensorType::with_units(
        TensorCarrier::F64,
        s22.clone(),
        Unit::one(),
        vec![Some(a_m1.clone()), Some(b_sv)],
        sp,
    )
    .map_err(|d| d.headline)?;
    let t_m1_gy = TensorType::with_units(
        TensorCarrier::F64,
        s22.clone(),
        Unit::one(),
        vec![Some(a_m1), Some(b_gy.clone())],
        sp,
    )
    .map_err(|d| d.headline)?;
    let t_ref_gy = TensorType::with_units(
        TensorCarrier::F64,
        s22,
        u_m.clone(),
        vec![Some(a_inv), Some(b_gy)],
        sp,
    )
    .map_err(|d| d.headline)?;

    assert!(
        check_tensor_entrywise(
            &mut unif,
            &env,
            EntrywiseOp::Add,
            &t_1m_sv,
            &t_1m_gy,
            &int,
            sp
        )
        .is_err()
    );
    assert!(
        check_tensor_entrywise(
            &mut unif,
            &env,
            EntrywiseOp::Add,
            &t_m1_sv,
            &t_m1_gy,
            &int,
            sp
        )
        .is_err()
    );
    assert!(
        check_tensor_entrywise(
            &mut unif,
            &env,
            EntrywiseOp::Add,
            &t_1m_sv,
            &t_ref_gy,
            &int,
            sp
        )
        .is_err()
    );

    // Equivalent factorization (leaf=1, ["m", "m"]) vs (leaf=m, None) still accepted:
    let mm = LevelUnitMap::from_unit_texts(&mut env, &["m", "m"], None, Some(2), &mut int, sp)
        .map_err(|d| d.headline)?;
    let eq_l = TensorType::with_units(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(2)),
        Unit::one(),
        vec![Some(mm)],
        sp,
    )
    .map_err(|d| d.headline)?;
    let eq_r = TensorType::with_units(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(2)),
        u_m.clone(),
        vec![None],
        sp,
    )
    .map_err(|d| d.headline)?;
    assert!(
        check_tensor_entrywise(&mut unif, &env, EntrywiseOp::Add, &eq_l, &eq_r, &int, sp).is_ok()
    );
    // Plain (None, None) entrywise + differing neutral-pick indices passing (`picks_r != picks_l`):
    let plain2 = TensorType::plain(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(2)),
    );
    assert!(
        check_tensor_entrywise(
            &mut unif,
            &env,
            EntrywiseOp::Add,
            &plain2,
            &plain2,
            &int,
            sp
        )
        .is_ok()
    );
    let b_ms = LevelUnitMap::from_unit_texts(&mut env, &["m", "s"], None, Some(2), &mut int, sp)
        .map_err(|d| d.headline)?;
    let a_1m_ok = LevelUnitMap::from_unit_texts(&mut env, &["1", "m"], None, Some(2), &mut int, sp)
        .map_err(|d| d.headline)?;
    let a_inv_ok =
        LevelUnitMap::from_unit_texts(&mut env, &["1/m", "1"], None, Some(2), &mut int, sp)
            .map_err(|d| d.headline)?;
    let s22_ok = TensorShape::matrix(SizeExpr::from_usize(2), SizeExpr::from_usize(2));
    let ref_l = TensorType::with_units(
        TensorCarrier::F64,
        s22_ok.clone(),
        Unit::one(),
        vec![Some(a_1m_ok), Some(b_ms.clone())],
        sp,
    )
    .map_err(|d| d.headline)?;
    let ref_r = TensorType::with_units(
        TensorCarrier::F64,
        s22_ok,
        u_m.clone(),
        vec![Some(a_inv_ok), Some(b_ms)],
        sp,
    )
    .map_err(|d| d.headline)?;
    assert!(
        check_tensor_entrywise(&mut unif, &env, EntrywiseOp::Add, &ref_l, &ref_r, &int, sp).is_ok()
    );

    // 2b. check_tensor_neg rejects affine point (°C) and log (log(m)) units, accepts linear m:
    let deg_c = env
        .resolve_unit_text("degC", &mut int, sp)
        .map_err(|d| d.headline)?;
    let log_m = env
        .resolve_unit_text("log(m)", &mut int, sp)
        .map_err(|d| d.headline)?;
    let neg_c = TensorType::with_units(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(2)),
        deg_c.clone(),
        vec![None],
        sp,
    )
    .map_err(|d| d.headline)?;
    let neg_log = TensorType::with_units(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(2)),
        log_m,
        vec![None],
        sp,
    )
    .map_err(|d| d.headline)?;
    let neg_lvl_c = TensorType {
        carrier: TensorCarrier::F64,
        shape: TensorShape::vector(SizeExpr::from_usize(2)),
        leaf_unit: Unit::one(),
        level_units: vec![Some(LevelUnitMap {
            axis_name: None,
            key_units: vec![deg_c.clone(), deg_c],
        })],
    };
    let neg_m = TensorType::with_units(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(2)),
        u_m,
        vec![None],
        sp,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(
        check_tensor_neg(&neg_c, sp).err().ok_or("neg °C")?.code.0,
        E_TENSOR_LEVEL_UNIT_ERROR
    );
    assert_eq!(
        check_tensor_neg(&neg_log, sp)
            .err()
            .ok_or("neg log(m)")?
            .code
            .0,
        E_TENSOR_LEVEL_UNIT_ERROR
    );
    assert_eq!(
        check_tensor_neg(&neg_lvl_c, sp)
            .err()
            .ok_or("neg lvl °C")?
            .code
            .0,
        E_TENSOR_LEVEL_UNIT_ERROR
    );
    assert!(check_tensor_neg(&neg_m, sp).is_ok());
    Ok(())
}

#[test]
fn round2_ast_bridge_finite_domain_and_malformed_units_facets() -> TestRes {
    let (mut env, mut int) = mk_env()?;

    let rejected_cases = [
        r#"type T = (int[0..] with units(["m"])) -> f64;"#,
        r#"type T = (int[n..=1] with units(["m"])) -> f64;"#,
        r#"type T = (int[2..<0] with units(["m"])) -> f64;"#,
        r#"type T = (int[0..<0] with units(["m"])) -> f64;"#,
        r#"type T = ((int, int) with units(["m", "m/s", "kg", "kg m/s"])) -> f64;"#,
        r#"type T = (f64 with units(["m"])) -> f64;"#,
        r#"type T = ([f64] with units(["m"])) -> f64;"#,
        r#"type T = ((int | f64) with units(["m", "s"])) -> f64;"#,
        r#"type T = (int[0..<2] with units([42])) -> f64;"#,
        r#"type T = (int[0..<2] with units(["m"], ["s"])) -> f64;"#,
        r#"type T = (int[0..<2] with units()) -> f64;"#,
    ];
    for (idx, src) in rejected_cases.iter().enumerate() {
        let parsed = parse_module(FileId(100 + idx as u32), src, &mut int);
        assert!(
            parsed.errors.is_empty(),
            "parse error on {src}: {:?}",
            parsed.errors
        );
        let rep = check_ast_tensor_shapes(&mut env, &parsed.arena, &parsed.top_decls, &mut int);
        assert!(
            rep.diagnostics
                .iter()
                .any(|d| d.code.0 == E_TENSOR_LEVEL_UNIT_ERROR),
            "expected E_TENSOR_LEVEL_UNIT_ERROR on `{src}`, got {:?}",
            rep.diagnostics
        );
    }

    let accepted_cases = [
        r#"type T = ((int[0..<2], int[0..<2]) with units(["m", "m/s", "kg", "kg m/s"])) -> f64;"#,
        r#"type T = (bool with units(["m", "s"])) -> f64;"#,
        r#"type T = ((#a | #b) with units(["m", "s"])) -> f64;"#,
        r#"type T = (#a with units(["m"])) -> f64;"#,
        r#"type T = ((Body, Qty) with units(["m", "s"])) -> f64;"#,
        r#"type T = (foo.Body with units(["m", "s"])) -> f64;"#,
        r#"type T = (int[0..<2] with units("m")) -> f64;"#,
        r#"type T = (int[0..<2] with units("m", "s")) -> f64;"#,
    ];
    for (idx, src) in accepted_cases.iter().enumerate() {
        let parsed = parse_module(FileId(200 + idx as u32), src, &mut int);
        assert!(
            parsed.errors.is_empty(),
            "parse error on {src}: {:?}",
            parsed.errors
        );
        let rep = check_ast_tensor_shapes(&mut env, &parsed.arena, &parsed.top_decls, &mut int);
        assert!(
            rep.diagnostics.is_empty(),
            "expected 0 diagnostics on `{src}`, got {:?}",
            rep.diagnostics
        );
    }
    Ok(())
}
