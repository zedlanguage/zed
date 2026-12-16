//! Final Slice B1 coverage closure tests for `ad/wire`, `inexact/eval_expr`,
//! and `tensor/{ops,units,units_entry}`.

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::too_many_lines,
    clippy::cast_possible_truncation,
    clippy::similar_names,
    reason = "integration test assertions"
)]

use zed_check::inexact::analyze_unit_precision_with_dead;
use zed_check::tensor::{
    EntrywiseOp, LevelUnitMap, ScalarScaleOp, ShapeAxis, ShapeUnifier, SizeExpr, TensorCarrier,
    TensorShape, TensorType, check_tensor_cross, check_tensor_dot, check_tensor_entrywise,
    check_tensor_inv, check_tensor_matmul, check_tensor_neg, check_tensor_norm,
    check_tensor_scalar_scale, check_tensor_solve,
};
use zed_check::unit_check::{Unit, UnitCheckEnv};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_span::{FileId, Span};
use zed_syntax::ast::{AstArena, Decl, Expr, ExprId, Stmt};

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
fn ad_wire_and_inexact_eval_expr_remaining_branches() {
    let mut interner = Interner::new();
    let src = "sq(x: f64) -> f64 = x * x;\n\
               abs(x: f64) -> f64 = x;\n\
               g(x: f64) -> f64 {\n\
                 a = integral(sq, x);\n\
                 b = anf(sq);\n\
                 c = dnf(sq);\n\
                 d = diff(sq::zir, x);\n\
                 e = abs(x);\n\
                 return e;\n\
               }\n";
    let _ =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);

    let mut interner2 = Interner::new();
    let src2 = "f(x: f64) -> f64 { a = 1.0 + x; if true { return a; } else { return 2.0; } }\n";
    let (parsed, resolved, typed) = check_module_source_with_config(
        FileId(0),
        src2,
        &mut interner2,
        CheckConfig::UNIFORM_BLOCKS,
    );
    let mut dead: FastHashSet<ExprId> = FastHashSet::default();
    for i in 0..parsed.arena.expr_count() {
        dead.insert(ExprId(i as u32));
    }
    let _ = analyze_unit_precision_with_dead(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner2,
        &dead,
    );

    let mut arena2 = AstArena::new();
    let this_e = arena2.alloc_expr(Expr::This, sp());
    let st0 = arena2.alloc_stmt(Stmt::Expr(this_e), sp());
    let blk = arena2.alloc_expr(
        Expr::Block {
            stmts: vec![st0],
            tail: Some(ExprId(9999)),
        },
        sp(),
    );
    let fn_name = interner2.intern("this_fn");
    let d = arena2.alloc_decl(
        Decl::Function {
            local: false,
            name: fn_name,
            params: vec![],
            ret_ty: None,
            body: blk,
            tests: vec![],
        },
        sp(),
    );
    let _ = analyze_unit_precision_with_dead(
        &arena2,
        &[d],
        &resolved,
        &typed,
        &interner2,
        &FastHashSet::default(),
    );
}

#[test]
fn tensor_ops_units_and_entrywise_remaining_branches() {
    let mut interner = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut interner).expect("prelude");
    let s = sp();
    let mut u = ShapeUnifier::new();
    let m = env.resolve_unit_text("m", &mut interner, s).expect("m");
    let deg_c = env
        .resolve_unit_text("degC", &mut interner, s)
        .expect("degC");

    let mk = |c: TensorCarrier, dims: &[usize], leaf: &Unit| {
        TensorType::with_units(
            c,
            shape_static(dims),
            leaf.clone(),
            vec![None; dims.len()],
            s,
        )
        .unwrap()
    };
    let (vf64, vf32, vdeg) = (
        mk(TensorCarrier::F64, &[2], &m),
        mk(TensorCarrier::F32, &[2], &m),
        mk(TensorCarrier::F64, &[2], &deg_c),
    );
    let (v3_f64, v3_f32, v3_deg) = (
        mk(TensorCarrier::F64, &[3], &m),
        mk(TensorCarrier::F32, &[3], &m),
        mk(TensorCarrier::F64, &[3], &deg_c),
    );
    let (m22_f64, m22_f32, m23_f64, m22_deg) = (
        mk(TensorCarrier::F64, &[2, 2], &m),
        mk(TensorCarrier::F32, &[2, 2], &m),
        mk(TensorCarrier::F64, &[2, 3], &m),
        mk(TensorCarrier::F64, &[2, 2], &deg_c),
    );
    let m22_int = TensorType::plain(TensorCarrier::Int, shape_static(&[2, 2]));

    assert!(
        check_tensor_entrywise(&mut u, &env, EntrywiseOp::Add, &vf64, &vf32, &interner, s).is_err()
    );
    assert!(
        check_tensor_entrywise(&mut u, &env, EntrywiseOp::Add, &vf64, &v3_f64, &interner, s)
            .is_err()
    );
    assert!(
        check_tensor_entrywise(
            &mut u,
            &env,
            EntrywiseOp::Add,
            &vf64,
            &m22_f64,
            &interner,
            s
        )
        .is_err()
    );
    assert!(
        check_tensor_entrywise(&mut u, &env, EntrywiseOp::Add, &vf64, &vdeg, &interner, s).is_err()
    );
    assert!(check_tensor_neg(&vf64, s).is_ok());
    assert!(
        check_tensor_scalar_scale(
            &env,
            ScalarScaleOp::LeftMul,
            &vdeg,
            TensorCarrier::F64,
            &m,
            s
        )
        .is_err()
    );
    assert!(
        check_tensor_scalar_scale(
            &env,
            ScalarScaleOp::RightDiv,
            &vf64,
            TensorCarrier::F64,
            &deg_c,
            s
        )
        .is_err()
    );
    assert!(
        check_tensor_matmul(
            &mut u,
            &env,
            &mk(TensorCarrier::F64, &[], &m),
            &m22_f64,
            &interner,
            s
        )
        .is_err()
    );
    assert!(check_tensor_matmul(&mut u, &env, &m22_f64, &m22_f32, &interner, s).is_err());
    assert!(check_tensor_matmul(&mut u, &env, &m23_f64, &m22_f64, &interner, s).is_err());
    assert!(check_tensor_matmul(&mut u, &env, &m22_deg, &m22_f64, &interner, s).is_err());
    assert!(check_tensor_dot(&mut u, &env, &m22_f64, &vf64, &interner, s).is_err());
    assert!(check_tensor_dot(&mut u, &env, &vf64, &vf32, &interner, s).is_err());
    assert!(check_tensor_dot(&mut u, &env, &vf64, &v3_f64, &interner, s).is_err());
    assert!(check_tensor_dot(&mut u, &env, &vdeg, &vf64, &interner, s).is_err());
    assert!(check_tensor_norm(&env, &vdeg, &interner, s).is_err());
    assert!(check_tensor_cross(&mut u, &env, &vf64, &vf64, &interner, s).is_err());
    assert!(check_tensor_cross(&mut u, &env, &v3_f64, &v3_f32, &interner, s).is_err());
    assert!(check_tensor_cross(&mut u, &env, &v3_deg, &v3_f64, &interner, s).is_err());
    assert!(check_tensor_inv(&mut u, &env, &vf64, s).is_err());
    assert!(check_tensor_inv(&mut u, &env, &m23_f64, s).is_err());
    assert!(check_tensor_inv(&mut u, &env, &m22_int, s).is_err());
    assert!(check_tensor_inv(&mut u, &env, &m22_deg, s).is_err());
    assert!(check_tensor_solve(&mut u, &env, &vf64, &vf64, &interner, s).is_err());
    assert!(check_tensor_solve(&mut u, &env, &m23_f64, &vf64, &interner, s).is_err());
    assert!(check_tensor_solve(&mut u, &env, &m22_f64, &v3_f64, &interner, s).is_err());
    assert!(check_tensor_solve(&mut u, &env, &m22_f64, &vf32, &interner, s).is_err());
    assert!(check_tensor_solve(&mut u, &env, &m22_int, &vf64, &interner, s).is_err());
    assert!(check_tensor_solve(&mut u, &env, &m22_deg, &vf64, &interner, s).is_err());

    let m_s = map_from(&mut env, &["m", "s"], &mut interner);
    let m3 = map_from(&mut env, &["m", "m", "m"], &mut interner);
    let v_ms = TensorType::with_units(
        TensorCarrier::F64,
        shape_static(&[2]),
        Unit::one(),
        vec![Some(m_s.clone())],
        s,
    )
    .unwrap();
    let v_plain = TensorType::plain(TensorCarrier::F64, shape_static(&[2]));
    assert!(check_tensor_dot(&mut u, &env, &v_ms, &v_plain, &interner, s).is_err());
    let sym_n = u.fresh_var();
    let sym_shape = TensorShape {
        axes: vec![ShapeAxis {
            name: None,
            extent: SizeExpr::var(sym_n),
        }],
    };
    let v_sym_2 = TensorType {
        carrier: TensorCarrier::F64,
        shape: sym_shape.clone(),
        leaf_unit: Unit::one(),
        level_units: vec![Some(m_s)],
    };
    let v_sym_3 = TensorType {
        carrier: TensorCarrier::F64,
        shape: sym_shape,
        leaf_unit: Unit::one(),
        level_units: vec![Some(m3)],
    };
    assert!(check_tensor_dot(&mut u, &env, &v_sym_2, &v_sym_3, &interner, s).is_err());

    assert!(
        check_tensor_entrywise(
            &mut u,
            &env,
            EntrywiseOp::Add,
            &v_plain,
            &v_ms,
            &interner,
            s
        )
        .is_err()
    );
    let l_pick = map_from(&mut env, &["m", "1"], &mut interner);
    let r_pick = map_from(&mut env, &["1", "1/m"], &mut interner);
    let t_pick_l = TensorType::with_units(
        TensorCarrier::F64,
        shape_static(&[2]),
        Unit::one(),
        vec![Some(l_pick)],
        s,
    )
    .unwrap();
    let t_pick_r = TensorType::with_units(
        TensorCarrier::F64,
        shape_static(&[2]),
        m,
        vec![Some(r_pick)],
        s,
    )
    .unwrap();
    assert!(
        check_tensor_entrywise(
            &mut u,
            &env,
            EntrywiseOp::Add,
            &t_pick_l,
            &t_pick_r,
            &interner,
            s
        )
        .is_ok()
    );
    let sv_map = map_from(&mut env, &["m", "Sv"], &mut interner);
    let gy_map = map_from(&mut env, &["m", "Gy"], &mut interner);
    let t_sv = TensorType::with_units(
        TensorCarrier::F64,
        shape_static(&[2]),
        Unit::one(),
        vec![Some(sv_map)],
        s,
    )
    .unwrap();
    let t_gy = TensorType::with_units(
        TensorCarrier::F64,
        shape_static(&[2]),
        Unit::one(),
        vec![Some(gy_map)],
        s,
    )
    .unwrap();
    assert!(
        check_tensor_entrywise(&mut u, &env, EntrywiseOp::Add, &t_sv, &t_gy, &interner, s).is_err()
    );
}
