//! End-to-end integration, invariant morphism subtyping, per-level unit maps,
//! tensor/linear-algebra ops, AST bridge, and 4-way differential parity tests
//! for `R6-02a/tensor-shape` (`design/04-05 §8.4`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::tensor::{
    AstTensorCheckReport, E_TENSOR_BINARY_MUL, E_TENSOR_CARRIER_ERROR, E_TENSOR_CROSS_DIM,
    E_TENSOR_INVALID_DIM, E_TENSOR_LEVEL_UNIT_ERROR, E_TENSOR_NONLINEAR_OBLIGATION,
    E_TENSOR_SHAPE_MISMATCH, EntrywiseOp, LevelUnitMap, ScalarScaleOp, ShapeError, ShapeUnifier,
    SizeExpr, SizeVarScope, TensorCarrier, TensorShape, TensorType, check_ast_tensor_shapes,
    check_tensor_binary_mul_rejected, check_tensor_cross, check_tensor_dot, check_tensor_entrywise,
    check_tensor_inv, check_tensor_matmul, check_tensor_neg, check_tensor_norm,
    check_tensor_scalar_scale, check_tensor_solve, lower_shape_dim_expr, lower_shape_dims,
    shape_error_to_diag, shape_to_morphism_type_id,
};
use zed_check::unit_check::{Unit, UnitCheckEnv};
use zed_check::{check_module_source, ty_lower};
use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{FileId, Span};
use zed_syntax::parse_module;
use zed_types::{TypeNode, is_subtype};

type TestRes = Result<(), Box<dyn Error>>;

fn mk_unit_env() -> Result<(UnitCheckEnv, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let env = UnitCheckEnv::with_prelude(&mut interner)?;
    Ok((env, interner))
}

#[test]
fn dependent_shape_lowering_and_exact_invariant_morphism_subtyping() -> TestRes {
    let mut int = Interner::new();
    let src = r#"
type Rgb = [f32; 3];
type Quad = [f32; 4];
type Batch = [f32; n: _, h: 224, w: 224, c: 3] with layout(n, h, w, c);
type Empty = [f64; 0];
type Small3 = [int[0..=10]; 3];
type Wide3 = [int; 3];
type Mat23 = [f64; 2, 3];
type Mat24 = [f64; 2, 4];
type DynArr = [f64];
f_rgb(x: Rgb) -> Rgb = x;
f_quad(x: Quad) -> Quad = x;
f_batch(x: Batch) -> Batch = x;
f_empty(x: Empty) -> Empty = x;
f_small3(x: Small3) -> Small3 = x;
f_wide3(x: Wide3) -> Wide3 = x;
f_mat23(x: Mat23) -> Mat23 = x;
f_mat24(x: Mat24) -> Mat24 = x;
f_dyn(x: DynArr) -> DynArr = x;
"#;
    let (parsed, resolved, mut typed) = check_module_source(FileId(0), src, &mut int);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    assert!(
        typed.diags.is_empty(),
        "unexpected type diagnostics: {:?}",
        typed.diags.as_slice()
    );

    let find_fn_ret = |name: &str| -> Result<zed_types::TypeId, Box<dyn Error>> {
        let sym = int.get(name).ok_or("missing sym")?;
        for (def_id, info) in resolved.defs.iter_enumerated() {
            if info.name == sym
                && let Some(&tid) = typed.def_types.get(def_id)
                && let Some(TypeNode::Fn { ret, .. }) = typed.arena.get(tid)
            {
                return Ok(*ret);
            }
        }
        Err(format!("missing fn {name}").into())
    };

    let rgb = find_fn_ret("f_rgb")?;
    let quad = find_fn_ret("f_quad")?;
    let batch = find_fn_ret("f_batch")?;
    let empty = find_fn_ret("f_empty")?;
    let small3 = find_fn_ret("f_small3")?;
    let wide3 = find_fn_ret("f_wide3")?;
    let mat23 = find_fn_ret("f_mat23")?;
    let mat24 = find_fn_ret("f_mat24")?;
    let dyn_arr = find_fn_ret("f_dyn")?;

    // `[f32; 3]` desugars to exact total morphism `int[0..<3] -> f32` (guarantee == permission, finite = true):
    assert!(matches!(
        typed.arena.get(rgb),
        Some(TypeNode::Morphism {
            guarantee,
            permission,
            finite: true,
            ..
        }) if guarantee == permission
    ));
    // `[f64]` without `; dims` remains ordinary `TypeNode::Array`:
    assert!(matches!(
        typed.arena.get(dyn_arr),
        Some(TypeNode::Array { .. })
    ));
    // `[f64; 0]` has empty key domain `never -> f64`:
    assert!(matches!(
        typed.arena.get(empty),
        Some(TypeNode::Morphism { guarantee, permission, finite: true, .. })
            if *guarantee == typed.arena.never && *permission == typed.arena.never
    ));
    // 4-level `[f32; n: _, h: 224, w: 224, c: 3]` nests 4 exact morphisms:
    let mut cur = batch;
    for _ in 0..4 {
        let Some(TypeNode::Morphism {
            val, finite: true, ..
        }) = typed.arena.get(cur)
        else {
            return Err("expected 4 nested finite morphisms for Batch".into());
        };
        cur = *val;
    }
    assert_eq!(cur, typed.arena.f32_ty);

    // Exact morphism domains are INVARIANT under subtyping (no silent inner joins!):
    assert!(!is_subtype(&typed.arena, rgb, quad)?);
    assert!(!is_subtype(&typed.arena, quad, rgb)?);
    assert!(!is_subtype(&typed.arena, mat23, mat24)?);
    assert!(!is_subtype(&typed.arena, mat24, mat23)?);
    // Covariant value type on matching exact domain `[int[0..=10]; 3] <: [int; 3]`:
    assert!(is_subtype(&typed.arena, small3, wide3)?);
    assert!(!is_subtype(&typed.arena, wide3, small3)?);

    // Negative / non-integer dimensions rejected in ty_lower with E_TENSOR_INVALID_DIM:
    let bad_src = r#"
b1(x: [f64; -3]) -> int = 0;
b2(x: [f64; "bad"]) -> int = 0;
b3(x: [f64; !1]) -> int = 0;
b4(x: [f64; 4 div 0]) -> int = 0;
b5(x: [f64; 4 mod 2]) -> int = 0;
"#;
    let (_p_bad, _r_bad, t_bad) = check_module_source(FileId(1), bad_src, &mut int);
    assert_eq!(
        t_bad.diags.as_slice().len(),
        5,
        "diags: {:?}",
        t_bad.diags.as_slice()
    );
    assert!(
        t_bad
            .diags
            .as_slice()
            .iter()
            .all(|d| d.code.0 == E_TENSOR_INVALID_DIM)
    );

    // Direct lowering of affine, nonlinear, pow, intdiv, named dims, and SizeVarScope lookup:
    let expr_src = "type T = [f64; n: m + 2, k: 2 * m, p: m * r, q: 2 ^ 3, d: 9 div 2, nd: m div r, np: m ^ r, neg_nl: -(m * r)];";
    let p_ex = parse_module(FileId(2), expr_src, &mut int);
    assert!(p_ex.errors.is_empty(), "parse errors: {:?}", p_ex.errors);
    let mut unif = ShapeUnifier::new();
    let mut scope = SizeVarScope::new();
    let alias_ty = match p_ex.arena.decl(p_ex.top_decls[0]) {
        Some(zed_syntax::ast::Decl::TypeAlias { ty, .. }) => *ty,
        _ => return Err("expected TypeAlias".into()),
    };
    let dims = p_ex.arena.array_type_dims(alias_ty).ok_or("missing dims")?;
    let shape = lower_shape_dims(dims, &p_ex.arena, &int, &mut unif, &mut scope)
        .map_err(|ds| format!("{ds:?}"))?;
    assert_eq!(shape.rank(), 8);
    assert_eq!(shape.axes[3].extent.as_const(), Some(&Int::from(8))); // 2 ^ 3
    assert_eq!(shape.axes[4].extent.as_const(), Some(&Int::from(4))); // 9 div 2
    assert!(shape.axes[2].extent.is_nonlinear()); // m * r
    assert!(shape.axes[5].extent.is_nonlinear()); // m div r
    assert!(shape.axes[6].extent.is_nonlinear()); // m ^ r
    assert!(shape.axes[7].extent.is_nonlinear()); // -(m * r)
    let sym_m = int.get("m").ok_or("m")?;
    assert!(scope.lookup(sym_m).is_some());
    let f64_ty = typed.arena.f64_ty;
    let _tid = shape_to_morphism_type_id(&mut typed.arena, &shape, f64_ty);
    // Out-of-bounds ExprId error path:
    assert!(
        lower_shape_dim_expr(
            0,
            zed_syntax::ast::ExprId(u32::MAX),
            &p_ex.arena,
            &int,
            &mut unif,
            &mut scope
        )
        .is_err()
    );
    let _ = ty_lower::eval_const_int;
    Ok(())
}

#[test]
fn level_unit_maps_matmul_inv_solve_dot_norm_cross_and_binary_mul() -> TestRes {
    let (mut env, mut int) = mk_unit_env()?;
    let sp = Span::synthetic();
    let u_one = Unit::one();
    let u_m = env
        .resolve_unit_text("m", &mut int, sp)
        .map_err(|d| d.headline)?;
    let u_s = env
        .resolve_unit_text("s", &mut int, sp)
        .map_err(|d| d.headline)?;
    let u_mps = env
        .resolve_unit_text("m/s", &mut int, sp)
        .map_err(|d| d.headline)?;
    let u_ms = env
        .resolve_unit_text("m s", &mut int, sp)
        .map_err(|d| d.headline)?;

    // 1. Finite per-level unit maps: validation errors & entry_unit exact product:
    assert_eq!(
        LevelUnitMap::from_unit_texts(&mut env, &["m"], None, Some(2), &mut int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_TENSOR_LEVEL_UNIT_ERROR)
    );
    assert_eq!(
        LevelUnitMap::from_unit_texts(&mut env, &[], None, None, &mut int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_TENSOR_LEVEL_UNIT_ERROR)
    );
    assert_eq!(
        LevelUnitMap::from_unit_texts(&mut env, &["°C", "K"], None, Some(2), &mut int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_TENSOR_LEVEL_UNIT_ERROR)
    );
    assert_eq!(
        LevelUnitMap::from_unit_texts(&mut env, &["log(m)", "m"], None, Some(2), &mut int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_TENSOR_LEVEL_UNIT_ERROR)
    );

    let r_map = LevelUnitMap::from_unit_texts(&mut env, &["m", "m/s"], None, Some(2), &mut int, sp)
        .map_err(|d| d.headline)?;
    let c_map = LevelUnitMap::from_unit_texts(&mut env, &["s", "s^2"], None, Some(2), &mut int, sp)
        .map_err(|d| d.headline)?;
    let bad_c_map =
        LevelUnitMap::from_unit_texts(&mut env, &["s", "s"], None, Some(2), &mut int, sp)
            .map_err(|d| d.headline)?;
    assert!(!r_map.is_empty());
    assert_eq!(r_map.len(), 2);

    let s2x2 = TensorShape::matrix(SizeExpr::from_usize(2), SizeExpr::from_usize(2));
    let mat_a = TensorType::with_units(
        TensorCarrier::F64,
        s2x2.clone(),
        u_one.clone(),
        vec![Some(r_map.clone()), Some(c_map.clone())],
        sp,
    )
    .map_err(|d| d.headline)?;
    // Entry units of A: A[0,0] = m*s, A[0,1] = m*s^2, A[1,0] = (m/s)*s = m, A[1,1] = (m/s)*s^2 = m*s:
    assert_eq!(
        mat_a
            .entry_unit(&[0, 0], &env, sp)
            .map_err(|d| d.headline)?,
        u_ms
    );
    assert_eq!(
        mat_a
            .entry_unit(&[1, 0], &env, sp)
            .map_err(|d| d.headline)?,
        u_m
    );
    assert_eq!(
        mat_a
            .entry_unit(&[1, 1], &env, sp)
            .map_err(|d| d.headline)?,
        u_ms
    );
    assert_eq!(
        mat_a.entry_unit(&[0], &env, sp).err().map(|d| d.code.0),
        Some(E_TENSOR_LEVEL_UNIT_ERROR)
    );
    assert_eq!(
        mat_a.entry_unit(&[2, 0], &env, sp).err().map(|d| d.code.0),
        Some(E_TENSOR_LEVEL_UNIT_ERROR)
    );

    // Validation catches rank mismatch, dynamic axis with level unit map, and wrong length:
    let mut unif = ShapeUnifier::new();
    let dyn_v = unif.fresh_var();
    assert_eq!(
        TensorType::with_units(
            TensorCarrier::F64,
            s2x2.clone(),
            u_one.clone(),
            vec![None],
            sp
        )
        .err()
        .map(|d| d.code.0),
        Some(E_TENSOR_LEVEL_UNIT_ERROR)
    );
    assert_eq!(
        TensorType::with_units(
            TensorCarrier::F64,
            TensorShape::vector(SizeExpr::var(dyn_v)),
            u_one.clone(),
            vec![Some(r_map.clone())],
            sp
        )
        .err()
        .map(|d| d.code.0),
        Some(E_TENSOR_LEVEL_UNIT_ERROR)
    );
    assert_eq!(
        TensorType::with_units(
            TensorCarrier::F64,
            TensorShape::vector(SizeExpr::from_usize(3)),
            u_one.clone(),
            vec![Some(r_map.clone())],
            sp
        )
        .err()
        .map(|d| d.code.0),
        Some(E_TENSOR_LEVEL_UNIT_ERROR)
    );

    // 2. matmul contracted level-unit uniformity (§8.4):
    // vec_ok: (j: int[0..<2] with units(["1/s", "1/s^2"])) -> f64; contracting c_map * vec_ok = [1, 1] (IDENTICAL!):
    let inv_c = c_map.invert(&env, sp).map_err(|d| d.headline)?;
    let vec_ok = TensorType::with_units(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(2)),
        u_one.clone(),
        vec![Some(inv_c)],
        sp,
    )
    .map_err(|d| d.headline)?;
    let prod_ax =
        check_tensor_matmul(&mut unif, &env, &mat_a, &vec_ok, &int, sp).map_err(|d| d.headline)?;
    assert_eq!(prod_ax.shape.static_dims(), Some(vec![Int::from(2)]));
    assert_eq!(
        prod_ax.entry_unit(&[0], &env, sp).map_err(|d| d.headline)?,
        u_m
    );
    assert_eq!(
        prod_ax.entry_unit(&[1], &env, sp).map_err(|d| d.headline)?,
        u_mps
    );

    // Mismatched contracted units: A's cols [s, s^2] contracted with [s, s] gives [s^2, s^3] -> REJECTED!
    let vec_bad = TensorType::with_units(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(2)),
        u_one.clone(),
        vec![Some(bad_c_map)],
        sp,
    )
    .map_err(|d| d.headline)?;
    let mm_err = check_tensor_matmul(&mut unif, &env, &mat_a, &vec_bad, &int, sp)
        .err()
        .ok_or("expected contracted unit mismatch")?;
    assert_eq!(mm_err.code.0, E_TENSOR_LEVEL_UNIT_ERROR);
    // Also contracting mapped axis [m, m/s] against unmapped axis [1, 1] -> REJECTED!
    let plain_vec2 = TensorType::plain(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(2)),
    );
    assert_eq!(
        check_tensor_matmul(&mut unif, &env, &mat_a, &plain_vec2, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_TENSOR_LEVEL_UNIT_ERROR)
    );
    assert_eq!(
        check_tensor_matmul(&mut unif, &env, &plain_vec2, &mat_a, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_TENSOR_LEVEL_UNIT_ERROR)
    );

    // 3. Matrix inverse `inv(A)` (`C(c)^-1 * R(r)^-1` on transposed shape `c -> r -> T`):
    let inv_a = check_tensor_inv(&mut unif, &env, &mat_a, sp).map_err(|d| d.headline)?;
    // `matmul(inv(A), A)` and `matmul(A, inv(A))` both typecheck and have dimensionless `1` on diagonal!
    let id_l =
        check_tensor_matmul(&mut unif, &env, &inv_a, &mat_a, &int, sp).map_err(|d| d.headline)?;
    let id_r =
        check_tensor_matmul(&mut unif, &env, &mat_a, &inv_a, &int, sp).map_err(|d| d.headline)?;
    assert_eq!(
        id_l.entry_unit(&[0, 0], &env, sp).map_err(|d| d.headline)?,
        u_one
    );
    assert_eq!(
        id_l.entry_unit(&[1, 1], &env, sp).map_err(|d| d.headline)?,
        u_one
    );
    assert_eq!(
        id_r.entry_unit(&[0, 0], &env, sp).map_err(|d| d.headline)?,
        u_one
    );
    assert_eq!(
        id_r.entry_unit(&[1, 1], &env, sp).map_err(|d| d.headline)?,
        u_one
    );
    // `inv(inv(A))` recovers exact original units!
    let inv_inv_a = check_tensor_inv(&mut unif, &env, &inv_a, sp).map_err(|d| d.headline)?;
    assert_eq!(inv_inv_a, mat_a);

    // `solve(A, b)` where `b` has row units `R = [m, m/s]` yields `x` with units `C^-1 = [1/s, 1/s^2]`:
    let solved =
        check_tensor_solve(&mut unif, &env, &mat_a, &prod_ax, &int, sp).map_err(|d| d.headline)?;
    assert_eq!(solved, vec_ok);
    // `solve` and `inv` reject `oct` and `int`, accept `quat`/`complex`/`rat`/`f32`/`f16`/`bf16`:
    let oct_mat = TensorType::plain(TensorCarrier::Oct, s2x2.clone());
    let int_mat = TensorType::plain(TensorCarrier::Int, s2x2.clone());
    let quat_mat = TensorType::plain(TensorCarrier::Quat, s2x2.clone());
    let quat_vec = TensorType::plain(
        TensorCarrier::Quat,
        TensorShape::vector(SizeExpr::from_usize(2)),
    );
    assert_eq!(
        check_tensor_inv(&mut unif, &env, &oct_mat, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_TENSOR_CARRIER_ERROR)
    );
    assert_eq!(
        check_tensor_inv(&mut unif, &env, &int_mat, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_TENSOR_CARRIER_ERROR)
    );
    assert!(check_tensor_inv(&mut unif, &env, &quat_mat, sp).is_ok());
    assert!(check_tensor_solve(&mut unif, &env, &quat_mat, &quat_vec, &int, sp).is_ok());
    assert!(TensorCarrier::Quat.is_non_commutative() && TensorCarrier::Oct.is_non_commutative());
    assert!(!TensorCarrier::Complex.is_non_commutative());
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
    }

    // 4. Entrywise `+`/`-` (including equivalent leaf/level factorizations), unary `-`, scalar scaling, binary `*` refusal:
    let fact_map =
        LevelUnitMap::from_unit_texts(&mut env, &["1", "1/s"], None, Some(2), &mut int, sp)
            .map_err(|d| d.headline)?;
    let vec_factored = TensorType::with_units(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(2)),
        u_m.clone(),
        vec![Some(fact_map)],
        sp,
    )
    .map_err(|d| d.headline)?;
    // `prod_ax` = leaf `1`, level `[m, m/s]`; `vec_factored` = leaf `m`, level `[1, 1/s]` -> identical entries!
    assert!(
        check_tensor_entrywise(
            &mut unif,
            &env,
            EntrywiseOp::Add,
            &prod_ax,
            &vec_factored,
            &int,
            sp
        )
        .is_ok()
    );
    assert!(
        check_tensor_entrywise(
            &mut unif,
            &env,
            EntrywiseOp::Sub,
            &prod_ax,
            &vec_factored,
            &int,
            sp
        )
        .is_ok()
    );
    // Entrywise mismatch on relative factor and on leaf unit:
    assert_eq!(
        check_tensor_entrywise(
            &mut unif,
            &env,
            EntrywiseOp::Add,
            &prod_ax,
            &vec_bad,
            &int,
            sp
        )
        .err()
        .map(|d| d.code.0),
        Some(E_TENSOR_LEVEL_UNIT_ERROR)
    );
    let plain_m = TensorType::with_units(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(2)),
        u_m.clone(),
        vec![None],
        sp,
    )
    .map_err(|d| d.headline)?;
    let plain_s = TensorType::with_units(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(2)),
        u_s.clone(),
        vec![None],
        sp,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(
        check_tensor_entrywise(
            &mut unif,
            &env,
            EntrywiseOp::Add,
            &plain_m,
            &plain_s,
            &int,
            sp
        )
        .err()
        .map(|d| d.code.0),
        Some(E_TENSOR_LEVEL_UNIT_ERROR)
    );
    assert_eq!(
        check_tensor_neg(&prod_ax, sp).map_err(|d| d.headline)?,
        prod_ax
    );

    // Scalar scaling `s * v`, `v * s`, `v / s` and carrier mismatch:
    let sc_l = check_tensor_scalar_scale(
        &env,
        ScalarScaleOp::LeftMul,
        &plain_m,
        TensorCarrier::F64,
        &u_s,
        sp,
    )
    .map_err(|d| d.headline)?;
    let sc_r = check_tensor_scalar_scale(
        &env,
        ScalarScaleOp::RightMul,
        &plain_m,
        TensorCarrier::F64,
        &u_s,
        sp,
    )
    .map_err(|d| d.headline)?;
    let sc_d = check_tensor_scalar_scale(
        &env,
        ScalarScaleOp::RightDiv,
        &plain_m,
        TensorCarrier::F64,
        &u_s,
        sp,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(sc_l.leaf_unit, u_ms);
    assert_eq!(sc_r.leaf_unit, u_ms);
    assert_eq!(sc_d.leaf_unit, u_mps);
    assert_eq!(
        check_tensor_scalar_scale(
            &env,
            ScalarScaleOp::LeftMul,
            &plain_m,
            TensorCarrier::F32,
            &u_s,
            sp
        )
        .err()
        .map(|d| d.code.0),
        Some(E_TENSOR_CARRIER_ERROR)
    );

    // Binary `tensor * tensor` rejected with actionable repairs (4 for rank-1, 3 for rank-2):
    let mul_diag_1 = check_tensor_binary_mul_rejected(&plain_m, &plain_s, sp);
    assert_eq!(mul_diag_1.code.0, E_TENSOR_BINARY_MUL);
    assert_eq!(mul_diag_1.repairs.len(), 4);
    assert!(
        mul_diag_1
            .repairs
            .iter()
            .any(|r| r.edits[0].replacement.contains("matmul"))
    );
    assert!(
        mul_diag_1
            .repairs
            .iter()
            .any(|r| r.edits[0].replacement.contains("dot"))
    );
    assert!(
        mul_diag_1
            .repairs
            .iter()
            .any(|r| r.edits[0].replacement.contains("into"))
    );
    assert!(
        mul_diag_1
            .repairs
            .iter()
            .any(|r| r.edits[0].replacement.contains("cross"))
    );
    let mul_diag_2 = check_tensor_binary_mul_rejected(&mat_a, &mat_a, sp);
    assert_eq!(mul_diag_2.repairs.len(), 3);

    // 5. dot, norm, cross (3D & 7D, rejecting 4D and heterogeneous units):
    let dot_r =
        check_tensor_dot(&mut unif, &env, &plain_m, &plain_s, &int, sp).map_err(|d| d.headline)?;
    assert_eq!(dot_r.shape, TensorShape::scalar());
    assert_eq!(dot_r.leaf_unit, u_ms);

    let uniform_m2 =
        LevelUnitMap::from_unit_texts(&mut env, &["m", "m"], None, Some(2), &mut int, sp)
            .map_err(|d| d.headline)?;
    let vec_unif_m = TensorType::with_units(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(2)),
        u_one.clone(),
        vec![Some(uniform_m2)],
        sp,
    )
    .map_err(|d| d.headline)?;
    let norm_r = check_tensor_norm(&env, &vec_unif_m, &int, sp).map_err(|d| d.headline)?;
    assert_eq!(norm_r.leaf_unit, u_m);
    assert_eq!(
        check_tensor_norm(&env, &prod_ax, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_TENSOR_LEVEL_UNIT_ERROR)
    );

    let v3_m = TensorType::with_units(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(3)),
        u_m.clone(),
        vec![None],
        sp,
    )
    .map_err(|d| d.headline)?;
    let v3_s = TensorType::with_units(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(3)),
        u_s.clone(),
        vec![None],
        sp,
    )
    .map_err(|d| d.headline)?;
    let v3_map =
        LevelUnitMap::from_unit_texts(&mut env, &["m", "m", "m"], None, Some(3), &mut int, sp)
            .map_err(|d| d.headline)?;
    let v3_mapped = TensorType::with_units(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(3)),
        u_one,
        vec![Some(v3_map)],
        sp,
    )
    .map_err(|d| d.headline)?;
    let cr3 =
        check_tensor_cross(&mut unif, &env, &v3_mapped, &v3_s, &int, sp).map_err(|d| d.headline)?;
    assert_eq!(cr3.shape.static_dims(), Some(vec![Int::from(3)]));
    assert_eq!(cr3.leaf_unit, u_ms);
    let _ =
        check_tensor_cross(&mut unif, &env, &v3_m, &v3_mapped, &int, sp).map_err(|d| d.headline)?;
    let v7 = TensorType::plain(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(7)),
    );
    assert!(check_tensor_cross(&mut unif, &env, &v7, &v7, &int, sp).is_ok());
    let v4 = TensorType::plain(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(4)),
    );
    assert_eq!(
        check_tensor_cross(&mut unif, &env, &v4, &v4, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_TENSOR_CROSS_DIM)
    );

    // Nonlinear matmul emits E_TENSOR_NONLINEAR_OBLIGATION:
    let na = unif.fresh_var();
    let nb = unif.fresh_var();
    let nc = unif.fresh_var();
    let nl_lhs = TensorType::plain(
        TensorCarrier::F64,
        TensorShape::matrix(
            SizeExpr::from_usize(2),
            SizeExpr::var(na).mul_expr(&SizeExpr::var(nb)),
        ),
    );
    let nl_rhs = TensorType::plain(
        TensorCarrier::F64,
        TensorShape::matrix(SizeExpr::var(nc), SizeExpr::from_usize(2)),
    );
    assert_eq!(
        check_tensor_matmul(&mut unif, &env, &nl_lhs, &nl_rhs, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_TENSOR_NONLINEAR_OBLIGATION)
    );

    // Direct shape_error_to_diag coverage for NegativeExtent & NonIntegerExtent & RankMismatch:
    assert_eq!(
        shape_error_to_diag(
            ShapeError::NonIntegerExtent {
                axis: 0,
                detail: "float".into(),
            },
            sp
        )
        .code
        .0,
        E_TENSOR_INVALID_DIM
    );
    assert_eq!(
        shape_error_to_diag(
            ShapeError::RankMismatch {
                expected: 2,
                actual: 1,
                context: "test",
            },
            sp
        )
        .code
        .0,
        E_TENSOR_SHAPE_MISMATCH
    );
    // Additional error/edge coverage in tensor/units.rs & tensor/ops.rs:
    let sym_n = unif.fresh_var();
    let m2 = LevelUnitMap::from_unit_texts(&mut env, &["m", "s"], None, None, &mut int, sp)
        .map_err(|d| d.headline)?;
    assert!(
        TensorType::with_units(
            TensorCarrier::F64,
            TensorShape::vector(SizeExpr::var(sym_n)),
            Unit::one(),
            vec![Some(m2.clone())],
            sp,
        )
        .is_err()
    );
    let sym_t2 = TensorType {
        carrier: TensorCarrier::F64,
        shape: TensorShape::vector(SizeExpr::var(sym_n)),
        leaf_unit: Unit::one(),
        level_units: vec![Some(m2.clone())],
    };
    assert!(sym_t2.entry_unit(&[5], &env, sp).is_err());
    let plain_2 = TensorType::plain(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(2)),
    );
    let u_ms_vec = TensorType::with_units(
        TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(2)),
        Unit::one(),
        vec![Some(m2)],
        sp,
    )
    .map_err(|d| d.headline)?;
    assert!(
        check_tensor_entrywise(
            &mut unif,
            &env,
            EntrywiseOp::Add,
            &plain_2,
            &u_ms_vec,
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
            &u_ms_vec,
            &plain_2,
            &int,
            sp
        )
        .is_err()
    );
    let deg_c = env
        .resolve_unit_text("degC", &mut int, sp)
        .map_err(|d| d.headline)?;
    assert!(
        check_tensor_scalar_scale(
            &env,
            ScalarScaleOp::LeftMul,
            &plain_2,
            TensorCarrier::F64,
            &deg_c,
            sp,
        )
        .is_err()
    );
    let neg_t = TensorType::plain(
        TensorCarrier::F64,
        TensorShape {
            axes: vec![zed_check::tensor::ShapeAxis::unnamed(SizeExpr::Affine(
                zed_check::tensor::AffineSize::constant(Int::from(-2)),
            ))],
        },
    );
    assert!(check_tensor_neg(&neg_t, sp).is_err());
    assert!(
        check_tensor_entrywise(
            &mut unif,
            &env,
            EntrywiseOp::Add,
            &plain_2,
            &neg_t,
            &int,
            sp
        )
        .is_err()
    );
    assert!(check_tensor_dot(&mut unif, &env, &plain_2, &neg_t, &int, sp).is_err());
    assert!(check_tensor_solve(&mut unif, &env, &plain_2, &plain_2, &int, sp).is_err());
    Ok(())
}

#[test]
fn ast_bridge_level_units_exhaustive_walk_and_four_way_parity() -> TestRes {
    let (mut env, mut int) = mk_unit_env()?;

    // 1. Surface AST bridge over `[T; ...]`, finite level unit maps `with units(["m", "m/s"])`,
    //    and exhaustive nested Decl/Type/Stmt/Expr forms:
    let ast_src = r#"
import foo.bar;
@pure
type StateVec = (int[0..<2] with units(["m", "m/s"])) -> f64;
type InclVec = (int[0..=1] with units(["m", "s"])) -> f64;
type BadLenVec = (int[0..<3] with units(["m", "m/s"])) -> f64;
type BadElemVec = (int[0..<2] with units([42])) -> f64;
type NonArrUnits = (int[0..<2] with units("m")) -> f64;
type TwoArgUnits = (int[0..<2] with units("m", "s")) -> f64;
type OpenVec = (int[0..] with units(["m"])) -> f64;
type NegBound = (int[-1..=1] with units(["m", "m", "m"])) -> f64;
type SymBound = (int[n..=1] with units(["m"])) -> f64;
type NegRange = (int[2..<0] with units(["m"])) -> f64;
type InfTuple = ((int, int) with units(["m", "m/s", "kg", "kg m/s"])) -> f64;
type FinTuple = ((int[0..<2], int[0..<2]) with units(["m", "m/s", "kg", "kg m/s"])) -> f64;
type BoolKeyed = (bool with units(["m", "s"])) -> f64;
type AtomUnion = ((#a | #b) with units(["m", "s"])) -> f64;
type NomTuple = ((Body, Qty) with units(["m", "s"])) -> f64;
type Batch = [f32; n: _, h: 224, w: 224, c: 3] with layout(n, h, w, c);
type BadShape = [f64; -2];
type Composed = List([f64; 3]) & (![f64; 2]) | ([f64; 4] \ [f64; 5]);
type Rec = { v: ([f64; 2], #ok([f64; 3])) };
struct Base { a: int }
struct Sub {
    import Base([f64; 2]),
    w: [f64; 3] = 0,
}
sig_x: [f64; 2];
top_b: [f64; 2] = 1;
top_arr[i in 0..<2] = i;
out_p[0] <- 1;
(1);

Vec.run(x: [f64; 3] = 0) -> [f64; 3] = {
    inner(y: [f64; 2]) -> [f64; 2] = y;
    a: [f64; 2] = if true { -x + x.len() } else { x[0] };
    x*.touch(1);
    b = (x.f, x?.f, x::len, x ~op~ 1, 0..<3, [1, 2], { k: 1 }, {}, { 1 }, { 1 -> 2 });
    c = "s=${1}" with tag(1);
    d = (x is [f64; -1]);
    e = (z: [f64; 2]) -> z;
    f = (1 else #err -> 0);
    g = match 1 { k where k > 0 -> k, _ -> 0 };
    h = x with { a = 1 };
    p = for i in 0..<2 where i > 0 { i };
    q = loop {
        initial s: [f64; 2] = 0;
        initial k = 0;
        local_a[i in 0..<2] = i;
        p_out[0] <- 1;
        while false;
        until true;
        break;
    };
    return a;
} test {
    1 -> 1,
}
"#;
    let parsed = parse_module(FileId(20), ast_src, &mut int);
    assert!(
        parsed.errors.is_empty(),
        "ast_src parse errors: {:?}",
        parsed.errors
    );
    let rep: AstTensorCheckReport =
        check_ast_tensor_shapes(&mut env, &parsed.arena, &parsed.top_decls, &mut int);
    assert!(rep.shapes.len() >= 15, "shapes: {}", rep.shapes.len());
    assert!(
        rep.level_unit_maps.len() >= 5,
        "level unit maps: {}",
        rep.level_unit_maps.len()
    );
    // BadShape (`-2`), `x is [f64; -1]`, BadLenVec, BadElemVec, OpenVec, SymBound, NegRange, InfTuple:
    assert_eq!(rep.diagnostics.len(), 8, "diags: {:?}", rep.diagnostics);
    assert_eq!(
        rep.diagnostics
            .iter()
            .filter(|d| d.code.0 == E_TENSOR_INVALID_DIM)
            .count(),
        2
    );
    assert_eq!(
        rep.diagnostics
            .iter()
            .filter(|d| d.code.0 == E_TENSOR_LEVEL_UNIT_ERROR)
            .count(),
        6
    );

    // 2. End-to-end 4-way differential parity (dot, 3D cross, 2x2 matmul & inv(A)*A == I):
    let prog = r#"
dot3(a0: f64, a1: f64, a2: f64, b0: f64, b1: f64, b2: f64) -> f64 =
    a0 * b0 + a1 * b1 + a2 * b2;

cross3_z(a0: f64, a1: f64, b0: f64, b1: f64) -> f64 =
    a0 * b1 - a1 * b0;

mat2_det(a00: f64, a01: f64, a10: f64, a11: f64) -> f64 =
    a00 * a11 - a01 * a10;

main() -> (f64, f64, f64, f64) = {
    local d = dot3(1.0, 2.0, 3.0, 4.0, 5.0, 6.0);
    local cz = cross3_z(1.0, 0.0, 0.0, 1.0);
    local det = mat2_det(2.0, 1.0, 1.0, 1.0);
    local i00 = 1.0 / det;
    local i01 = -1.0 / det;
    local id00 = i00 * 2.0 + i01 * 1.0;
    local id01 = i00 * 1.0 + i01 * 1.0;
    (d, cz, id00, id01)
};
"#;
    let diff = verify_differential("r6_tensor_shape_4way", prog, &OracleConfig::default())?;
    assert_eq!(diff.max_check_executions, 1);
    assert!(diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(diff.kernel_canonical, diff.jit_pre_pe_canonical);
    assert_eq!(diff.kernel_canonical, diff.jit_post_pe_canonical);
    assert_eq!(diff.kernel_canonical, diff.aot_canonical);
    assert!(
        diff.aot_canonical
            .contains(&format!("f64:{:#018x}", 32.0_f64.to_bits()))
    );
    assert!(
        diff.aot_canonical
            .contains(&format!("f64:{:#018x}", 1.0_f64.to_bits()))
    );
    assert!(
        diff.aot_canonical
            .contains(&format!("f64:{:#018x}", 0.0_f64.to_bits()))
    );
    Ok(())
}
