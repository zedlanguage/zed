//! Comprehensive integration tests for `zed-check::ad` covering iterative
//! differentiability classification, tangent-space type projection (including
//! refined floats, structs, arrays, unions, higher-order functions, recursive
//! `mu` rejection, and `2^60`-path shared DAGs), `check_jvp_call`, physical
//! units & affine point-vs-delta checking, tensor shapes, and real AST surface
//! `check_unit_jvp_calls` integrated with `EffectTable`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::{
    AdCheckError, AdShape, DiffClass, E_AD_ARITY_MISMATCH, E_AD_IMPURE_CALLEE,
    E_AD_NON_DIFFERENTIABLE_CALLEE, E_AD_NON_DIFFERENTIABLE_TYPE, E_AD_SHAPE_MISMATCH,
    E_AD_TANGENT_MISMATCH, E_AD_UNIT_MISMATCH, ExternalEffects, JvpCheckRequest, JvpUnitMode,
    QuantityType, UnitCheckEnv, UnitOrigin, check_jvp_call, check_jvp_shapes, check_jvp_units,
    check_unit, check_unit_jvp_calls, classify_differentiability, jvp_curried_type,
    standard_prelude_with_collections, tangent_space_type,
};
use zed_domains::units::{Unit, UnitAxisId};
use zed_domains::units_affine::NumericKind;
use zed_domains::{FloatInterval, IntDomain};
use zed_intern::Interner;
use zed_num::{CanonF64, Int, Rat};
use zed_resolve::resolve_unit;
use zed_span::{FileId, Span};
use zed_syntax::parse_module;
use zed_types::{FloatDomain, TypeArena, TypeId, TypeNode, is_subtype};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn differentiability_and_tangent_space_all_carriers_and_shared_dag() -> TestRes {
    let mut interner = Interner::new();
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let tag = interner.intern("divByZero");
    let mut arena = TypeArena::new();

    let (f16_t, bf16_t, f32_t, f64_t, rat_t) = (
        arena.f16_ty,
        arena.bf16_ty,
        arena.f32_ty,
        arena.f64_ty,
        arena.rat_ty,
    );

    // Continuous leaves (including refined float -> unconstrained float tangent!).
    assert_eq!(
        classify_differentiability(&mut arena, f16_t),
        DiffClass::Continuous
    );
    assert_eq!(
        classify_differentiability(&mut arena, bf16_t),
        DiffClass::Continuous
    );
    assert_eq!(
        classify_differentiability(&mut arena, f32_t),
        DiffClass::Continuous
    );
    assert_eq!(
        classify_differentiability(&mut arena, f64_t),
        DiffClass::Continuous
    );
    assert_eq!(
        classify_differentiability(&mut arena, rat_t),
        DiffClass::Continuous
    );

    let pos_f64 = arena.float(FloatDomain::F64(FloatInterval::closed(
        CanonF64::new(0.0),
        CanonF64::new(10.0),
        false,
    )));
    assert_eq!(
        classify_differentiability(&mut arena, pos_f64),
        DiffClass::Continuous
    );
    assert_eq!(tangent_space_type(&mut arena, pos_f64)?, f64_t);
    assert_eq!(tangent_space_type(&mut arena, f16_t)?, f16_t);
    assert_eq!(tangent_space_type(&mut arena, bf16_t)?, bf16_t);
    assert_eq!(tangent_space_type(&mut arena, f32_t)?, f32_t);
    assert_eq!(tangent_space_type(&mut arena, rat_t)?, rat_t);

    // Discrete leaves -> tangent is `()`.
    let atom_ty = arena.atom(tag);
    let atom_pay = arena.atom_payload(tag, arena.int_ty);
    let range_ty = arena.range(arena.int_ty);
    for disc in [
        arena.unit,
        arena.bool_ty,
        arena.bool_true,
        arena.int_ty,
        arena.str_ty,
        arena.bytes_ty,
        arena.any_atom,
        atom_ty,
        atom_pay,
        range_ty,
    ] {
        assert_eq!(
            classify_differentiability(&mut arena, disc),
            DiffClass::Discrete
        );
        assert_eq!(tangent_space_type(&mut arena, disc)?, arena.unit);
    }

    // Compound types: Tuple, open Record, closed Record, length-refined Array, Union, Fn.
    let tup = arena.tuple([pos_f64, arena.int_ty]);
    assert_eq!(
        classify_differentiability(&mut arena, tup),
        DiffClass::Continuous
    );
    let expected_tup_tan = arena.tuple([arena.f64_ty, arena.unit]);
    assert_eq!(tangent_space_type(&mut arena, tup)?, expected_tup_tan);

    let open_rec = arena.record([(fx, pos_f64), (fy, arena.bool_ty)]);
    let closed_rec = arena.closed_record([(fx, arena.f32_ty), (fy, arena.int_ty)]);
    let open_rec_tan = arena.record([(fx, arena.f64_ty), (fy, arena.unit)]);
    let closed_rec_tan = arena.closed_record([(fx, arena.f32_ty), (fy, arena.unit)]);
    assert_eq!(tangent_space_type(&mut arena, open_rec)?, open_rec_tan);
    assert_eq!(tangent_space_type(&mut arena, closed_rec)?, closed_rec_tan);

    let len3 = IntDomain::singleton(Int::from(3));
    let arr3 = arena.intern(TypeNode::Array {
        elem: pos_f64,
        len: Some(len3.clone()),
    });
    let expected_arr3_tan = arena.intern(TypeNode::Array {
        elem: arena.f64_ty,
        len: Some(len3),
    });
    assert_eq!(tangent_space_type(&mut arena, arr3)?, expected_arr3_tan);

    // Unions: f64 | #divByZero -> f64; atom-only union -> (); mixed f32 | f64 -> f32 | f64.
    let f_or_err = arena.union([pos_f64, atom_ty]);
    assert_eq!(
        classify_differentiability(&mut arena, f_or_err),
        DiffClass::Continuous
    );
    assert_eq!(tangent_space_type(&mut arena, f_or_err)?, arena.f64_ty);
    let atom2 = arena.atom(interner.intern("empty"));
    let atoms_only = arena.union([atom_ty, atom2]);
    assert_eq!(
        classify_differentiability(&mut arena, atoms_only),
        DiffClass::Discrete
    );
    assert_eq!(tangent_space_type(&mut arena, atoms_only)?, arena.unit);
    let mixed_f = arena.union([arena.f32_ty, arena.f64_ty]);
    assert_eq!(
        classify_differentiability(&mut arena, mixed_f),
        DiffClass::Continuous
    );
    assert_eq!(tangent_space_type(&mut arena, mixed_f)?, mixed_f);

    // Higher-order function tangent type: (f64) -> f64  ==>  (f64, f64) -> (f64, f64).
    let ho_fn = arena.func([pos_f64], arena.f64_ty);
    assert_eq!(
        classify_differentiability(&mut arena, ho_fn),
        DiffClass::Continuous
    );
    let ho_tan = tangent_space_type(&mut arena, ho_fn)?;
    let expected_ho_pair = arena.tuple([arena.f64_ty, arena.f64_ty]);
    let expected_ho_fn = arena.func([pos_f64, arena.f64_ty], expected_ho_pair);
    assert_eq!(ho_tan, expected_ho_fn);

    // Non-differentiable carriers & Mu types & unknown TypeId.
    let set_ty = arena.set(arena.f64_ty);
    let map_ty = arena.map(arena.int_ty, arena.f64_ty);
    let neg_ty = arena.neg(arena.int_ty);
    let mu_var = arena.intern(TypeNode::MuVar(0));
    let mu_body = arena.tuple([arena.f64_ty, mu_var]);
    let mu_ty = arena.intern(TypeNode::Mu {
        name: Some(fx),
        body: mu_body,
    });
    for bad in [arena.any, arena.never, set_ty, map_ty, neg_ty, mu_ty] {
        assert_eq!(
            classify_differentiability(&mut arena, bad),
            DiffClass::NonDifferentiable
        );
        assert!(matches!(
            tangent_space_type(&mut arena, bad),
            Err(AdCheckError::NonDifferentiableType { .. })
        ));
    }
    assert!(matches!(
        tangent_space_type(&mut arena, TypeId(999_999)),
        Err(AdCheckError::UnknownType { .. })
    ));
    assert!(matches!(
        jvp_curried_type(&mut arena, f64_t, None),
        Err(AdCheckError::NotAFunction { .. })
    ));

    // 60-deep shared diamond DAG (2^60 logical paths) finishes in O(60) via memoization!
    let mut dag = arena.f64_ty;
    for _ in 0..60 {
        dag = arena.tuple([dag, dag]);
    }
    assert_eq!(
        classify_differentiability(&mut arena, dag),
        DiffClass::Continuous
    );
    let dag_tan = tangent_space_type(&mut arena, dag)?;
    assert_eq!(dag_tan, dag);
    Ok(())
}

#[test]
fn check_jvp_call_curried_applied_kinks_and_all_diagnostic_codes() -> TestRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let err_sym = interner.intern("divByZero");
    let sp = Span::synthetic();
    let mut arena = TypeArena::new();

    let pos_f64 = arena.float(FloatDomain::F64(FloatInterval::closed(
        CanonF64::new(0.0),
        CanonF64::new(10.0),
        false,
    )));
    let err_atom = arena.atom(err_sym);
    let ret_or_err = arena.union([arena.f64_ty, err_atom]);
    let fn_ty = arena.func([pos_f64, arena.int_ty], ret_or_err);

    // 1. Curried pure jvp(f) with kink atom.
    let mut curried_req = JvpCheckRequest::curried(fn_ty, ExternalEffects::PURE, sp);
    curried_req.not_diff_atom = Some(nd);
    curried_req.may_kink = true;
    let curried = check_jvp_call(&mut arena, &curried_req, &interner).map_err(|d| d.headline)?;
    assert_eq!(curried.param_tangent_tys, vec![arena.f64_ty, arena.unit]);
    assert!(curried.may_produce_not_diff);
    let nd_ty = arena.atom(nd);
    assert!(is_subtype(&arena, nd_ty, curried.tangent_ret_ty)?);
    assert!(is_subtype(&arena, err_atom, curried.tangent_ret_ty)?);

    // 2. Applied jvp(f, x, dx): refined primal `pos_f64`, full signed tangent `f64`, discrete `int` -> `()`.
    let p_args = [pos_f64, arena.int_ty];
    let t_args = [arena.f64_ty, arena.unit];
    let applied_req = JvpCheckRequest::applied(fn_ty, ExternalEffects::PURE, &p_args, &t_args, sp);
    let applied = check_jvp_call(&mut arena, &applied_req, &interner).map_err(|d| d.headline)?;
    assert!(!applied.may_produce_not_diff);
    let expected_pair = arena.tuple([ret_or_err, applied.tangent_ret_ty]);
    assert_eq!(applied.result_ty, expected_pair);

    // 3. Impure callee rejections (`READS`, `WRITES`, `READ_WRITE`).
    for eff in [
        ExternalEffects::READS,
        ExternalEffects::WRITES,
        ExternalEffects::READ_WRITE,
    ] {
        let req = JvpCheckRequest::curried(fn_ty, eff, sp);
        let err = check_jvp_call(&mut arena, &req, &interner)
            .err()
            .ok_or("expected impure err")?;
        assert_eq!(err.code, E_AD_IMPURE_CALLEE);
    }

    // 4. Non-callable callee.
    let bad_callee = JvpCheckRequest::curried(arena.f64_ty, ExternalEffects::PURE, sp);
    let err = check_jvp_call(&mut arena, &bad_callee, &interner)
        .err()
        .ok_or("expected non-callable")?;
    assert_eq!(err.code, E_AD_NON_DIFFERENTIABLE_CALLEE);

    // 5. Non-differentiable param & return.
    let bad_param_fn = arena.func([arena.any], arena.f64_ty);
    let err_bp = check_jvp_call(
        &mut arena,
        &JvpCheckRequest::curried(bad_param_fn, ExternalEffects::PURE, sp),
        &interner,
    )
    .err()
    .ok_or("expected non-diff param")?;
    assert_eq!(err_bp.code, E_AD_NON_DIFFERENTIABLE_TYPE);

    let set_f64 = arena.set(arena.f64_ty);
    let bad_ret_fn = arena.func([arena.f64_ty], set_f64);
    let err_br = check_jvp_call(
        &mut arena,
        &JvpCheckRequest::curried(bad_ret_fn, ExternalEffects::PURE, sp),
        &interner,
    )
    .err()
    .ok_or("expected non-diff ret")?;
    assert_eq!(err_br.code, E_AD_NON_DIFFERENTIABLE_TYPE);

    // 6. Tangent type mismatch (passing f32 tangent for f64 param, or f64 for discrete int).
    let wrong_t = [arena.f32_ty, arena.unit];
    let err_tm = check_jvp_call(
        &mut arena,
        &JvpCheckRequest::applied(fn_ty, ExternalEffects::PURE, &p_args, &wrong_t, sp),
        &interner,
    )
    .err()
    .ok_or("expected tangent mismatch")?;
    assert_eq!(err_tm.code, E_AD_TANGENT_MISMATCH);

    // 7. Primal argument subtype mismatch (passing unconstrained f64 to pos_f64 param).
    let wrong_p = [arena.f64_ty, arena.int_ty];
    let err_pm = check_jvp_call(
        &mut arena,
        &JvpCheckRequest::applied(fn_ty, ExternalEffects::PURE, &wrong_p, &t_args, sp),
        &interner,
    )
    .err()
    .ok_or("expected primal mismatch")?;
    assert_eq!(err_pm.code, E_AD_NON_DIFFERENTIABLE_TYPE);

    // 8. Arity mismatches (mismatched slice len, missing tangents, missing primals).
    let err_ar1 = check_jvp_call(
        &mut arena,
        &JvpCheckRequest::applied(fn_ty, ExternalEffects::PURE, &[pos_f64], &t_args, sp),
        &interner,
    )
    .err()
    .ok_or("expected arity mismatch")?;
    assert_eq!(err_ar1.code, E_AD_ARITY_MISMATCH);

    let mut only_p = JvpCheckRequest::curried(fn_ty, ExternalEffects::PURE, sp);
    only_p.primal_arg_tys = Some(&p_args);
    let err_ar2 = check_jvp_call(&mut arena, &only_p, &interner)
        .err()
        .ok_or("expected missing tangent args")?;
    assert_eq!(err_ar2.code, E_AD_ARITY_MISMATCH);

    let mut only_t = JvpCheckRequest::curried(fn_ty, ExternalEffects::PURE, sp);
    only_t.tangent_arg_tys = Some(&t_args);
    let err_ar3 = check_jvp_call(&mut arena, &only_t, &interner)
        .err()
        .ok_or("expected missing primal args")?;
    assert_eq!(err_ar3.code, E_AD_ARITY_MISMATCH);
    Ok(())
}

#[test]
fn jvp_physical_units_affine_delta_directional_scale_and_shapes() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut uenv = UnitCheckEnv::with_prelude(&mut interner)?;
    let u_m = uenv
        .resolve_unit_text("m", &mut interner, sp)
        .map_err(|d| d.headline)?;
    let u_km = uenv
        .resolve_unit_text("km", &mut interner, sp)
        .map_err(|d| d.headline)?;
    let u_s = uenv
        .resolve_unit_text("s", &mut interner, sp)
        .map_err(|d| d.headline)?;
    let u_mps = uenv
        .resolve_unit_text("m/s", &mut interner, sp)
        .map_err(|d| d.headline)?;
    let u_mps2 = uenv
        .resolve_unit_text("m/s^2", &mut interner, sp)
        .map_err(|d| d.headline)?;
    let u_degc = uenv
        .resolve_unit_text("°C", &mut interner, sp)
        .map_err(|d| d.headline)?;
    let u_k = uenv
        .resolve_unit_text("K", &mut interner, sp)
        .map_err(|d| d.headline)?;
    let u_logm = uenv
        .resolve_unit_text("log(m)", &mut interner, sp)
        .map_err(|d| d.headline)?;

    let q = |u| {
        Some(QuantityType::strict(
            NumericKind::F64,
            u,
            UnitOrigin::Written,
        ))
    };

    // 1. StrictSameUnit: `m` primal + `m` tangent -> `m`; `m` primal + `km` tangent -> E_AD_UNIT_MISMATCH!
    let dy_strict = check_jvp_units(
        &uenv,
        &interner,
        JvpUnitMode::StrictSameUnit,
        &[q(u_m.clone())],
        &[q(u_m.clone())],
        q(u_m.clone()).as_ref(),
        sp,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(
        dy_strict.as_ref().map(QuantityType::effective_unit),
        Some(u_m.clone())
    );
    let err_scale = check_jvp_units(
        &uenv,
        &interner,
        JvpUnitMode::StrictSameUnit,
        &[q(u_m.clone())],
        &[q(u_km.clone())],
        q(u_m.clone()).as_ref(),
        sp,
    )
    .err()
    .ok_or("expected StrictSameUnit scale mismatch for m vs km")?;
    assert_eq!(err_scale.code, E_AD_UNIT_MISMATCH);

    // 2. Affine point primal `°C` + linear delta tangent `K` -> delta `K`!
    let dy_temp = check_jvp_units(
        &uenv,
        &interner,
        JvpUnitMode::StrictSameUnit,
        &[q(u_degc.clone())],
        &[q(u_k.clone())],
        q(u_degc.clone()).as_ref(),
        sp,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(
        dy_temp.as_ref().map(QuantityType::effective_unit),
        Some(u_k)
    );

    // 3. Reject affine point `°C` as tangent `dx`!
    let err_pt = check_jvp_units(
        &uenv,
        &interner,
        JvpUnitMode::StrictSameUnit,
        &[q(u_degc.clone())],
        &[q(u_degc.clone())],
        q(u_degc).as_ref(),
        sp,
    )
    .err()
    .ok_or("expected affine point tangent error")?;
    assert_eq!(err_pt.code, E_AD_UNIT_MISMATCH);

    // 4. Reject logarithmic tangent and logarithmic return!
    let err_log = check_jvp_units(
        &uenv,
        &interner,
        JvpUnitMode::StrictSameUnit,
        &[q(u_m.clone())],
        &[q(u_logm.clone())],
        q(u_m.clone()).as_ref(),
        sp,
    )
    .err()
    .ok_or("expected log tangent error")?;
    assert_eq!(err_log.code, E_AD_UNIT_MISMATCH);

    let err_log_ret = check_jvp_units(
        &uenv,
        &interner,
        JvpUnitMode::StrictSameUnit,
        &[q(u_m.clone())],
        &[q(u_m.clone())],
        q(u_logm).as_ref(),
        sp,
    )
    .err()
    .ok_or("expected log return error")?;
    assert_eq!(err_log_ret.code, E_AD_UNIT_MISMATCH);

    // 5. Reject incompatible linear tangent (`m` primal vs `s` tangent).
    let err_lin = check_jvp_units(
        &uenv,
        &interner,
        JvpUnitMode::StrictSameUnit,
        &[q(u_m.clone())],
        &[q(u_s.clone())],
        q(u_m.clone()).as_ref(),
        sp,
    )
    .err()
    .ok_or("expected linear mismatch")?;
    assert_eq!(err_lin.code, E_AD_UNIT_MISMATCH);

    // 6. DirectionalScale: `f(t: s) -> m` with unitless seed `dt = 1` yields `dy: m/s`,
    //    and preserves scale factors (`m^2 / km == 10^-3 m`, NOT `m`).
    let u_mm = uenv
        .resolve_unit_text("mm", &mut interner, sp)
        .map_err(|d| d.headline)?;
    let ds =
        |ps: &[Option<QuantityType>], ts: &[Option<QuantityType>], ret: Option<&QuantityType>| {
            check_jvp_units(
                &uenv,
                &interner,
                JvpUnitMode::DirectionalScale,
                ps,
                ts,
                ret,
                sp,
            )
        };
    let dy_vel = ds(&[q(u_s.clone())], &[None], q(u_m.clone()).as_ref()).map_err(|d| d.headline)?;
    assert_eq!(
        dy_vel.as_ref().map(QuantityType::effective_unit),
        Some(u_mps)
    );
    let dy_multi = ds(
        &[q(u_s.clone()), q(u_mps2.clone())],
        &[q(u_s.clone()), q(u_mps2.clone())],
        q(u_m.clone()).as_ref(),
    )
    .map_err(|d| d.headline)?;
    assert_eq!(
        dy_multi.as_ref().map(QuantityType::effective_unit),
        Some(u_m.clone())
    );
    // Scale preservation: (x: km, dx: m) -> m yields m^2/km (scale 1/1000 == mm), NOT m!
    let dy_scaled = ds(
        &[q(u_km.clone())],
        &[q(u_m.clone())],
        q(u_m.clone()).as_ref(),
    )
    .map_err(|d| d.headline)?
    .ok_or("expected scaled unit")?;
    let exp_scaled = uenv
        .registry()
        .expand_vec_to_base(&dy_scaled.effective_unit().vec);
    let exp_mm = uenv.registry().expand_vec_to_base(&u_mm.vec);
    assert_eq!(exp_scaled.base_vec, exp_mm.base_vec);
    assert_eq!(exp_scaled.rational_factor, exp_mm.rational_factor);
    assert_ne!(exp_scaled.rational_factor, Rat::one());
    // Multi-input scale mismatch: (s, km) with (s, m) -> m must fail (1 m vs 10^-3 m), while (s, km) with (s, km) cancels to m!
    let err_dir_scale = ds(
        &[q(u_s.clone()), q(u_km.clone())],
        &[q(u_s.clone()), q(u_m.clone())],
        q(u_m.clone()).as_ref(),
    )
    .err()
    .ok_or("expected DirectionalScale 1000x mismatch")?;
    assert_eq!(err_dir_scale.code, E_AD_UNIT_MISMATCH);
    let ok_km_cancel = ds(
        &[q(u_s.clone()), q(u_km.clone())],
        &[q(u_s), q(u_km)],
        q(u_m.clone()).as_ref(),
    )
    .map_err(|d| d.headline)?;
    assert_eq!(
        ok_km_cancel.as_ref().map(QuantityType::effective_unit),
        Some(u_m.clone())
    );
    let err_dir_mis = ds(
        &[q(u_m.clone()), q(u_mps2.clone())],
        &[q(u_mps2), q(u_m.clone())],
        q(u_m).as_ref(),
    )
    .err()
    .ok_or("expected directional mismatch")?;
    assert_eq!(err_dir_mis.code, E_AD_UNIT_MISMATCH);

    // 7. Tensor shapes: matching preserved, mismatch rejected.
    let s34 = AdShape::new(vec![3, 4]);
    let s35 = AdShape::new(vec![3, 5]);
    assert_eq!(s34.rank(), 2);
    let out_sh = check_jvp_shapes(&[Some(s34.clone())], &[Some(s34.clone())], Some(&s34), sp)
        .map_err(|d| d.headline)?;
    assert_eq!(out_sh, Some(s34.clone()));
    let err_sh = check_jvp_shapes(&[Some(s34)], &[Some(s35)], None, sp)
        .err()
        .ok_or("expected shape mismatch")?;
    assert_eq!(err_sh.code, E_AD_SHAPE_MISMATCH);

    // 8. End-to-end check_jvp_call with unit_env + shapes attached.
    let mut arena = TypeArena::new();
    let fn_ty = arena.func([arena.f64_ty], arena.f64_ty);
    let f64_arg = [arena.f64_ty];
    let mut req = JvpCheckRequest::applied(fn_ty, ExternalEffects::PURE, &f64_arg, &f64_arg, sp);
    let p_sh = [Some(AdShape::new(vec![2, 2]))];
    let r_sh = AdShape::new(vec![2, 2]);
    req.unit_env = Some(&uenv);
    req.primal_shapes = &p_sh;
    req.tangent_shapes = &p_sh;
    req.return_shape = Some(&r_sh);
    let checked = check_jvp_call(&mut arena, &req, &interner).map_err(|d| d.headline)?;
    assert_eq!(checked.tangent_shape, Some(r_sh));
    Ok(())
}

#[test]
fn surface_unit_jvp_calls_with_real_effect_inference() -> TestRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let src = r#"
pure_sq(x: f64) -> f64 = x * x + 1.0;
pure_add(x: f64, y: f64) -> f64 = x * y + x;

noisy_write(x: f64) -> f64 = {
    print(x);
    x * 2.0
};

demo() -> () = {
    local a = jvp(pure_sq);
    local b = jvp(pure_sq, 3.0, 1.0);
    local c = jvp(pure_add, 2.0, 4.0, 1.0, 0.0);
    local d = jvp((t: f64) -> t * t, 5.0, 1.0);
    local bad_impure = jvp(noisy_write, 3.0, 1.0);
    local bad_lam = jvp((t: f64) -> noisy_write(t), 3.0, 1.0);
    local bad_zero = jvp();
    local bad_odd = jvp(pure_sq, 3.0);
    ()
};
"#;
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let mut prelude = standard_prelude_with_collections(&mut interner);
    prelude.funcs.push(interner.intern("jvp"));
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );

    let report = check_unit_jvp_calls(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut typed,
        &interner,
        Some(nd),
    );
    assert_eq!(
        report.checked_calls.len(),
        4,
        "expected 4 valid jvp sites: {:?}",
        report.diagnostics
    );
    assert!(report.has_errors());
    assert_eq!(
        report.diagnostics.len(),
        4,
        "expected 4 invalid jvp sites: {:?}",
        report.diagnostics
    );
    let impure_count = report
        .diagnostics
        .iter()
        .filter(|d| d.code == E_AD_IMPURE_CALLEE)
        .count();
    let arity_count = report
        .diagnostics
        .iter()
        .filter(|d| d.code == E_AD_ARITY_MISMATCH)
        .count();
    assert_eq!(
        impure_count, 2,
        "expected both noisy_write and impure lambda rejected"
    );
    assert_eq!(
        arity_count, 2,
        "expected both jvp() and odd-arg jvp rejected"
    );
    Ok(())
}

#[test]
fn edge_cases_unknown_handles_record_array_diffclass_unit_kinds_and_surface_decls() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let k1 = interner.intern("angle");
    let k2 = interner.intern("solid");
    let mut arena = TypeArena::new();
    let (f64_t, int_t, bool_t, any_t) = (arena.f64_ty, arena.int_ty, arena.bool_ty, arena.any);

    // DiffClass on Record, Array, (int, bool) Discrete.join(Discrete), (f64, any) NonDiff, unknown TypeId
    let rec_cont = arena.closed_record([(fx, f64_t), (fy, int_t)]);
    let rec_nd = arena.closed_record([(fx, f64_t), (fy, any_t)]);
    let arr_cont = arena.intern(TypeNode::Array {
        elem: f64_t,
        len: None,
    });
    let tup_disc = arena.tuple([int_t, bool_t]);
    assert_eq!(
        classify_differentiability(&mut arena, rec_cont),
        DiffClass::Continuous
    );
    assert_eq!(
        classify_differentiability(&mut arena, rec_nd),
        DiffClass::NonDifferentiable
    );
    assert_eq!(
        classify_differentiability(&mut arena, arr_cont),
        DiffClass::Continuous
    );
    assert_eq!(
        classify_differentiability(&mut arena, tup_disc),
        DiffClass::Discrete
    );
    assert_eq!(
        classify_differentiability(&mut arena, TypeId(9999)),
        DiffClass::NonDifferentiable
    );

    // ad_err_to_diag: UnknownType via callee returning TypeId(9999), plus NotAFunction & NonDifferentiableType
    let bad_ret_fn = arena.func([f64_t], TypeId(9999));
    let req_unk = JvpCheckRequest::curried(bad_ret_fn, ExternalEffects::PURE, sp);
    assert_eq!(
        check_jvp_call(&mut arena, &req_unk, &interner)
            .err()
            .map(|d| d.code.as_str().to_owned()),
        Some(E_AD_NON_DIFFERENTIABLE_TYPE.to_owned())
    );
    let req_not_fn = JvpCheckRequest::curried(f64_t, ExternalEffects::PURE, sp);
    assert_eq!(
        check_jvp_call(&mut arena, &req_not_fn, &interner)
            .err()
            .map(|d| d.code.as_str().to_owned()),
        Some(E_AD_NON_DIFFERENTIABLE_CALLEE.to_owned())
    );
    let nd_fn = arena.func([any_t], f64_t);
    let req_nd = JvpCheckRequest::curried(nd_fn, ExternalEffects::PURE, sp);
    assert_eq!(
        check_jvp_call(&mut arena, &req_nd, &interner)
            .err()
            .map(|d| d.code.as_str().to_owned()),
        Some(E_AD_NON_DIFFERENTIABLE_TYPE.to_owned())
    );

    // Units edge cases: None return/primal, unregistered point axis on tangent & primal, mismatched UnitKind
    let uenv = UnitCheckEnv::with_prelude(&mut interner)?;
    let cu =
        |m, ps: &[Option<QuantityType>], ts: &[Option<QuantityType>], r: Option<&QuantityType>| {
            check_jvp_units(&uenv, &interner, m, ps, ts, r, sp)
        };
    assert!(
        cu(JvpUnitMode::StrictSameUnit, &[None], &[None], None)
            .map_err(|d| d.headline)?
            .is_none()
    );
    let unreg_pt = QuantityType::strict(
        NumericKind::F64,
        Unit::point(UnitAxisId(9999), Rat::zero(), None),
        UnitOrigin::Derived,
    );
    let q_one = QuantityType::strict(NumericKind::F64, Unit::one(), UnitOrigin::Derived);
    assert_eq!(
        cu(
            JvpUnitMode::StrictSameUnit,
            &[Some(q_one.clone())],
            &[Some(unreg_pt.clone())],
            Some(&q_one)
        )
        .err()
        .map(|d| d.code.as_str().to_owned()),
        Some(E_AD_UNIT_MISMATCH.to_owned())
    );
    assert_eq!(
        cu(
            JvpUnitMode::StrictSameUnit,
            &[Some(unreg_pt)],
            &[Some(q_one.clone())],
            Some(&q_one)
        )
        .err()
        .map(|d| d.code.as_str().to_owned()),
        Some(E_AD_UNIT_MISMATCH.to_owned())
    );
    let q_k1 = QuantityType::strict(
        NumericKind::F64,
        Unit::linear(Unit::one().vec, Some(k1)),
        UnitOrigin::Derived,
    );
    let q_k2 = QuantityType::strict(
        NumericKind::F64,
        Unit::linear(Unit::one().vec, Some(k2)),
        UnitOrigin::Derived,
    );
    assert_eq!(
        cu(
            JvpUnitMode::StrictSameUnit,
            &[Some(q_k1.clone())],
            &[Some(q_k2.clone())],
            Some(&q_k1)
        )
        .err()
        .map(|d| d.code.as_str().to_owned()),
        Some(E_AD_UNIT_MISMATCH.to_owned())
    );
    let dir_mixed = cu(
        JvpUnitMode::DirectionalScale,
        &[Some(q_k1.clone())],
        &[Some(q_k2)],
        Some(&q_k1),
    )
    .map_err(|d| d.headline)?
    .ok_or("expected directional unit result")?;
    assert_eq!(dir_mixed.effective_unit().kind, None);

    // Rich AST surface walk: @annotated decl, top-level bind, default param, nested block (with & without tail) + local fn, unknown idents
    let rich_src = r#"
type Scalar = f64;
@inline
sq(x: f64 = 1.0) -> f64 = x * x;
top_j = jvp(sq);
driver(x: f64) -> () = {
    local_sq(v: f64) -> f64 = v * v;
    local _no_tail = { _tmp = 1.0; };
    local a = jvp(local_sq, x, 1.0);
    local b = jvp((t: f64 = 2.0) -> t + 1.0, x, 1.0);
    local _u1 = jvp(missing_fn, 1.0, 1.0);
    local _u2 = jvp(sq, missing_arg, 1.0);
    local _u3 = jvp(sq, 1.0, missing_tan);
    ()
};
"#;
    let parsed = parse_module(FileId(1), rich_src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let mut prelude = standard_prelude_with_collections(&mut interner);
    prelude.funcs.push(interner.intern("jvp"));
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(rich_src),
    );
    let report = check_unit_jvp_calls(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut typed,
        &interner,
        None,
    );
    assert_eq!(report.checked_calls.len(), 5);
    assert_eq!(report.diagnostics.len(), 1);

    // Clearing expr_types exercises def_type fallback (single_def_ref) and untyped argument skipping.
    typed.expr_types.clear();
    let fallback_report = check_unit_jvp_calls(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut typed,
        &interner,
        None,
    );
    assert!(
        !fallback_report.checked_calls.is_empty(),
        "top_j = jvp(sq) resolves sq via def_type fallback"
    );
    Ok(())
}

#[test]
fn surface_nested_jvp_kink_detection_and_unitless_return_directional_scale() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");

    // 1. DirectionalScale with return_unit: None rejects incompatible (dt: s, dx: s) for f(t: s, x: m) -> f64
    let mut uenv = UnitCheckEnv::with_prelude(&mut interner)?;
    let u_m = uenv
        .resolve_unit_text("m", &mut interner, sp)
        .map_err(|d| d.headline)?;
    let u_s = uenv
        .resolve_unit_text("s", &mut interner, sp)
        .map_err(|d| d.headline)?;
    let q = |u| {
        Some(QuantityType::strict(
            NumericKind::F64,
            u,
            UnitOrigin::Written,
        ))
    };
    let err_none_ret = check_jvp_units(
        &uenv,
        &interner,
        JvpUnitMode::DirectionalScale,
        &[q(u_s.clone()), q(u_m.clone())],
        &[q(u_s.clone()), q(u_s.clone())],
        None,
        sp,
    )
    .err()
    .ok_or("expected DirectionalScale mismatch when return_unit is None")?;
    assert_eq!(err_none_ret.code, E_AD_UNIT_MISMATCH);

    let ok_none_ret = check_jvp_units(
        &uenv,
        &interner,
        JvpUnitMode::DirectionalScale,
        &[q(u_s.clone()), q(u_m.clone())],
        &[q(u_s), q(u_m)],
        None,
        sp,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(ok_none_ret, None);

    // 2. Post-order nested jvp(jvp(f)) + surface kink detection (direct abs, transitive call, lambda min, method abs)
    let src = r#"
pure_sq(x: f64) -> f64 = x * x;
min(a: f64, b: f64) -> f64 = if a < b { a } else { b };
kinky_abs(x: f64) -> f64 = abs(x);
call_kinky(x: f64) -> f64 = kinky_abs(x);
method_kinky(x: f64) -> f64 = x.abs();
driver(x: f64) -> () = {
    local a = jvp(pure_sq, x, 1.0);
    local b = jvp(call_kinky, x, 1.0);
    local c = jvp(method_kinky, x, 1.0);
    local d = jvp((u: f64) -> min(u, 1.0), x, 1.0);
    local e = jvp(jvp(pure_sq));
    local f = jvp(jvp(pure_sq), 2.0, 1.0, 1.0, 0.0);
    local g = jvp(jvp(kinky_abs));
    ()
};
"#;
    let parsed = parse_module(FileId(2), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let mut prelude = standard_prelude_with_collections(&mut interner);
    prelude.funcs.push(interner.intern("jvp"));
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    let report = check_unit_jvp_calls(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut typed,
        &interner,
        Some(nd),
    );
    assert!(
        report.diagnostics.is_empty(),
        "unexpected JVP diagnostics: {:?}",
        report.diagnostics
    );
    // 10 jvp sites: a, b, c, d, inner(e), outer(e), inner(f), outer(f), inner(g), outer(g)
    assert_eq!(report.checked_calls.len(), 10);
    // Smooth sites (a, inner/outer e, inner/outer f) have may_produce_not_diff == false
    // Kinky sites (b, c, d, inner/outer g) have may_produce_not_diff == true
    let kinky_count = report
        .checked_calls
        .iter()
        .filter(|s| s.typed.may_produce_not_diff)
        .count();
    let smooth_count = report
        .checked_calls
        .iter()
        .filter(|s| !s.typed.may_produce_not_diff)
        .count();
    assert_eq!(
        kinky_count, 5,
        "expected 5 kinky jvp sites (b, c, d, inner g, outer g)"
    );
    assert_eq!(
        smooth_count, 5,
        "expected 5 smooth jvp sites (a, inner/outer e, inner/outer f)"
    );
    // Verify outer applied jvp(jvp(pure_sq), 2.0, 1.0, 1.0, 0.0) returns nested tuple ((f64, f64), (f64, f64))
    let nested_applied = report
        .checked_calls
        .iter()
        .find(|s| {
            s.typed.result_ty != s.typed.curried_fn_ty && s.typed.param_tangent_tys.len() == 2
        })
        .ok_or("missing outer applied jvp(jvp(pure_sq), ...)")?;
    assert!(matches!(
        typed.arena.get(nested_applied.typed.primal_ret_ty),
        Some(TypeNode::Tuple(elems)) if elems.len() == 2
    ));
    assert!(matches!(
        typed.arena.get(nested_applied.typed.tangent_ret_ty),
        Some(TypeNode::Tuple(elems)) if elems.len() == 2
    ));
    // Verify kinky site tangent_ret_ty carries #notDifferentiable union!
    let kinky_site = report
        .checked_calls
        .iter()
        .find(|s| s.typed.may_produce_not_diff && s.typed.result_ty != s.typed.curried_fn_ty)
        .ok_or("missing applied kinky site")?;
    assert!(matches!(
        typed.arena.get(kinky_site.typed.tangent_ret_ty),
        Some(TypeNode::Union(arms)) if arms.iter().any(|&a| matches!(typed.arena.get(a), Some(TypeNode::Atom(s)) if *s == nd))
    ));
    Ok(())
}
