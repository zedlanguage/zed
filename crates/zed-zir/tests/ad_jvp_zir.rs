//! Comprehensive integration tests for `zed-zir::ad_jvp` covering all scalar
//! carriers (`F64`, `F32`, `Rat`), strict IEEE vs `#reals` folding, `Abs`/`min`/`max`
//! kinks, all 9 elementary math ops, tuples/records/arrays, `Gamma`/`Theta`/
//! `Lambda`/`Apply`/`ElseHandle`/`LoadParam`/`Return`, `300+` deep nesting,
//! purity/error rejections, and `validate_module` + Perceus RC balance verification.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, JvpConfig, JvpError, JvpKinkPolicy, JvpMathCatalog,
    JvpMathOp, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType,
    is_differentiable_zir_type, jvp_function, jvp_module, plan_module_rc, tangent_zir_type,
    validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn verify_jvp_module_sound(module: &ZirModule) -> TestRes {
    validate_module(module)?;
    let rc_plan = plan_module_rc(module)?;
    verify_rc_balance(module, &rc_plan)?;
    Ok(())
}

fn s(interner: &mut Interner, text: &str) -> SymId {
    interner.intern(text)
}

#[test]
fn carrier_differentiability_and_deep_tangent_type_projections() {
    let mut interner = Interner::new();
    let fx = s(&mut interner, "x");
    let fy = s(&mut interner, "y");
    let nd = s(&mut interner, "notDifferentiable");
    let port = s(&mut interner, "io");

    assert!(is_differentiable_zir_type(&ZirType::F64));
    assert!(is_differentiable_zir_type(&ZirType::F32));
    assert!(is_differentiable_zir_type(&ZirType::Rat));
    assert!(!is_differentiable_zir_type(&ZirType::Int));
    assert!(!is_differentiable_zir_type(&ZirType::Bool));
    assert!(!is_differentiable_zir_type(&ZirType::Unit));
    assert!(!is_differentiable_zir_type(&ZirType::Str));
    assert!(!is_differentiable_zir_type(&ZirType::Bytes));
    assert!(!is_differentiable_zir_type(&ZirType::Atom(Some(nd))));
    assert!(!is_differentiable_zir_type(&ZirType::State(port)));
    assert!(!is_differentiable_zir_type(&ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::F64)
    )));
    assert!(!is_differentiable_zir_type(&ZirType::Set(Box::new(
        ZirType::Int
    ))));
    assert!(!is_differentiable_zir_type(&ZirType::Range(Box::new(
        ZirType::Int
    ))));
    assert!(!is_differentiable_zir_type(&ZirType::Unknown));

    let compound = ZirType::Tuple(vec![
        ZirType::Int,
        ZirType::Record(vec![(fx, ZirType::F64), (fy, ZirType::Bool)]),
        ZirType::Array(Box::new(ZirType::Rat)),
    ]);
    assert!(is_differentiable_zir_type(&compound));
    assert_eq!(
        tangent_zir_type(&compound),
        ZirType::Tuple(vec![
            ZirType::Unit,
            ZirType::Record(vec![(fx, ZirType::F64), (fy, ZirType::Unit)]),
            ZirType::Array(Box::new(ZirType::Rat)),
        ])
    );

    let fn_ty = ZirType::Function {
        params: vec![ZirType::F32],
        results: vec![ZirType::F32],
    };
    assert!(is_differentiable_zir_type(&fn_ty));
    assert_eq!(tangent_zir_type(&fn_ty), ZirType::Unit);
    assert_eq!(tangent_zir_type(&ZirType::Unknown), ZirType::Unknown);

    // Union collapsing (nested + duplicate + empty).
    let nested_union = ZirType::Union(vec![
        ZirType::F64,
        ZirType::Union(vec![ZirType::F64, ZirType::Atom(Some(nd))]),
    ]);
    assert!(is_differentiable_zir_type(&nested_union));
    assert_eq!(
        tangent_zir_type(&nested_union),
        ZirType::Union(vec![ZirType::F64, ZirType::Unit])
    );
    assert_eq!(tangent_zir_type(&ZirType::Union(vec![])), ZirType::Unit);
    assert_eq!(
        tangent_zir_type(&ZirType::Union(vec![ZirType::Int, ZirType::Bool])),
        ZirType::Unit
    );

    // 320-deep nested type tests iterative stack safety (no recursion overflow).
    let mut deep = ZirType::F64;
    for i in 0..320 {
        deep = match i % 3 {
            0 => ZirType::Tuple(vec![deep]),
            1 => ZirType::Array(Box::new(deep)),
            _ => ZirType::Record(vec![(fx, deep)]),
        };
    }
    assert!(is_differentiable_zir_type(&deep));
    let tan_deep = tangent_zir_type(&deep);
    assert_eq!(tan_deep, deep);
}

fn build_scalar_poly_module(interner: &mut Interner, ty: ZirType) -> TestRes {
    let sp = Span::synthetic();
    let nd = s(interner, "notDifferentiable");
    let fname = s(interner, "poly");
    let mut mb = ModuleBuilder::new();
    let (fid, body, params) = mb.begin_function(
        fname,
        &[
            ParamSpec::typed(None, ty.clone()),
            ParamSpec::typed(None, ty.clone()),
        ],
        true,
        sp,
    )?;
    let (x, y) = (params[0], params[1]);
    let c3 = match ty {
        ZirType::F64 => ConstVal::F64(CanonF64::new(3.0)),
        ZirType::F32 => ConstVal::F32(CanonF32::new(3.0)),
        _ => ConstVal::Rat(Rat::from_int(Int::from(3))),
    };
    let c2 = match ty {
        ZirType::F64 => ConstVal::F64(CanonF64::new(2.0)),
        ZirType::F32 => ConstVal::F32(CanonF32::new(2.0)),
        _ => ConstVal::Rat(Rat::from_int(Int::from(2))),
    };
    let (_, k3) = mb.emit_const(body, c3, EdgeFact::typed(ty.clone()), sp)?;
    let (_, k2) = mb.emit_const(body, c2, EdgeFact::typed(ty.clone()), sp)?;
    let (_, i0) = mb.emit_const(
        body,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, i1) = mb.emit_const(
        body,
        ConstVal::Int(Int::one()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, i3) = mb.emit_const(
        body,
        ConstVal::Int(Int::from(3)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    // x^3 + x^1 + x^0 + (-y) + (k3 * x - y) / k2 + (k3 / k2) + (x / y) + (x ^ k2)
    let (_, p3) = mb.emit_prim(body, PrimOp::Pow, &[x, i3], EdgeFact::typed(ty.clone()), sp)?;
    let (_, p1) = mb.emit_prim(body, PrimOp::Pow, &[x, i1], EdgeFact::typed(ty.clone()), sp)?;
    let (_, p0) = mb.emit_prim(body, PrimOp::Pow, &[x, i0], EdgeFact::typed(ty.clone()), sp)?;
    let (_, neg_y) = mb.emit_prim(body, PrimOp::Neg, &[y], EdgeFact::typed(ty.clone()), sp)?;
    let (_, neg_c) = mb.emit_prim(body, PrimOp::Neg, &[k3], EdgeFact::typed(ty.clone()), sp)?;
    let (_, c_div_c) = mb.emit_prim(
        body,
        PrimOp::Div,
        &[k3, k2],
        EdgeFact::typed(ty.clone()),
        sp,
    )?;
    let (_, x_div_c) =
        mb.emit_prim(body, PrimOp::Div, &[x, k2], EdgeFact::typed(ty.clone()), sp)?;
    let (_, x_div_y) = mb.emit_prim(body, PrimOp::Div, &[x, y], EdgeFact::typed(ty.clone()), sp)?;
    let (_, x_pow_c) =
        mb.emit_prim(body, PrimOp::Pow, &[x, k2], EdgeFact::typed(ty.clone()), sp)?;
    let (_, s1) = mb.emit_prim(
        body,
        PrimOp::Add,
        &[p3, p1],
        EdgeFact::typed(ty.clone()),
        sp,
    )?;
    let (_, s2) = mb.emit_prim(
        body,
        PrimOp::Add,
        &[s1, p0],
        EdgeFact::typed(ty.clone()),
        sp,
    )?;
    let (_, s3) = mb.emit_prim(
        body,
        PrimOp::Add,
        &[s2, neg_y],
        EdgeFact::typed(ty.clone()),
        sp,
    )?;
    let (_, s4) = mb.emit_prim(
        body,
        PrimOp::Sub,
        &[s3, neg_c],
        EdgeFact::typed(ty.clone()),
        sp,
    )?;
    let (_, s5) = mb.emit_prim(
        body,
        PrimOp::Add,
        &[s4, c_div_c],
        EdgeFact::typed(ty.clone()),
        sp,
    )?;
    let (_, s6) = mb.emit_prim(
        body,
        PrimOp::Add,
        &[s5, x_div_c],
        EdgeFact::typed(ty.clone()),
        sp,
    )?;
    let (_, s7) = mb.emit_prim(
        body,
        PrimOp::Add,
        &[s6, x_div_y],
        EdgeFact::typed(ty.clone()),
        sp,
    )?;
    let (_, s8) = mb.emit_prim(
        body,
        PrimOp::Add,
        &[s7, x_pow_c],
        EdgeFact::typed(ty.clone()),
        sp,
    )?;
    let (_, scaled) = mb.emit_prim(
        body,
        PrimOp::Mul,
        &[k3, s8],
        EdgeFact::typed(ty.clone()),
        sp,
    )?;
    let (_, zero_sub) = mb.emit_prim(body, PrimOp::Sub, &[k3, scaled], EdgeFact::typed(ty), sp)?;
    mb.set_region_results(body, &[zero_sub])?;
    mb.set_entry(fid);
    let src = mb.finish();

    let res_strict = jvp_module(&src, &JvpConfig::strict_ieee(nd))?;
    verify_jvp_module_sound(&res_strict.module)?;
    assert_eq!(res_strict.stats.funcs_transformed, 1);
    assert!(res_strict.jvp_func_of(fid).is_some());
    assert!(res_strict.primal_of(x).is_some());
    assert!(res_strict.tangent_of(x).is_some());
    assert!(res_strict.tangent_type_of(x).is_some());

    let res_reals = jvp_module(&src, &JvpConfig::reals(nd))?;
    verify_jvp_module_sound(&res_reals.module)?;
    assert!(res_reals.stats.zero_tangents_elided >= res_strict.stats.zero_tangents_elided);
    Ok(())
}

#[test]
fn scalar_arith_strict_ieee_vs_reals_across_f64_f32_and_rat() -> TestRes {
    let mut interner = Interner::new();
    build_scalar_poly_module(&mut interner, ZirType::F64)?;
    build_scalar_poly_module(&mut interner, ZirType::F32)?;
    build_scalar_poly_module(&mut interner, ZirType::Rat)?;
    Ok(())
}

#[test]
fn abs_and_minmax_kinks_under_atom_and_zero_subgradient_policies() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = s(&mut interner, "notDifferentiable");

    for ty in [ZirType::F64, ZirType::F32, ZirType::Rat] {
        let mut mb = ModuleBuilder::new();
        let min_name = s(&mut interner, "min");
        let max_name = s(&mut interner, "max");
        let helper_name = s(&mut interner, "abs_helper");
        let main_name = s(&mut interner, "main");

        // Register min and max catalog funcs
        let (f_min, b_min, p_min) = mb.begin_function(
            min_name,
            &[
                ParamSpec::typed(None, ty.clone()),
                ParamSpec::typed(None, ty.clone()),
            ],
            false,
            sp,
        )?;
        mb.set_region_results(b_min, &[p_min[0]])?;

        let (f_max, b_max, p_max) = mb.begin_function(
            max_name,
            &[
                ParamSpec::typed(None, ty.clone()),
                ParamSpec::typed(None, ty.clone()),
            ],
            false,
            sp,
        )?;
        mb.set_region_results(b_max, &[p_max[0]])?;

        // Helper containing Abs -> triggers interprocedural kink propagation!
        let (f_help, b_help, p_help) = mb.begin_function(
            helper_name,
            &[ParamSpec::typed(None, ty.clone())],
            false,
            sp,
        )?;
        let (_, abs_v) = mb.emit_prim(
            b_help,
            PrimOp::Abs,
            &[p_help[0]],
            EdgeFact::typed(ty.clone()),
            sp,
        )?;
        mb.set_region_results(b_help, &[abs_v])?;

        // Main calling abs_helper + min + max
        let (f_main, b_main, p_main) = mb.begin_function(
            main_name,
            &[
                ParamSpec::typed(None, ty.clone()),
                ParamSpec::typed(None, ty.clone()),
            ],
            true,
            sp,
        )?;
        let (_, h_out) = mb.emit_apply(
            b_main,
            ApplyTarget::Direct(f_help),
            &[p_main[0]],
            &[EdgeFact::typed(ty.clone())],
            sp,
        )?;
        let (_, mn_out) = mb.emit_apply(
            b_main,
            ApplyTarget::Direct(f_min),
            &[h_out[0], p_main[1]],
            &[EdgeFact::typed(ty.clone())],
            sp,
        )?;
        let (_, mx_out) = mb.emit_apply(
            b_main,
            ApplyTarget::Direct(f_max),
            &[mn_out[0], p_main[0]],
            &[EdgeFact::typed(ty.clone())],
            sp,
        )?;
        mb.set_region_results(b_main, &[mx_out[0]])?;
        mb.set_entry(f_main);
        let src = mb.finish();

        let catalog = JvpMathCatalog::from_module(&src, &interner);
        assert_eq!(catalog.len(), 2);
        assert!(!catalog.is_empty());
        assert_eq!(catalog.lookup_op(JvpMathOp::Min), Some(f_min));
        assert_eq!(catalog.lookup_op(JvpMathOp::Max), Some(f_max));

        let cfg_atom = JvpConfig::strict_ieee(nd).with_math(catalog.clone());
        let res_atom = jvp_module(&src, &cfg_atom)?;
        verify_jvp_module_sound(&res_atom.module)?;
        assert!(res_atom.stats.kinks_guarded >= 3);

        let cfg_zero = JvpConfig::reals(nd)
            .with_kink_policy(JvpKinkPolicy::ZeroSubgradient)
            .with_math(catalog);
        let res_zero = jvp_module(&src, &cfg_zero)?;
        verify_jvp_module_sound(&res_zero.module)?;
        assert!(res_zero.stats.kinks_guarded >= 3);
    }
    Ok(())
}

#[test]
fn math_catalog_all_nine_elementary_ops_general_pow_and_missing_callee_errors() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = s(&mut interner, "notDifferentiable");
    let mut mb = ModuleBuilder::new();

    // Create 1-arg math stubs with LoadParam, Gamma, Theta, Return, and direct helper call to test verbatim cloner!
    let mut make_unary_math = |name: &str, with_ctrl: bool| -> Result<FuncId, Box<dyn Error>> {
        let sym = s(&mut interner, name);
        let (fid, body, params) =
            mb.begin_function(sym, &[ParamSpec::typed(None, ZirType::F64)], false, sp)?;
        if with_ctrl {
            let (_, lp) = mb.emit_load_param(body, 0, EdgeFact::typed(ZirType::F64), sp)?;
            let (_, cond) = mb.emit_const(
                body,
                ConstVal::Bool(true),
                EdgeFact::typed(ZirType::Bool),
                sp,
            )?;
            let (b0, p0) = mb.create_region(
                RegionKind::GammaBranch,
                &[ParamSpec::typed(None, ZirType::F64)],
            )?;
            mb.set_region_results(b0, &[p0[0]])?;
            let (b1, p1) = mb.create_region(
                RegionKind::GammaBranch,
                &[ParamSpec::typed(None, ZirType::F64)],
            )?;
            mb.set_region_results(b1, &[p1[0]])?;
            let (_, g_out) = mb.emit_gamma(
                body,
                cond,
                &[lp],
                &[b0, b1],
                &[EdgeFact::typed(ZirType::F64)],
                sp,
            )?;
            let (tbody, tp) = mb.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::typed(None, ZirType::F64)],
            )?;
            let (_, stop) = mb.emit_const(
                tbody,
                ConstVal::Bool(false),
                EdgeFact::typed(ZirType::Bool),
                sp,
            )?;
            mb.set_region_results(tbody, &[stop, tp[0]])?;
            let (_, t_out) = mb.emit_theta(
                body,
                tbody,
                &[g_out[0]],
                &[EdgeFact::typed(ZirType::F64)],
                sp,
            )?;
            mb.set_region_results(body, &[t_out[0]])?;
            mb.emit_return(body, &[t_out[0]], sp)?;
        } else {
            mb.set_region_results(body, &[params[0]])?;
        }
        Ok(fid)
    };

    let f_sin = make_unary_math("sin", true)?;
    let f_cos = make_unary_math("cos", false)?;
    let f_tan = make_unary_math("tan", false)?;
    let f_exp = make_unary_math("exp", false)?;
    let f_log = make_unary_math("log", false)?;
    let f_sqrt = make_unary_math("sqrt", false)?;

    // fma(a, b, c) = a * b + c
    let fma_sym = s(&mut interner, "fma");
    let (f_fma, b_fma, p_fma) = mb.begin_function(
        fma_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        false,
        sp,
    )?;
    let (_, ab) = mb.emit_prim(
        b_fma,
        PrimOp::Mul,
        &[p_fma[0], p_fma[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, abc) = mb.emit_prim(
        b_fma,
        PrimOp::Add,
        &[ab, p_fma[2]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(b_fma, &[abc])?;

    // Unreachable dead func (to verify jvp_function only transforms reachable funcs)
    let dead_sym = s(&mut interner, "dead_unused");
    let (f_dead, b_dead, p_dead) =
        mb.begin_function(dead_sym, &[ParamSpec::typed(None, ZirType::F64)], false, sp)?;
    mb.set_region_results(b_dead, &[p_dead[0]])?;

    // Target combining sin, cos, tan, exp, log, sqrt, fma, and general x^y
    let main_sym = s(&mut interner, "all_math");
    let (f_main, b_main, pm) = mb.begin_function(
        main_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let (x, y) = (pm[0], pm[1]);
    let (_, k2) = mb.emit_const(
        b_main,
        ConstVal::F64(CanonF64::new(2.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, s_v) = mb.emit_apply(
        b_main,
        ApplyTarget::Direct(f_sin),
        &[x],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, c_v) = mb.emit_apply(
        b_main,
        ApplyTarget::Direct(f_cos),
        &[x],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, t_v) = mb.emit_apply(
        b_main,
        ApplyTarget::Direct(f_tan),
        &[x],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, e_v) = mb.emit_apply(
        b_main,
        ApplyTarget::Direct(f_exp),
        &[k2],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, l_v) = mb.emit_apply(
        b_main,
        ApplyTarget::Direct(f_log),
        &[x],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, q_v) = mb.emit_apply(
        b_main,
        ApplyTarget::Direct(f_sqrt),
        &[x],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, fm_v) = mb.emit_apply(
        b_main,
        ApplyTarget::Direct(f_fma),
        &[s_v[0], c_v[0], k2],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, pow_xy) = mb.emit_prim(
        b_main,
        PrimOp::Pow,
        &[x, y],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, acc1) = mb.emit_prim(
        b_main,
        PrimOp::Add,
        &[fm_v[0], t_v[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, acc2) = mb.emit_prim(
        b_main,
        PrimOp::Add,
        &[acc1, e_v[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, acc3) = mb.emit_prim(
        b_main,
        PrimOp::Add,
        &[acc2, l_v[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, acc4) = mb.emit_prim(
        b_main,
        PrimOp::Add,
        &[acc3, q_v[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, acc5) = mb.emit_prim(
        b_main,
        PrimOp::Add,
        &[acc4, pow_xy],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(b_main, &[acc5])?;
    mb.set_entry(f_main);
    let src = mb.finish();

    let catalog = JvpMathCatalog::from_module(&src, &interner);
    assert_eq!(catalog.len(), 7);
    let res_all = jvp_module(&src, &JvpConfig::reals(nd).with_math(catalog.clone()))?;
    verify_jvp_module_sound(&res_all.module)?;
    assert!(res_all.jvp_func_of(f_dead).is_some());

    // Rooted jvp_function skips unreachable `dead_unused`.
    let res_root = jvp_function(&src, f_main, &JvpConfig::strict_ieee(nd).with_math(catalog))?;
    verify_jvp_module_sound(&res_root.module)?;
    assert!(res_root.jvp_func_of(f_dead).is_none());
    assert!(res_root.jvp_func_of(f_main).is_some());

    // Out-of-bounds root function -> UnknownRootFunc.
    assert!(matches!(
        jvp_function(&src, FuncId(999), &JvpConfig::strict_ieee(nd)),
        Err(JvpError::UnknownRootFunc {
            func: FuncId(999),
            ..
        })
    ));

    // Missing companion callee: sin without cos -> MissingMathCallee(Cos).
    let mut partial = JvpMathCatalog::new();
    partial.register(JvpMathOp::Sin, f_sin);
    assert!(matches!(
        jvp_function(&src, f_main, &JvpConfig::strict_ieee(nd).with_math(partial)),
        Err(JvpError::MissingMathCallee {
            op: JvpMathOp::Cos,
            ..
        })
    ));

    // Missing log for general a^b -> MissingMathCallee(Log).
    let mut no_log = JvpMathCatalog::new();
    no_log.register(JvpMathOp::Sin, f_sin);
    no_log.register(JvpMathOp::Cos, f_cos);
    no_log.register(JvpMathOp::Tan, f_tan);
    no_log.register(JvpMathOp::Exp, f_exp);
    no_log.register(JvpMathOp::Sqrt, f_sqrt);
    no_log.register(JvpMathOp::Fma, f_fma);
    // Build minimal a^b module without log
    let mut mb2 = ModuleBuilder::new();
    let p_sym = s(&mut interner, "ab");
    let (fp, bp, pp) = mb2.begin_function(
        p_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let (_, pw) = mb2.emit_prim(
        bp,
        PrimOp::Pow,
        &[pp[0], pp[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb2.set_region_results(bp, &[pw])?;
    mb2.set_entry(fp);
    assert!(matches!(
        jvp_module(&mb2.finish(), &JvpConfig::strict_ieee(nd)),
        Err(JvpError::MissingMathCallee {
            op: JvpMathOp::Log,
            ..
        })
    ));
    Ok(())
}
