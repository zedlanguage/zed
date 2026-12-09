//! Edge-case integration tests for `zed-zir::ad_jvp`: canonical math op names,
//! `F32`/`Rat` carriers, math helper direct-call cloning, `Pow` fast paths,
//! `(Zero, Zero)` elision, `Union([Scalar, Atom])` carriers, and error paths.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, Int, Rat};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, JvpConfig, JvpError, JvpKinkPolicy, JvpMathCatalog, JvpMathOp,
    ModuleBuilder, ParamSpec, PortOp, PrimOp, RegionKind, ZirModule, ZirType, jvp_function,
    jvp_module, plan_module_rc, validate_module, verify_rc_balance,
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
fn canonical_names_f32_rat_math_pow_zero_elision_and_clone_math_edges() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = s(&mut interner, "notDifferentiable");
    let other_atom = s(&mut interner, "divByZero");
    let port = s(&mut interner, "io");

    // Exercise all 9 JvpMathOp::canonical_name arms.
    let expected = [
        (JvpMathOp::Sin, "sin"),
        (JvpMathOp::Cos, "cos"),
        (JvpMathOp::Tan, "tan"),
        (JvpMathOp::Exp, "exp"),
        (JvpMathOp::Log, "log"),
        (JvpMathOp::Sqrt, "sqrt"),
        (JvpMathOp::Fma, "fma"),
        (JvpMathOp::Min, "min"),
        (JvpMathOp::Max, "max"),
    ];
    for (op, name) in expected {
        assert_eq!(op.canonical_name(), name);
    }

    // F32 + Rat math (tan uses one_const, sqrt uses two_const, tan helper calls sin/cos -> clone_math Direct apply!),
    // plus Pow fast paths (x^2, const^3, const^2.5, x^zero_tan_var), (const + const) zero elision,
    // Rat const mul/div, fma with constant zero tangent under Reals, and Union([F64, Atom]) arithmetic.
    let mut mb = ModuleBuilder::new();
    let f32_sin = s(&mut interner, "sin");
    let f32_cos = s(&mut interner, "cos");
    let f32_tan = s(&mut interner, "tan");
    let f32_sqrt = s(&mut interner, "sqrt");
    let f32_fma = s(&mut interner, "fma");
    let f32_log = s(&mut interner, "log");
    let f32_dup = s(&mut interner, "sin");
    let (fsin, bsin, psin) =
        mb.begin_function(f32_sin, &[ParamSpec::typed(None, ZirType::F32)], false, sp)?;
    mb.set_region_results(bsin, &[psin[0]])?;
    let (fcos, bcos, pcos) =
        mb.begin_function(f32_cos, &[ParamSpec::typed(None, ZirType::F32)], false, sp)?;
    mb.set_region_results(bcos, &[pcos[0]])?;
    // tan helper calls sin & cos directly -> exercises clone_math Direct callee remapping!
    let (ftan, btan, ptan) =
        mb.begin_function(f32_tan, &[ParamSpec::typed(None, ZirType::F32)], false, sp)?;
    let (_, s_o) = mb.emit_apply(
        btan,
        ApplyTarget::Direct(fsin),
        &[ptan[0]],
        &[EdgeFact::typed(ZirType::F32)],
        sp,
    )?;
    let (_, c_o) = mb.emit_apply(
        btan,
        ApplyTarget::Direct(fcos),
        &[ptan[0]],
        &[EdgeFact::typed(ZirType::F32)],
        sp,
    )?;
    let (_, q_tan) = mb.emit_prim(
        btan,
        PrimOp::Div,
        &[s_o[0], c_o[0]],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    mb.set_region_results(btan, &[q_tan])?;
    // sqrt with Unknown return edge fact -> exercises populate_math_wrapper_func param-carrier fallback!
    let (fsqrt, bsqrt, psqrt) =
        mb.begin_function(f32_sqrt, &[ParamSpec::typed(None, ZirType::F32)], false, sp)?;
    let (_, u_sq) = mb.emit_prim(bsqrt, PrimOp::Neg, &[psqrt[0]], EdgeFact::unknown(), sp)?;
    mb.set_region_results(bsqrt, &[u_sq])?;
    let (ffma, bfma, pfma) = mb.begin_function(
        f32_fma,
        &[
            ParamSpec::typed(None, ZirType::F32),
            ParamSpec::typed(None, ZirType::F32),
            ParamSpec::typed(None, ZirType::F32),
        ],
        false,
        sp,
    )?;
    mb.set_region_results(bfma, &[pfma[0]])?;
    let (flog, blog, plog) =
        mb.begin_function(f32_log, &[ParamSpec::typed(None, ZirType::F32)], false, sp)?;
    mb.set_region_results(blog, &[plog[0]])?;
    // Duplicate `sin` name -> exercises from_module skip-already-registered branch!
    let (_fdup, bdup, pdup) =
        mb.begin_function(f32_dup, &[ParamSpec::typed(None, ZirType::F32)], false, sp)?;
    mb.set_region_results(bdup, &[pdup[0]])?;

    let main_sym = s(&mut interner, "edge_main");
    let u_f64 = ZirType::Union(vec![ZirType::F64, ZirType::Atom(Some(other_atom))]);
    let u_f32 = ZirType::Union(vec![ZirType::F32, ZirType::Atom(Some(other_atom))]);
    let u_rat = ZirType::Union(vec![ZirType::Rat, ZirType::Atom(Some(other_atom))]);
    let u_mix = ZirType::Union(vec![ZirType::F64, ZirType::F32]);
    let u_int = ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(other_atom))]);
    let (fmain, bm, pm) = mb.begin_function(
        main_sym,
        &[
            ParamSpec::typed(None, ZirType::F32),
            ParamSpec::typed(None, ZirType::Rat),
            ParamSpec::typed(None, u_f64.clone()),
            ParamSpec::typed(None, u_f32.clone()),
            ParamSpec::typed(None, u_rat.clone()),
            ParamSpec::typed(None, u_mix.clone()),
            ParamSpec::typed(None, u_int.clone()),
        ],
        true,
        sp,
    )?;
    let (xf, xr, xu64, xu32, xur, xmix, xuint) = (pm[0], pm[1], pm[2], pm[3], pm[4], pm[5], pm[6]);
    let (_, c0_f32) = mb.emit_const(
        bm,
        ConstVal::F32(CanonF32::new(0.0)),
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, c2_f32) = mb.emit_const(
        bm,
        ConstVal::F32(CanonF32::new(2.5)),
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, c2_int) = mb.emit_const(
        bm,
        ConstVal::Int(Int::from(2)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, c3_int) = mb.emit_const(
        bm,
        ConstVal::Int(Int::from(3)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, t_o) = mb.emit_apply(
        bm,
        ApplyTarget::Direct(ftan),
        &[xf],
        &[EdgeFact::typed(ZirType::F32)],
        sp,
    )?;
    let (_, sq_o) = mb.emit_apply(
        bm,
        ApplyTarget::Direct(fsqrt),
        &[t_o[0]],
        &[EdgeFact::typed(ZirType::F32)],
        sp,
    )?;
    let (_, fm_o) = mb.emit_apply(
        bm,
        ApplyTarget::Direct(ffma),
        &[sq_o[0], c0_f32, c2_f32],
        &[EdgeFact::typed(ZirType::F32)],
        sp,
    )?;
    let (_, cz_sum) = mb.emit_prim(
        bm,
        PrimOp::Add,
        &[c0_f32, c2_f32],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, p_sq) = mb.emit_prim(
        bm,
        PrimOp::Pow,
        &[fm_o[0], c2_int],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, p_ci) = mb.emit_prim(
        bm,
        PrimOp::Pow,
        &[c2_f32, c3_int],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, p_cs) = mb.emit_prim(
        bm,
        PrimOp::Pow,
        &[c2_f32, c2_f32],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, p_gen0) = mb.emit_prim(
        bm,
        PrimOp::Pow,
        &[p_sq, cz_sum],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, f32_a) = mb.emit_prim(
        bm,
        PrimOp::Add,
        &[p_ci, p_cs],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, f32_out) = mb.emit_prim(
        bm,
        PrimOp::Add,
        &[f32_a, p_gen0],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, r2) = mb.emit_const(
        bm,
        ConstVal::Rat(Rat::from_int(Int::from(2))),
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    let (_, r_mul) = mb.emit_prim(
        bm,
        PrimOp::Mul,
        &[xr, r2],
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    let (_, r_div) = mb.emit_prim(
        bm,
        PrimOp::Div,
        &[r2, r_mul],
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    let (_, r_pow) = mb.emit_prim(
        bm,
        PrimOp::Pow,
        &[r_div, r2],
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    let (_, u64_abs) = mb.emit_prim(bm, PrimOp::Abs, &[xu64], EdgeFact::typed(u_f64), sp)?;
    let (_, u32_neg) = mb.emit_prim(bm, PrimOp::Neg, &[xu32], EdgeFact::typed(u_f32), sp)?;
    let (_, ur_neg) = mb.emit_prim(bm, PrimOp::Neg, &[xur], EdgeFact::typed(u_rat), sp)?;
    let (_, _mix_neg) = mb.emit_prim(bm, PrimOp::Neg, &[xmix], EdgeFact::typed(u_mix), sp)?;
    let (_, _int_neg) = mb.emit_prim(bm, PrimOp::Neg, &[xuint], EdgeFact::typed(u_int), sp)?;
    let (_, _sum_r) = mb.emit_prim(
        bm,
        PrimOp::Add,
        &[r_pow, ur_neg],
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    let (_, _sum_f32) = mb.emit_prim(
        bm,
        PrimOp::Add,
        &[f32_out, u32_neg],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    mb.set_region_results(bm, &[u64_abs])?;
    mb.set_entry(fmain);
    let src = mb.finish();
    let cat = JvpMathCatalog::from_module(&src, &interner);
    assert!(cat.lookup_op(JvpMathOp::Log) == Some(flog));
    let res = jvp_module(&src, &JvpConfig::reals(nd).with_math(cat))?;
    verify_jvp_module_sound(&res.module)?;

    // Wrong-arity math call (sin registered for 2-arg fn) -> MalformedOperand
    let mut mb_wa = ModuleBuilder::new();
    let f_bad_sin = s(&mut interner, "sin");
    let (fbs, bbs, pbs) = mb_wa.begin_function(
        f_bad_sin,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        false,
        sp,
    )?;
    mb_wa.set_region_results(bbs, &[pbs[0]])?;
    let f_call = s(&mut interner, "caller");
    let (fc, bc, pc) =
        mb_wa.begin_function(f_call, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, co) = mb_wa.emit_apply(
        bc,
        ApplyTarget::Direct(fbs),
        &[pc[0], pc[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    mb_wa.set_region_results(bc, &[co[0]])?;
    mb_wa.set_entry(fc);
    let wa_mod = mb_wa.finish();
    let mut wa_cat = JvpMathCatalog::new();
    wa_cat.register(JvpMathOp::Sin, fbs);
    assert!(matches!(
        jvp_module(&wa_mod, &JvpConfig::strict_ieee(nd).with_math(wa_cat)),
        Err(JvpError::MalformedOperand { .. })
    ));

    // Math helper containing PortCall -> ImpurePortCall; math helper containing Lambda -> MalformedOperand
    let mut mb_mp = ModuleBuilder::new();
    let f_mp = s(&mut interner, "exp");
    let (fmp, bmp, pmp) = mb_mp.begin_function(
        f_mp,
        &[ParamSpec::typed(None, ZirType::State(port))],
        true,
        sp,
    )?;
    let (_, po) = mb_mp.emit_port_call(
        bmp,
        port,
        PortOp::Read,
        &[pmp[0]],
        &[
            EdgeFact::typed(ZirType::F64),
            EdgeFact::typed(ZirType::State(port)),
        ],
        sp,
    )?;
    mb_mp.set_region_results(bmp, &[po[0], po[1]])?;
    mb_mp.set_entry(fmp);
    let mp_mod = mb_mp.finish();
    let mp_cat = JvpMathCatalog::from_module(&mp_mod, &interner);
    assert!(matches!(
        jvp_module(&mp_mod, &JvpConfig::strict_ieee(nd).with_math(mp_cat)),
        Err(JvpError::ImpurePortCall { .. })
    ));

    let mut mb_ml = ModuleBuilder::new();
    let f_ml = s(&mut interner, "exp");
    let (fml, bml, pml) =
        mb_ml.begin_function(f_ml, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (lb, lp) =
        mb_ml.create_region(RegionKind::Lambda, &[ParamSpec::typed(None, ZirType::F64)])?;
    mb_ml.set_region_results(lb, &[lp[0]])?;
    let (_, _lv) = mb_ml.emit_lambda(
        bml,
        lb,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::F64],
            results: vec![ZirType::F64],
        }),
        sp,
    )?;
    mb_ml.set_region_results(bml, &[pml[0]])?;
    mb_ml.set_entry(fml);
    let ml_mod = mb_ml.finish();
    let ml_cat = JvpMathCatalog::from_module(&ml_mod, &interner);
    assert!(matches!(
        jvp_module(&ml_mod, &JvpConfig::strict_ieee(nd).with_math(ml_cat)),
        Err(JvpError::MalformedOperand { .. })
    ));
    Ok(())
}

#[test]
fn rejects_runtime_int_pow_and_discrete_unit_in_scalar_arith() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = s(&mut interner, "notDifferentiable");
    let f64_f = EdgeFact::typed(ZirType::F64);

    // 1. Runtime integer exponent Pow(x: f64, n: int) -> UnsupportedPrimOp(Pow)
    let mut mb = ModuleBuilder::new();
    let fn_pow = s(&mut interner, "pow_rt_int");
    let (fid, b, p) = mb.begin_function(
        fn_pow,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        sp,
    )?;
    let (_, y) = mb.emit_prim(b, PrimOp::Pow, &[p[0], p[1]], f64_f.clone(), sp)?;
    mb.set_region_results(b, &[y])?;
    mb.set_entry(fid);
    assert!(matches!(
        jvp_module(&mb.finish(), &JvpConfig::strict_ieee(nd)),
        Err(JvpError::UnsupportedPrimOp {
            op: PrimOp::Pow,
            ..
        })
    ));

    // 2. Discrete TangentVal::Unit (Unknown param) into Neg/Abs/Add/Sub/Mul/Div/Pow -> MalformedOperand
    for (name, op, binary) in [
        ("neg_u", PrimOp::Neg, false),
        ("abs_u", PrimOp::Abs, false),
        ("add_u", PrimOp::Add, true),
        ("sub_u", PrimOp::Sub, true),
        ("mul_u", PrimOp::Mul, true),
        ("div_u", PrimOp::Div, true),
        ("pow_u", PrimOp::Pow, true),
    ] {
        let mut mb_u = ModuleBuilder::new();
        let sym = s(&mut interner, name);
        let specs = if binary {
            vec![
                ParamSpec::typed(None, ZirType::Unknown),
                ParamSpec::typed(None, ZirType::F64),
            ]
        } else {
            vec![ParamSpec::typed(None, ZirType::Unknown)]
        };
        let (f_u, b_u, p_u) = mb_u.begin_function(sym, &specs, true, sp)?;
        let ins: Vec<_> = if binary {
            vec![p_u[0], p_u[1]]
        } else {
            vec![p_u[0]]
        };
        let (_, o) = mb_u.emit_prim(b_u, op, &ins, f64_f.clone(), sp)?;
        mb_u.set_region_results(b_u, &[o])?;
        mb_u.set_entry(f_u);
        assert!(
            matches!(
                jvp_module(&mb_u.finish(), &JvpConfig::strict_ieee(nd)),
                Err(JvpError::MalformedOperand { .. })
            ),
            "{name} should reject discrete operand in continuous scalar arithmetic"
        );
    }

    // 3. Pow(x: f64, b: Unknown) in StrictIeee: tb == TangentVal::Unit skips log term cleanly
    let mut mb_pu = ModuleBuilder::new();
    let sym_pu = s(&mut interner, "pow_unit_exp");
    let (f_pu, b_pu, p_pu) = mb_pu.begin_function(
        sym_pu,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Unknown),
        ],
        true,
        sp,
    )?;
    let (_, o_pu) = mb_pu.emit_prim(b_pu, PrimOp::Pow, &[p_pu[0], p_pu[1]], f64_f, sp)?;
    mb_pu.set_region_results(b_pu, &[o_pu])?;
    mb_pu.set_entry(f_pu);
    let res_pu = jvp_module(&mb_pu.finish(), &JvpConfig::strict_ieee(nd))?;
    assert_eq!(res_pu.stats.funcs_transformed, 1);
    Ok(())
}

#[test]
fn rooted_jvp_function_ignores_unreachable_ports_and_covers_carrier_kink() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = s(&mut interner, "notDifferentiable");
    let port = s(&mut interner, "io");
    let ka = s(&mut interner, "a");
    let kb = s(&mut interner, "b");
    let f64_f = EdgeFact::typed(ZirType::F64);

    // 1. Module with pure_sq, unreachable impure main (PortCall), unreachable state_only, unreachable min
    let mut mb = ModuleBuilder::new();
    let f_sq = s(&mut interner, "pure_sq");
    let f_main = s(&mut interner, "main");
    let f_state = s(&mut interner, "state_only");
    let f_min = s(&mut interner, "min");

    let (sq_fid, bsq, psq) =
        mb.begin_function(f_sq, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, sq_out) = mb.emit_prim(bsq, PrimOp::Mul, &[psq[0], psq[0]], f64_f.clone(), sp)?;
    mb.set_region_results(bsq, &[sq_out])?;

    let (main_fid, bm, pm) = mb.begin_function(
        f_main,
        &[ParamSpec::typed(None, ZirType::State(port))],
        true,
        sp,
    )?;
    let (_, po) = mb.emit_port_call(
        bm,
        port,
        PortOp::Read,
        &[pm[0]],
        &[f64_f.clone(), EdgeFact::typed(ZirType::State(port))],
        sp,
    )?;
    mb.set_region_results(bm, &[po[0], po[1]])?;

    let (st_fid, bst, pst) = mb.begin_function(
        f_state,
        &[ParamSpec::typed(None, ZirType::State(port))],
        true,
        sp,
    )?;
    mb.set_region_results(bst, &[pst[0]])?;

    let (min_fid, bmin, pmin) = mb.begin_function(
        f_min,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        false,
        sp,
    )?;
    mb.set_region_results(bmin, &[pmin[0]])?;
    mb.set_entry(main_fid);
    let m = mb.finish();

    let mut cat = JvpMathCatalog::new();
    cat.register(JvpMathOp::Min, min_fid);
    let cfg = JvpConfig::strict_ieee(nd).with_math(cat);

    // Rooted jvp_function on pure_sq SUCCEEDS and keeps unboxed F64 tangent!
    let jvp_sq = jvp_function(&m, sq_fid, &cfg)?;
    let jsq_fid = jvp_sq.func_map.get(sq_fid).copied().ok_or("missing sq")?;
    let jsq_body = jvp_sq
        .module
        .funcs
        .get(jsq_fid)
        .ok_or("missing sq body")?
        .body;
    let dx_vid = jvp_sq
        .module
        .regions
        .get(jsq_body)
        .ok_or("missing reg")?
        .params[1];
    assert_eq!(
        jvp_sq.module.edge_fact(dx_vid).map(|f| &f.ty),
        Some(&ZirType::F64),
        "unreachable min must not box smooth pure_sq tangent"
    );
    verify_jvp_module_sound(&jvp_sq.module)?;

    // Whole-module and impure roots STILL fail closed!
    assert!(matches!(
        jvp_module(&m, &cfg),
        Err(JvpError::ImpurePortCall { .. })
    ));
    assert!(matches!(
        jvp_function(&m, main_fid, &cfg),
        Err(JvpError::ImpurePortCall { .. })
    ));
    assert!(matches!(
        jvp_function(&m, st_fid, &cfg),
        Err(JvpError::StateTokenNotDifferentiable { .. })
    ));

    // 2. Deep carrier_kink coverage: nested Tuple/Record/Array/Union + Function inside aggregates
    let fn_ty = ZirType::Function {
        params: vec![ZirType::F64],
        results: vec![ZirType::F64],
    };
    let tup_nest_ty = ZirType::Tuple(vec![ZirType::F64, ZirType::Int]);
    let rec_nest_ty = ZirType::Record(vec![(ka, ZirType::F64), (kb, ZirType::Int)]);
    let arr_f_ty = ZirType::Array(Box::new(ZirType::F64));
    let other_atom = s(&mut interner, "otherErr");
    let scalar_other_u = ZirType::Union(vec![ZirType::F64, ZirType::Atom(Some(other_atom))]);
    let union_agg_ty = ZirType::Union(vec![tup_nest_ty.clone(), ZirType::Int]);
    let ho_tup_ty = ZirType::Tuple(vec![
        fn_ty.clone(),
        ZirType::Record(vec![(ka, fn_ty.clone())]),
        ZirType::Array(Box::new(fn_ty)),
    ]);

    let mut mb2 = ModuleBuilder::new();
    let f_deep = s(&mut interner, "deep_kink_types");
    let (dfid, bd, pd) = mb2.begin_function(
        f_deep,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Bool),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ho_tup_ty),
            ParamSpec::typed(None, union_agg_ty.clone()),
            ParamSpec::typed(None, scalar_other_u.clone()),
        ],
        true,
        sp,
    )?;
    // Smooth heterogenous join (F64 vs Unit tangent, neither has kink atom -> enter_join !has_kink)
    let (_, _arr_het) = mb2.emit_prim(
        bd,
        PrimOp::ArrayMake,
        &[pd[0], pd[2]],
        EdgeFact::typed(arr_f_ty.clone()),
        sp,
    )?;
    let (_, ax) = mb2.emit_prim(bd, PrimOp::Abs, &[pd[0]], f64_f.clone(), sp)?;
    // Join smooth vs kinky Tuple([F64, Int]) in ArrayMake
    let (_, t_sm) = mb2.emit_prim(
        bd,
        PrimOp::TupleMake,
        &[pd[0], pd[2]],
        EdgeFact::typed(tup_nest_ty.clone()),
        sp,
    )?;
    let (_, t_kn) = mb2.emit_prim(
        bd,
        PrimOp::TupleMake,
        &[ax, pd[2]],
        EdgeFact::typed(tup_nest_ty.clone()),
        sp,
    )?;
    let (_, _arr_t) = mb2.emit_prim(
        bd,
        PrimOp::ArrayMake,
        &[t_sm, t_kn],
        EdgeFact::typed(ZirType::Array(Box::new(tup_nest_ty))),
        sp,
    )?;
    // Join smooth vs kinky Record({a: F64, b: Int}) in ArrayMake
    let (_, ka_c) = mb2.emit_const(
        bd,
        ConstVal::Atom(ka),
        EdgeFact::typed(ZirType::Atom(Some(ka))),
        sp,
    )?;
    let (_, kb_c) = mb2.emit_const(
        bd,
        ConstVal::Atom(kb),
        EdgeFact::typed(ZirType::Atom(Some(kb))),
        sp,
    )?;
    let (_, r_sm) = mb2.emit_prim(
        bd,
        PrimOp::RecordMake,
        &[ka_c, pd[0], kb_c, pd[2]],
        EdgeFact::typed(rec_nest_ty.clone()),
        sp,
    )?;
    let (_, r_kn) = mb2.emit_prim(
        bd,
        PrimOp::RecordMake,
        &[ka_c, ax, kb_c, pd[2]],
        EdgeFact::typed(rec_nest_ty.clone()),
        sp,
    )?;
    let (_, _arr_r) = mb2.emit_prim(
        bd,
        PrimOp::ArrayMake,
        &[r_sm, r_kn],
        EdgeFact::typed(ZirType::Array(Box::new(rec_nest_ty))),
        sp,
    )?;
    // Join smooth vs kinky Array(F64) in ArrayMake (exercises JoinFrame::Array!)
    let (_, a_sm) = mb2.emit_prim(
        bd,
        PrimOp::ArrayMake,
        &[pd[0]],
        EdgeFact::typed(arr_f_ty.clone()),
        sp,
    )?;
    let (_, a_kn) = mb2.emit_prim(
        bd,
        PrimOp::ArrayMake,
        &[ax],
        EdgeFact::typed(arr_f_ty.clone()),
        sp,
    )?;
    let (_, _arr_a) = mb2.emit_prim(
        bd,
        PrimOp::ArrayMake,
        &[a_sm, a_kn],
        EdgeFact::typed(ZirType::Array(Box::new(arr_f_ty.clone()))),
        sp,
    )?;
    // Gamma returning Array(F64), Union([Tuple, Int]), & Union([F64, Atom(other)]) -> all AttachFrame arms!
    let (gf, gfp) = mb2.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::typed(None, arr_f_ty.clone()),
            ParamSpec::typed(None, union_agg_ty.clone()),
            ParamSpec::typed(None, scalar_other_u.clone()),
        ],
    )?;
    mb2.set_region_results(gf, &[gfp[0], gfp[1], gfp[2]])?;
    let (gt, gtp) = mb2.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::typed(None, arr_f_ty.clone()),
            ParamSpec::typed(None, union_agg_ty.clone()),
            ParamSpec::typed(None, scalar_other_u.clone()),
        ],
    )?;
    mb2.set_region_results(gt, &[gtp[0], gtp[1], gtp[2]])?;
    let (_, gouts) = mb2.emit_gamma(
        bd,
        pd[1],
        &[a_kn, pd[4], pd[5]],
        &[gf, gt],
        &[
            EdgeFact::typed(arr_f_ty),
            EdgeFact::typed(union_agg_ty),
            EdgeFact::typed(scalar_other_u),
        ],
        sp,
    )?;
    let (_, i0) = mb2.emit_const(
        bd,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, out_v) = mb2.emit_prim(bd, PrimOp::ArrayGet, &[gouts[0], i0], f64_f, sp)?;
    mb2.set_region_results(bd, &[out_v])?;
    mb2.set_entry(dfid);

    let deep_mod = mb2.finish();
    let jvp_deep = jvp_module(&deep_mod, &JvpConfig::strict_ieee(nd))?;
    assert_eq!(jvp_deep.stats.funcs_transformed, 1);
    verify_jvp_module_sound(&jvp_deep.module)?;
    // ZeroSubgradient exercises attach_not_diff_atom(ty, None) early return!
    let jvp_zero = jvp_module(
        &deep_mod,
        &JvpConfig::strict_ieee(nd).with_kink_policy(JvpKinkPolicy::ZeroSubgradient),
    )?;
    assert_eq!(jvp_zero.stats.funcs_transformed, 1);
    verify_jvp_module_sound(&jvp_zero.module)?;
    Ok(())
}

#[test]
fn jvp_fails_closed_on_parallel_nodes_and_nested_port_calls() -> TestRes {
    use zed_zir::{
        DagChunkMeta, DagInputSource, DagScheduleEmitSpec, ForkMode, JoinMode, ParBoolOp,
        ParForkEmitSpec, WorkQuantum,
    };

    let mut interner = Interner::new();
    let nd = interner.intern("#notDifferentiable");
    let fname = interner.intern("par_fn");
    let pname = interner.intern("io");
    let sp = Span::synthetic();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let p_bool = [ParamSpec::typed(None, ZirType::Bool)];
    let p_f64 = [ParamSpec::typed(None, ZirType::F64)];

    // 1. ParBool fails closed instead of silently returning Ok(()).
    let mut b1 = ModuleBuilder::new();
    let (r1, p1) = b1.create_region(RegionKind::Function, &p_bool)?;
    let fid1 = b1.add_function(fname, r1, true, sp)?;
    let (pb_r1, pb_p1) = b1.create_region(RegionKind::ParBoolBranch, &p_bool)?;
    b1.set_region_results(pb_r1, &[pb_p1[0]])?;
    let (pb_r2, pb_p2) = b1.create_region(RegionKind::ParBoolBranch, &p_bool)?;
    b1.set_region_results(pb_r2, &[pb_p2[0]])?;
    let (_, pb_out) = b1.emit_par_bool(
        r1,
        ParBoolOp::And,
        false,
        &[p1[0]],
        &[pb_r1, pb_r2],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b1.set_region_results(r1, &[pb_out])?;
    b1.set_entry(fid1);
    let m1 = b1.finish();
    validate_module(&m1)?;
    assert!(matches!(
        jvp_function(&m1, fid1, &JvpConfig::strict_ieee(nd)),
        Err(JvpError::MalformedOperand { .. })
    ));

    // 2. ParFork with nested Lambda -> PortCall is caught by analyze pre-pass under jvp_function.
    let mut b2 = ModuleBuilder::new();
    let (r2, p2) = b2.create_region(RegionKind::Function, &p_f64)?;
    let fid2 = b2.add_function(fname, r2, true, sp)?;
    let st_ty = ZirType::State(pname);
    let st_f = EdgeFact::typed(st_ty.clone());
    let (lam_r, lam_p) = b2.create_region(RegionKind::Lambda, &[ParamSpec::typed(None, st_ty)])?;
    let (_, pc_outs) = b2.emit_port_call(
        lam_r,
        pname,
        PortOp::Read,
        &[lam_p[0]],
        &[f64_f.clone(), st_f],
        sp,
    )?;
    b2.set_region_results(lam_r, &[pc_outs[1]])?;
    let (pf_a, pf_pa) = b2.create_region(RegionKind::ParForkBranch, &p_f64)?;
    let _ = b2.emit_lambda(pf_a, lam_r, 1, 1, &[], EdgeFact::unknown(), sp)?;
    b2.set_region_results(pf_a, &[pf_pa[0]])?;
    let (pf_b, pf_pb) = b2.create_region(RegionKind::ParForkBranch, &p_f64)?;
    b2.set_region_results(pf_b, &[pf_pb[0]])?;
    let (_, pf_outs) = b2.emit_par_fork(
        r2,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[p2[0]],
            branches: &[pf_a, pf_b],
            branch_quanta: vec![WorkQuantum::default(); 2],
            out_facts: &[f64_f.clone(), f64_f.clone()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    b2.set_region_results(r2, &[pf_outs[0]])?;
    b2.set_entry(fid2);
    let m2 = b2.finish();
    validate_module(&m2)?;
    assert!(matches!(
        jvp_function(&m2, fid2, &JvpConfig::strict_ieee(nd)),
        Err(JvpError::ImpurePortCall { .. })
    ));

    // 3. Pure DagSchedule fails closed in translate_node (and its chunks are scanned).
    let mut b3 = ModuleBuilder::new();
    let (r3, p3) = b3.create_region(RegionKind::Function, &p_f64)?;
    let fid3 = b3.add_function(fname, r3, true, sp)?;
    let (c0, cp0) = b3.create_region(RegionKind::DagChunk, &p_f64)?;
    b3.set_region_results(c0, &[cp0[0]])?;
    let (c1, cp1) = b3.create_region(RegionKind::DagChunk, &p_f64)?;
    b3.set_region_results(c1, &[cp1[0]])?;
    let mk = |region, lane| DagChunkMeta {
        region,
        quantum: WorkQuantum::default(),
        heft_rank: 1,
        lpt_rank: 1,
        heft_lane: lane,
        input_sources: vec![DagInputSource::OuterInput(0)],
        result_count: 1,
    };
    let (_, ds_outs) = b3.emit_dag_schedule(
        r3,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Always,
            guard: None,
            outer_inputs: &[p3[0]],
            chunks: vec![mk(c0, 0), mk(c1, 1)],
            edges: vec![],
            output_sources: vec![(0, 0)],
            out_facts: &[f64_f],
        },
        sp,
    )?;
    b3.set_region_results(r3, &[ds_outs[0]])?;
    b3.set_entry(fid3);
    let m3 = b3.finish();
    validate_module(&m3)?;
    assert!(matches!(
        jvp_module(&m3, &JvpConfig::strict_ieee(nd)),
        Err(JvpError::MalformedOperand { .. })
    ));
    Ok(())
}
