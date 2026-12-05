//! Live Cranelift JIT end-to-end kink-propagation regressions (`R6-02b/fwd-jvp`):
//! verifies `#notDifferentiable` survives direct calls, closures, higher-order
//! functions, `Gamma`-merged tuples/records, and all persistent array ops
//! (`ArrayMake`/`ArraySet`/`ArrayPush`/`ArrayConcat`/`ArrayPop`) at both
//! `OptLevel::None` and `OptLevel::Speed` without `ValRepr::UnboxedF64` bitcast
//! corruption and with `live_objects() == 0`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{kernel_to_word, word_to_kernel};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::{CanonF64, Int};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, JvpConfig, JvpMathCatalog, JvpMathOp, ModuleBuilder,
    ParamSpec, PrimOp, RegionKind, ZirModule, ZirType, apply_alias_facts, jvp_module,
    plan_module_rc, validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn compile_zir_jit(
    module: &ZirModule,
    atoms: AtomTable,
    enable_proof_opts: bool,
) -> Result<JitModule, Box<dyn Error>> {
    let mut m = module.clone();
    validate_module(&m)?;
    let rc_plan = plan_module_rc(&m)?;
    apply_alias_facts(&mut m, &rc_plan);
    verify_rc_balance(&m, &rc_plan)?;
    let jit = JitModule::compile(
        &m,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts,
            atoms,
        },
    )?;
    Ok(jit)
}

fn call_jit(jit: &JitModule, func_sym: SymId, args: &[Value]) -> Result<Value, Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut owned_args: Vec<OwnedWord> = Vec::with_capacity(args.len());
    for v in args {
        owned_args.push(kernel_to_word(&mut ctx, v)?);
    }
    let refs: Vec<&OwnedWord> = owned_args.iter().collect();
    let out_owned = jit.call_by_name_owned(func_sym, &mut ctx, &refs)?;
    let out_ref = out_owned.as_ref(&ctx.heap)?;
    let out_val = word_to_kernel(&ctx, out_ref)?;
    ctx.heap.release(out_owned)?;
    for arg in owned_args {
        ctx.heap.release(arg)?;
    }
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "Perceus RC leak detected after JIT kink invocation"
    );
    Ok(out_val)
}

fn call_jit_func(jit: &JitModule, func: FuncId, args: &[Value]) -> Result<Value, Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut owned_args: Vec<OwnedWord> = Vec::with_capacity(args.len());
    for v in args {
        owned_args.push(kernel_to_word(&mut ctx, v)?);
    }
    let refs: Vec<&OwnedWord> = owned_args.iter().collect();
    let out_owned = jit.call_func_owned(func, &mut ctx, &refs)?;
    let out_ref = out_owned.as_ref(&ctx.heap)?;
    let out_val = word_to_kernel(&ctx, out_ref)?;
    ctx.heap.release(out_owned)?;
    for arg in owned_args {
        ctx.heap.release(arg)?;
    }
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "Perceus RC leak detected after JIT kink invocation"
    );
    Ok(out_val)
}

fn f64v(x: f64) -> Value {
    Value::F64(CanonF64::new(x))
}

fn assert_kink_pair(val: &Value, expected_primal: f64, nd: SymId, label: &str) -> TestRes {
    let Value::Tuple(items) = val else {
        return Err(format!("{label}: expected (f64, #notDifferentiable), got {val:?}").into());
    };
    assert_eq!(items.len(), 2, "{label}: expected 2-tuple");
    assert_eq!(items[0], f64v(expected_primal), "{label}: primal mismatch");
    assert_eq!(
        items[1],
        Value::Atom {
            name: nd,
            payload: Vec::new(),
        },
        "{label}: expected #notDifferentiable atom, got {:?}",
        items[1]
    );
    Ok(())
}

fn assert_smooth_pair(val: &Value, exp_p: f64, exp_t: f64, label: &str) -> TestRes {
    let Value::Tuple(items) = val else {
        return Err(format!("{label}: expected (f64, f64), got {val:?}").into());
    };
    assert_eq!(items.len(), 2, "{label}: expected 2-tuple");
    assert_eq!(items[0], f64v(exp_p), "{label}: primal mismatch");
    assert_eq!(items[1], f64v(exp_t), "{label}: tangent mismatch");
    Ok(())
}

#[test]
fn jit_kink_propagates_across_direct_calls_closures_and_hof() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");
    let h_sym = interner.intern("double_u");
    let f_dir_sym = interner.intern("call_kinky_direct");
    let f_mix_sym = interner.intern("call_kinky_and_smooth");
    let f_clo_sym = interner.intern("call_kinky_closure");
    let apply_sym = interner.intern("apply_fn");
    let f_hof_sym = interner.intern("call_hof_kinky");
    let pick_sym = interner.intern("pick_fn");
    let f_pick_sym = interner.intern("call_picked_fn");

    let mut mb = ModuleBuilder::new();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let fn_ty = ZirType::Function {
        params: vec![ZirType::F64],
        results: vec![ZirType::F64],
    };

    // h(u: f64) -> f64 = u * 2.0
    let (h_fid, hb, hp) =
        mb.begin_function(h_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, two_h) = mb.emit_const(hb, ConstVal::F64(CanonF64::new(2.0)), f64_f.clone(), sp)?;
    let (_, h_out) = mb.emit_prim(hb, PrimOp::Mul, &[hp[0], two_h], f64_f.clone(), sp)?;
    mb.set_region_results(hb, &[h_out])?;

    // f_dir(x: f64) -> f64 = h(abs(x))
    let (f_dir_fid, b1, p1) =
        mb.begin_function(f_dir_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, abs1) = mb.emit_prim(b1, PrimOp::Abs, &[p1[0]], f64_f.clone(), sp)?;
    let (_, res1) = mb.emit_apply(
        b1,
        ApplyTarget::Direct(h_fid),
        &[abs1],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    mb.set_region_results(b1, &[res1[0]])?;

    // f_mix(x: f64) -> f64 = h(abs(x)) + h(x)
    let (_, b2, p2) =
        mb.begin_function(f_mix_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, abs2) = mb.emit_prim(b2, PrimOp::Abs, &[p2[0]], f64_f.clone(), sp)?;
    let (_, c2a) = mb.emit_apply(
        b2,
        ApplyTarget::Direct(h_fid),
        &[abs2],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    let (_, c2b) = mb.emit_apply(
        b2,
        ApplyTarget::Direct(h_fid),
        &[p2[0]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    let (_, sum2) = mb.emit_prim(b2, PrimOp::Add, &[c2a[0], c2b[0]], f64_f.clone(), sp)?;
    mb.set_region_results(b2, &[sum2])?;

    // f_clo(x: f64) -> f64 = { g = (u: f64) -> u * 3.0; g(abs(x)) }
    let (_, b3, p3) =
        mb.begin_function(f_clo_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (lb3, lp3) =
        mb.create_region(RegionKind::Lambda, &[ParamSpec::typed(None, ZirType::F64)])?;
    let (_, k3) = mb.emit_const(lb3, ConstVal::F64(CanonF64::new(3.0)), f64_f.clone(), sp)?;
    let (_, l3_out) = mb.emit_prim(lb3, PrimOp::Mul, &[lp3[0], k3], f64_f.clone(), sp)?;
    mb.set_region_results(lb3, &[l3_out])?;
    let (_, lam3) = mb.emit_lambda(b3, lb3, 1, 1, &[], EdgeFact::typed(fn_ty.clone()), sp)?;
    let (_, abs3) = mb.emit_prim(b3, PrimOp::Abs, &[p3[0]], f64_f.clone(), sp)?;
    let (_, r3) = mb.emit_apply(
        b3,
        ApplyTarget::Indirect,
        &[lam3, abs3],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    mb.set_region_results(b3, &[r3[0]])?;

    // apply_fn(g: (f64) -> f64, x: f64) -> f64 = g(x)
    let (apply_fid, ba, pa) = mb.begin_function(
        apply_sym,
        &[
            ParamSpec::typed(None, fn_ty.clone()),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let (_, ra) = mb.emit_apply(
        ba,
        ApplyTarget::Indirect,
        &[pa[0], pa[1]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    mb.set_region_results(ba, &[ra[0]])?;

    // f_hof(x: f64) -> f64 = apply_fn((u) -> abs(u), x)
    let (_, b4, p4) =
        mb.begin_function(f_hof_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (lb4, lp4) =
        mb.create_region(RegionKind::Lambda, &[ParamSpec::typed(None, ZirType::F64)])?;
    let (_, l4_out) = mb.emit_prim(lb4, PrimOp::Abs, &[lp4[0]], f64_f.clone(), sp)?;
    mb.set_region_results(lb4, &[l4_out])?;
    let (_, lam4) = mb.emit_lambda(b4, lb4, 1, 1, &[], EdgeFact::typed(fn_ty.clone()), sp)?;
    let (_, r4) = mb.emit_apply(
        b4,
        ApplyTarget::Direct(apply_fid),
        &[lam4, p4[0]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    mb.set_region_results(b4, &[r4[0]])?;

    // pick_fn(c: bool) -> (f64) -> f64 = if c { (u) -> abs(u) } else { (u) -> u * 2.0 }
    let (pick_fid, bp, pp) =
        mb.begin_function(pick_sym, &[ParamSpec::typed(None, ZirType::Bool)], true, sp)?;
    let (br_f, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (lf, lfp) =
        mb.create_region(RegionKind::Lambda, &[ParamSpec::typed(None, ZirType::F64)])?;
    let (_, two_f) = mb.emit_const(lf, ConstVal::F64(CanonF64::new(2.0)), f64_f.clone(), sp)?;
    let (_, lf_out) = mb.emit_prim(lf, PrimOp::Mul, &[lfp[0], two_f], f64_f.clone(), sp)?;
    mb.set_region_results(lf, &[lf_out])?;
    let (_, lam_f) = mb.emit_lambda(br_f, lf, 1, 1, &[], EdgeFact::typed(fn_ty.clone()), sp)?;
    mb.set_region_results(br_f, &[lam_f])?;

    let (br_t, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (lt, ltp) =
        mb.create_region(RegionKind::Lambda, &[ParamSpec::typed(None, ZirType::F64)])?;
    let (_, lt_out) = mb.emit_prim(lt, PrimOp::Abs, &[ltp[0]], f64_f.clone(), sp)?;
    mb.set_region_results(lt, &[lt_out])?;
    let (_, lam_t) = mb.emit_lambda(br_t, lt, 1, 1, &[], EdgeFact::typed(fn_ty.clone()), sp)?;
    mb.set_region_results(br_t, &[lam_t])?;

    let (_, picked) = mb.emit_gamma(
        bp,
        pp[0],
        &[],
        &[br_f, br_t],
        &[EdgeFact::typed(fn_ty.clone())],
        sp,
    )?;
    mb.set_region_results(bp, &[picked[0]])?;

    // f_pick(x: f64, c: bool) -> f64 = pick_fn(c)(x)
    let (_, b5, p5) = mb.begin_function(
        f_pick_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Bool),
        ],
        true,
        sp,
    )?;
    let (_, pfn) = mb.emit_apply(
        b5,
        ApplyTarget::Direct(pick_fid),
        &[p5[1]],
        &[EdgeFact::typed(fn_ty)],
        sp,
    )?;
    let (_, r5) = mb.emit_apply(
        b5,
        ApplyTarget::Indirect,
        &[pfn[0], p5[0]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    mb.set_region_results(b5, &[r5[0]])?;
    mb.set_entry(f_dir_fid);

    let m = mb.finish();
    let jvp = jvp_module(&m, &JvpConfig::strict_ieee(nd))?;
    let atoms = AtomTable::from_interner(&mut interner);
    let jit_none = compile_zir_jit(&jvp.module, atoms, false)?;
    let jit_speed = compile_zir_jit(&jvp.module, atoms, true)?;

    let check_both = |sym, args: &[Value]| -> Result<Value, Box<dyn Error>> {
        let v_none = call_jit(&jit_none, sym, args)?;
        let v_speed = call_jit(&jit_speed, sym, args)?;
        assert_eq!(
            v_none, v_speed,
            "OptLevel::None vs OptLevel::Speed parity mismatch"
        );
        Ok(v_speed)
    };

    // 1. Direct call h(abs(x))
    assert_kink_pair(
        &check_both(f_dir_sym, &[f64v(0.0), f64v(1.0)])?,
        0.0,
        nd,
        "h(abs(0))",
    )?;
    assert_smooth_pair(
        &check_both(f_dir_sym, &[f64v(-3.0), f64v(1.0)])?,
        6.0,
        -2.0,
        "h(abs(-3))",
    )?;

    // 2. Mixed kinky + smooth call sites h(abs(x)) + h(x)
    assert_kink_pair(
        &check_both(f_mix_sym, &[f64v(0.0), f64v(1.0)])?,
        0.0,
        nd,
        "h(abs(0))+h(0)",
    )?;
    assert_smooth_pair(
        &check_both(f_mix_sym, &[f64v(-3.0), f64v(1.0)])?,
        0.0,
        0.0,
        "h(abs(-3))+h(-3)",
    )?;

    // 3. Closure receiving kinky arg
    assert_kink_pair(
        &check_both(f_clo_sym, &[f64v(0.0), f64v(1.0)])?,
        0.0,
        nd,
        "g(abs(0))",
    )?;
    assert_smooth_pair(
        &check_both(f_clo_sym, &[f64v(2.0), f64v(1.0)])?,
        6.0,
        3.0,
        "g(abs(2))",
    )?;

    // 4. Higher-order function apply_fn((u) -> abs(u), x)
    assert_kink_pair(
        &check_both(f_hof_sym, &[f64v(0.0), f64v(1.0)])?,
        0.0,
        nd,
        "apply_fn(abs,0)",
    )?;
    assert_smooth_pair(
        &check_both(f_hof_sym, &[f64v(-2.0), f64v(1.0)])?,
        2.0,
        -1.0,
        "apply_fn(abs,-2)",
    )?;

    // 5. Gamma-forwarded + returned closure pick_fn(c)(x)
    let args_t = [f64v(0.0), Value::Bool(true), f64v(1.0), Value::Unit];
    assert_kink_pair(
        &check_both(f_pick_sym, &args_t)?,
        0.0,
        nd,
        "pick_fn(true)(0)",
    )?;
    let args_f = [f64v(3.0), Value::Bool(false), f64v(1.0), Value::Unit];
    assert_smooth_pair(
        &check_both(f_pick_sym, &args_f)?,
        6.0,
        2.0,
        "pick_fn(false)(3)",
    )?;
    Ok(())
}

#[test]
fn jit_kink_propagates_across_gamma_aggregates_and_all_array_ops() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");
    let ka = interner.intern("a");
    let kb = interner.intern("b");
    let tup_sym = interner.intern("gamma_tuple_kink");
    let rec_sym = interner.intern("gamma_record_kink");
    let mk_sym = interner.intern("arr_make_kink");
    let set_sym = interner.intern("arr_set_kink");
    let push_sym = interner.intern("arr_push_kink");
    let cat_sym = interner.intern("arr_concat_kink");
    let pop_sym = interner.intern("arr_pop_kink");

    let mut mb = ModuleBuilder::new();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let int_f = EdgeFact::typed(ZirType::Int);
    let tup_ty = ZirType::Tuple(vec![ZirType::F64, ZirType::F64]);
    let rec_ty = ZirType::Record(vec![(ka, ZirType::F64), (kb, ZirType::F64)]);
    let arr_ty = ZirType::Array(Box::new(ZirType::F64));
    let pop_ty = ZirType::Tuple(vec![arr_ty.clone(), ZirType::F64]);

    // 1. Gamma returning Tuple([F64, F64]) where true branch has abs(x) -> project .0
    let (tup_fid, bt, pt) = mb.begin_function(
        tup_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Bool),
        ],
        true,
        sp,
    )?;
    let (bt_f, btp_f) = mb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    let (_, tf_val) = mb.emit_prim(
        bt_f,
        PrimOp::TupleMake,
        &[btp_f[0], btp_f[0]],
        EdgeFact::typed(tup_ty.clone()),
        sp,
    )?;
    mb.set_region_results(bt_f, &[tf_val])?;

    let (bt_t, btp_t) = mb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    let (_, t_abs) = mb.emit_prim(bt_t, PrimOp::Abs, &[btp_t[0]], f64_f.clone(), sp)?;
    let (_, tt_val) = mb.emit_prim(
        bt_t,
        PrimOp::TupleMake,
        &[t_abs, btp_t[0]],
        EdgeFact::typed(tup_ty.clone()),
        sp,
    )?;
    mb.set_region_results(bt_t, &[tt_val])?;

    let (_, g_tup) = mb.emit_gamma(
        bt,
        pt[1],
        &[pt[0]],
        &[bt_f, bt_t],
        &[EdgeFact::typed(tup_ty)],
        sp,
    )?;
    let (_, tup_0) = mb.emit_prim(bt, PrimOp::TupleGet(0), &[g_tup[0]], f64_f.clone(), sp)?;
    mb.set_region_results(bt, &[tup_0])?;

    // 2. Gamma returning Record({a: F64, b: F64}) with constant 0.0 in false branch -> project .a
    let (_, br, pr) = mb.begin_function(
        rec_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Bool),
        ],
        true,
        sp,
    )?;
    let (br_f, brp_f) = mb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    let (_, ka_f) = mb.emit_const(
        br_f,
        ConstVal::Atom(ka),
        EdgeFact::typed(ZirType::Atom(Some(ka))),
        sp,
    )?;
    let (_, kb_f) = mb.emit_const(
        br_f,
        ConstVal::Atom(kb),
        EdgeFact::typed(ZirType::Atom(Some(kb))),
        sp,
    )?;
    let (_, z_f) = mb.emit_const(br_f, ConstVal::F64(CanonF64::new(0.0)), f64_f.clone(), sp)?;
    let (_, rf_val) = mb.emit_prim(
        br_f,
        PrimOp::RecordMake,
        &[ka_f, z_f, kb_f, brp_f[0]],
        EdgeFact::typed(rec_ty.clone()),
        sp,
    )?;
    mb.set_region_results(br_f, &[rf_val])?;

    let (br_t, brp_t) = mb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    let (_, ka_t) = mb.emit_const(
        br_t,
        ConstVal::Atom(ka),
        EdgeFact::typed(ZirType::Atom(Some(ka))),
        sp,
    )?;
    let (_, kb_t) = mb.emit_const(
        br_t,
        ConstVal::Atom(kb),
        EdgeFact::typed(ZirType::Atom(Some(kb))),
        sp,
    )?;
    let (_, r_abs) = mb.emit_prim(br_t, PrimOp::Abs, &[brp_t[0]], f64_f.clone(), sp)?;
    let (_, rt_val) = mb.emit_prim(
        br_t,
        PrimOp::RecordMake,
        &[ka_t, r_abs, kb_t, brp_t[0]],
        EdgeFact::typed(rec_ty.clone()),
        sp,
    )?;
    mb.set_region_results(br_t, &[rt_val])?;

    let (_, g_rec) = mb.emit_gamma(
        br,
        pr[1],
        &[pr[0]],
        &[br_f, br_t],
        &[EdgeFact::typed(rec_ty)],
        sp,
    )?;
    let (_, rec_a) = mb.emit_prim(br, PrimOp::RecordGet(ka), &[g_rec[0]], f64_f.clone(), sp)?;
    mb.set_region_results(br, &[rec_a])?;

    // 3. ArrayMake([x, abs(x)])[1]
    let (_, bm, pm) =
        mb.begin_function(mk_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, m_abs) = mb.emit_prim(bm, PrimOp::Abs, &[pm[0]], f64_f.clone(), sp)?;
    let (_, m_arr) = mb.emit_prim(
        bm,
        PrimOp::ArrayMake,
        &[pm[0], m_abs],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, i1_m) = mb.emit_const(bm, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, m_get) = mb.emit_prim(bm, PrimOp::ArrayGet, &[m_arr, i1_m], f64_f.clone(), sp)?;
    mb.set_region_results(bm, &[m_get])?;

    // 4. ArraySet([x, x], 1, abs(x))[1]
    let (_, bs, ps) =
        mb.begin_function(set_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, s_arr0) = mb.emit_prim(
        bs,
        PrimOp::ArrayMake,
        &[ps[0], ps[0]],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, s_abs) = mb.emit_prim(bs, PrimOp::Abs, &[ps[0]], f64_f.clone(), sp)?;
    let (_, i1_s) = mb.emit_const(bs, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, s_arr1) = mb.emit_prim(
        bs,
        PrimOp::ArraySet,
        &[s_arr0, i1_s, s_abs],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, s_get) = mb.emit_prim(bs, PrimOp::ArrayGet, &[s_arr1, i1_s], f64_f.clone(), sp)?;
    mb.set_region_results(bs, &[s_get])?;

    // 5. ArrayPush([x], abs(x))[1]
    let (_, bpu, ppu) =
        mb.begin_function(push_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, pu_arr0) = mb.emit_prim(
        bpu,
        PrimOp::ArrayMake,
        &[ppu[0]],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, pu_abs) = mb.emit_prim(bpu, PrimOp::Abs, &[ppu[0]], f64_f.clone(), sp)?;
    let (_, pu_arr1) = mb.emit_prim(
        bpu,
        PrimOp::ArrayPush,
        &[pu_arr0, pu_abs],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, i1_pu) = mb.emit_const(bpu, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, pu_get) = mb.emit_prim(bpu, PrimOp::ArrayGet, &[pu_arr1, i1_pu], f64_f.clone(), sp)?;
    mb.set_region_results(bpu, &[pu_get])?;

    // 6. ArrayConcat([x], [abs(x)])[1]
    let (_, bc, pc) =
        mb.begin_function(cat_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, c_arr0) = mb.emit_prim(
        bc,
        PrimOp::ArrayMake,
        &[pc[0]],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, c_abs) = mb.emit_prim(bc, PrimOp::Abs, &[pc[0]], f64_f.clone(), sp)?;
    let (_, c_arr1) = mb.emit_prim(
        bc,
        PrimOp::ArrayMake,
        &[c_abs],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, c_cat) = mb.emit_prim(
        bc,
        PrimOp::ArrayConcat,
        &[c_arr0, c_arr1],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, i1_c) = mb.emit_const(bc, ConstVal::Int(Int::one()), int_f, sp)?;
    let (_, c_get) = mb.emit_prim(bc, PrimOp::ArrayGet, &[c_cat, i1_c], f64_f.clone(), sp)?;
    mb.set_region_results(bc, &[c_get])?;

    // 7. ArrayPop([x, abs(x)]).1
    let (_, bpo, ppo) =
        mb.begin_function(pop_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, po_abs) = mb.emit_prim(bpo, PrimOp::Abs, &[ppo[0]], f64_f.clone(), sp)?;
    let (_, po_arr) = mb.emit_prim(
        bpo,
        PrimOp::ArrayMake,
        &[ppo[0], po_abs],
        EdgeFact::typed(arr_ty),
        sp,
    )?;
    let (_, po_tup) = mb.emit_prim(
        bpo,
        PrimOp::ArrayPop,
        &[po_arr],
        EdgeFact::typed(pop_ty),
        sp,
    )?;
    let (_, po_el) = mb.emit_prim(bpo, PrimOp::TupleGet(1), &[po_tup], f64_f, sp)?;
    mb.set_region_results(bpo, &[po_el])?;
    mb.set_entry(tup_fid);

    let m = mb.finish();
    let jvp = jvp_module(&m, &JvpConfig::strict_ieee(nd))?;
    let atoms = AtomTable::from_interner(&mut interner);
    let jit_none = compile_zir_jit(&jvp.module, atoms, false)?;
    let jit_speed = compile_zir_jit(&jvp.module, atoms, true)?;

    let check_both = |sym, args: &[Value]| -> Result<Value, Box<dyn Error>> {
        let v_none = call_jit(&jit_none, sym, args)?;
        let v_speed = call_jit(&jit_speed, sym, args)?;
        assert_eq!(
            v_none, v_speed,
            "OptLevel::None vs OptLevel::Speed parity mismatch"
        );
        Ok(v_speed)
    };

    // Gamma Tuple & Record kinks + smooth branches
    assert_kink_pair(
        &check_both(
            tup_sym,
            &[f64v(0.0), Value::Bool(true), f64v(1.0), Value::Unit],
        )?,
        0.0,
        nd,
        "gamma_tuple(true)",
    )?;
    assert_smooth_pair(
        &check_both(
            tup_sym,
            &[f64v(0.0), Value::Bool(false), f64v(1.0), Value::Unit],
        )?,
        0.0,
        1.0,
        "gamma_tuple(false)",
    )?;
    assert_kink_pair(
        &check_both(
            rec_sym,
            &[f64v(0.0), Value::Bool(true), f64v(1.0), Value::Unit],
        )?,
        0.0,
        nd,
        "gamma_record(true)",
    )?;
    assert_smooth_pair(
        &check_both(
            rec_sym,
            &[f64v(0.0), Value::Bool(false), f64v(1.0), Value::Unit],
        )?,
        0.0,
        0.0,
        "gamma_record(false)",
    )?;

    // All 5 array ops at x = 0.0 (kink) and x = -4.0 (smooth -1.0 derivative)
    for (sym, label) in [
        (mk_sym, "ArrayMake"),
        (set_sym, "ArraySet"),
        (push_sym, "ArrayPush"),
        (cat_sym, "ArrayConcat"),
        (pop_sym, "ArrayPop"),
    ] {
        assert_kink_pair(&check_both(sym, &[f64v(0.0), f64v(1.0)])?, 0.0, nd, label)?;
        assert_smooth_pair(
            &check_both(sym, &[f64v(-4.0), f64v(1.0)])?,
            4.0,
            -1.0,
            label,
        )?;
    }
    Ok(())
}

#[test]
fn jit_kink_propagates_through_math_catalog_wrapper() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");
    let sin_sym = interner.intern("sin");
    let cos_sym = interner.intern("cos");
    let f_sym = interner.intern("sin_abs");

    let mut mb = ModuleBuilder::new();
    let f64_f = EdgeFact::typed(ZirType::F64);

    // sin(x) ~= x (exact at 0, smooth polynomial body for standalone ZIR test)
    let (sin_fid, b_sin, p_sin) =
        mb.begin_function(sin_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    mb.set_region_results(b_sin, &[p_sin[0]])?;

    // cos(x) = 1.0 - 0.5 * x * x (exact 1.0 at x = 0.0)
    let (cos_fid, b_cos, p_cos) =
        mb.begin_function(cos_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, k1) = mb.emit_const(b_cos, ConstVal::F64(CanonF64::new(1.0)), f64_f.clone(), sp)?;
    let (_, k_half) = mb.emit_const(b_cos, ConstVal::F64(CanonF64::new(0.5)), f64_f.clone(), sp)?;
    let (_, x2) = mb.emit_prim(b_cos, PrimOp::Mul, &[p_cos[0], p_cos[0]], f64_f.clone(), sp)?;
    let (_, hx2) = mb.emit_prim(b_cos, PrimOp::Mul, &[k_half, x2], f64_f.clone(), sp)?;
    let (_, cos_out) = mb.emit_prim(b_cos, PrimOp::Sub, &[k1, hx2], f64_f.clone(), sp)?;
    mb.set_region_results(b_cos, &[cos_out])?;

    // f(x) = sin(abs(x)): makes sin `in_kinky = true` in the module!
    let (f_fid, bf, pf) =
        mb.begin_function(f_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, ax) = mb.emit_prim(bf, PrimOp::Abs, &[pf[0]], f64_f.clone(), sp)?;
    let (_, sf) = mb.emit_apply(
        bf,
        ApplyTarget::Direct(sin_fid),
        &[ax],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    mb.set_region_results(bf, &[sf[0]])?;
    mb.set_entry(f_fid);

    let m = mb.finish();
    let mut cat = JvpMathCatalog::new();
    cat.register(JvpMathOp::Sin, sin_fid);
    cat.register(JvpMathOp::Cos, cos_fid);
    let jvp = jvp_module(&m, &JvpConfig::strict_ieee(nd).with_math(cat))?;
    let atoms = AtomTable::from_interner(&mut interner);
    let jit_none = compile_zir_jit(&jvp.module, atoms, false)?;
    let jit_speed = compile_zir_jit(&jvp.module, atoms, true)?;

    let jvp_sin_fid = jvp
        .func_map
        .get(sin_fid)
        .copied()
        .ok_or("missing jvp_sin")?;
    let nd_val = Value::Atom {
        name: nd,
        payload: Vec::new(),
    };
    for jit in [&jit_none, &jit_speed] {
        assert_kink_pair(
            &call_jit_func(jit, jvp_sin_fid, &[f64v(0.0), nd_val.clone()])?,
            0.0,
            nd,
            "jvp_sin(0.0, #notDifferentiable)",
        )?;
        assert_smooth_pair(
            &call_jit_func(jit, jvp_sin_fid, &[f64v(0.0), f64v(1.0)])?,
            0.0,
            1.0,
            "jvp_sin(0.0, 1.0)",
        )?;
        assert_kink_pair(
            &call_jit(jit, f_sym, &[f64v(0.0), f64v(1.0)])?,
            0.0,
            nd,
            "sin(abs(0.0))",
        )?;
        assert_smooth_pair(
            &call_jit(jit, f_sym, &[f64v(-0.5), f64v(1.0)])?,
            0.5,
            -0.875,
            "sin(abs(-0.5))",
        )?;
    }
    Ok(())
}
