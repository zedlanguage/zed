//! Final Slice C3 coverage tests (2D wavefront family JIT/AOT, jit.rs, scalar_ret.rs, tail_return_call.rs).

use zed_codegen::{
    AotConfig, AtomTable, BackendKernelBundle, JitConfig, JitModule, OptLevel,
    WavefrontDispatchPolicy, WavefrontTiled2DPlan, emit_module_object,
    emit_module_object_with_backends,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{RtContext, plan_wavefront_hyperplane};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ZirType, plan_module_rc,
};

fn jit_cfg(intr: &mut Interner) -> JitConfig {
    JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: AtomTable::from_interner(intr),
    }
}

#[test]
fn wavefront_tiled_2d_family_jit_compile_cov() -> Result<(), Box<dyn std::error::Error>> {
    let sp = Span::synthetic();
    let mut intr = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let p_i = ParamSpec::new(int_f.clone());
    let p_a = ParamSpec::new(arr_f.clone());
    let mut b = ModuleBuilder::new();
    let (fid, root, rps) = b.begin_function(
        intr.intern("wf2d_fam"),
        &[
            p_a.clone(),
            p_a.clone(),
            p_a.clone(),
            p_i.clone(),
            p_i.clone(),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, c1) = b.emit_const(root, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (ib, ips) = b.create_region(RegionKind::ThetaBody, &[p_i.clone(), p_a.clone()])?;
    let (ob, ops) =
        b.create_region(RegionKind::ThetaBody, &[p_i, p_a.clone(), p_a.clone(), p_a])?;
    let (_, pj_next) = b.emit_prim(ib, PrimOp::Add, &[ips[0], c1], int_f.clone(), sp)?;
    let (_, cj_v) = b.emit_prim(ib, PrimOp::Le, &[pj_next, rps[4]], bool_f.clone(), sp)?;
    let (_, up_v) = b.emit_prim(ib, PrimOp::ArrayGet, &[ops[1], ips[0]], int_f.clone(), sp)?;
    let (_, rhs_v) = b.emit_prim(ib, PrimOp::Add, &[up_v, c1], int_f.clone(), sp)?;
    let (_, set_v) = b.emit_prim(
        ib,
        PrimOp::ArraySet,
        &[ips[1], ips[0], rhs_v],
        arr_f.clone(),
        sp,
    )?;
    b.set_region_results(ib, &[cj_v, pj_next, set_v])?;

    let (_, pi_next) = b.emit_prim(ob, PrimOp::Add, &[ops[0], c1], int_f.clone(), sp)?;
    let (_, ci_v) = b.emit_prim(ob, PrimOp::Le, &[pi_next, rps[3]], bool_f, sp)?;
    let (_, c0_set) = b.emit_prim(
        ob,
        PrimOp::ArraySet,
        &[ops[2], c0, ops[0]],
        arr_f.clone(),
        sp,
    )?;
    let (_, in_outs) = b.emit_theta(ob, ib, &[c1, c0_set], &[int_f.clone(), arr_f.clone()], sp)?;
    let (_, last_v) = b.emit_prim(
        ob,
        PrimOp::ArrayGet,
        &[in_outs[1], rps[4]],
        int_f.clone(),
        sp,
    )?;
    let (_, col_out) = b.emit_prim(ob, PrimOp::ArrayPush, &[ops[3], last_v], arr_f.clone(), sp)?;
    b.set_region_results(ob, &[ci_v, pi_next, in_outs[1], ops[1], col_out])?;

    let (_, o_outs) = b.emit_theta(
        root,
        ob,
        &[c1, rps[0], rps[1], rps[2]],
        &[int_f, arr_f.clone(), arr_f.clone(), arr_f],
        sp,
    )?;
    b.set_region_results(root, &[o_outs[1]])?;
    let z = b.finish();
    let rc = plan_module_rc(&z)?;
    let jm = JitModule::compile(&z, &rc, jit_cfg(&mut intr))?;
    let _ = jm.ump_stats();
    let mut ctx = RtContext::new(64);
    assert!(
        jm.call_by_name_owned(intr.intern("missing_fn_c3"), &mut ctx, &[])
            .is_err()
    );

    let sched = plan_wavefront_hyperplane(&[1, 1], &[&[1, 0], &[0, 1], &[1, 1]])?;
    let mut bundle = BackendKernelBundle::default();
    bundle.wavefront_tiled_plans.push(WavefrontTiled2DPlan {
        symbol: "zed_wf_bundle_c3".to_owned(),
        schedule: sched,
        body: None,
        policy: WavefrontDispatchPolicy::default(),
        static_dims: None,
    });
    let cfg = AotConfig {
        atoms: AtomTable::from_interner(&mut intr),
        ..Default::default()
    };
    let _ = emit_module_object_with_backends(&z, &rc, None, None, &cfg, &bundle)?;
    Ok(())
}

#[test]
fn scalar_ret_exported_wrapper_jit_and_aot_cov() -> Result<(), Box<dyn std::error::Error>> {
    let sp = Span::synthetic();
    let mut intr = Interner::new();
    let bnd =
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval {
            lo: Some(Int::from(0)),
            hi: Some(Int::from(10)),
        }));
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
    let mut b = ModuleBuilder::new();
    let (pf, pr, pps) = b.begin_function(
        intr.intern("mk_pair"),
        &[ParamSpec::new(bnd.clone()), ParamSpec::new(bnd.clone())],
        true,
        sp,
    )?;
    let mut acc = pps[0];
    let (_, one) = b.emit_const(pr, ConstVal::Int(Int::from(1)), bnd.clone(), sp)?;
    for _ in 0..20 {
        let (_, nxt) = b.emit_prim(pr, PrimOp::Add, &[acc, one], bnd.clone(), sp)?;
        acc = nxt;
    }
    let (_, mk) = b.emit_prim(pr, PrimOp::TupleMake, &[acc, pps[1]], tup_f.clone(), sp)?;
    b.set_region_results(pr, &[mk])?;

    let (mf, mr, mps) = b.begin_function(
        intr.intern("main"),
        &[ParamSpec::new(bnd.clone()), ParamSpec::new(bnd.clone())],
        true,
        sp,
    )?;
    let (_, call) = b.emit_apply(mr, ApplyTarget::Direct(pf), &[mps[0], mps[1]], &[tup_f], sp)?;
    let (_, proj) = b.emit_prim(mr, PrimOp::TupleGet(0), &[call[0]], bnd, sp)?;
    b.set_region_results(mr, &[proj])?;
    b.set_entry(mf);
    let z = b.finish();
    let rc = plan_module_rc(&z)?;
    let _ = JitModule::compile(&z, &rc, jit_cfg(&mut intr))?;
    let cfg = AotConfig {
        atoms: AtomTable::from_interner(&mut intr),
        ..Default::default()
    };
    let _ = emit_module_object(&z, &rc, None, None, &cfg)?;
    Ok(())
}

#[test]
fn tail_return_call_65_param_borrowed_mask_cov() {
    let mut intr = Interner::new();
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let any_f = EdgeFact::unknown();
    let mut b = ModuleBuilder::new();
    let mut params: Vec<ParamSpec> = vec![ParamSpec::new(bool_f)];
    params.extend((0..65).map(|_| ParamSpec::new(any_f.clone())));
    let (f65, r65, ps) = b
        .begin_function(intr.intern("f65"), &params, true, sp)
        .unwrap();
    let cond = ps[0];
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let (_, z0) = b
        .emit_const(g0, ConstVal::Int(Int::from(0)), any_f.clone(), sp)
        .unwrap();
    b.set_region_results(g0, &[z0]).unwrap();
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let (_, rec) = b
        .emit_apply(
            g1,
            ApplyTarget::Direct(f65),
            &ps,
            std::slice::from_ref(&any_f),
            sp,
        )
        .unwrap();
    b.set_region_results(g1, &[rec[0]]).unwrap();
    let (_, gout) = b
        .emit_gamma(r65, cond, &[], &[g0, g1], &[any_f], sp)
        .unwrap();
    b.set_region_results(r65, &[gout[0]]).unwrap();
    b.set_entry(f65);
    let z = b.finish();
    let rc = plan_module_rc(&z).unwrap();
    let _ = JitModule::compile(&z, &rc, jit_cfg(&mut intr));
    let _ = emit_module_object(&z, &rc, None, Some(&intr), &AotConfig::default());
}

#[test]
fn jit_ambiguous_symbol_and_wavefront_dispatch_fallbacks_cov()
-> Result<(), Box<dyn std::error::Error>> {
    use zed_codegen::decide_wavefront_2d_dispatch;
    use zed_codegen::strategy::TargetKind;

    // jit.rs: ambiguous top-level symbol (two functions with identical name)
    let mut intr = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let dup = intr.intern("dup_fn");
    let mut b = ModuleBuilder::new();
    let (f1, r1, _) = b.begin_function(dup, &[], true, sp)?;
    let (_, c1) = b.emit_const(r1, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    b.set_region_results(r1, &[c1])?;
    let (_, r2, _) = b.begin_function(dup, &[], true, sp)?;
    let (_, c2) = b.emit_const(r2, ConstVal::Int(Int::from(2)), int_f, sp)?;
    b.set_region_results(r2, &[c2])?;
    b.set_entry(f1);
    let z = b.finish();
    let rc = plan_module_rc(&z)?;
    let jm = JitModule::compile(&z, &rc, jit_cfg(&mut intr))?;
    let mut ctx = RtContext::new(64);
    assert!(jm.call_by_name_owned(dup, &mut ctx, &[]).is_err());

    // wavefront_tiled.rs: all 5 serial fallback reasons in decide_wavefront_2d_dispatch
    let sched_11 = plan_wavefront_hyperplane(&[1, 1], &[&[1, 0], &[0, 1], &[1, 1]])?;
    let sched_21 = plan_wavefront_hyperplane(&[2, 1], &[&[1, 0], &[0, 1], &[1, 1]])?;
    let mut pol = WavefrontDispatchPolicy {
        no_threads: true,
        ..Default::default()
    };
    let _ = decide_wavefront_2d_dispatch(&sched_11, 1024, 1024, pol);
    pol.no_threads = false;
    pol.target = TargetKind::WasmSimd128;
    let _ = decide_wavefront_2d_dispatch(&sched_11, 1024, 1024, pol);
    pol.target = TargetKind::X86_64Avx2;
    let _ = decide_wavefront_2d_dispatch(&sched_21, 1024, 1024, pol);
    pol.tile_r = 0;
    let _ = decide_wavefront_2d_dispatch(&sched_11, 1024, 1024, pol);
    pol.tile_r = 64;
    let _ = decide_wavefront_2d_dispatch(&sched_11, 1, 1, pol);
    Ok(())
}

#[test]
fn loop_body_extract_arity_gamma_and_fail_atom_cov() -> Result<(), Box<dyn std::error::Error>> {
    use zed_codegen::{LoopBodyKind, extract_loop_body};

    let sp = Span::synthetic();
    let int_f =
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval {
            lo: Some(Int::from(0)),
            hi: Some(Int::from(100)),
        }));
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let any_f = EdgeFact::unknown();
    let p4 = [
        ParamSpec::new(int_f.clone()),
        ParamSpec::new(int_f.clone()),
        ParamSpec::new(int_f.clone()),
        ParamSpec::new(int_f.clone()),
    ];

    // Case 1 & 2: unary 0-input and binary 1-input on 4-param DirectRing
    for (name, op, use_p0) in [("u0", PrimOp::Neg, false), ("b1", PrimOp::Add, true)] {
        let mut intr = Interner::new();
        let mut b = ModuleBuilder::new();
        let (_, r0, ps) = b.begin_function(intr.intern(name), &p4, true, sp)?;
        let ins: Vec<_> = if use_p0 { vec![ps[0]] } else { vec![] };
        let (_, v) = b.emit_prim(r0, op, &ins, int_f.clone(), sp)?;
        b.set_region_results(r0, &[v])?;
        assert!(extract_loop_body(&b.finish(), r0, LoopBodyKind::DirectRing, &intr).is_err());
    }
    // Case 3: 3-branch Gamma + non-Bool predicate + Select Gamma with forwarded param
    {
        let mut intr = Interner::new();
        let mut b = ModuleBuilder::new();
        let (_, r0, ps) = b.begin_function(intr.intern("g3"), &p4, true, sp)?;
        let (_, c0) = b.emit_const(r0, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
        let (_, cond) = b.emit_prim(r0, PrimOp::Eq, &[ps[0], c0], bool_f.clone(), sp)?;
        let (ga, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(ga, &[ps[1]])?;
        let (gb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(gb, &[ps[1]])?;
        let (gc, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(gc, &[ps[1]])?;
        let (_, gv) = b.emit_gamma(
            r0,
            cond,
            &[],
            &[ga, gb, gc],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(r0, &[gv[0]])?;
        assert!(extract_loop_body(&b.finish(), r0, LoopBodyKind::DirectRing, &intr).is_err());

        let mut b2 = ModuleBuilder::new();
        let (_, r2, ps2) = b2.begin_function(intr.intern("gnb"), &p4, true, sp)?;
        let (ga2, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
        b2.set_region_results(ga2, &[ps2[0]])?;
        let (gb2, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
        b2.set_region_results(gb2, &[ps2[0]])?;
        let (_, gv2) = b2.emit_gamma(
            r2,
            ps2[0],
            &[],
            &[ga2, gb2],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b2.set_region_results(r2, &[gv2[0]])?;
        assert!(extract_loop_body(&b2.finish(), r2, LoopBodyKind::DirectRing, &intr).is_err());

        // Select Gamma with forwarded param
        let mut b3 = ModuleBuilder::new();
        let (_, r3, ps3) = b3.begin_function(intr.intern("gsel"), &p4, true, sp)?;
        let (_, z0) = b3.emit_const(r3, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
        let (_, cond3) = b3.emit_prim(r3, PrimOp::Eq, &[ps3[0], z0], bool_f.clone(), sp)?;
        let (ga3, gaps) =
            b3.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (_, one) = b3.emit_const(ga3, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
        let (_, inc) = b3.emit_prim(ga3, PrimOp::Add, &[gaps[0], one], int_f.clone(), sp)?;
        b3.set_region_results(ga3, &[inc])?;
        let (gb3, gbps) =
            b3.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        b3.set_region_results(gb3, &[gbps[0]])?;
        let (_, gv3) = b3.emit_gamma(
            r3,
            cond3,
            &[ps3[1]],
            &[ga3, gb3],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b3.set_region_results(r3, &[gv3[0]])?;
        assert!(extract_loop_body(&b3.finish(), r3, LoopBodyKind::DirectRing, &intr).is_ok());
    }
    // Case 4: Stencil1D fail-atom Gamma with forwarded param
    {
        let mut intr = Interner::new();
        let mut b = ModuleBuilder::new();
        let (_, r0, ps) = b.begin_function(intr.intern("gf"), &p4[..3], true, sp)?;
        let (_, c0) = b.emit_const(r0, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
        let (_, cond) = b.emit_prim(r0, PrimOp::Eq, &[ps[0], c0], bool_f, sp)?;
        let (ga, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (_, fa) = b.emit_const(ga, ConstVal::Atom(intr.intern("err_div")), any_f, sp)?;
        b.set_region_results(ga, &[fa])?;
        let (gb, gbps) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        b.set_region_results(gb, &[gbps[0]])?;
        let (_, gv) = b.emit_gamma(r0, cond, &[ps[1]], &[ga, gb], &[int_f], sp)?;
        b.set_region_results(r0, &[gv[0]])?;
        assert!(extract_loop_body(&b.finish(), r0, LoopBodyKind::Stencil1D, &intr).is_ok());
    }
    Ok(())
}

#[test]
fn scalar_ret_ad_site_used_tuple_and_wavefront_span_cov() -> Result<(), Box<dyn std::error::Error>>
{
    use zed_codegen::detect_certified_wavefront_2d_thetas;
    use zed_zir::{
        ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaStepCountSpec, ThetaWavefrontSpec,
        ZirAdKind, ZirAdSite,
    };

    let mut intr = Interner::new();
    let sp = Span::synthetic();
    let sp_outer = Span::new(
        zed_span::FileId(1),
        zed_span::BytePos(10),
        zed_span::BytePos(40),
    );
    let int_f =
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval {
            lo: Some(Int::from(0)),
            hi: Some(Int::from(1000)),
        }));
    let any_f = EdgeFact::unknown();
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // scalar_ret.rs: ad_sites exclusion + ret_vid used by another node (TupleGet)
    let mut b = ModuleBuilder::new();
    let (f_used, r_used, ps) = b.begin_function(
        intr.intern("used_pair"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, tup) = b.emit_prim(
        r_used,
        PrimOp::TupleMake,
        &[ps[0], ps[1]],
        any_f.clone(),
        sp,
    )?;
    let (_, _g0) = b.emit_prim(r_used, PrimOp::TupleGet(0), &[tup], int_f.clone(), sp)?;
    b.set_region_results(r_used, &[tup])?;
    let (f_main, r_main, _) = b.begin_function(intr.intern("main"), &[], true, sp)?;
    let (_, c1) = b.emit_const(r_main, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, c2) = b.emit_const(r_main, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, cv) = b.emit_apply(
        r_main,
        zed_zir::ApplyTarget::Direct(f_used),
        &[c1, c2],
        &[any_f],
        sp,
    )?;
    let (_, res) = b.emit_prim(r_main, PrimOp::TupleGet(0), &[cv[0]], int_f.clone(), sp)?;
    b.set_region_results(r_main, &[res])?;
    b.record_ad_site(ZirAdSite {
        func: f_main,
        primal_func: f_main,
        kind: ZirAdKind::Grad,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    });
    b.set_entry(f_main);
    let z = b.finish();
    let rc = plan_module_rc(&z)?;
    let _ = JitModule::compile(&z, &rc, jit_cfg(&mut intr))?;

    // wavefront_tiled.rs: detect_certified_wavefront_2d_thetas via theta_plans span match
    let mut bw = ModuleBuilder::new();
    let (_, rw, _) = bw.begin_function(intr.intern("wf_span"), &[], true, sp)?;
    let (_, init) = bw.emit_const(rw, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (tb_out, p_out) =
        bw.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (tb_in, p_in) =
        bw.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, f_in) = bw.emit_const(tb_in, ConstVal::Bool(false), bool_f.clone(), sp)?;
    bw.set_region_results(tb_in, &[f_in, p_in[0]])?;
    let (_, in_out) =
        bw.emit_theta(tb_out, tb_in, &[p_out[0]], std::slice::from_ref(&int_f), sp)?;
    let (_, f_out) = bw.emit_const(tb_out, ConstVal::Bool(false), bool_f, sp)?;
    bw.set_region_results(tb_out, &[f_out, in_out[0]])?;
    let (_, o_out) = bw.emit_theta(rw, tb_out, &[init], &[int_f], sp_outer)?;
    bw.set_region_results(rw, &[o_out[0]])?;
    let mut plan = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![],
        vec![],
        vec![],
        vec![],
        ThetaStepCountSpec::RuntimeTested { min_steps: 0 },
        None,
        ThetaKeyOnlySplit::default(),
        false,
        None,
        sp_outer,
        &intr,
    );
    plan.wavefront = Some(ThetaWavefrontSpec {
        normal: vec![1, 1],
        dependence_vectors: vec![vec![1, 0], vec![0, 1], vec![1, 1]],
    });
    let mut zw = bw.finish();
    zw.theta_plans.push(plan);
    assert_eq!(detect_certified_wavefront_2d_thetas(&zw).len(), 1);
    let rcw = plan_module_rc(&zw)?;
    let _ = emit_module_object(&zw, &rcw, None, Some(&intr), &AotConfig::default());
    let sched = plan_wavefront_hyperplane(&[1, 1], &[&[1, 0], &[0, 1], &[1, 1]])?;
    let dp = zed_codegen::WavefrontTiled2DPlan {
        symbol: "main".into(),
        schedule: sched,
        body: None,
        policy: WavefrontDispatchPolicy::default(),
        static_dims: None,
    };
    let mut bdl = zed_codegen::BackendKernelBundle::default();
    bdl.wavefront_tiled_plans.extend([dp.clone(), dp]);
    let _ = JitModule::compile_with_backends(&z, &rc, jit_cfg(&mut intr), &bdl);
    let _ = zed_codegen::emit_module_object_with_backends(
        &z,
        &rc,
        None,
        Some(&intr),
        &AotConfig::default(),
        &bdl,
    );
    Ok(())
}
