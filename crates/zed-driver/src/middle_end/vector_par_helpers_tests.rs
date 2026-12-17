//! Unit tests for `middle_end::vector_par_helpers` covering `@cryptosafe` region
//! collection across all nested RVSDG regions, SIMD element detection, all
//! bilinear candidate shapes (int 4/4+tuple3/8/16 + float 8 + non-numeric mul),
//! multi-tier intrinsic vector planning, DAG coarsening, and `ParBool` promotion.

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::{CanonF64, Rat};
use zed_opt::bilinear_lower::{BilinearSchemeKind, FloatStrassenSpec};
use zed_opt::par_fork_plan::ForkPlanConfig;
use zed_opt::vectorize::SimdElemKind;
use zed_span::Span;
use zed_verify::fptaylor::{ErrorBudget, FpFormat, RatInterval};
use zed_zir::{
    ConstVal, CpuTierSpec, DagChunkMeta, DagScheduleEmitSpec, EdgeFact, ElseArm, ForkMode, FuncDef,
    FuncId, IntrinsicId, ModuleBuilder, NodeId, ParBoolOp, ParamSpec, PrimOp, RegionId, RegionKind,
    TargetArch, ValueId, WorkQuantum, ZirType, required_feature_mask,
};

use super::{
    collect_cryptosafe_regions, detect_bilinear_candidates, detect_simd_elem_kind,
    plan_par_forks_and_dag, plan_tier_vectors, promote_admitted_par_forks,
};
use crate::middle_end::vector_par_pass::VectorParConfig;
use crate::{CompileConfig, MiddleEndLevel, compile_source};

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn const_region(b: &mut ModuleBuilder, kind: RegionKind, n: i64, sp: Span) -> RegionId {
    let (r, _) = b.create_region(kind, &[]).expect("reg");
    let (_, v) = b
        .emit_const(r, ConstVal::Int(n.into()), int_f(), sp)
        .expect("c");
    b.set_region_results(r, &[v]).expect("res");
    r
}

fn emit_mul_chain(
    b: &mut ModuleBuilder,
    r: RegionId,
    seed: ValueId,
    count: usize,
    ty: ZirType,
    sp: Span,
) -> ValueId {
    let mut v = seed;
    for _ in 0..count {
        v = b
            .emit_prim(r, PrimOp::Mul, &[v, seed], EdgeFact::typed(ty.clone()), sp)
            .expect("mul")
            .1;
    }
    v
}

fn build_heavy_par_bool_branches(b: &mut ModuleBuilder, sp: Span) -> Vec<RegionId> {
    let mut out = Vec::with_capacity(2);
    for _ in 0..2 {
        let (br, bp) = b
            .create_region(
                RegionKind::ParBoolBranch,
                &[ParamSpec::typed(None, ZirType::Int)],
            )
            .expect("br");
        let x = emit_mul_chain(b, br, bp[0], 250, ZirType::Int, sp);
        let (_, z) = b
            .emit_const(br, ConstVal::Int(0.into()), int_f(), sp)
            .expect("z");
        let (_, cmp) = b
            .emit_prim(br, PrimOp::Gt, &[x, z], EdgeFact::typed(ZirType::Bool), sp)
            .expect("gt");
        b.set_region_results(br, &[cmp]).expect("res br");
        out.push(br);
    }
    out
}

#[test]
fn cryptosafe_regions_and_simd_elem_detection_cover_all_forms() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let (f_sym, a_err) = (interner.intern("cs_all"), interner.intern("ioError"));

    let mut b = ModuleBuilder::new();
    let (fid, r_fn, _) = b.begin_function(f_sym, &[], true, sp).expect("fn");
    let (_, c0) = b
        .emit_const(r_fn, ConstVal::Int(1.into()), int_f(), sp)
        .expect("c0");
    let f64_f = EdgeFact::typed(ZirType::F64);
    let (_, cf) = b
        .emit_const(r_fn, ConstVal::F64(CanonF64::new(1.5)), f64_f.clone(), sp)
        .expect("cf");
    let (_, cb) = b
        .emit_const(
            r_fn,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("cb");

    // Theta with F64 node inside ThetaBody.
    let (r_th, th_p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, ZirType::F64)],
        )
        .expect("th");
    let (_, th_f) = b
        .emit_prim(r_th, PrimOp::Add, &[th_p[0], th_p[0]], f64_f.clone(), sp)
        .expect("thf");
    let (_, th_b) = b
        .emit_const(
            r_th,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("thb");
    b.set_region_results(r_th, &[th_b, th_f]).expect("res th");
    let _ = b.emit_theta(r_fn, r_th, &[cf], &[f64_f], sp).expect("th");

    // Lambda, Gamma, ElseHandle (with default_arm Some and None).
    let r_lam = const_region(&mut b, RegionKind::Lambda, 2, sp);
    let _ = b
        .emit_lambda(r_fn, r_lam, 0, 1, &[], int_f(), sp)
        .expect("lam");
    let r_g0 = const_region(&mut b, RegionKind::GammaBranch, 3, sp);
    let r_g1 = const_region(&mut b, RegionKind::GammaBranch, 4, sp);
    let _ = b
        .emit_gamma(r_fn, cb, &[], &[r_g0, r_g1], &[int_f()], sp)
        .expect("gamma");

    let r_eb = const_region(&mut b, RegionKind::ElseBody, 5, sp);
    let r_ea = const_region(&mut b, RegionKind::ElseHandler, 6, sp);
    let r_ed = const_region(&mut b, RegionKind::ElseHandler, 7, sp);
    let _ = b
        .emit_else_handle(
            r_fn,
            r_eb,
            &[ElseArm {
                atom: a_err,
                handler: r_ea,
            }],
            Some(r_ed),
            &[],
            &[int_f()],
            sp,
        )
        .expect("else");
    let r_eb2 = const_region(&mut b, RegionKind::ElseBody, 8, sp);
    let _ = b
        .emit_else_handle(r_fn, r_eb2, &[], None, &[], &[int_f()], sp)
        .expect("else none");

    b.set_region_results(r_fn, &[c0]).expect("res fn");
    b.record_cryptosafe(fid);
    let mut module = b.finish();
    module.cryptosafe_funcs.push(fid);
    module.cryptosafe_funcs.push(FuncId(999));
    if let Some(reg) = module.regions.get_mut(r_fn) {
        reg.nodes.push(NodeId(999));
    }

    let cs = collect_cryptosafe_regions(&module);
    for r in [r_fn, r_th, r_lam, r_g0, r_g1, r_eb, r_ea, r_ed, r_eb2] {
        assert!(cs.contains(&r));
    }
    assert_eq!(detect_simd_elem_kind(&module, true), SimdElemKind::I64);
    assert_eq!(detect_simd_elem_kind(&module, false), SimdElemKind::F64);
}

#[test]
fn detect_bilinear_candidates_covers_all_schemes_and_edge_cases() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let ip = [ParamSpec::typed(None, ZirType::Int)];

    // 1. 16 int muls -> DeGrooteQuat8Mul + non-numeric Bool Mul (`_ => {}`).
    let (_, r16, p16) = b
        .begin_function(interner.intern("f16"), &ip, true, sp)
        .expect("f16");
    let v16 = emit_mul_chain(&mut b, r16, p16[0], 16, ZirType::Int, sp);
    let _ = b
        .emit_prim(
            r16,
            PrimOp::Mul,
            &[v16, v16],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("bool mul");
    b.set_region_results(r16, &[v16]).expect("res");

    // 2. 4 int muls with 3-tuple result -> Karatsuba2Limb.
    let (_, r4k, p4k) = b
        .begin_function(interner.intern("f4k"), &ip, true, sp)
        .expect("f4k");
    let vk = emit_mul_chain(&mut b, r4k, p4k[0], 4, ZirType::Int, sp);
    let tup_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int, ZirType::Int]);
    let (_, tv) = b
        .emit_prim(
            r4k,
            PrimOp::TupleMake,
            &[vk, vk, vk],
            EdgeFact::typed(tup_ty),
            sp,
        )
        .expect("tup");
    b.set_region_results(r4k, &[tv]).expect("res");

    // 3. 8 float muls -> StrassenWinograd2x2 (ApproxFloat).
    let (_, r8f, p8f) = b
        .begin_function(
            interner.intern("f8f"),
            &[ParamSpec::typed(None, ZirType::F64)],
            true,
            sp,
        )
        .expect("f8f");
    let vf = emit_mul_chain(&mut b, r8f, p8f[0], 8, ZirType::F64, sp);
    b.set_region_results(r8f, &[vf]).expect("res");

    let mut module = b.finish();
    module.funcs.push(FuncDef {
        name: interner.intern("missing_body"),
        body: RegionId(999),
        exported: false,
        span: sp,
    });

    let mut cfg = VectorParConfig::default();
    let iv = RatInterval::new(
        Rat::from_f64(-1.0).expect("lo"),
        Rat::from_f64(1.0).expect("hi"),
    )
    .expect("iv");
    cfg.approx_float_strassen = Some(FloatStrassenSpec {
        format: FpFormat::F64,
        budget: ErrorBudget::Abs(Rat::new(1.into(), 1000.into()).expect("rat")),
        a_domain: iv.clone(),
        b_domain: iv,
    });
    let cands = detect_bilinear_candidates(&module, &cfg);
    assert!(
        cands
            .iter()
            .any(|(s, _, _)| *s == BilinearSchemeKind::DeGrooteQuat8Mul)
    );
    assert!(
        cands
            .iter()
            .any(|(s, _, _)| *s == BilinearSchemeKind::Karatsuba2Limb)
    );
    assert!(
        cands
            .iter()
            .any(|(s, _, _)| *s == BilinearSchemeKind::StrassenWinograd2x2)
    );
}

#[test]
fn plan_tier_vectors_dag_schedules_and_par_fork_promotion_edges() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let ip = [ParamSpec::typed(None, ZirType::Int)];
    let mut b = ModuleBuilder::new();
    let (fid, r_fn, params) = b
        .begin_function(interner.intern("vec_intr"), &ip, true, sp)
        .expect("fn");
    let _ = b
        .emit_prim(
            r_fn,
            PrimOp::TargetHasIntrinsic(IntrinsicId::BitPopcount),
            &[],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("has_intr");
    let (_, res_i) = b
        .emit_prim(r_fn, PrimOp::Add, &[params[0], params[0]], int_f(), sp)
        .expect("add");
    b.set_region_results(r_fn, &[res_i]).expect("res");
    b.record_intrinsic(fid, IntrinsicId::BitPopcount);
    b.record_intrinsic(fid, IntrinsicId::CryptoAesEncRound);

    // full_scan=true ParBool in separate fn; two short-circuit ParBools (And & Or) in r_fn.
    let (_, r_full, p_full) = b
        .begin_function(interner.intern("full_scan_fn"), &ip, true, sp)
        .expect("full fn");
    let (brs_a, brs_b, brs_c) = (
        build_heavy_par_bool_branches(&mut b, sp),
        build_heavy_par_bool_branches(&mut b, sp),
        build_heavy_par_bool_branches(&mut b, sp),
    );
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (_, full_pb_v) = b
        .emit_par_bool(
            r_full,
            ParBoolOp::And,
            true,
            &[p_full[0]],
            &brs_a,
            bool_f.clone(),
            sp,
        )
        .expect("full_scan");
    b.set_region_results(r_full, &[full_pb_v])
        .expect("res full");
    let _ = b
        .emit_par_bool(
            r_fn,
            ParBoolOp::And,
            false,
            &[params[0]],
            &brs_b,
            bool_f.clone(),
            sp,
        )
        .expect("pb1");
    let _ = b
        .emit_par_bool(
            r_fn,
            ParBoolOp::Or,
            false,
            &[params[0]],
            &brs_c,
            bool_f.clone(),
            sp,
        )
        .expect("pb2");

    // Structurally valid DagSchedule so `module.dag_schedules` is counted.
    let r_dc0 = const_region(&mut b, RegionKind::DagChunk, 1, sp);
    let r_dc1 = const_region(&mut b, RegionKind::DagChunk, 2, sp);
    let mk_chunk = |region, heft_lane| DagChunkMeta {
        region,
        quantum: WorkQuantum::constant(40, 60, 0),
        heft_rank: 40,
        lpt_rank: 40,
        heft_lane,
        input_sources: Vec::new(),
        result_count: 1,
    };
    let _ = b
        .emit_dag_schedule(
            r_fn,
            DagScheduleEmitSpec {
                fork_mode: ForkMode::Always,
                guard: None,
                outer_inputs: &[],
                chunks: vec![mk_chunk(r_dc0, 0), mk_chunk(r_dc1, 1)],
                edges: Vec::new(),
                output_sources: vec![(0, 0), (1, 0)],
                out_facts: &[int_f(), int_f()],
            },
            sp,
        )
        .expect("dag sched");
    b.set_entry(fid);
    let mut module = b.finish();

    module.cpu_tiers.push(CpuTierSpec {
        name: "popcnt".to_owned(),
        arch: TargetArch::host(),
        req_mask: required_feature_mask(TargetArch::host(), IntrinsicId::BitPopcount),
        vector_width_bits: 128,
        ct_dit_active: false,
    });
    let tv = plan_tier_vectors(&module, None, SimdElemKind::I64, false).expect("multi-tier");
    assert_eq!(tv.plans.len(), 1);
    assert!(tv.intrinsic_vec_rewrites >= 2);

    // Invalid module exercises error `?` in single-tier and multi-tier plan_tier_vectors.
    let mut bad_mod = zed_zir::ZirModule::new();
    bad_mod.funcs.push(FuncDef {
        name: interner.intern("broken_vec"),
        body: RegionId(999),
        exported: true,
        span: sp,
    });
    assert!(plan_tier_vectors(&bad_mod, None, SimdElemKind::I64, false).is_err());
    bad_mod.cpu_tiers.push(CpuTierSpec {
        name: "baseline".to_owned(),
        arch: TargetArch::host(),
        req_mask: 0,
        vector_width_bits: 128,
        ct_dit_active: false,
    });
    assert!(plan_tier_vectors(&bad_mod, None, SimdElemKind::I64, false).is_err());

    // Real vectorizable loop exercises `tile_bytes >= 16 && tier_vec > 0` and I64 ThetaBody check.
    let loop_src = concat!(
        "sum_loop(n: int) -> int = loop { initial i = 0; initial .acc = 0; ",
        "while i < n; acc' = acc + i; i' = i + 1; }.acc;\n",
    );
    let loop_u = compile_source("vl.zed", loop_src, CompileConfig::at(MiddleEndLevel::Off))
        .expect("compile");
    let loop_mod = &loop_u.residual().expect("res").residual_module;
    assert_eq!(detect_simd_elem_kind(loop_mod, false), SimdElemKind::I64);
    assert!(plan_tier_vectors(loop_mod, None, SimdElemKind::I64, false).is_ok());

    // Two parallel ParBools trigger DAG coarsening (`parallel_tasks.len() >= 2`).
    let mut fork_cfg = ForkPlanConfig::default();
    let par_sum = plan_par_forks_and_dag(&module, &fork_cfg, FastHashSet::default()).expect("dag");
    assert!(par_sum.dag_schedule.is_some() && par_sum.chunks >= 4);

    let mut bad_dag_cfg = ForkPlanConfig::default();
    bad_dag_cfg.target.worker_count = 0;
    assert!(plan_par_forks_and_dag(&module, &bad_dag_cfg, FastHashSet::default()).is_err());

    assert_eq!(
        promote_admitted_par_forks(&mut module, &fork_cfg).expect("p1"),
        2
    );
    assert_eq!(
        promote_admitted_par_forks(&mut module, &fork_cfg).expect("p2"),
        0
    );

    // Mixing full_scan=true and full_scan=false in one fn fails verify_par_fork_module.
    let mut b_mix = ModuleBuilder::new();
    let (fid_m, r_m, pm) = b_mix
        .begin_function(interner.intern("mixed_cs"), &ip, true, sp)
        .expect("mix");
    let (brs_m1, brs_m2) = (
        build_heavy_par_bool_branches(&mut b_mix, sp),
        build_heavy_par_bool_branches(&mut b_mix, sp),
    );
    let (_, vm1) = b_mix
        .emit_par_bool(
            r_m,
            ParBoolOp::And,
            true,
            &[pm[0]],
            &brs_m1,
            bool_f.clone(),
            sp,
        )
        .expect("m1");
    let _ = b_mix
        .emit_par_bool(r_m, ParBoolOp::And, false, &[pm[0]], &brs_m2, bool_f, sp)
        .expect("m2");
    b_mix.set_region_results(r_m, &[vm1]).expect("res m");
    b_mix.set_entry(fid_m);
    assert!(promote_admitted_par_forks(&mut b_mix.finish(), &fork_cfg).is_err());

    fork_cfg.target.tau_fork_us = 0;
    assert!(plan_par_forks_and_dag(&module, &fork_cfg, FastHashSet::default()).is_err());
    assert!(promote_admitted_par_forks(&mut module, &fork_cfg).is_err());
}
