//! Dual-strategy niche/C-ABI, `ParFork` multi-worker parity & policy guards,
//! placement -> GPU metadata bridge, multi-tier `intrinsic_vec`, and
//! `BilinearCert` negative controls for `r7_backends_wire`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_codegen::abi_dual::{
    AbiBoundaryKind, DualNicheKind, TaggedWord, decode_niche_word, encode_niche_word,
    niche_raw_skips_rc,
};
use zed_codegen::gpu::{GpuTarget, lower_gpu_with_placement};
use zed_codegen::ssa_par_fork::{audit_module_par_forks, verify_par_fork_worker_parity};
use zed_codegen::ssa_vec_backends::{
    niche_boundary_fast_check, verify_dual_strategy_and_emit_clif,
};
use zed_codegen::strategy::TargetKind;
use zed_codegen::{AtomTable, BackendKernelBundle, JitConfig, JitModule, OptLevel};
use zed_driver::middle_end::vector_par_pass::{
    VectorParConfig, analyze_module_vector_par, placement_to_gpu_metadata,
    promote_admitted_par_forks,
};
use zed_driver::{
    CompileConfig, MiddleEndLevel, SyntaxMode, compile_source_with_cpu_tiers,
    compile_source_with_mode, format_word_canonical, parse_cpu_tiers_flag,
    verify_multi_tier_differential,
};
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_num::{Int, Rat};
use zed_opt::bilinear_lower::{
    AlgebraicCarrier, BilinearLoweringDecision, BilinearSchemeKind, FloatStrassenSpec,
    checked_in_template_cert,
};
use zed_opt::par_fork_plan::{ForkPlanConfig, MIN_TAU_FORK_US};
use zed_opt::placement::{DeviceAssignment, PlacementProfile, PlacementTargetKind};
use zed_opt::proof_catalog::analyze_ddg_proof_unlocks;
use zed_rt::{CpuFeatureOverride, RtContext, cpu_feat as rt_feat};
use zed_span::Span;
use zed_verify::fptaylor::{ErrorBudget, FpFormat, RatInterval};
use zed_verify::{encode_bilinear_cert, karatsuba_2limb_cert, verify_bilinear_cert};
use zed_zir::{
    ApplyTarget, ConstVal, CostHint, DdgEdgeRank, DomainSummary, EdgeFact, ForkMode, IntInterval,
    JoinMode, ModuleBuilder, NodeKind, ParBoolOp, ParForkEmitSpec, ParamSpec, PrimOp, RegionKind,
    ValueDdgRank, VersionRank, WorkQuantum, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;
const AVX2: TargetKind = TargetKind::X86_64Avx2;

fn temp_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!("zed-r7-wire-{tag}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

#[test]
fn t4_dual_strategy_niche_unboxing_and_external_cabi_enforcement() -> TestRes {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let a_miss = SymId(11);
    let u_i64 = ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(a_miss))]);
    let dom_nn = DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(1000)));
    let fact = EdgeFact {
        ty: u_i64.clone(),
        domain: Some(dom_nn.clone()),
        ..EdgeFact::default()
    };
    let (f_poly, r_poly, p_poly) = b.begin_function(
        interner.intern("poly_helper"),
        &[ParamSpec {
            name: None,
            fact: fact.clone(),
        }],
        false,
        sp,
    )?;
    b.set_region_results(r_poly, &[p_poly[0]])?;
    let (f_exp, r_exp, p_exp) = b.begin_function(
        interner.intern("c_export_api"),
        &[ParamSpec {
            name: None,
            fact: fact.clone(),
        }],
        true,
        sp,
    )?;
    let (_, call_outs) = b.emit_apply(
        r_exp,
        ApplyTarget::Direct(f_poly),
        &[p_exp[0]],
        std::slice::from_ref(&fact),
        sp,
    )?;
    b.set_region_results(r_exp, &[call_outs[0]])?;
    b.set_entry(f_exp);
    let module = b.finish();

    let mut poly_set = FastHashSet::default();
    poly_set.insert(f_poly);
    let mut exp_set = FastHashSet::default();
    exp_set.insert(f_exp);
    let arts = verify_dual_strategy_and_emit_clif(&module, &poly_set, &exp_set)?;
    assert_eq!(arts.witness_plan.witness_table_func_count, 1);
    assert_eq!(arts.speed_plan.witness_table_func_count, 0);
    assert_eq!(arts.clif_artifacts.len(), 4);
    assert!(arts.clif_artifacts.iter().all(|a| a.verified));

    let internal =
        niche_boundary_fast_check(&u_i64, Some(&dom_nn), AbiBoundaryKind::InternalSsa, false);
    assert_eq!(
        internal.kind,
        DualNicheKind::NichedI64 { bare_atom_count: 1 }
    );
    let raw_v = encode_niche_word(&internal, TaggedWord::int(42))?;
    assert_eq!(decode_niche_word(&internal, raw_v)?, TaggedWord::int(42));
    assert!(niche_raw_skips_rc(&internal, raw_v));
    let external =
        niche_boundary_fast_check(&u_i64, Some(&dom_nn), AbiBoundaryKind::ExternalCAbi, false);
    assert_eq!(external.kind, DualNicheKind::StandardWord);
    assert!(external.abi_boundary_materializes_word);

    let rc = plan_module_rc(&module)?;
    let bundle = BackendKernelBundle {
        polymorphic_funcs: poly_set,
        ..BackendKernelBundle::default()
    };
    let jit = JitModule::compile_with_backends(
        &module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Fast,
            ..JitConfig::default()
        },
        &bundle,
    )?;
    let sum = jit.vec_backend_summary();
    assert_eq!(sum.dual_witness_funcs, 1);
    assert_eq!(sum.dual_exported_boundaries, 1);
    assert!(sum.dual_niched_values >= 1);

    // Defensive tree-shaking must remap `polymorphic_funcs` across compacted FuncIds
    // and drop pruned dead functions so stale FuncId(0) never collides with surviving funcs.
    let mut b2 = ModuleBuilder::new();
    let (f_dead, r_dead, p_dead) = b2.begin_function(
        interner.intern("dead_uncalled"),
        &[ParamSpec {
            name: None,
            fact: fact.clone(),
        }],
        false,
        sp,
    )?;
    b2.set_region_results(r_dead, &[p_dead[0]])?;
    let (f_live_poly, r_lp, p_lp) = b2.begin_function(
        interner.intern("live_poly"),
        &[ParamSpec {
            name: None,
            fact: fact.clone(),
        }],
        false,
        sp,
    )?;
    b2.set_region_results(r_lp, &[p_lp[0]])?;
    let (f_live_exp, r_le, p_le) = b2.begin_function(
        interner.intern("live_export"),
        &[ParamSpec {
            name: None,
            fact: fact.clone(),
        }],
        true,
        sp,
    )?;
    let (_, le_out) = b2.emit_apply(
        r_le,
        ApplyTarget::Direct(f_live_poly),
        &[p_le[0]],
        &[fact],
        sp,
    )?;
    b2.set_region_results(r_le, &[le_out[0]])?;
    b2.set_entry(f_live_exp);
    let mod_with_dead = b2.finish();
    let rc_dead = plan_module_rc(&mod_with_dead)?;

    let mut shifted_poly = FastHashSet::default();
    shifted_poly.insert(f_live_poly);
    let jit_shifted = JitModule::compile_with_backends(
        &mod_with_dead,
        &rc_dead,
        JitConfig {
            opt_level: OptLevel::Fast,
            ..JitConfig::default()
        },
        &BackendKernelBundle {
            polymorphic_funcs: shifted_poly,
            ..BackendKernelBundle::default()
        },
    )?;
    let s_shifted = jit_shifted.vec_backend_summary();
    assert_eq!(s_shifted.dual_witness_funcs, 1);
    assert_eq!(s_shifted.dual_exported_boundaries, 1);
    assert!(s_shifted.dual_niched_values >= 1);

    let mut only_dead_poly = FastHashSet::default();
    only_dead_poly.insert(f_dead);
    let jit_pruned = JitModule::compile_with_backends(
        &mod_with_dead,
        &rc_dead,
        JitConfig {
            opt_level: OptLevel::Fast,
            ..JitConfig::default()
        },
        &BackendKernelBundle {
            polymorphic_funcs: only_dead_poly,
            ..BackendKernelBundle::default()
        },
    )?;
    assert_eq!(jit_pruned.vec_backend_summary().dual_witness_funcs, 0);
    Ok(())
}

#[test]
fn t5_par_fork_worker_parity_spec_policy_and_cryptosafe_rejection() -> TestRes {
    let parity = verify_par_fork_worker_parity(&[1, 2, 4], 6, 3)?;
    assert_eq!(parity.worker_counts, vec![1, 2, 4]);
    assert_eq!(parity.par_all_values.len(), 6);
    assert!(!parity.cancel_on_false && parity.cancel_on_true);
    assert_eq!(parity.spec_selected_value, 4242);
    assert!(parity.dag_sink_value > 0);
    assert!(verify_par_fork_worker_parity(&[], 4, 1).is_err());
    assert!(verify_par_fork_worker_parity(&[0], 4, 1).is_err());
    assert!(verify_par_fork_worker_parity(&[1], 1, 0).is_err());

    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, _) = b.begin_function(interner.intern("spec_entry"), &[], true, sp)?;
    b.set_entry(fid);
    let (rc_r, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, cv) = b.emit_const(
        rc_r,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(rc_r, &[cv])?;
    let (ra0, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, v0) = b.emit_const(
        ra0,
        ConstVal::Int(123.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(ra0, &[v0])?;
    let (ra1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, v1) = b.emit_const(
        ra1,
        ConstVal::Int(456.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(ra1, &[v1])?;
    let (_, outs) = b.emit_par_fork(
        body,
        ParForkEmitSpec {
            join_mode: JoinMode::SpeculativeSelect,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0b01,
            guard: None,
            forwarded_inputs: &[],
            branches: &[rc_r, ra0, ra1],
            branch_quanta: vec![WorkQuantum::constant(40, 60, 0); 3],
            out_facts: &[EdgeFact::typed(ZirType::Int)],
            spec_mem_headroom_pct: 25,
            cryptosafe: false,
        },
        sp,
    )?;
    b.set_region_results(body, &outs)?;
    let spec_mod = b.finish();
    let spec_rc = plan_module_rc(&spec_mod)?;

    for no_spec in [false, true] {
        let bundle = BackendKernelBundle {
            no_speculate: no_spec,
            ..BackendKernelBundle::default()
        };
        let jit =
            JitModule::compile_with_backends(&spec_mod, &spec_rc, JitConfig::default(), &bundle)?;
        let audit = jit.vec_backend_summary().par_fork_audit;
        assert_eq!(audit.total_par_forks, 1);
        if no_spec {
            assert_eq!(audit.spec_select_downgraded, 1);
        } else {
            assert_eq!(audit.spec_select_admitted, 1);
        }
        let mut rt = RtContext::default();
        let out = jit.call_entry_owned(&mut rt)?;
        assert_eq!(format_word_canonical(&rt, out.as_ref(&rt.heap)?), "int:123");
        rt.heap.release(out)?;
        assert_eq!(rt.heap.live_objects(), 0);
    }

    let mut cs_spec = spec_mod.clone();
    cs_spec.cryptosafe_funcs.push(fid);
    assert!(audit_module_par_forks(&cs_spec, AVX2, false).is_err());
    assert!(
        JitModule::compile_with_backends(
            &cs_spec,
            &spec_rc,
            JitConfig::default(),
            &BackendKernelBundle::default(),
        )
        .is_err()
    );

    let mut pb = ModuleBuilder::new();
    let (pf_id, pbody, _) = pb.begin_function(interner.intern("heavy_pb"), &[], true, sp)?;
    pb.set_entry(pf_id);
    let heavy_fact = EdgeFact::typed(ZirType::Bool).with_cost(CostHint::Bounded {
        work: 80,
        alloc_bytes: 0,
    });
    let (pb0, _) = pb.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, b0v) = pb.emit_const(pb0, ConstVal::Bool(true), heavy_fact.clone(), sp)?;
    pb.set_region_results(pb0, &[b0v])?;
    let (pb1, _) = pb.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, b1v) = pb.emit_const(pb1, ConstVal::Bool(true), heavy_fact, sp)?;
    pb.set_region_results(pb1, &[b1v])?;
    let (_, pb_out) = pb.emit_par_bool(
        pbody,
        ParBoolOp::And,
        false,
        &[],
        &[pb0, pb1],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    pb.set_region_results(pbody, &[pb_out])?;
    let mut pb_mod = pb.finish();
    let mut fcfg = ForkPlanConfig::default();
    fcfg.work_overrides
        .insert(pb0, WorkQuantum::constant(MIN_TAU_FORK_US + 10, 60, 0));
    fcfg.work_overrides
        .insert(pb1, WorkQuantum::constant(MIN_TAU_FORK_US + 10, 60, 0));
    let promoted = promote_admitted_par_forks(&mut pb_mod, &fcfg)?;
    assert_eq!(promoted, 1);
    assert!(
        pb_mod
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::ParFork { .. }))
    );
    Ok(())
}

#[test]
fn t6_placement_gpu_bridge_multi_tier_intrinsic_vec_and_bilinear_negatives() -> TestRes {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, _) = b.begin_function(interner.intern("gpu_work"), &[], true, sp)?;
    b.set_entry(fid);
    let (_, v0) = b.emit_const(
        body,
        ConstVal::Int(42.into()),
        EdgeFact::typed(ZirType::Int).with_cost(CostHint::Bounded {
            work: 200_000,
            alloc_bytes: 4096,
        }),
        sp,
    )?;
    let (_, v1) = b.emit_const(
        body,
        ConstVal::Int(7.into()),
        EdgeFact::typed(ZirType::Int).with_cost(CostHint::Bounded {
            work: 200_000,
            alloc_bytes: 4096,
        }),
        sp,
    )?;
    let (_, vsum) = b.emit_prim(
        body,
        PrimOp::Add,
        &[v0, v1],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(body, &[vsum])?;
    let mut gmod = b.finish();
    gmod.ddg_ranks.extend([
        ValueDdgRank::new(v0, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 0)),
        ValueDdgRank::new(v1, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 1)),
        ValueDdgRank::new(
            vsum,
            Some(v0),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ),
    ]);

    let gpu_cfg = VectorParConfig {
        placement_profile: PlacementProfile::hybrid_cpu_gpu(4, PlacementTargetKind::GpuCuda),
        ..VectorParConfig::default()
    };
    let bundle = analyze_module_vector_par(&gmod, &interner, &gpu_cfg)?;
    assert_eq!(bundle.placement_plan.placements.len(), 3);
    assert!(bundle.placement_plan.gpu_offloaded_count >= 1);
    assert!(
        bundle
            .placement_plan
            .placements
            .iter()
            .any(|p| matches!(p.device, DeviceAssignment::GpuKernel { .. }))
    );
    let gpu_meta = placement_to_gpu_metadata(&bundle.placement_plan);
    assert_eq!(
        gpu_meta.gpu_offloaded_values,
        bundle.placement_plan.gpu_offloaded_count
    );

    let admit = || -> Result<Vec<u8>, String> {
        let cert = karatsuba_2limb_cert();
        verify_bilinear_cert(&cert).map_err(|e| e.to_string())?;
        Ok(encode_bilinear_cert(&cert))
    };
    let cuda_src = lower_gpu_with_placement(
        &gmod,
        &interner,
        AtomTable::default(),
        GpuTarget::Cuda,
        false,
        &gpu_meta,
        admit,
    )?;
    assert!(cuda_src.contains("// zed-gpu-placement: offloaded="));
    let spirv_src = lower_gpu_with_placement(
        &gmod,
        &interner,
        AtomTable::default(),
        GpuTarget::Spirv,
        false,
        &gpu_meta,
        admit,
    )?;
    assert!(spirv_src.starts_with("#version 450\n// zed-gpu-placement:"));

    let mut cs_gmod = gmod.clone();
    cs_gmod.cryptosafe_funcs.push(fid);
    assert!(
        lower_gpu_with_placement(
            &cs_gmod,
            &interner,
            AtomTable::default(),
            GpuTarget::Cuda,
            false,
            &gpu_meta,
            admit,
        )
        .is_err()
    );

    let ieee_src = r#"
sum_f64(n: int) -> f64 = loop {
    initial i = 0;
    initial acc = 0.0;
    while i < n;
    acc' = acc + 1.5;
    i' = i + 1;
}.acc;
mat2_f64(
    a0: f64, a1: f64, a2: f64, a3: f64,
    b0: f64, b1: f64, b2: f64, b3: f64,
) -> (f64, f64, f64, f64) = (
    a0 * b0 + a1 * b2,
    a0 * b1 + a1 * b3,
    a2 * b0 + a3 * b2,
    a2 * b1 + a3 * b3,
);
main() -> (f64, f64) = {
    local c0, _, _, _ = mat2_f64(1.0, 2.0, 3.0, 4.0, 0.5, 1.5, 2.5, 3.5);
    (c0, sum_f64(8))
};
"#;
    let ieee_unit = compile_source_with_mode(
        "strict_ieee.zed",
        ieee_src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::Legacy,
    )?;
    assert_eq!(
        ieee_unit.middle_end.ok_or("no report")?.bilinear_lowerings,
        0
    );
    let dom = RatInterval::new(Rat::from_int(Int::from(-2)), Rat::from_int(Int::from(2)))
        .ok_or("bad interval")?;
    let approx_cfg = VectorParConfig {
        approx_float_strassen: Some(FloatStrassenSpec {
            format: FpFormat::F64,
            budget: ErrorBudget::Abs(Rat::new(Int::from(1), Int::from(1_000_000))?),
            a_domain: dom.clone(),
            b_domain: dom,
        }),
        strassen_crossover_n: 2,
        ..VectorParConfig::default()
    };
    let ieee_res = ieee_unit.residual().ok_or("missing residual")?;
    let approx_bundle =
        analyze_module_vector_par(&ieee_res.residual_module, &ieee_unit.interner, &approx_cfg)?;
    assert!(approx_bundle.stats.bilinear_lowerings >= 1);
    assert!(approx_bundle.bilinear_decisions.iter().any(|d| matches!(
        d,
        BilinearLoweringDecision::LowerToScheme {
            float_bundle: Some(_),
            ..
        }
    )));

    let mut forged = checked_in_template_cert(BilinearSchemeKind::GaussComplex3Mul);
    forged.w[0].value = Int::from(99);
    let bad_cert_cfg = VectorParConfig {
        custom_bilinear_certs: vec![(
            forged,
            BilinearSchemeKind::GaussComplex3Mul,
            AlgebraicCarrier::ExactInt,
        )],
        ..VectorParConfig::default()
    };
    assert!(
        analyze_module_vector_par(
            &ieee_res.residual_module,
            &ieee_unit.interner,
            &bad_cert_cfg
        )
        .is_err()
    );

    let intr_src = r#"
tier_pop(x: i64) -> int = @equivalent if target::has_intrinsic("bit.popcount") {
    popcount(x)
} else {
    popcount(x)
};
main() -> int = tier_pop(65535);
"#;
    let tiers = parse_cpu_tiers_flag("baseline,v2+,v3+,v4+")?;
    assert_eq!(tiers.len(), 4);
    let mt =
        compile_source_with_cpu_tiers("mt_vec.zed", intr_src, &tiers, CompileConfig::default())?;
    assert_eq!(mt.vector_plans.len(), 4);
    let dir = temp_dir("mt_vec")?;
    let mrep = verify_multi_tier_differential("mt_vec.zed", intr_src, &tiers, &dir)?;
    assert_eq!(mrep.kernel_canonical, "int:16");
    assert_eq!(mrep.kernel_canonical, mrep.aot_canonical);
    let _g = CpuFeatureOverride::scoped(rt_feat::SSE2);
    assert_eq!(zed_rt::active_cpu_feature_mask(), rt_feat::SSE2);
    let _ = fs::remove_dir_all(&dir);

    // Ungrounded Tier2BranchInduced on a straight-line value must NOT certify vectorizable.
    let mut ungrounded = gmod.clone();
    ungrounded.ddg_ranks[0].edge_rank = DdgEdgeRank::Tier2BranchInduced;
    let ug_rep = analyze_ddg_proof_unlocks(&ungrounded, None)?;
    assert!(!ug_rep.vectorizable_values.contains(&v0));
    Ok(())
}
