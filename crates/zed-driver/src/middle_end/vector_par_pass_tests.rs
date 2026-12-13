//! Unit tests for `middle_end::vector_par_pass` covering `placement_to_gpu_metadata`,
//! `remarks_from_vector_par_stats` (all filters + 0/non-zero counters),
//! `analyze_module_vector_par` (cached DDG vs auto-DDG, custom BilinearCert ok/err,
//! KeepNaive vs LowerToScheme, cryptosafe, placement/fork error paths), and
//! `run_vector_par_passes` (with/without pre-populated DDG & promoted `ParBool`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_opt::bilinear_lower::{AlgebraicCarrier, BilinearSchemeKind};
use zed_opt::par_fork_plan::ForkPlanConfig;
use zed_opt::placement::{
    DeviceAssignment, ExecStrategy, NodePlacement, PlacementPlan, PlacementProfile, PlacementReason,
};
use zed_span::Span;
use zed_verify::{BilinearCert, karatsuba_2limb_cert};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParBoolOp, ParamSpec, PrimOp, RegionKind, ValueId, ZirType,
};

use super::{
    VectorParConfig, VectorParStats, analyze_module_vector_par, placement_to_gpu_metadata,
    remarks_from_vector_par_stats, run_vector_par_passes,
};
use crate::middle_end::MiddleEndReport;
use crate::remarks::RemarkFilter;

fn build_mul_module(
    interner: &mut Interner,
    n_muls: usize,
    cryptosafe: bool,
) -> zed_zir::ZirModule {
    let sp = Span::synthetic();
    let f_sym = interner.intern("mul_fn");
    let mut b = ModuleBuilder::new();
    let (fid, r_fn, params) = b
        .begin_function(
            f_sym,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
            true,
            sp,
        )
        .expect("fn");
    let mut last = params[0];
    for _ in 0..n_muls {
        let (_, out) = b
            .emit_prim(
                r_fn,
                PrimOp::Mul,
                &[last, params[1]],
                EdgeFact::typed(ZirType::Int),
                sp,
            )
            .expect("mul");
        last = out;
    }
    b.set_region_results(r_fn, &[last]).expect("res");
    if cryptosafe {
        b.record_cryptosafe(fid);
    }
    b.set_entry(fid);
    b.finish()
}

fn build_heavy_par_bool_module(interner: &mut Interner, op: ParBoolOp) -> zed_zir::ZirModule {
    let sp = Span::synthetic();
    let f_sym = interner.intern("par_fn");
    let mut b = ModuleBuilder::new();
    let (fid, r_fn, params) = b
        .begin_function(f_sym, &[ParamSpec::typed(None, ZirType::Int)], true, sp)
        .expect("fn");
    let mut branches = Vec::new();
    for _ in 0..2 {
        let (br, bp) = b
            .create_region(
                RegionKind::ParBoolBranch,
                &[ParamSpec::typed(None, ZirType::Int)],
            )
            .expect("br");
        // Emit heavy chain so branch work_lb_us exceeds tau_fork_us (30 us).
        let mut v = bp[0];
        for _ in 0..200 {
            let (_, next) = b
                .emit_prim(
                    br,
                    PrimOp::Mul,
                    &[v, bp[0]],
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )
                .expect("mul");
            v = next;
        }
        let (_, z) = b
            .emit_const(
                br,
                ConstVal::Int(0.into()),
                EdgeFact::typed(ZirType::Int),
                sp,
            )
            .expect("z");
        let (_, cmp) = b
            .emit_prim(br, PrimOp::Gt, &[v, z], EdgeFact::typed(ZirType::Bool), sp)
            .expect("gt");
        b.set_region_results(br, &[cmp]).expect("res br");
        branches.push(br);
    }
    let (_, pb_v) = b
        .emit_par_bool(
            r_fn,
            op,
            false,
            &[params[0]],
            &branches,
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("par_bool");
    b.set_region_results(r_fn, &[pb_v]).expect("res fn");
    b.set_entry(fid);
    b.finish()
}

#[test]
fn placement_metadata_and_remarks_cover_all_branches() {
    let plan = PlacementPlan {
        profile: PlacementProfile::multicore_cpu(4),
        unlock_digest: [0u8; 32],
        levels: Vec::new(),
        placements: vec![
            NodePlacement {
                value: ValueId(0),
                level: 0,
                upward_rank: 100,
                work_us: 100,
                transfer_bytes: 0,
                device: DeviceAssignment::GpuKernel {
                    stream: 0,
                    wavefront_schedule_id: Some(7),
                },
                strategy: ExecStrategy::GpuSegmentedFlattening,
                reason: PlacementReason::GpuHyperplaneWavefront,
            },
            NodePlacement {
                value: ValueId(1),
                level: 1,
                upward_rank: 10,
                work_us: 10,
                transfer_bytes: 0,
                device: DeviceAssignment::CpuSerial,
                strategy: ExecStrategy::SerialInline,
                reason: PlacementReason::BelowForkQuantumInline,
            },
        ],
        max_antichain_width: 2,
        total_work_us: 110,
        critical_path_us: 100,
        estimated_makespan_us: 100,
        brent_speedup_x100: 110,
        gpu_offloaded_count: 1,
        cpu_parallel_count: 0,
        cryptosafe_pinned_count: 0,
        plan_digest: [3u8; 32],
    };
    let meta = placement_to_gpu_metadata(&plan);
    assert_eq!(meta.gpu_offloaded_values, 1);
    assert_eq!(meta.wavefront_schedule_ids, vec![7]);

    // Remarks disabled -> empty.
    let all_nonzero = VectorParStats {
        vectorized_loops: 2,
        tier_vector_plans: 2,
        intrinsic_vec_rewrites: 1,
        bilinear_lowerings: 3,
        par_fork_chunks: 4,
        placement_decisions: 5,
    };
    assert!(
        remarks_from_vector_par_stats(Span::synthetic(), all_nonzero, RemarkFilter::None)
            .is_empty()
    );
    // All zero under Opt -> empty (exercises false branch of all 4 `if stats.* > 0`).
    assert!(
        remarks_from_vector_par_stats(
            Span::synthetic(),
            VectorParStats::default(),
            RemarkFilter::Opt
        )
        .is_empty()
    );
    // All nonzero under All -> 4 remarks.
    let docs = remarks_from_vector_par_stats(Span::synthetic(), all_nonzero, RemarkFilter::All);
    assert_eq!(docs.len(), 4);
}

#[test]
fn analyze_and_run_vector_par_cover_ddg_certs_errors_and_promotion() {
    let mut interner = Interner::new();
    let m4 = build_mul_module(&mut interner, 4, false);

    // 1. Valid custom BilinearCert + GaussComplex3Mul lowering + auto-DDG population.
    let mut cfg_ok = VectorParConfig::default();
    cfg_ok.custom_bilinear_certs.push((
        karatsuba_2limb_cert(),
        BilinearSchemeKind::Karatsuba2Limb,
        AlgebraicCarrier::ExactInt,
    ));
    let b_ok = analyze_module_vector_par(&m4, &interner, &cfg_ok).expect("analyze ok");
    assert!(b_ok.stats.bilinear_lowerings >= 1);

    // 2. Cryptosafe 8-mul module with pre-populated DDG exercises `ddg_ranks.is_empty() == false`,
    //    while crossover_n = 1 triggers verify_and_lower_bilinear Err.
    let m8_cs = build_mul_module(&mut interner, 8, true);
    let mut m8_ddg = m8_cs.clone();
    let _ = crate::ddg_emit::emit_module_ddg_ranks(&mut m8_ddg, &interner).expect("ddg");
    let b_cs = analyze_module_vector_par(&m8_ddg, &interner, &VectorParConfig::default())
        .expect("cs analyze");
    assert_eq!(b_cs.stats.bilinear_lowerings, 1);

    let cfg_bad_xover = VectorParConfig {
        strassen_crossover_n: 1,
        ..VectorParConfig::default()
    };
    assert!(analyze_module_vector_par(&m8_ddg, &interner, &cfg_bad_xover).is_err());

    // 3. Invalid custom BilinearCert fails closed.
    let mut cfg_bad_cert = VectorParConfig::default();
    let mut bad_cert: BilinearCert = karatsuba_2limb_cert();
    bad_cert.rank_count = 0;
    cfg_bad_cert.custom_bilinear_certs.push((
        bad_cert,
        BilinearSchemeKind::Karatsuba2Limb,
        AlgebraicCarrier::ExactInt,
    ));
    assert!(analyze_module_vector_par(&m4, &interner, &cfg_bad_cert).is_err());

    // 4. Invalid ForkPlanConfig (tau_fork_us = 0) fails closed at plan_par_forks_and_dag.
    let mut bad_fork_cfg = ForkPlanConfig::default();
    bad_fork_cfg.target.tau_fork_us = 0;
    let cfg_bad_fork = VectorParConfig {
        fork_config: bad_fork_cfg,
        ..VectorParConfig::default()
    };
    assert!(analyze_module_vector_par(&m4, &interner, &cfg_bad_fork).is_err());

    // 5. Invalid PlacementProfile (cpu_workers = 0) fails closed at plan_placement.
    let mut cfg_bad_place = VectorParConfig::default();
    cfg_bad_place.placement_profile.cpu_workers = 0;
    assert!(analyze_module_vector_par(&m4, &interner, &cfg_bad_place).is_err());

    // 6. run_vector_par_passes with had_ddg = false (clears ddg afterwards) and had_ddg = true (preserves).
    let mut rep = MiddleEndReport::default();
    let mut m_plain = m4.clone();
    assert!(!run_vector_par_passes(&mut m_plain, &interner, &mut rep).expect("run plain"));
    assert!(m_plain.ddg_ranks.is_empty());
    assert!(rep.bilinear_lowerings >= 1);

    let mut m_with_ddg = m4;
    let _ = crate::ddg_emit::emit_module_ddg_ranks(&mut m_with_ddg, &interner).expect("ddg");
    let ddg_len = m_with_ddg.ddg_ranks.len();
    assert!(!run_vector_par_passes(&mut m_with_ddg, &interner, &mut rep).expect("run cached"));
    assert_eq!(m_with_ddg.ddg_ranks.len(), ddg_len);

    // Pre-populated DDG containing Tier3Hyperplane/Tier2DisjointWrite triggers TraceOrderCert re-emission.
    let mut m_witness = m_with_ddg.clone();
    if let Some(first) = m_witness.ddg_ranks.first_mut() {
        first.edge_rank = zed_zir::DdgEdgeRank::Tier3Hyperplane { schedule_id: 0 };
    }
    assert!(analyze_module_vector_par(&m_witness, &interner, &VectorParConfig::default()).is_ok());
    assert!(!run_vector_par_passes(&mut m_witness, &interner, &mut rep).expect("run witness"));

    // 7. run_vector_par_passes promotes heavy ParBool (Or) into ParFork when DDG is pre-populated.
    let mut m_pb = build_heavy_par_bool_module(&mut interner, ParBoolOp::Or);
    let _ = crate::ddg_emit::emit_module_ddg_ranks(&mut m_pb, &interner).expect("ddg pb");
    let promoted = run_vector_par_passes(&mut m_pb, &interner, &mut rep).expect("run par_bool");
    assert!(promoted);

    // Without pre-populated DDG, emit_module_ddg_ranks now ranks promoted ParFork cleanly (`D4` fix)!
    let mut m_pb_no_ddg = build_heavy_par_bool_module(&mut interner, ParBoolOp::Or);
    assert!(
        run_vector_par_passes(&mut m_pb_no_ddg, &interner, &mut rep).expect("run par_bool no ddg")
    );

    // Invalid ConstId passes `plan_module_par_forks` and hits `emit_module_ddg_ranks` error `?` branch.
    let mut m_bad_const = build_mul_module(&mut interner, 2, false);
    let r0 = m_bad_const.funcs.get(zed_zir::FuncId(0)).expect("f0").body;
    let nid = m_bad_const.regions.get(r0).expect("r0").nodes[0];
    m_bad_const.nodes.get_mut(nid).expect("n0").kind =
        zed_zir::NodeKind::Const(zed_zir::ConstId(999));
    assert!(run_vector_par_passes(&mut m_bad_const, &interner, &mut rep).is_err());
}
