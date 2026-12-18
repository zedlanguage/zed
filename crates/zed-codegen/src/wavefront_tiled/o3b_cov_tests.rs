//! Targeted unit tests sealing `>= 95.0%` R/F/L coverage on Wave O3-B
//! (`wavefront_tiled.rs`, `unswitch.rs`, `emit.rs`, `extract.rs`, `extract_body.rs`).

use zed_hash::Digest;
use zed_intern::Interner;

use zed_rt::{SkewSchedule2D, plan_wavefront_hyperplane};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, RegionKind, ThetaKeyOnlySplit, ThetaLoopKind,
    ThetaLoopPlan, ThetaStepCountSpec, ThetaWavefrontSpec, ZirType,
};

use super::emit::{
    compile_wavefront_tiled_2d_jit, dump_wavefront_tiled_2d_clif, emit_wavefront_tiled_2d_object,
    exec_wavefront_tiled_edit_jit,
};
use super::unswitch::{
    WavefrontTileRegion, classify_tile_region, unswitch_wavefront_2d_interior_body,
};
use super::{
    SerialFallbackReason, WavefrontDispatchDecision, WavefrontDispatchPolicy, WavefrontTiled2DPlan,
    decide_skew_2d_dispatch, decide_wavefront_2d_dispatch, detect_certified_wavefront_2d_thetas,
    extract_wavefront_2d_families,
};
use crate::OptLevel;
use crate::loop_gen_body::{
    BodyBinOp, BodyInst, BodyUnOp, LoopBodyKind, LoopBodyProgram, compute_loop_body_digest,
};
use crate::proof_opts::analyze_module_opts;
use crate::strategy::TargetKind;
use zed_zir::ModuleRcPlan;

fn mk_prog(kind: LoopBodyKind, params: u32, insts: Vec<BodyInst>, res: u32) -> LoopBodyProgram {
    let has_guard = insts
        .iter()
        .any(|i| matches!(i, BodyInst::GuardFail { .. }));
    LoopBodyProgram {
        kind,
        param_count: params,
        digest: compute_loop_body_digest(kind, params, &insts, res, has_guard, Digest::ZERO),
        insts,
        result_slot: res,
        has_guard_fail: has_guard,
        module_alpha_digest: Digest::ZERO,
    }
}

#[test]
fn unswitch_covers_all_comparisons_flipped_booleans_not_and_guard_fail() {
    assert_eq!(classify_tile_region(0, 0), WavefrontTileRegion::Border);
    assert_eq!(classify_tile_region(0, 5), WavefrontTileRegion::Border);
    assert_eq!(classify_tile_region(5, 0), WavefrontTileRegion::Border);
    assert_eq!(classify_tile_region(1, 1), WavefrontTileRegion::Interior);

    // Exercise every eval_ge2_cmp + flip_cmp + Not + And/Or/Xor + GuardFail + Un/Bin/Select compaction arm
    let insts = vec![
        BodyInst::Param(5),                    // 0: r (>= 2)
        BodyInst::Param(6),                    // 1: c (>= 2)
        BodyInst::ConstInt(1),                 // 2: 1
        BodyInst::ConstInt(2),                 // 3: 2
        BodyInst::Bin(BodyBinOp::Eq, 0, 2),    // 4: r == 1 -> false
        BodyInst::Bin(BodyBinOp::Ne, 0, 2),    // 5: r != 1 -> true
        BodyInst::Bin(BodyBinOp::Lt, 0, 3),    // 6: r < 2 -> false
        BodyInst::Bin(BodyBinOp::Le, 0, 2),    // 7: r <= 1 -> false
        BodyInst::Bin(BodyBinOp::Gt, 0, 2),    // 8: r > 1 -> true
        BodyInst::Bin(BodyBinOp::Ge, 0, 3),    // 9: r >= 2 -> true
        BodyInst::Bin(BodyBinOp::Eq, 2, 1),    // 10: 1 == c -> false
        BodyInst::Bin(BodyBinOp::Ne, 2, 1),    // 11: 1 != c -> true
        BodyInst::Bin(BodyBinOp::Lt, 2, 1),    // 12: 1 < c -> true
        BodyInst::Bin(BodyBinOp::Le, 2, 1),    // 13: 1 <= c -> true
        BodyInst::Bin(BodyBinOp::Gt, 3, 1),    // 14: 2 > c -> false
        BodyInst::Bin(BodyBinOp::Ge, 2, 1),    // 15: 1 >= c -> false
        BodyInst::Un(BodyUnOp::Not, 4),        // 16: !false -> true
        BodyInst::Bin(BodyBinOp::And, 5, 16),  // 17: true && true -> true
        BodyInst::Bin(BodyBinOp::Or, 4, 6),    // 18: false || false -> false
        BodyInst::Bin(BodyBinOp::Xor, 5, 8),   // 19: true ^ true -> false
        BodyInst::Param(2),                    // 20: up (Unknown)
        BodyInst::Bin(BodyBinOp::Eq, 20, 2),   // 21: up == 1 (Unknown bool)
        BodyInst::Bin(BodyBinOp::And, 18, 21), // 22: false && unk -> false
        BodyInst::Bin(BodyBinOp::Or, 17, 21),  // 23: true || unk -> true
        BodyInst::Un(BodyUnOp::Neg, 20),       // 24: -up
        BodyInst::ConstBool(true),             // 25: true
        BodyInst::GuardFail {
            cond: 21,
            fail_on_true: false,
            atom_id: 7,
        }, // 26: guard kept live via Select below
        BodyInst::Select {
            cond: 23,
            then_val: 24,
            else_val: 20,
        }, // 27: folds to 24 (-up)
        BodyInst::Select {
            cond: 22,
            then_val: 20,
            else_val: 27,
        }, // 28: folds to 27 -> 24
        BodyInst::Select {
            cond: 21,
            then_val: 28,
            else_val: 26,
        }, // 29: non-constant Select keeping GuardFail live
    ];
    let prog = mk_prog(LoopBodyKind::Wavefront2D, 7, insts, 29);
    let plan = unswitch_wavefront_2d_interior_body(&prog);
    assert_eq!(plan.eliminated_boundary_cmps, 12);
    assert_eq!(plan.eliminated_selects, 2);
    let ib = plan.interior_body.expect("interior body");
    assert!(ib.has_guard_fail);
    assert!(ib.verify_digest());

    // Unfoldable program returns interior_body = None
    let plain = mk_prog(
        LoopBodyKind::Wavefront2D,
        7,
        vec![
            BodyInst::Param(2),
            BodyInst::Param(3),
            BodyInst::Bin(BodyBinOp::Add, 0, 1),
        ],
        2,
    );
    let no_plan = unswitch_wavefront_2d_interior_body(&plain);
    assert!(no_plan.interior_body.is_none());
}

#[test]
fn dispatch_policy_emit_object_clif_and_validation_edges() {
    let sched = plan_wavefront_hyperplane(&[1, 1], &[&[1, 0], &[0, 1], &[1, 1]]).expect("sched");
    let def_pol = WavefrontDispatchPolicy::default();
    assert_eq!(
        decide_wavefront_2d_dispatch(
            &sched,
            10,
            10,
            WavefrontDispatchPolicy::for_target(TargetKind::X86_64Avx2, true)
        ),
        WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::NoThreadsFlag
        }
    );
    assert_eq!(
        decide_wavefront_2d_dispatch(
            &sched,
            1000,
            1000,
            WavefrontDispatchPolicy::for_target(TargetKind::WasmSimd128, false)
        ),
        WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::TargetNoThreads
        }
    );
    let bad_sched = plan_wavefront_hyperplane(&[2, 1], &[&[1, 0], &[0, 1]]).expect("bad");
    assert_eq!(
        decide_wavefront_2d_dispatch(&bad_sched, 1000, 1000, def_pol),
        WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::NonUnitAntiDiagNormal
        }
    );
    let mut bad_tile = def_pol;
    bad_tile.tile_r = 0;
    assert_eq!(
        decide_wavefront_2d_dispatch(&sched, 1000, 1000, bad_tile),
        WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::InvalidTileSpec
        }
    );
    assert_eq!(
        decide_wavefront_2d_dispatch(&sched, 4, 4, def_pol),
        WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::SubQuantumDomain
        }
    );
    assert!(matches!(
        decide_skew_2d_dispatch(
            SkewSchedule2D {
                a: 1,
                b: 1,
                min_wave_step: 1,
                tile_rows: 256,
                tile_cols: 256
            },
            1000,
            1000,
            def_pol
        ),
        WavefrontDispatchDecision::ParallelTiledAntiDiag { .. }
    ));
    assert_eq!(
        decide_skew_2d_dispatch(
            SkewSchedule2D {
                a: 0,
                b: 0,
                min_wave_step: 0,
                tile_rows: 256,
                tile_cols: 256
            },
            1000,
            1000,
            def_pol
        ),
        WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::NonUnitAntiDiagNormal
        }
    );

    // Serial fallback CLIF + ELF object emission + JIT kernel methods
    let ser_plan = WavefrontTiled2DPlan {
        symbol: "zed_wf_ser_cov".to_owned(),
        schedule: sched.clone(),
        body: None,
        policy: WavefrontDispatchPolicy::for_target(TargetKind::X86_64Avx2, true),
        static_dims: Some((4, 4)),
    };
    let clif = dump_wavefront_tiled_2d_clif(&ser_plan).expect("clif");
    assert!(clif.contains("inline_serial_ring2"));
    let obj = emit_wavefront_tiled_2d_object(&ser_plan, OptLevel::Speed).expect("obj");
    assert!(!obj.is_empty());
    let jit = compile_wavefront_tiled_2d_jit(&ser_plan, OptLevel::Speed).expect("jit");
    assert!(!jit.emitted_parallel_path());
    assert_eq!(jit.plan().symbol, "zed_wf_ser_cov");
    let (d, _, _) = exec_wavefront_tiled_edit_jit(&jit, b"kitten", b"sitting", 1).expect("run");
    assert_eq!(d, 3);

    // Invalid body kind / param count fails closed
    let bad_body = mk_prog(LoopBodyKind::DirectRing, 3, vec![BodyInst::ConstInt(0)], 0);
    let bad_plan = WavefrontTiled2DPlan {
        symbol: "zed_wf_bad".to_owned(),
        schedule: sched.clone(),
        body: Some(bad_body),
        policy: def_pol,
        static_dims: None,
    };
    assert!(dump_wavefront_tiled_2d_clif(&bad_plan).is_err());
    let bad_struct = mk_prog(LoopBodyKind::Wavefront2D, 7, vec![], 99);
    let bad_struct_plan = WavefrontTiled2DPlan {
        symbol: "zed_wf_bad_struct".to_owned(),
        schedule: sched.clone(),
        body: Some(bad_struct),
        policy: def_pol,
        static_dims: None,
    };
    assert!(dump_wavefront_tiled_2d_clif(&bad_struct_plan).is_err());

    // GuardFail body produces WavefrontError::FailureAtom through exec_wavefront_tiled_edit_jit
    let fail_body = mk_prog(
        LoopBodyKind::Wavefront2D,
        7,
        vec![
            BodyInst::ConstBool(true),
            BodyInst::GuardFail {
                cond: 0,
                fail_on_true: true,
                atom_id: 9,
            },
        ],
        1,
    );
    let fail_plan = WavefrontTiled2DPlan {
        symbol: "zed_wf_fail_atom".to_owned(),
        schedule: sched,
        body: Some(fail_body),
        policy: WavefrontDispatchPolicy::for_target(TargetKind::X86_64Avx2, true),
        static_dims: None,
    };
    let fail_jit = compile_wavefront_tiled_2d_jit(&fail_plan, OptLevel::Speed).expect("fail jit");
    let err = exec_wavefront_tiled_edit_jit(&fail_jit, b"ab", b"cd", 1).expect_err("must fail");
    assert!(matches!(
        err,
        zed_rt::WavefrontError::FailureAtom { atom_id: 9, .. }
    ));
}

#[test]
fn detect_and_extract_fail_closed_on_conflicting_theta_plan() {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let (fid, rid, ps) = b
        .begin_function(
            interner.intern("wf_conf"),
            &[ParamSpec {
                name: Some(interner.intern("n")),
                fact: int_f.clone(),
            }],
            true,
            sp,
        )
        .expect("fn");
    b.set_entry(fid);
    let (ib, ips) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec {
                name: None,
                fact: int_f.clone(),
            }],
        )
        .expect("ib");
    let (_, cf) = b
        .emit_const(
            ib,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("cf");
    b.set_region_results(ib, &[cf, ips[0]]).expect("ir");
    let (ob, ops) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec {
                name: None,
                fact: int_f.clone(),
            }],
        )
        .expect("ob");
    let (_, inner_outs) = b
        .emit_theta(ob, ib, &[ops[0]], std::slice::from_ref(&int_f), sp)
        .expect("it");
    let (_, ocf) = b
        .emit_const(
            ob,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("ocf");
    b.set_region_results(ob, &[ocf, inner_outs[0]]).expect("or");
    let (_, o_outs) = b
        .emit_theta(rid, ob, &[ps[0]], std::slice::from_ref(&int_f), sp)
        .expect("ot");
    b.set_region_results(rid, &[o_outs[0]]).expect("rr");
    let mut m = b.finish();
    // Attach matching [1, 1] theta_plan -> detect_certified_wavefront_2d_thetas finds it!
    let base_plan = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        ThetaStepCountSpec::RuntimeTested { min_steps: 0 },
        None,
        ThetaKeyOnlySplit::default(),
        false,
        None,
        sp,
        &interner,
    );
    m.theta_plans.push(base_plan.clone().with_wavefront(
        ThetaWavefrontSpec {
            normal: vec![1, 1],
            dependence_vectors: vec![vec![1, 0], vec![0, 1]],
        },
        &interner,
    ));
    assert_eq!(detect_certified_wavefront_2d_thetas(&m).len(), 1);

    // Conflicting [2, 1] theta_plan -> extract_wavefront_2d_families fails closed (0)
    m.theta_plans[0] = base_plan.with_wavefront(
        ThetaWavefrontSpec {
            normal: vec![2, 1],
            dependence_vectors: vec![vec![2, 0]],
        },
        &interner,
    );
    let rc = ModuleRcPlan::default();
    let opt = analyze_module_opts(&m, &rc, true);
    assert!(extract_wavefront_2d_families(&m, &opt).is_empty());

    // Empty module -> 0 certified thetas; ddg_ranks Tier3Hyperplane on outer output & inner output both match
    assert!(detect_certified_wavefront_2d_thetas(&zed_zir::ZirModule::new()).is_empty());
    let mut m_no_wf = m.clone();
    m_no_wf.theta_plans.clear();
    assert!(detect_certified_wavefront_2d_thetas(&m_no_wf).is_empty());
    let mut m_hyp = m_no_wf.clone();
    m_hyp.ddg_ranks.push(zed_zir::ValueDdgRank {
        value: o_outs[0],
        version_rank: zed_zir::VersionRank::new(0, 1),
        edge_rank: zed_zir::DdgEdgeRank::Tier3Hyperplane { schedule_id: 7 },
        source: None,
    });
    assert_eq!(detect_certified_wavefront_2d_thetas(&m_hyp).len(), 1);
    let mut m_hyp2 = m_no_wf;
    m_hyp2.ddg_ranks.push(zed_zir::ValueDdgRank {
        value: inner_outs[0],
        version_rank: zed_zir::VersionRank::new(0, 2),
        edge_rank: zed_zir::DdgEdgeRank::Tier3Hyperplane { schedule_id: 8 },
        source: None,
    });
    assert_eq!(detect_certified_wavefront_2d_thetas(&m_hyp2).len(), 1);
    // Cover `emit_wavefront_tiled_kernels` with explicit plan & zero `zed_wf_auto_t*` stubs.
    let isa = crate::host_isa(OptLevel::Speed).expect("isa");
    let ob = cranelift_object::ObjectBuilder::new(
        isa,
        "o3b_bundle_cov",
        cranelift_module::default_libcall_names(),
    )
    .expect("ob");
    let mut om = cranelift_object::ObjectModule::new(ob);
    let sched = plan_wavefront_hyperplane(&[1, 1], &[&[1, 0], &[0, 1], &[1, 1]]).expect("sched");
    let explicit_plan = WavefrontTiled2DPlan {
        symbol: "zed_wf_explicit_cov".to_owned(),
        schedule: sched,
        body: None,
        policy: WavefrontDispatchPolicy::for_target(
            crate::wavefront_tiled::TargetKind::X86_64Avx2,
            true,
        ),
        static_dims: Some((16, 16)),
    };
    let bundle = crate::BackendKernelBundle {
        no_threads: true,
        wavefront_tiled_plans: vec![explicit_plan],
        ..crate::BackendKernelBundle::default()
    };
    let opt2 = analyze_module_opts(&m_hyp2, &rc, true);
    let (cert_n, lowered_n, _) = crate::wavefront_tiled::emit_wavefront_tiled_kernels(
        &m_hyp2,
        &opt2,
        &mut om,
        None,
        crate::wavefront_tiled::TargetKind::X86_64Avx2,
        Some(&bundle),
    )
    .expect("emit bundle");
    assert_eq!(cert_n, 1);
    assert_eq!(lowered_n, 1);
    let obj_bytes = om.finish().emit().expect("emit obj");
    assert!(!String::from_utf8_lossy(&obj_bytes).contains("zed_wf_auto_t"));
    // Cover parallel ObjectModule import (`emit.rs:170-171`), `body: None` + parallel (`emit.rs:182`),
    // non-hyperplane ddg_rank (`wavefront_tiled.rs:214`), and bad/duplicate regions (`261,264,268`).
    let sched2 = plan_wavefront_hyperplane(&[1, 1], &[&[1, 0], &[0, 1], &[1, 1]]).expect("sched2");
    let par_plan = WavefrontTiled2DPlan {
        symbol: "zed_wf_par_obj_cov".to_owned(),
        schedule: sched2,
        body: None,
        policy: WavefrontDispatchPolicy::for_target(
            crate::wavefront_tiled::TargetKind::X86_64Avx2,
            false,
        ),
        static_dims: Some((512, 512)),
    };
    let par_bundle = crate::BackendKernelBundle {
        no_threads: false,
        wavefront_tiled_plans: vec![par_plan],
        ..crate::BackendKernelBundle::default()
    };
    let isa2 = crate::host_isa(OptLevel::Speed).expect("isa2");
    let ob2 = cranelift_object::ObjectBuilder::new(
        isa2,
        "o3b_bundle_par_cov",
        cranelift_module::default_libcall_names(),
    )
    .expect("ob2");
    let mut om2 = cranelift_object::ObjectModule::new(ob2);
    let (_, lowered_par, _) = crate::wavefront_tiled::emit_wavefront_tiled_kernels(
        &m_hyp2,
        &opt2,
        &mut om2,
        None,
        crate::wavefront_tiled::TargetKind::X86_64Avx2,
        Some(&par_bundle),
    )
    .expect("emit par bundle");
    assert_eq!(lowered_par, 1);
    let obj_par_bytes = om2.finish().emit().expect("emit par obj");
    assert!(!String::from_utf8_lossy(&obj_par_bytes).contains("zed_wf_auto_t"));
    // Cover `emit.rs:351-353` runtime error (`rc < -1`) via invalid worker count on parallel path.
    let pol_err = WavefrontDispatchPolicy {
        min_work_quantum: 1,
        ..WavefrontDispatchPolicy::default()
    };
    let plan_zero = WavefrontTiled2DPlan {
        symbol: "zed_wf_zero_cov".to_owned(),
        schedule: plan_wavefront_hyperplane(&[1, 1], &[&[1, 0], &[0, 1], &[1, 1]]).expect("s0"),
        body: None,
        policy: pol_err,
        static_dims: Some((64, 64)),
    };
    let jit_zero = compile_wavefront_tiled_2d_jit(&plan_zero, OptLevel::Speed).expect("jit0");
    assert!(exec_wavefront_tiled_edit_jit(&jit_zero, b"ab", b"cd", 10_000).is_err());
    // Cover non-hyperplane ddg_rank + duplicate/invalid region & node IDs in `find_first_nested_theta`.
    let mut m_edge = m_hyp2;
    m_edge.ddg_ranks.push(zed_zir::ValueDdgRank {
        value: inner_outs[0],
        version_rank: zed_zir::VersionRank::new(0, 3),
        edge_rank: zed_zir::DdgEdgeRank::Tier1Static,
        source: None,
    });
    if let Some(reg) = m_edge.regions.get_mut(zed_zir::RegionId(0)) {
        reg.nodes.insert(0, zed_zir::NodeId(999));
    }
    let _ = detect_certified_wavefront_2d_thetas(&m_edge);
}
