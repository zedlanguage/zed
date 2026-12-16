//! Unit & coverage tests for Wave O20 4x-unrolled, hoisted-pointer, dense `FlatI64`,
//! and `@cryptosafe`-guarded 2D tiled wavefront codegen (`wavefront_tiled*`).

#![forbid(unsafe_code)]

use zed_hash::Digest;
use zed_rt::{
    DpDep2D, SkewSchedule2D, WavefrontError, edit_distance_serial_omin,
    edit_distance_serial_omin_i64, plan_wavefront_hyperplane, plan_wavefront_skew_2d,
};
use zed_span::Span;
use zed_zir::{
    DdgEdgeRank, EdgeFact, ModuleBuilder, RegionKind, ValueDdgRank, VersionRank, ZirModule, ZirType,
};

use crate::OptLevel;
use crate::loop_gen_body::{
    BodyBinOp, BodyInst, LoopBodyKind, LoopBodyProgram, compute_loop_body_digest,
};
use crate::strategy::TargetKind;
use crate::wavefront_tiled::{
    SerialFallbackReason, WavefrontDispatchDecision, WavefrontDispatchPolicy, WavefrontElemKind,
    WavefrontTiled2DPlan, compile_wavefront_tiled_2d_jit, compile_wavefront_tiled_2d_jit_ex,
    decide_skew_2d_dispatch, decide_wavefront_2d_dispatch, decide_wavefront_2d_dispatch_guarded,
    detect_certified_wavefront_2d_thetas, dump_wavefront_tiled_2d_clif,
    dump_wavefront_tiled_2d_clif_ex, emit_wavefront_tiled_2d_object,
    emit_wavefront_tiled_2d_object_ex, exec_wavefront_tiled_edit_jit,
    exec_wavefront_tiled_flat_i64_jit,
};

fn unit_schedule() -> zed_rt::HyperplaneSchedule {
    plan_wavefront_hyperplane(&[1, 1], &[&[1, 0], &[0, 1], &[1, 1]]).expect("unit 2D schedule")
}

fn gen_seq_u8(len: usize, seed: u64) -> Vec<u8> {
    let mut s = seed;
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        s = (s.wrapping_mul(1_103_515_245).wrapping_add(12_345)) & 0x7FFF_FFFF;
        out.push(((s >> 16) & 3) as u8);
    }
    out
}

fn gen_seq_i64(len: usize, seed: u64) -> Vec<i64> {
    gen_seq_u8(len, seed).into_iter().map(i64::from).collect()
}

fn make_plan(sym: &str, tile: usize, min_q: usize, no_threads: bool) -> WavefrontTiled2DPlan {
    WavefrontTiled2DPlan {
        symbol: sym.to_owned(),
        schedule: unit_schedule(),
        body: None,
        policy: WavefrontDispatchPolicy {
            target: TargetKind::X86_64Avx2,
            no_threads,
            tile_r: tile,
            tile_c: tile,
            min_work_quantum: min_q,
        },
        static_dims: None,
    }
}

#[test]
fn o20_dispatch_policy_and_cryptosafe_barrier() {
    assert_eq!(WavefrontElemKind::default(), WavefrontElemKind::BytesU8);
    assert_eq!(WavefrontElemKind::BytesU8.byte_size(), 1);
    assert_eq!(WavefrontElemKind::DenseI64.byte_size(), 8);

    let sched = unit_schedule();
    let pol = WavefrontDispatchPolicy::default();
    assert!(pol.allows_parallel());
    assert_eq!(
        decide_wavefront_2d_dispatch(&sched, 512, 512, pol),
        WavefrontDispatchDecision::ParallelTiledAntiDiag {
            tile_r: 256,
            tile_c: 256
        }
    );
    assert_eq!(
        decide_wavefront_2d_dispatch_guarded(&sched, 512, 512, pol, true),
        WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::CryptosafeBarrier
        }
    );
    assert_eq!(
        decide_wavefront_2d_dispatch_guarded(&sched, 512, 512, pol, false),
        WavefrontDispatchDecision::ParallelTiledAntiDiag {
            tile_r: 256,
            tile_c: 256
        }
    );
    assert_eq!(
        decide_wavefront_2d_dispatch(
            &sched,
            512,
            512,
            WavefrontDispatchPolicy::for_target(TargetKind::X86_64Avx2, true),
        ),
        WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::NoThreadsFlag
        }
    );
    assert_eq!(
        decide_wavefront_2d_dispatch(
            &sched,
            512,
            512,
            WavefrontDispatchPolicy::for_target(TargetKind::WasmScalar, false),
        ),
        WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::TargetNoThreads
        }
    );
}

#[test]
fn o20_dispatch_policy_subquantum_and_skew() {
    let sched = unit_schedule();
    let pol = WavefrontDispatchPolicy::default();
    let mut bad_tile = pol;
    bad_tile.tile_r = 0;
    assert_eq!(
        decide_wavefront_2d_dispatch(&sched, 512, 512, bad_tile),
        WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::InvalidTileSpec
        }
    );
    assert_eq!(
        decide_wavefront_2d_dispatch(&sched, 16, 16, pol),
        WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::SubQuantumDomain
        }
    );
    let non_unit = plan_wavefront_hyperplane(&[1, 1, 1], &[&[1, 0, 0]]).expect("3D schedule");
    assert_eq!(
        decide_wavefront_2d_dispatch(&non_unit, 512, 512, pol),
        WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::NonUnitAntiDiagNormal
        }
    );
    let skew = plan_wavefront_skew_2d(
        &[
            DpDep2D { di: 1, dj: 0 },
            DpDep2D { di: 0, dj: 1 },
            DpDep2D { di: 1, dj: 1 },
        ],
        64,
        64,
    )
    .expect("skew");
    assert_eq!(
        decide_skew_2d_dispatch(skew, 512, 512, pol),
        WavefrontDispatchDecision::ParallelTiledAntiDiag {
            tile_r: 256,
            tile_c: 256
        }
    );
    let bad_skew = SkewSchedule2D {
        a: 0,
        b: 0,
        min_wave_step: 0,
        tile_rows: 16,
        tile_cols: 16,
    };
    assert_eq!(
        decide_skew_2d_dispatch(bad_skew, 512, 512, pol),
        WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::NonUnitAntiDiagNormal
        }
    );
}

#[test]
fn o20_clif_and_object_emit_bytes_dense_i64_and_cryptosafe() {
    let par_plan = make_plan("o20_par", 64, 1024, false);
    assert!(par_plan.should_emit_parallel_dispatch());
    assert!(!par_plan.should_emit_parallel_dispatch_guarded(true));

    let clif_u8 = dump_wavefront_tiled_2d_clif(&par_plan).expect("u8 clif");
    assert!(clif_u8.contains("zed_rt_wavefront_tiled_2d_run"));
    assert!(clif_u8.contains("uload8"));

    let clif_i64 = dump_wavefront_tiled_2d_clif_ex(&par_plan, WavefrontElemKind::DenseI64, false)
        .expect("i64 clif");
    assert!(clif_i64.contains("zed_rt_wavefront_tiled_2d_run"));
    assert!(!clif_i64.contains("uload8"));

    let clif_crypto = dump_wavefront_tiled_2d_clif_ex(&par_plan, WavefrontElemKind::DenseI64, true)
        .expect("crypto clif");
    assert!(!clif_crypto.contains("zed_rt_wavefront_tiled_2d_run"));
    assert!(clif_crypto.contains("inline_serial_ring2"));

    let obj_u8 = emit_wavefront_tiled_2d_object(&par_plan, OptLevel::Speed).expect("u8 obj");
    let obj_i64 = emit_wavefront_tiled_2d_object_ex(
        &par_plan,
        WavefrontElemKind::DenseI64,
        true,
        OptLevel::Speed,
    )
    .expect("i64 crypto obj");
    assert!(!obj_u8.is_empty() && !obj_i64.is_empty());
}

#[test]
fn o20_jit_bytes_and_flat_i64_parity_all_edge_and_parallel_cases() {
    let plan = make_plan("o20_exec", 32, 256, false);
    let k_u8 = compile_wavefront_tiled_2d_jit(&plan, OptLevel::Speed).expect("u8 jit");
    let k_i64 = compile_wavefront_tiled_2d_jit_ex(
        &plan,
        WavefrontElemKind::DenseI64,
        false,
        OptLevel::Speed,
    )
    .expect("i64 jit");
    let k_ser = compile_wavefront_tiled_2d_jit_ex(
        &plan,
        WavefrontElemKind::DenseI64,
        true,
        OptLevel::Speed,
    )
    .expect("ser i64 jit");

    assert_eq!(k_u8.plan().symbol, "o20_exec");
    assert!(k_u8.emitted_parallel_path());
    assert_eq!(k_u8.elem_kind(), WavefrontElemKind::BytesU8);
    assert_eq!(k_i64.elem_kind(), WavefrontElemKind::DenseI64);
    assert!(!k_ser.emitted_parallel_path());

    assert!(matches!(
        exec_wavefront_tiled_edit_jit(&k_i64, b"ab", b"ac", 1),
        Err(WavefrontError::InvalidHyperplane { .. })
    ));
    assert!(matches!(
        exec_wavefront_tiled_flat_i64_jit(&k_u8, &[1, 2], &[1, 3], 1),
        Err(WavefrontError::InvalidHyperplane { .. })
    ));

    for &(m, n) in &[(0, 0), (0, 5), (5, 0), (3, 3), (4, 4), (7, 11), (80, 67)] {
        let au = gen_seq_u8(m, 42);
        let bu = gen_seq_u8(n, 99);
        let ai: Vec<i64> = au.iter().copied().map(i64::from).collect();
        let bi: Vec<i64> = bu.iter().copied().map(i64::from).collect();
        let expected = edit_distance_serial_omin(&au, &bu);
        assert_eq!(edit_distance_serial_omin_i64(&ai, &bi), expected);

        let (d_u8_1, r_u8_1, c_u8_1) = exec_wavefront_tiled_edit_jit(&k_u8, &au, &bu, 1).unwrap();
        let (d_u8_4, r_u8_4, c_u8_4) = exec_wavefront_tiled_edit_jit(&k_u8, &au, &bu, 4).unwrap();
        let (d_i64_1, r_i64_1, c_i64_1) =
            exec_wavefront_tiled_flat_i64_jit(&k_i64, &ai, &bi, 1).unwrap();
        let (d_i64_4, r_i64_4, c_i64_4) =
            exec_wavefront_tiled_flat_i64_jit(&k_i64, &ai, &bi, 4).unwrap();
        let (d_ser, r_ser, c_ser) = exec_wavefront_tiled_flat_i64_jit(&k_ser, &ai, &bi, 4).unwrap();

        assert_eq!(d_u8_1, expected);
        assert_eq!((d_u8_4, &r_u8_4, &c_u8_4), (d_u8_1, &r_u8_1, &c_u8_1));
        assert_eq!((d_i64_1, &r_i64_1, &c_i64_1), (d_u8_1, &r_u8_1, &c_u8_1));
        assert_eq!((d_i64_4, &r_i64_4, &c_i64_4), (d_u8_1, &r_u8_1, &c_u8_1));
        assert_eq!((d_ser, &r_ser, &c_ser), (d_u8_1, &r_u8_1, &c_u8_1));
    }
}

#[test]
fn o20_custom_body_and_failure_atom_and_validation() {
    let bad_insts = vec![BodyInst::Param(0)];
    let bad_kind = LoopBodyProgram {
        kind: LoopBodyKind::ParallelPatch,
        param_count: 2,
        digest: compute_loop_body_digest(
            LoopBodyKind::ParallelPatch,
            2,
            &bad_insts,
            0,
            false,
            Digest::ZERO,
        ),
        insts: bad_insts,
        result_slot: 0,
        has_guard_fail: false,
        module_alpha_digest: Digest::ZERO,
    };
    let mut bad_plan = make_plan("o20_bad", 16, 64, true);
    bad_plan.body = Some(bad_kind);
    assert!(compile_wavefront_tiled_2d_jit(&bad_plan, OptLevel::Speed).is_err());
}

#[test]
fn o20_custom_body_failure_atom_determinism() {
    let insts = vec![
        BodyInst::Param(5),                  // 0: r
        BodyInst::ConstInt(3),               // 1
        BodyInst::Bin(BodyBinOp::Eq, 0, 1),  // 2: r == 3
        BodyInst::Param(6),                  // 3: c
        BodyInst::ConstInt(4),               // 4
        BodyInst::Bin(BodyBinOp::Eq, 3, 4),  // 5: c == 4
        BodyInst::Bin(BodyBinOp::And, 2, 5), // 6: r == 3 && c == 4
        BodyInst::GuardFail {
            cond: 6,
            fail_on_true: true,
            atom_id: 7,
        },
        BodyInst::Param(2),                  // 8: up
        BodyInst::Param(3),                  // 9: left
        BodyInst::Bin(BodyBinOp::Add, 8, 9), // 10
    ];
    let prog = LoopBodyProgram {
        kind: LoopBodyKind::Wavefront2D,
        param_count: 7,
        digest: compute_loop_body_digest(
            LoopBodyKind::Wavefront2D,
            7,
            &insts,
            10,
            true,
            Digest::ZERO,
        ),
        insts,
        result_slot: 10,
        has_guard_fail: true,
        module_alpha_digest: Digest::ZERO,
    };
    let mut plan = make_plan("o20_body_fail", 4, 16, false);
    plan.body = Some(prog);
    let k_i64 = compile_wavefront_tiled_2d_jit_ex(
        &plan,
        WavefrontElemKind::DenseI64,
        false,
        OptLevel::Speed,
    )
    .expect("custom body jit");
    let a = gen_seq_i64(6, 11);
    let b = gen_seq_i64(6, 22);
    let err_1 = exec_wavefront_tiled_flat_i64_jit(&k_i64, &a, &b, 1).unwrap_err();
    let err_4 = exec_wavefront_tiled_flat_i64_jit(&k_i64, &a, &b, 4).unwrap_err();
    assert!(matches!(
        err_1,
        WavefrontError::FailureAtom {
            cell_idx: 25,
            atom_id: 7,
            ..
        }
    ));
    assert!(matches!(
        err_4,
        WavefrontError::FailureAtom {
            cell_idx: 25,
            atom_id: 7,
            ..
        }
    ));
}

#[test]
fn o20_detect_certified_wavefront_2d_thetas_paths() {
    let empty = ZirModule::new();
    assert!(detect_certified_wavefront_2d_thetas(&empty).is_empty());

    let mut mb = ModuleBuilder::new();
    let (root, _) = mb.create_region(RegionKind::ThetaBody, &[]).unwrap();
    let (outer_body, _) = mb.create_region(RegionKind::ThetaBody, &[]).unwrap();
    let (inner_body, _) = mb.create_region(RegionKind::ThetaBody, &[]).unwrap();
    let (inner_nid, inner_outs) = mb
        .emit_theta(
            outer_body,
            inner_body,
            &[],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        )
        .unwrap();
    let (outer_nid, outer_outs) = mb
        .emit_theta(
            root,
            outer_body,
            &[],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        )
        .unwrap();
    let mut zir = mb.finish();
    let outer_out = outer_outs[0];
    let inner_out = inner_outs[0];

    zir.ddg_ranks.push(ValueDdgRank {
        value: outer_out,
        source: None,
        edge_rank: DdgEdgeRank::Tier1Static,
        version_rank: VersionRank { epoch: 0, step: 0 },
    });
    assert!(detect_certified_wavefront_2d_thetas(&zir).is_empty());

    zir.ddg_ranks.push(ValueDdgRank {
        value: inner_out,
        source: None,
        edge_rank: DdgEdgeRank::Tier3Hyperplane { schedule_id: 3 },
        version_rank: VersionRank { epoch: 0, step: 1 },
    });
    let hits_body = detect_certified_wavefront_2d_thetas(&zir);
    assert_eq!(hits_body.len(), 1);
    assert_eq!(hits_body[0].schedule_id, 3);
    assert_eq!(hits_body[0].outer_theta, outer_nid);
    assert_eq!(hits_body[0].inner_theta, inner_nid);

    zir.ddg_ranks.clear();
    zir.ddg_ranks.push(ValueDdgRank {
        value: outer_out,
        source: None,
        edge_rank: DdgEdgeRank::Tier3Hyperplane { schedule_id: 9 },
        version_rank: VersionRank { epoch: 0, step: 2 },
    });
    let hits_outer = detect_certified_wavefront_2d_thetas(&zir);
    assert_eq!(hits_outer.len(), 1);
    assert_eq!(hits_outer[0].schedule_id, 9);
}

#[test]
fn o20_detect_certified_wavefront_2d_thetas_gamma_nested() {
    // Non-nested Theta + Gamma-wrapped nested Theta to cover push_child_regions & continue paths.
    let mut mb2 = ModuleBuilder::new();
    let (r_root, _) = mb2.create_region(RegionKind::ThetaBody, &[]).unwrap();
    let (r_leaf, _) = mb2.create_region(RegionKind::ThetaBody, &[]).unwrap();
    let _ = mb2
        .emit_theta(
            r_root,
            r_leaf,
            &[],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        )
        .unwrap();
    let (r_outer, _) = mb2.create_region(RegionKind::ThetaBody, &[]).unwrap();
    let (r_branch, _) = mb2.create_region(RegionKind::ThetaBody, &[]).unwrap();
    let (r_in, _) = mb2.create_region(RegionKind::ThetaBody, &[]).unwrap();
    let _ = mb2
        .emit_theta(
            r_branch,
            r_in,
            &[],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        )
        .unwrap();
    let (_, pred_v) = mb2
        .emit_const(
            r_outer,
            zed_zir::ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )
        .unwrap();
    let _ = mb2
        .emit_gamma(
            r_outer,
            pred_v,
            &[],
            &[r_branch],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        )
        .unwrap();
    let (_, o2_outs) = mb2
        .emit_theta(
            r_root,
            r_outer,
            &[],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        )
        .unwrap();
    let mut zir2 = mb2.finish();
    zir2.ddg_ranks.push(ValueDdgRank {
        value: o2_outs[0],
        source: None,
        edge_rank: DdgEdgeRank::Tier3Hyperplane { schedule_id: 11 },
        version_rank: VersionRank { epoch: 0, step: 0 },
    });
    assert_eq!(detect_certified_wavefront_2d_thetas(&zir2).len(), 1);
}
