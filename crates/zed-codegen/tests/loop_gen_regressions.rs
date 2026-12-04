//! Round-2 soundness and edge-case regressions for `loop_gen` (`R4-01b/par-seq-upd`):
//! - Lossless `atom_id == 0` (and `u32::MAX`) in both Cranelift failure-atom JIT kernels
//! - Uniform `fail_threshold` on boundary (`left`, `right`, 2D border) + interior cells
//! - Fail-closed rejection of `dt > 1` / `|dx| > 1` / `InPlaceZero` in `classify_stencil_1d`
//! - Fail-closed re-validation of forged `LoopGenPlan` digests (zero `SIGFPE`)
//! - `exec_stencil_2d_jit` `[1, 2, 1] / 1` check, `rows.checked_mul(cols)`, ragged sentinels

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{
    LoopDependenceSpec, LoopExecPlan, LoopGenError, LoopGenPlan, OptLevel, classify_loop_exec_plan,
    compile_loop_kernel_jit, compute_loop_gen_digest, dump_loop_kernel_clif,
    emit_loop_kernel_object, eval_direct_ring_ref, eval_parallel_patch_ref, eval_stencil_1d_ref,
    eval_stencil_2d_ref, exec_parallel_patch_jit, exec_stencil_1d_jit, exec_stencil_2d_jit,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_rt::{
    HeartbeatConfig, HeartbeatScheduler, RtHeap, SkewSchedule2D, StencilDep1D, StencilHalo1D,
    WavefrontError,
};
use zed_span::Span;
use zed_zir::{
    FrameWindowPlan, PatchDomainPrune, PatchEditSpec, PatchKeyPresence, PatchOpKind, PatchPlan,
    PatchTargetKind, ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan,
    ThetaRetentionSpec, ThetaStepCountSpec, ThetaStopKind, ThetaStopSpec, ZirType,
};

type TestResult = Result<(), Box<dyn Error>>;

fn build_theta_and_frames(
    lookback: u32,
    retention: ThetaRetentionSpec,
    interner: &Interner,
) -> Result<(ThetaLoopPlan, FrameWindowPlan), Box<dyn Error>> {
    let sp = Span::synthetic();
    let theta = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![ThetaGenVarSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            carry_forward: false,
            max_lookback: lookback,
            retention,
            may_carry_skipped_sentinel: false,
            debug_name: None,
        }],
        vec![],
        vec![ThetaStopSpec {
            kind: ThetaStopKind::WhileBefore,
            is_presburger: true,
            can_bubble_atom: false,
            reads_primed: false,
        }],
        vec![],
        ThetaStepCountSpec::ExactConst(32),
        None,
        ThetaKeyOnlySplit::default(),
        true,
        None,
        sp,
        interner,
    );
    let frames = FrameWindowPlan::from_theta_plan(&theta, &[], interner)?;
    Ok((theta, frames))
}

fn make_seq_patch_plan(interner: &Interner) -> PatchPlan {
    let edit = PatchEditSpec::set(0, 0, 0, 42, PatchKeyPresence::GuaranteedPresent);
    PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Seq,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![edit],
        None,
        Span::synthetic(),
        interner,
    )
}

fn forged_plan(exec_plan: LoopExecPlan) -> LoopGenPlan {
    let z = Digest::from_bytes([7u8; 32]);
    let digest = compute_loop_gen_digest(exec_plan, z, z, None);
    LoopGenPlan {
        exec_plan,
        theta_digest: z,
        frame_digest: z,
        patch_digest: None,
        body: None,
        digest,
    }
}

#[test]
fn lossless_atom_id_zero_and_u32_max_in_both_jit_kernels() -> TestResult {
    let interner = Interner::new();
    let (theta1, frames1) = build_theta_and_frames(1, ThetaRetentionSpec::FixedRing(1), &interner)?;
    let deps_3pt = vec![
        StencilDep1D { dt: 1, dx: -1 },
        StencilDep1D { dt: 1, dx: 0 },
        StencilDep1D { dt: 1, dx: 1 },
    ];
    let p_plan = make_seq_patch_plan(&interner);

    let mut heap = RtHeap::new();
    let width = 160;
    let mut row = vec![10i64; width];
    row[30] = 2_000;
    row[110] = 3_000;

    for atom_id in [0u32, u32::MAX] {
        // 1. Unswitched1DStencil with atom_id == 0 and u32::MAX (serial + 1/2/4/8 workers).
        let st_plan = classify_loop_exec_plan(
            &theta1,
            &frames1,
            None,
            None,
            &LoopDependenceSpec::Stencil1D {
                width,
                deps: deps_3pt.clone(),
                weights: [1, 2, 1],
                divisor: 4,
                fail_threshold: Some((200, atom_id)),
            },
            &interner,
        )?;
        let st_kernel = compile_loop_kernel_jit(&st_plan, OptLevel::Speed)?;
        let expected_st = eval_stencil_1d_ref(&row, [1, 2, 1], 4, Some((200, atom_id)), 1);
        assert_eq!(
            expected_st,
            Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
                wave: 0,
                cell_idx: 29,
                atom_id,
            }))
        );
        assert_eq!(
            exec_stencil_1d_jit(&st_kernel, &mut heap, None, &row, 1),
            expected_st
        );
        assert_eq!(heap.live_objects(), 0);

        for workers in [1usize, 2, 4, 8] {
            let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1))?;
            assert_eq!(
                exec_stencil_1d_jit(&st_kernel, &mut heap, Some(&sched), &row, 1),
                expected_st
            );
            assert_eq!(heap.live_objects(), 0);
            sched.shutdown();
        }

        // 2. ParallelPatchUpdate with atom_id == 0 and u32::MAX (serial + 1/2/4/8 workers).
        let patch_plan = classify_loop_exec_plan(
            &theta1,
            &frames1,
            Some(&p_plan),
            None,
            &LoopDependenceSpec::ParallelPatch {
                len: width,
                scale: 3,
                bias: 5,
                fail_on_val: Some((99, atom_id)),
            },
            &interner,
        )?;
        let patch_kernel = compile_loop_kernel_jit(&patch_plan, OptLevel::Speed)?;
        let mut p_in: Vec<i64> = (0..width as i64).collect();
        p_in[17] = 99;
        p_in[120] = 99;
        let expected_p = eval_parallel_patch_ref(&p_in, 3, 5, Some((99, atom_id)));
        assert_eq!(
            expected_p,
            Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
                wave: 0,
                cell_idx: 17,
                atom_id,
            }))
        );
        assert_eq!(
            exec_parallel_patch_jit(&patch_kernel, &mut heap, None, &p_in),
            expected_p
        );
        assert_eq!(heap.live_objects(), 0);

        for workers in [1usize, 2, 4, 8] {
            let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1))?;
            assert_eq!(
                exec_parallel_patch_jit(&patch_kernel, &mut heap, Some(&sched), &p_in),
                expected_p
            );
            assert_eq!(heap.live_objects(), 0);
            sched.shutdown();
        }
    }
    Ok(())
}

#[test]
fn uniform_boundary_fail_threshold_and_stencil_scope_enforcement() -> TestResult {
    let interner = Interner::new();
    let (theta1, frames1) = build_theta_and_frames(1, ThetaRetentionSpec::FixedRing(1), &interner)?;
    let (theta0, frames0) = build_theta_and_frames(0, ThetaRetentionSpec::InPlaceZero, &interner)?;
    let deps_3pt = vec![
        StencilDep1D { dt: 1, dx: -1 },
        StencilDep1D { dt: 1, dx: 0 },
        StencilDep1D { dt: 1, dx: 1 },
    ];

    let width = 160;
    let plan = classify_loop_exec_plan(
        &theta1,
        &frames1,
        None,
        None,
        &LoopDependenceSpec::Stencil1D {
            width,
            deps: deps_3pt.clone(),
            weights: [0, 1, 0],
            divisor: 1,
            fail_threshold: Some((50, 0xCAFE)),
        },
        &interner,
    )?;
    let kernel = compile_loop_kernel_jit(&plan, OptLevel::Speed)?;
    let mut heap = RtHeap::new();

    // Case A: i == 0 AND interior i == 50 AND right i == width - 1 exceed threshold -> cell_idx 0 wins!
    let mut hot_left = vec![10i64; width];
    hot_left[0] = 100;
    hot_left[50] = 200;
    hot_left[width - 1] = 300;
    let exp_left = eval_stencil_1d_ref(&hot_left, [0, 1, 0], 1, Some((50, 0xCAFE)), 1);
    assert_eq!(
        exp_left,
        Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
            wave: 0,
            cell_idx: 0,
            atom_id: 0xCAFE,
        }))
    );
    assert_eq!(
        exec_stencil_1d_jit(&kernel, &mut heap, None, &hot_left, 1),
        exp_left
    );
    for workers in [1usize, 2, 4, 8] {
        let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1))?;
        assert_eq!(
            exec_stencil_1d_jit(&kernel, &mut heap, Some(&sched), &hot_left, 1),
            exp_left
        );
        assert_eq!(heap.live_objects(), 0);
        sched.shutdown();
    }

    // Case B: ONLY right boundary i == width - 1 exceeds threshold -> cell_idx == width - 1!
    let mut hot_right = vec![10i64; width];
    hot_right[width - 1] = 99;
    let exp_right = eval_stencil_1d_ref(&hot_right, [0, 1, 0], 1, Some((50, 0xCAFE)), 1);
    assert_eq!(
        exp_right,
        Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
            wave: 0,
            cell_idx: width - 1,
            atom_id: 0xCAFE,
        }))
    );
    assert_eq!(
        exec_stencil_1d_jit(&kernel, &mut heap, None, &hot_right, 1),
        exp_right
    );
    let sched4 = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1))?;
    assert_eq!(
        exec_stencil_1d_jit(&kernel, &mut heap, Some(&sched4), &hot_right, 1),
        exp_right
    );
    assert_eq!(heap.live_objects(), 0);

    // Case C: 2D stencil border cell_idx == 0 vs interior-only cell_idx == 5 failure!
    let st2d_plan = classify_loop_exec_plan(
        &theta1,
        &frames1,
        None,
        None,
        &LoopDependenceSpec::Stencil1D {
            width: 4,
            deps: deps_3pt.clone(),
            weights: [1, 2, 1],
            divisor: 1,
            fail_threshold: Some((50, 0xBEEF)),
        },
        &interner,
    )?;
    let st2d_kernel = compile_loop_kernel_jit(&st2d_plan, OptLevel::Speed)?;
    let all_hot = vec![100i64; 16];
    assert_eq!(
        exec_stencil_2d_jit(&st2d_kernel, Some(&sched4), 4, 4, &all_hot, 1),
        Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
            wave: 0,
            cell_idx: 0,
            atom_id: 0xBEEF,
        }))
    );
    let mut inner_hot = vec![0i64; 25];
    inner_hot[12] = 100;
    assert_eq!(
        exec_stencil_2d_jit(&st2d_kernel, Some(&sched4), 5, 5, &inner_hot, 1),
        Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
            wave: 0,
            cell_idx: 11,
            atom_id: 0xBEEF,
        }))
    );
    sched4.shutdown();

    // Case D: classify_stencil_1d rejects dt > 1, dx < -1, dx > 1, and InPlaceZero retention.
    for bad_dep in [
        StencilDep1D { dt: 2, dx: 0 },
        StencilDep1D { dt: 1, dx: -2 },
        StencilDep1D { dt: 1, dx: 2 },
    ] {
        assert!(matches!(
            classify_loop_exec_plan(
                &theta1,
                &frames1,
                None,
                None,
                &LoopDependenceSpec::Stencil1D {
                    width: 8,
                    deps: vec![bad_dep],
                    weights: [1, 2, 1],
                    divisor: 4,
                    fail_threshold: None,
                },
                &interner,
            ),
            Err(LoopGenError::InvalidSpec { .. })
        ));
    }
    assert!(matches!(
        classify_loop_exec_plan(
            &theta0,
            &frames0,
            None,
            None,
            &LoopDependenceSpec::Stencil1D {
                width: 8,
                deps: deps_3pt,
                weights: [1, 2, 1],
                divisor: 4,
                fail_threshold: None,
            },
            &interner,
        ),
        Err(LoopGenError::InvalidSpec { .. })
    ));
    Ok(())
}

#[test]
fn forged_plans_wrong_2d_kernel_and_ragged_sentinels_fail_closed() -> TestResult {
    // 1. Forged LoopGenPlans with valid BLAKE3 digests fail closed in JIT, AOT, and CLIF dump.
    let valid_halo = StencilHalo1D {
        max_lookback: 1,
        left_halo: 1,
        right_halo: 1,
    };
    let forged_cases = [
        LoopExecPlan::DirectRingBuffer {
            var_count: 0,
            max_lookback: 1,
            sentinel_depth: 0,
            peeled_steps: 0,
        },
        LoopExecPlan::DirectRingBuffer {
            var_count: 2,
            max_lookback: 0,
            sentinel_depth: 0,
            peeled_steps: 0,
        },
        LoopExecPlan::Unswitched1DStencil {
            width: 8,
            halo: valid_halo,
            weights: [1, 2, 1],
            divisor: 0,
            fail_threshold: None,
        },
        LoopExecPlan::Unswitched1DStencil {
            width: 8,
            halo: valid_halo,
            weights: [1, 2, 1],
            divisor: -2,
            fail_threshold: None,
        },
        LoopExecPlan::Unswitched1DStencil {
            width: 0,
            halo: valid_halo,
            weights: [1, 2, 1],
            divisor: 4,
            fail_threshold: None,
        },
        LoopExecPlan::Unswitched1DStencil {
            width: 8,
            halo: StencilHalo1D {
                max_lookback: 2,
                left_halo: 1,
                right_halo: 1,
            },
            weights: [1, 2, 1],
            divisor: 4,
            fail_threshold: None,
        },
        LoopExecPlan::Skewed2DWavefront {
            rows: 0,
            cols: 4,
            schedule: SkewSchedule2D {
                a: 1,
                b: 1,
                min_wave_step: 1,
                tile_rows: 4,
                tile_cols: 4,
            },
        },
        LoopExecPlan::Skewed2DWavefront {
            rows: 4,
            cols: 4,
            schedule: SkewSchedule2D {
                a: 0,
                b: 1,
                min_wave_step: 1,
                tile_rows: 4,
                tile_cols: 4,
            },
        },
        LoopExecPlan::ParallelPatchUpdate {
            len: 0,
            target: PatchTargetKind::Seq,
            scale: 1,
            bias: 0,
            fail_on_val: None,
        },
    ];
    for exec_plan in forged_cases {
        let plan = forged_plan(exec_plan);
        assert!(plan.verify_digest());
        assert!(compile_loop_kernel_jit(&plan, OptLevel::Fast).is_err());
        assert!(emit_loop_kernel_object(&plan, OptLevel::Fast).is_err());
        assert!(dump_loop_kernel_clif(&plan).is_err());
    }

    // 2. exec_stencil_2d_jit rejects kernels whose weights/divisor != [1, 2, 1] / 1 and overflowing dims.
    let interner = Interner::new();
    let (theta1, frames1) = build_theta_and_frames(1, ThetaRetentionSpec::FixedRing(1), &interner)?;
    let div4_plan = classify_loop_exec_plan(
        &theta1,
        &frames1,
        None,
        None,
        &LoopDependenceSpec::Stencil1D {
            width: 4,
            deps: vec![
                StencilDep1D { dt: 1, dx: -1 },
                StencilDep1D { dt: 1, dx: 1 },
            ],
            weights: [1, 2, 1],
            divisor: 4,
            fail_threshold: None,
        },
        &interner,
    )?;
    let div4_kernel = compile_loop_kernel_jit(&div4_plan, OptLevel::Fast)?;
    let init = vec![10i64; 16];
    assert!(matches!(
        exec_stencil_2d_jit(&div4_kernel, None, 4, 4, &init, 1),
        Err(LoopGenError::InvalidSpec { .. })
    ));

    let ok2d_plan = classify_loop_exec_plan(
        &theta1,
        &frames1,
        None,
        None,
        &LoopDependenceSpec::Stencil1D {
            width: 4,
            deps: vec![
                StencilDep1D { dt: 1, dx: -1 },
                StencilDep1D { dt: 1, dx: 1 },
            ],
            weights: [1, 2, 1],
            divisor: 1,
            fail_threshold: None,
        },
        &interner,
    )?;
    let ok2d_kernel = compile_loop_kernel_jit(&ok2d_plan, OptLevel::Fast)?;
    assert!(matches!(
        exec_stencil_2d_jit(&ok2d_kernel, None, usize::MAX / 2, 4, &init, 1),
        Err(LoopGenError::InvalidSpec { .. })
    ));
    assert!(matches!(
        eval_stencil_2d_ref(usize::MAX / 2, 4, &init, 1),
        Err(LoopGenError::InvalidSpec { .. })
    ));

    // 3. Ragged sentinel rows fail closed in eval_direct_ring_ref without panicking.
    assert!(matches!(
        eval_direct_ring_ref(&[vec![1, 2], vec![3]], 2, 1),
        Err(LoopGenError::InvalidSpec { .. })
    ));

    // 4. Dimension mismatches and empty-width guards fail closed in 2D stencil, wavefront, and DirectRing JIT.
    assert!(matches!(
        exec_stencil_2d_jit(&ok2d_kernel, None, 4, 4, &[1, 2, 3], 1),
        Err(LoopGenError::InvalidSpec { .. })
    ));
    let wf_plan = classify_loop_exec_plan(
        &theta1,
        &frames1,
        None,
        None,
        &LoopDependenceSpec::Wavefront2D {
            rows: 2,
            cols: 2,
            deps: vec![
                zed_rt::DpDep2D { di: 1, dj: 0 },
                zed_rt::DpDep2D { di: 0, dj: 1 },
            ],
            tile_rows: 2,
            tile_cols: 2,
        },
        &interner,
    )?;
    let wf_kern = compile_loop_kernel_jit(&wf_plan, OptLevel::Fast)?;
    assert!(matches!(
        zed_codegen::exec_edit_distance_jit(&wf_kern, None, &[], &[1]),
        Ok(1)
    ));
    let mut heap = zed_rt::RtHeap::new();
    let dr_plan = classify_loop_exec_plan(
        &theta1,
        &frames1,
        None,
        None,
        &LoopDependenceSpec::DirectRing { lookback: 1 },
        &interner,
    )?;
    let dr_kern = compile_loop_kernel_jit(&dr_plan, OptLevel::Fast)?;
    assert!(zed_codegen::exec_direct_ring_jit(&dr_kern, &mut heap, &[], 1).is_err());
    assert!(zed_codegen::exec_stencil_1d_jit(&ok2d_kernel, &mut heap, None, &[], 1).is_err());
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}
