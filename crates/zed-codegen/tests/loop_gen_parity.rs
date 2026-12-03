//! End-to-end classification, Cranelift CLIF boundary-unswitching inspection,
//! PIC ELF `.o` emission, multi-worker (`1, 2, 4, 8`) Cranelift JIT parity
//! (Corpus `#3` Levenshtein edit distance & Corpus `#26` 1D/2D heat diffusion),
//! negative-sentinel ring buffers, and fail-closed negative controls for
//! `zed-codegen::loop_gen` (`R4-01b/par-seq-upd`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{
    LoopDependenceSpec, LoopExecPlan, LoopGenError, OptLevel, classify_loop_exec_plan,
    compile_loop_kernel_jit, dump_loop_kernel_clif, emit_loop_kernel_object, eval_direct_ring_ref,
    eval_edit_distance_ref, eval_parallel_patch_ref, eval_stencil_1d_ref, eval_stencil_2d_ref,
    exec_direct_ring_jit, exec_edit_distance_jit, exec_parallel_patch_jit, exec_stencil_1d_jit,
    exec_stencil_2d_jit,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_rt::{DpDep2D, HeartbeatConfig, HeartbeatScheduler, RtHeap, StencilDep1D, WavefrontError};
use zed_span::Span;
use zed_zir::{
    FrameWindowPlan, PatchDomainPrune, PatchEditSpec, PatchKeyPresence, PatchOpKind, PatchPlan,
    PatchTargetKind, SplicePlan, ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan,
    ThetaRetentionSpec, ThetaStepCountSpec, ThetaStopKind, ThetaStopSpec, ZirType,
};

type TestResult = Result<(), Box<dyn Error>>;

fn make_theta_and_frames(
    var_count: usize,
    lookback: u32,
    retention: ThetaRetentionSpec,
    step_count: ThetaStepCountSpec,
    interner: &Interner,
) -> Result<(ThetaLoopPlan, FrameWindowPlan), Box<dyn Error>> {
    let sp = Span::synthetic();
    let gen_vars: Vec<ThetaGenVarSpec> = (0..var_count)
        .map(|i| ThetaGenVarSpec {
            slot: i as u32,
            ty: ZirType::Int,
            local: false,
            carry_forward: false,
            max_lookback: lookback,
            retention,
            may_carry_skipped_sentinel: false,
            debug_name: None,
        })
        .collect();
    let stops = vec![ThetaStopSpec {
        kind: ThetaStopKind::WhileBefore,
        is_presburger: true,
        can_bubble_atom: false,
        reads_primed: false,
    }];
    let theta = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        gen_vars,
        vec![],
        stops,
        vec![],
        step_count,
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

fn make_patch_plan(
    target: PatchTargetKind,
    interner: &Interner,
) -> Result<PatchPlan, Box<dyn Error>> {
    let sp = Span::synthetic();
    let edit = PatchEditSpec::set(0, 0, 0, 42, PatchKeyPresence::GuaranteedPresent);
    let static_len = matches!(target, PatchTargetKind::RankArray).then_some(128);
    Ok(PatchPlan::new(
        PatchOpKind::Patch,
        target,
        ZirType::Int,
        ZirType::Int,
        static_len,
        PatchDomainPrune::pruned_all(),
        vec![edit],
        None,
        sp,
        interner,
    ))
}

fn make_splice_plan(
    target: PatchTargetKind,
    interner: &Interner,
) -> Result<SplicePlan, Box<dyn Error>> {
    let sp = Span::synthetic();
    let edit = PatchEditSpec::set(0, 0, 0, 42, PatchKeyPresence::GuaranteedPresent);
    let static_len = matches!(target, PatchTargetKind::RankArray).then_some(128);
    Ok(SplicePlan::new(
        target,
        ZirType::Int,
        ZirType::Int,
        static_len,
        PatchDomainPrune::pruned_all(),
        vec![edit],
        None,
        sp,
        interner,
    ))
}

#[test]
fn direct_ring_buffer_cranelift_jit_and_aot_parity() -> TestResult {
    let interner = Interner::new();
    // min_steps = 1 < max_lookback = 2 -> sentinel_depth = 2, peeled_steps = 2!
    let (theta, frames) = make_theta_and_frames(
        3,
        2,
        ThetaRetentionSpec::FixedRing(2),
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps: 1,
            has_upper_bound: true,
        },
        &interner,
    )?;
    let plan = classify_loop_exec_plan(
        &theta,
        &frames,
        None,
        None,
        &LoopDependenceSpec::DirectRing { lookback: 2 },
        &interner,
    )?;
    assert!(plan.verify_digest());
    assert_eq!(
        plan.exec_plan,
        LoopExecPlan::DirectRingBuffer {
            var_count: 3,
            max_lookback: 2,
            sentinel_depth: 2,
            peeled_steps: 2,
        }
    );

    let clif = dump_loop_kernel_clif(&plan)?;
    assert!(clif.contains("zed_loop_direct_ring"));
    let elf = emit_loop_kernel_object(&plan, OptLevel::Speed)?;
    assert_eq!(&elf[..4], b"\x7fELF");

    let sentinels = vec![vec![10, 20, 30], vec![1, 2, 3]];
    for opt in [OptLevel::Fast, OptLevel::Speed] {
        let kernel = compile_loop_kernel_jit(&plan, opt)?;
        assert_eq!(kernel.plan().digest, plan.digest);
        for steps in [0usize, 1, 2, 12] {
            let mut heap = RtHeap::new();
            let got = exec_direct_ring_jit(&kernel, &mut heap, &sentinels, steps)?;
            let exp = eval_direct_ring_ref(&sentinels, 2, steps)?;
            assert_eq!(got, exp, "DirectRing mismatch at steps={steps} opt={opt:?}");
            assert_eq!(heap.live_objects(), 0);
        }
    }
    Ok(())
}

#[test]
fn corpus26_unswitched_1d_and_2d_heat_diffusion_jit_parity() -> TestResult {
    let interner = Interner::new();
    let (theta, frames) = make_theta_and_frames(
        1,
        1,
        ThetaRetentionSpec::FixedRing(2),
        ThetaStepCountSpec::ExactConst(10),
        &interner,
    )?;
    let deps = vec![
        StencilDep1D { dt: 1, dx: -1 },
        StencilDep1D { dt: 1, dx: 0 },
        StencilDep1D { dt: 1, dx: 1 },
    ];

    // 1. Branchless interior CLIF check (weights = [1, 2, 1], divisor = 4, fail_threshold = None).
    let width = 160usize;
    let plan = classify_loop_exec_plan(
        &theta,
        &frames,
        None,
        None,
        &LoopDependenceSpec::Stencil1D {
            width,
            deps: deps.clone(),
            weights: [1, 2, 1],
            divisor: 4,
            fail_threshold: None,
        },
        &interner,
    )?;
    assert!(plan.verify_digest());

    // Verify directly in emitted CLIF IR that the interior kernel contains ONLY 1 `icmp`
    // (the loop induction condition `idx < end`) — ZERO boundary checks!
    let clif = dump_loop_kernel_clif(&plan)?;
    let interior_clif = clif
        .split("; zed_loop_stencil1d_boundary")
        .next()
        .unwrap_or("");
    assert_eq!(
        interior_clif.matches("icmp").count(),
        1,
        "expected strictly 1 icmp (loop induction only, 0 boundary guards) in interior CLIF:\n{interior_clif}"
    );
    let elf = emit_loop_kernel_object(&plan, OptLevel::Speed)?;
    assert_eq!(&elf[..4], b"\x7fELF");

    // 2. Corpus #26 1D heat diffusion across 8 generations: ref == seq JIT == 1/2/4/8 workers!
    let mut init = vec![100i64; width];
    init[width / 2] = 100_000;
    init[width / 4] = 50_000;
    let ref_1d = eval_stencil_1d_ref(&init, [1, 2, 1], 4, None, 8)?;
    let kernel = compile_loop_kernel_jit(&plan, OptLevel::Speed)?;

    let mut heap = RtHeap::new();
    assert_eq!(
        exec_stencil_1d_jit(&kernel, &mut heap, None, &init, 8)?,
        ref_1d
    );
    assert_eq!(heap.live_objects(), 0);
    for workers in [1usize, 2, 4, 8] {
        let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1))?;
        let got = exec_stencil_1d_jit(&kernel, &mut heap, Some(&sched), &init, 8)?;
        assert_eq!(got, ref_1d, "1D heat stencil diverged at workers={workers}");
        assert_eq!(heap.live_objects(), 0);
        sched.shutdown();
    }

    // 3. Mid-wave failure-atom determinism across seq & 1/2/4/8 workers (`live_objects() == 0`).
    let fail_plan = classify_loop_exec_plan(
        &theta,
        &frames,
        None,
        None,
        &LoopDependenceSpec::Stencil1D {
            width,
            deps: deps.clone(),
            weights: [1, 2, 1],
            divisor: 4,
            fail_threshold: Some((20_000, 0x9001)),
        },
        &interner,
    )?;
    let fail_kernel = compile_loop_kernel_jit(&fail_plan, OptLevel::Speed)?;
    let ref_err = eval_stencil_1d_ref(&init, [1, 2, 1], 4, Some((20_000, 0x9001)), 8);
    assert_eq!(
        ref_err,
        Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
            wave: 0,
            cell_idx: width / 4,
            atom_id: 0x9001,
        }))
    );
    assert_eq!(
        exec_stencil_1d_jit(&fail_kernel, &mut heap, None, &init, 8),
        ref_err
    );
    assert_eq!(heap.live_objects(), 0);
    for workers in [1usize, 2, 4, 8] {
        let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1))?;
        let got = exec_stencil_1d_jit(&fail_kernel, &mut heap, Some(&sched), &init, 8);
        assert_eq!(
            got, ref_err,
            "1D failure atom diverged at workers={workers}"
        );
        assert_eq!(heap.live_objects(), 0);
        sched.shutdown();
    }

    // 4. Corpus #26 2D heat diffusion 5-point stencil: ref == seq JIT == 1/2/4/8 workers!
    let rows = 10usize;
    let cols = 80usize;
    let horiz_plan = classify_loop_exec_plan(
        &theta,
        &frames,
        None,
        None,
        &LoopDependenceSpec::Stencil1D {
            width: cols,
            deps,
            weights: [1, 2, 1],
            divisor: 1,
            fail_threshold: None,
        },
        &interner,
    )?;
    let horiz_kernel = compile_loop_kernel_jit(&horiz_plan, OptLevel::Speed)?;
    let mut init_2d = vec![100i64; rows * cols];
    init_2d[(rows / 2) * cols + (cols / 2)] = 80_000;
    let ref_2d = eval_stencil_2d_ref(rows, cols, &init_2d, 5)?;
    assert_eq!(
        exec_stencil_2d_jit(&horiz_kernel, None, rows, cols, &init_2d, 5)?,
        ref_2d
    );
    for workers in [1usize, 2, 4, 8] {
        let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1))?;
        let got = exec_stencil_2d_jit(&horiz_kernel, Some(&sched), rows, cols, &init_2d, 5)?;
        assert_eq!(got, ref_2d, "2D heat stencil diverged at workers={workers}");
        sched.shutdown();
    }
    Ok(())
}

#[test]
fn corpus3_edit_distance_wavefront_and_parallel_patch_jit_parity() -> TestResult {
    let interner = Interner::new();
    let (theta, frames) = make_theta_and_frames(
        1,
        1,
        ThetaRetentionSpec::FixedRing(2),
        ThetaStepCountSpec::ExactConst(64),
        &interner,
    )?;

    // 1. Corpus #3 Levenshtein edit distance: memoized pull DP == skewed 2D Cranelift JIT!
    let edit_plan = classify_loop_exec_plan(
        &theta,
        &frames,
        None,
        None,
        &LoopDependenceSpec::Wavefront2D {
            rows: 81,
            cols: 81,
            deps: vec![
                DpDep2D { di: 1, dj: 0 },
                DpDep2D { di: 0, dj: 1 },
                DpDep2D { di: 1, dj: 1 },
            ],
            tile_rows: 16,
            tile_cols: 16,
        },
        &interner,
    )?;
    assert!(edit_plan.verify_digest());
    let clif = dump_loop_kernel_clif(&edit_plan)?;
    assert!(clif.contains("zed_loop_edit2d_cell"));
    let elf = emit_loop_kernel_object(&edit_plan, OptLevel::Speed)?;
    assert_eq!(&elf[..4], b"\x7fELF");

    let edit_kernel = compile_loop_kernel_jit(&edit_plan, OptLevel::Speed)?;
    let a = b"zed_wavefront_skewed_dynamic_programming_edit_distance_benchmark_corpus_03_alpha";
    let b = b"zed_wavefront_skewed_dynamic_program_edit_distance_parity_corpus_03_beta_extra!!";
    let ref_dist = eval_edit_distance_ref(a, b);
    assert_eq!(exec_edit_distance_jit(&edit_kernel, None, a, b)?, ref_dist);
    for workers in [1usize, 2, 4, 8] {
        let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1))?;
        let got = exec_edit_distance_jit(&edit_kernel, Some(&sched), a, b)?;
        assert_eq!(got, ref_dist, "edit distance diverged at workers={workers}");
        sched.shutdown();
    }

    // 2. ParallelPatchUpdate paired with PatchPlan AND SplicePlan (normal + failure abort).
    for use_splice in [false, true] {
        let (p_opt, s_opt) = if use_splice {
            (
                None,
                Some(make_splice_plan(PatchTargetKind::Seq, &interner)?),
            )
        } else {
            (
                Some(make_patch_plan(PatchTargetKind::RankArray, &interner)?),
                None,
            )
        };
        let patch_plan = classify_loop_exec_plan(
            &theta,
            &frames,
            p_opt.as_ref(),
            s_opt.as_ref(),
            &LoopDependenceSpec::ParallelPatch {
                len: 128,
                scale: 3,
                bias: -5,
                fail_on_val: Some((999, 0xA001)),
            },
            &interner,
        )?;
        assert!(patch_plan.verify_digest());
        let p_clif = dump_loop_kernel_clif(&patch_plan)?;
        assert!(p_clif.contains("zed_loop_patch_range"));
        let p_elf = emit_loop_kernel_object(&patch_plan, OptLevel::Fast)?;
        assert_eq!(&p_elf[..4], b"\x7fELF");

        let p_kernel = compile_loop_kernel_jit(&patch_plan, OptLevel::Speed)?;
        let good_in: Vec<i64> = (0..128).collect();
        let ref_ok = eval_parallel_patch_ref(&good_in, 3, -5, Some((999, 0xA001)))?;
        let mut heap = RtHeap::new();
        assert_eq!(
            exec_parallel_patch_jit(&p_kernel, &mut heap, None, &good_in)?,
            ref_ok
        );
        assert_eq!(heap.live_objects(), 0);

        let mut bad_in = good_in;
        bad_in[42] = 999;
        bad_in[100] = 999;
        let ref_fail = eval_parallel_patch_ref(&bad_in, 3, -5, Some((999, 0xA001)));
        assert_eq!(
            ref_fail,
            Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
                wave: 0,
                cell_idx: 42,
                atom_id: 0xA001,
            }))
        );
        for workers in [1usize, 2, 4, 8] {
            let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1))?;
            let got = exec_parallel_patch_jit(&p_kernel, &mut heap, Some(&sched), &bad_in);
            assert_eq!(got, ref_fail, "patch failure diverged at workers={workers}");
            assert_eq!(heap.live_objects(), 0);
            sched.shutdown();
        }
    }

    // Cover all PatchTargetKind tags in compute_loop_gen_digest (`Map` and `FunctionOverride`).
    for target in [PatchTargetKind::Map, PatchTargetKind::FunctionOverride] {
        let pp = make_patch_plan(target, &interner)?;
        let lp = classify_loop_exec_plan(
            &theta,
            &frames,
            Some(&pp),
            None,
            &LoopDependenceSpec::ParallelPatch {
                len: 8,
                scale: 1,
                bias: 0,
                fail_on_val: None,
            },
            &interner,
        )?;
        assert!(lp.verify_digest());
    }
    Ok(())
}

#[test]
fn loop_gen_fail_closed_negative_controls() -> TestResult {
    let interner = Interner::new();
    let (theta1, frames1) = make_theta_and_frames(
        1,
        1,
        ThetaRetentionSpec::FixedRing(1),
        ThetaStepCountSpec::ExactConst(8),
        &interner,
    )?;
    let (_, frames2) = make_theta_and_frames(
        2,
        1,
        ThetaRetentionSpec::FixedRing(1),
        ThetaStepCountSpec::ExactConst(8),
        &interner,
    )?;
    let p_plan = make_patch_plan(PatchTargetKind::RankArray, &interner)?;
    let s_plan = make_splice_plan(PatchTargetKind::Seq, &interner)?;

    // 1. Var count mismatch & simultaneous PatchPlan + SplicePlan.
    assert!(matches!(
        classify_loop_exec_plan(
            &theta1,
            &frames2,
            None,
            None,
            &LoopDependenceSpec::DirectRing { lookback: 1 },
            &interner
        ),
        Err(LoopGenError::InvalidSpec { .. })
    ));
    assert!(matches!(
        classify_loop_exec_plan(
            &theta1,
            &frames1,
            Some(&p_plan),
            Some(&s_plan),
            &LoopDependenceSpec::DirectRing { lookback: 1 },
            &interner
        ),
        Err(LoopGenError::InvalidSpec { .. })
    ));

    // 2. DirectRing zero lookback & insufficient retention.
    assert!(matches!(
        classify_loop_exec_plan(
            &theta1,
            &frames1,
            None,
            None,
            &LoopDependenceSpec::DirectRing { lookback: 0 },
            &interner
        ),
        Err(LoopGenError::InvalidSpec { .. })
    ));
    assert!(matches!(
        classify_loop_exec_plan(
            &theta1,
            &frames1,
            None,
            None,
            &LoopDependenceSpec::DirectRing { lookback: 2 },
            &interner
        ),
        Err(LoopGenError::InvalidSpec { .. })
    ));

    // 3. Stencil1D zero width/divisor, cyclic/forward deps, insufficient retention.
    assert!(matches!(
        classify_loop_exec_plan(
            &theta1,
            &frames1,
            None,
            None,
            &LoopDependenceSpec::Stencil1D {
                width: 0,
                deps: vec![StencilDep1D { dt: 1, dx: 0 }],
                weights: [1, 2, 1],
                divisor: 4,
                fail_threshold: None,
            },
            &interner
        ),
        Err(LoopGenError::InvalidSpec { .. })
    ));
    assert!(matches!(
        classify_loop_exec_plan(
            &theta1,
            &frames1,
            None,
            None,
            &LoopDependenceSpec::Stencil1D {
                width: 8,
                deps: vec![StencilDep1D { dt: 0, dx: -1 }],
                weights: [1, 2, 1],
                divisor: 4,
                fail_threshold: None,
            },
            &interner
        ),
        Err(LoopGenError::Wavefront(
            WavefrontError::NonPositiveTimeDependence { .. }
        ))
    ));
    assert!(matches!(
        classify_loop_exec_plan(
            &theta1,
            &frames1,
            None,
            None,
            &LoopDependenceSpec::Stencil1D {
                width: 8,
                deps: vec![StencilDep1D { dt: 2, dx: 0 }],
                weights: [1, 2, 1],
                divisor: 4,
                fail_threshold: None,
            },
            &interner
        ),
        Err(LoopGenError::InvalidSpec { .. })
    ));

    // 4. Wavefront2D zero dims & cyclic deps; ParallelPatch zero len & missing PatchPlan.
    assert!(matches!(
        classify_loop_exec_plan(
            &theta1,
            &frames1,
            None,
            None,
            &LoopDependenceSpec::Wavefront2D {
                rows: 0,
                cols: 4,
                deps: vec![DpDep2D { di: 1, dj: 0 }],
                tile_rows: 4,
                tile_cols: 4,
            },
            &interner
        ),
        Err(LoopGenError::InvalidSpec { .. })
    ));
    assert!(matches!(
        classify_loop_exec_plan(
            &theta1,
            &frames1,
            None,
            None,
            &LoopDependenceSpec::Wavefront2D {
                rows: 4,
                cols: 4,
                deps: vec![DpDep2D { di: -1, dj: 0 }],
                tile_rows: 4,
                tile_cols: 4,
            },
            &interner
        ),
        Err(LoopGenError::Wavefront(
            WavefrontError::IllegalDpDependence { .. }
        ))
    ));
    assert!(matches!(
        classify_loop_exec_plan(
            &theta1,
            &frames1,
            Some(&p_plan),
            None,
            &LoopDependenceSpec::ParallelPatch {
                len: 0,
                scale: 1,
                bias: 0,
                fail_on_val: None,
            },
            &interner
        ),
        Err(LoopGenError::InvalidSpec { .. })
    ));
    assert!(matches!(
        classify_loop_exec_plan(
            &theta1,
            &frames1,
            None,
            None,
            &LoopDependenceSpec::ParallelPatch {
                len: 8,
                scale: 1,
                bias: 0,
                fail_on_val: None,
            },
            &interner
        ),
        Err(LoopGenError::InvalidSpec { .. })
    ));

    // 5. DigestMismatch rejected by compile, emit_object, and dump_clif.
    let mut valid = classify_loop_exec_plan(
        &theta1,
        &frames1,
        None,
        None,
        &LoopDependenceSpec::DirectRing { lookback: 1 },
        &interner,
    )?;
    valid.digest = Digest::from_bytes([0u8; 32]);
    assert!(matches!(
        compile_loop_kernel_jit(&valid, OptLevel::Fast),
        Err(LoopGenError::DigestMismatch)
    ));
    assert!(matches!(
        emit_loop_kernel_object(&valid, OptLevel::Fast),
        Err(LoopGenError::DigestMismatch)
    ));
    assert!(matches!(
        dump_loop_kernel_clif(&valid),
        Err(LoopGenError::DigestMismatch)
    ));

    // 6. Mismatched kernel kind & bad exec/ref input negative controls.
    let ring_plan = classify_loop_exec_plan(
        &theta1,
        &frames1,
        None,
        None,
        &LoopDependenceSpec::DirectRing { lookback: 1 },
        &interner,
    )?;
    let ring_kernel = compile_loop_kernel_jit(&ring_plan, OptLevel::Fast)?;
    let mut heap = RtHeap::new();
    assert!(eval_direct_ring_ref(&[], 1, 1).is_err());
    assert!(exec_direct_ring_jit(&ring_kernel, &mut heap, &[], 1).is_err());
    assert!(eval_stencil_1d_ref(&[], [1, 2, 1], 4, None, 1).is_err());
    assert!(exec_stencil_1d_jit(&ring_kernel, &mut heap, None, &[1, 2], 1).is_err());
    assert!(eval_stencil_2d_ref(0, 2, &[], 1).is_err());
    assert!(exec_stencil_2d_jit(&ring_kernel, None, 2, 2, &[0; 4], 1).is_err());
    assert!(exec_edit_distance_jit(&ring_kernel, None, b"a", b"b").is_err());
    assert!(exec_parallel_patch_jit(&ring_kernel, &mut heap, None, &[1, 2]).is_err());

    let st_plan = classify_loop_exec_plan(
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
    let st_kernel = compile_loop_kernel_jit(&st_plan, OptLevel::Fast)?;
    assert!(exec_direct_ring_jit(&st_kernel, &mut heap, &[vec![1]], 1).is_err());
    assert!(exec_stencil_1d_jit(&st_kernel, &mut heap, None, &[1, 2], 1).is_err());
    assert!(exec_stencil_2d_jit(&st_kernel, None, 2, 2, &[0; 3], 1).is_err());

    // Exercise exec_stencil_1d_step_in_ring error guards (wrong kernel, width mismatch, empty ring).
    let halo = zed_rt::validate_stencil_deps_1d(&[
        StencilDep1D { dt: 1, dx: -1 },
        StencilDep1D { dt: 1, dx: 1 },
    ])?;
    let mut empty_ring = zed_rt::StencilRing1D::new(4, 2, halo)?;
    let mut b1 = [0i64; 4];
    let mut b2 = [0i64; 4];
    assert!(
        zed_codegen::exec_stencil_1d_step_in_ring(
            &ring_kernel,
            &mut empty_ring,
            &mut heap,
            None,
            &mut b1,
            &mut b2
        )
        .is_err()
    );
    assert!(
        zed_codegen::exec_stencil_1d_step_in_ring(
            &st_kernel,
            &mut empty_ring,
            &mut heap,
            None,
            &mut b1[..2],
            &mut b2
        )
        .is_err()
    );
    assert!(
        zed_codegen::exec_stencil_1d_step_in_ring(
            &st_kernel,
            &mut empty_ring,
            &mut heap,
            None,
            &mut b1,
            &mut b2
        )
        .is_err()
    );
    empty_ring.release_into(&mut heap)?;

    // Exercise 2D stencil interior failure-atom propagation through exec_stencil_2d_jit.
    let fail_2d_plan = classify_loop_exec_plan(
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
            fail_threshold: Some((50, 0xB001)),
        },
        &interner,
    )?;
    let fail_2d_kernel = compile_loop_kernel_jit(&fail_2d_plan, OptLevel::Fast)?;
    let hot_2d = vec![100i64; 16];
    assert!(matches!(
        exec_stencil_2d_jit(&fail_2d_kernel, None, 4, 4, &hot_2d, 1),
        Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
            wave: 0,
            atom_id: 0xB001,
            ..
        }))
    ));

    // Boundary-only width=2 1D stencil (empty interior middle region) + zero-step checks.
    let tiny_plan = classify_loop_exec_plan(
        &theta1,
        &frames1,
        None,
        None,
        &LoopDependenceSpec::Stencil1D {
            width: 2,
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
    let tiny_kernel = compile_loop_kernel_jit(&tiny_plan, OptLevel::Speed)?;
    assert_eq!(
        exec_stencil_1d_jit(&tiny_kernel, &mut heap, None, &[40, 80], 3)?,
        eval_stencil_1d_ref(&[40, 80], [1, 2, 1], 4, None, 3)?
    );
    assert_eq!(
        exec_stencil_1d_jit(&tiny_kernel, &mut heap, None, &[40, 80], 0)?,
        vec![40, 80]
    );
    assert_eq!(
        exec_direct_ring_jit(&ring_kernel, &mut heap, &[vec![7]], 0)?,
        vec![7]
    );

    // Parallel patch under zero-budget OOM RtHeap fails cleanly with zero live leaks.
    let oom_patch_plan = classify_loop_exec_plan(
        &theta1,
        &frames1,
        Some(&p_plan),
        None,
        &LoopDependenceSpec::ParallelPatch {
            len: 3,
            scale: 2,
            bias: 1,
            fail_on_val: None,
        },
        &interner,
    )?;
    let oom_patch_kernel = compile_loop_kernel_jit(&oom_patch_plan, OptLevel::Fast)?;
    let mut oom_heap = RtHeap::with_memory_limit(0);
    assert!(exec_parallel_patch_jit(&oom_patch_kernel, &mut oom_heap, None, &[1, 2, 3]).is_err());
    assert_eq!(oom_heap.live_objects(), 0);
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}
