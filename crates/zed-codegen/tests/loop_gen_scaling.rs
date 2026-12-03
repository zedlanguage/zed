//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification for
//! `zed-codegen::loop_gen` (`R4-01b/par-seq-upd`).
//!
//! Enforces:
//! - `loop_gen_stencil_1d_jit_ring_steady_zero_alloc`: compiled Cranelift JIT
//!   3-region boundary-unswitched 1D stencil executing in a pre-warmed
//!   `StencilRing1D` (`512 -> 4_096` width: `<= 9.0x` work, **`0 -> 0` B `ExpectZero`**!),
//! - `loop_gen_stencil_1d_jit_multiworker_zero_alloc`: compiled Cranelift JIT
//!   1D stencil on a live 4-worker `HeartbeatScheduler` (`512 -> 4_096` width:
//!   `<= 9.0x` work, **`0 -> 0` B `ExpectZero`**, proving `promoted_tasks > 0`!),
//! - `loop_gen_edit_distance_jit_wavefront_on`: compiled Cranelift JIT Corpus `#3`
//!   wavefront edit distance (`rows = 16`, `cols = 64 -> 512`: `<= 9.0x` work & bytes),
//! - `loop_gen_direct_ring_jit_steps_on`: compiled Cranelift JIT `DirectRingBuffer`
//!   (`256 -> 2_048` steps: `<= 9.0x` work),
//! - `loop_gen_classify_on`: `classify_loop_exec_plan` over `32 -> 256` variables
//!   (`<= 9.0x` work & bytes),
//! - Quadratic negative control proving scaling gate rejects `O(n^2)`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh, check_scaling_with_threads,
};
use zed_codegen::{
    LoopDependenceSpec, OptLevel, classify_loop_exec_plan, compile_loop_kernel_jit,
    exec_direct_ring_jit, exec_edit_distance_jit, exec_stencil_1d_step_in_ring,
};
use zed_intern::Interner;
use zed_rt::{
    DpDep2D, HeartbeatConfig, HeartbeatScheduler, RtHeap, StencilDep1D, StencilRing1D, Word,
    validate_stencil_deps_1d,
};
use zed_span::Span;
use zed_zir::{
    FrameWindowPlan, ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan,
    ThetaRetentionSpec, ThetaStepCountSpec, ThetaStopKind, ThetaStopSpec, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

fn make_theta_frames(
    var_count: usize,
    lookback: u32,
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
            retention: ThetaRetentionSpec::FixedRing(lookback.max(2)),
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
        ThetaStepCountSpec::ExactConst(64),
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

fn assert_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestResult {
    eprintln!(
        "[loop_gen_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

#[test]
fn loop_gen_hardware_pmu_scaling_suite() -> TestResult {
    let interner = Interner::new();
    let (theta1, frames1) = make_theta_frames(1, 1, &interner)?;
    let deps_1d = vec![
        StencilDep1D { dt: 1, dx: -1 },
        StencilDep1D { dt: 1, dx: 0 },
        StencilDep1D { dt: 1, dx: 1 },
    ];
    let halo_1d = validate_stencil_deps_1d(&deps_1d)?;

    // 1. Steady-state Cranelift JIT 1D stencil step in pre-warmed StencilRing1D (512 -> 4_096, 0 B!).
    let r_stencil_zero = check_scaling_fresh(
        "loop_gen_stencil_1d_jit_ring_steady_zero_alloc",
        512,
        3,
        |width| {
            let plan = classify_loop_exec_plan(
                &theta1,
                &frames1,
                None,
                None,
                &LoopDependenceSpec::Stencil1D {
                    width,
                    deps: deps_1d.clone(),
                    weights: [1, 2, 1],
                    divisor: 4,
                    fail_threshold: None,
                },
                &interner,
            )
            .ok();
            let kernel = plan
                .as_ref()
                .and_then(|p| compile_loop_kernel_jit(p, OptLevel::Speed).ok());
            let mut heap = RtHeap::new();
            let mut ring = StencilRing1D::new(width, 2, halo_1d).ok();
            let init = vec![Word::int(1_000); width];
            if let Some(ref mut r) = ring {
                let _ = r.push_initial_scalars(&mut heap, &init);
                let _ = r.push_initial_scalars(&mut heap, &init);
            }
            (kernel, heap, ring, vec![0i64; width], vec![0i64; width])
        },
        |(kernel, mut heap, mut ring, mut prev_i64, mut next_i64)| {
            let mut last = 0i64;
            if let (Some(k), Some(r)) = (kernel.as_ref(), ring.as_mut()) {
                for _ in 0..8 {
                    let _ = exec_stencil_1d_step_in_ring(
                        k,
                        r,
                        &mut heap,
                        None,
                        &mut prev_i64,
                        &mut next_i64,
                    );
                }
                last = next_i64[0];
            }
            black_box((last, kernel, heap, ring, prev_i64, next_i64))
        },
    )?;
    assert_linear(
        &r_stencil_zero,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 2. Multi-worker Cranelift JIT 1D stencil step (4 workers, 512 -> 4_096, 0 -> 0 B ExpectZero!).
    let sched4 = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 16))?;
    let r_stencil_par = check_scaling_with_threads(
        "loop_gen_stencil_1d_jit_multiworker_zero_alloc",
        512,
        3,
        |width| {
            let plan = classify_loop_exec_plan(
                &theta1,
                &frames1,
                None,
                None,
                &LoopDependenceSpec::Stencil1D {
                    width,
                    deps: deps_1d.clone(),
                    weights: [1, 2, 1],
                    divisor: 4,
                    fail_threshold: None,
                },
                &interner,
            )
            .ok();
            let kernel = plan
                .as_ref()
                .and_then(|p| compile_loop_kernel_jit(p, OptLevel::Speed).ok());
            let mut heap = RtHeap::new();
            let mut ring = StencilRing1D::new(width, 2, halo_1d).ok();
            let init = vec![Word::int(500); width];
            if let Some(ref mut r) = ring {
                let _ = r.push_initial_scalars(&mut heap, &init);
                let _ = r.push_initial_scalars(&mut heap, &init);
            }
            RefCell::new((kernel, heap, ring, vec![0i64; width], vec![0i64; width]))
        },
        |cell| {
            let mut state = cell.borrow_mut();
            let (ref kernel, ref mut heap, ref mut ring, ref mut prev_i64, ref mut next_i64) =
                *state;
            if let (Some(k), Some(r)) = (kernel.as_ref(), ring.as_mut()) {
                let _ = exec_stencil_1d_step_in_ring(k, r, heap, Some(&sched4), prev_i64, next_i64);
            }
            black_box(next_i64[0])
        },
    )?;
    assert!(
        sched4.stats().promoted_tasks > 0,
        "expected promoted_tasks > 0 on 4-worker Cranelift JIT stencil"
    );
    sched4.shutdown();
    assert_linear(
        &r_stencil_par,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 3. Corpus #3 Cranelift JIT wavefront edit distance (rows=16 fixed, cols=64 -> 512 => 8x!).
    let edit_plan = classify_loop_exec_plan(
        &theta1,
        &frames1,
        None,
        None,
        &LoopDependenceSpec::Wavefront2D {
            rows: 17,
            cols: 513,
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
    let edit_kernel = compile_loop_kernel_jit(&edit_plan, OptLevel::Speed)?;
    let r_edit = check_scaling(
        "loop_gen_edit_distance_jit_wavefront_on",
        64,
        3,
        |cols| {
            let a = vec![b'a'; 16];
            let b: Vec<u8> = (0..cols).map(|i| b'a' + (i % 4) as u8).collect();
            (a, b)
        },
        |(a, b)| {
            let d = exec_edit_distance_jit(&edit_kernel, None, a, b).unwrap_or(-1);
            black_box(d)
        },
    )?;
    assert_linear(
        &r_edit,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 4. DirectRingBuffer Cranelift JIT execution scaling (256 -> 2_048 steps).
    let (theta2, frames2) = make_theta_frames(2, 2, &interner)?;
    let ring_plan = classify_loop_exec_plan(
        &theta2,
        &frames2,
        None,
        None,
        &LoopDependenceSpec::DirectRing { lookback: 2 },
        &interner,
    )?;
    let ring_kernel = compile_loop_kernel_jit(&ring_plan, OptLevel::Speed)?;
    let r_direct = check_scaling(
        "loop_gen_direct_ring_jit_steps_on",
        256,
        3,
        |steps| (steps, vec![vec![1i64, 2], vec![3, 4]]),
        |(steps, sentinels)| {
            let mut heap = RtHeap::new();
            let out = exec_direct_ring_jit(&ring_kernel, &mut heap, sentinels, *steps).ok();
            black_box((out, heap))
        },
    )?;
    assert_linear(
        &r_direct,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        2.0,
    )?;

    // 5. Loop classification + validation + digest over `256 -> 2_048` carried variables.
    let r_cls = check_scaling(
        "loop_gen_classify_on",
        256,
        3,
        |vars| {
            let (t, f) = make_theta_frames(vars, 2, &interner)
                .ok()
                .unwrap_or_else(|| (theta2.clone(), frames2.clone()));
            (t, f)
        },
        |(t, f)| {
            let p = classify_loop_exec_plan(
                t,
                f,
                None,
                None,
                &LoopDependenceSpec::DirectRing { lookback: 2 },
                &interner,
            )
            .ok();
            black_box(p)
        },
    )?;
    assert_linear(&r_cls, BytesExpectation::MustAllocate, PREFERRED_RATIO, 2.0)?;

    // 6. Quadratic negative control MUST fail zed-benchkit's linear work cap!
    let neg = check_scaling(
        "loop_gen_quadratic_neg_control",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    match neg {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[loop_gen_scaling] quadratic negative control rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    Ok(())
}
