//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification for
//! `zed-codegen::loop_gen` (`R4-01b/par-seq-upd`).
//!
//! Enforces:
//! - `loop_gen_stencil_1d_jit_ring_steady_zero_alloc`: compiled Cranelift JIT
//!   3-region boundary-unswitched 1D stencil executing in a pre-warmed
//!   `StencilRing1D` (`512 -> 4_096` width: `<= 9.0x` work, **`0 -> 0` B `ExpectZero`**),
//! - `loop_gen_body_bound_stencil_1d_jit_zero_alloc`: body-bound ZIR 1D stencil
//!   compiled via `classify_loop_body_exec_plan` (`512 -> 4_096` width:
//!   `<= 9.0x` work, **`0 -> 0` B `ExpectZero`**),
//! - `loop_gen_stencil_1d_jit_multiworker_zero_alloc`: compiled Cranelift JIT
//!   1D stencil on a live 4-worker `HeartbeatScheduler` (`512 -> 4_096` width:
//!   `<= 9.0x` work, **`0 -> 0` B `ExpectZero`**, proving `promoted_tasks > 0`),
//! - `loop_gen_edit_distance_jit_wavefront_on`: compiled Cranelift JIT Corpus `#3`
//!   wavefront edit distance (`rows = 16`, `cols = 64 -> 512`: `<= 9.0x` work & bytes),
//! - `loop_gen_direct_ring_jit_steps_on`: compiled Cranelift JIT `DirectRingBuffer`
//!   (`256 -> 2_048` steps: `<= 9.0x` work, pre-created `RtHeap` outside closure),
//! - `loop_gen_classify_on`: `classify_loop_exec_plan` over `256 -> 2_048` variables
//!   (`<= 9.0x` work & bytes),
//! - Quadratic & `ExpectZero` negative controls proving scaling checks reject regressions.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh, check_scaling_with_threads,
};
use zed_codegen::{
    LoopDependenceSpec, OptLevel, ZirLoopBodyRef, classify_loop_body_exec_plan,
    classify_loop_exec_plan, compile_loop_kernel_jit, exec_direct_ring_jit, exec_edit_distance_jit,
    exec_stencil_1d_step_in_ring,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{
    DpDep2D, HeartbeatConfig, HeartbeatScheduler, RtHeap, StencilDep1D, StencilRing1D, Word,
    validate_stencil_deps_1d,
};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, FrameWindowPlan, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RegionId, ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan,
    ThetaRetentionSpec, ThetaStepCountSpec, ThetaStopKind, ThetaStopSpec, ZirModule, ZirType,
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

fn build_zir_stencil_body(
    interner: &mut Interner,
) -> Result<(ZirModule, RegionId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(-1_000_000), Int::from(1_000_000)),
    ));
    let mut b = ModuleBuilder::new();
    let fname = interner.intern("stencil_body_161_div8");
    let (fid, rid, ps) = b.begin_function(
        fname,
        &[
            ParamSpec::new(f_int.clone()),
            ParamSpec::new(f_int.clone()),
            ParamSpec::new(f_int.clone()),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, c6) = b.emit_const(rid, ConstVal::Int(Int::from(6)), f_int.clone(), sp)?;
    let (_, c8) = b.emit_const(rid, ConstVal::Int(Int::from(8)), f_int.clone(), sp)?;
    let (_, mid) = b.emit_prim(rid, PrimOp::Mul, &[ps[1], c6], f_int.clone(), sp)?;
    let (_, s1) = b.emit_prim(rid, PrimOp::Add, &[ps[0], mid], f_int.clone(), sp)?;
    let (_, s2) = b.emit_prim(rid, PrimOp::Add, &[s1, ps[2]], f_int.clone(), sp)?;
    let (_, q) = b.emit_prim(rid, PrimOp::Div, &[s2, c8], f_int, sp)?;
    b.set_region_results(rid, &[q])?;
    Ok((b.finish(), rid))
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
    let mut interner = Interner::new();
    let (body_mod, body_rid) = build_zir_stencil_body(&mut interner)?;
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
            .expect("stencil plan setup must succeed");
            let kernel = compile_loop_kernel_jit(&plan, OptLevel::Speed)
                .expect("stencil JIT compile must succeed");
            let mut heap = RtHeap::new();
            let mut ring =
                StencilRing1D::new(width, 2, halo_1d).expect("stencil ring setup must succeed");
            let init = vec![Word::int(1_000); width];
            ring.push_initial_scalars(&mut heap, &init)
                .expect("initial scalar push 1 must succeed");
            ring.push_initial_scalars(&mut heap, &init)
                .expect("initial scalar push 2 must succeed");
            (kernel, heap, ring, vec![0i64; width], vec![0i64; width])
        },
        |(kernel, mut heap, mut ring, mut prev_i64, mut next_i64)| {
            for _ in 0..8 {
                exec_stencil_1d_step_in_ring(
                    &kernel,
                    &mut ring,
                    &mut heap,
                    None,
                    &mut prev_i64,
                    &mut next_i64,
                )
                .expect("stencil step must succeed");
            }
            let last = next_i64[0];
            assert_eq!(last, 1_000);
            black_box((last, kernel, heap, ring, prev_i64, next_i64))
        },
    )?;
    assert_linear(
        &r_stencil_zero,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 2. Body-bound ZIR 1D stencil compiled via classify_loop_body_exec_plan (512 -> 4_096, 0 B!).
    let r_body_stencil = check_scaling_fresh(
        "loop_gen_body_bound_stencil_1d_jit_zero_alloc",
        512,
        3,
        |width| {
            let plan = classify_loop_body_exec_plan(
                ZirLoopBodyRef {
                    module: &body_mod,
                    region: body_rid,
                },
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
            .expect("body-bound stencil plan setup must succeed");
            let kernel = compile_loop_kernel_jit(&plan, OptLevel::Speed)
                .expect("body-bound stencil JIT compile must succeed");
            let mut heap = RtHeap::new();
            let mut ring =
                StencilRing1D::new(width, 2, halo_1d).expect("stencil ring setup must succeed");
            let init = vec![Word::int(800); width];
            ring.push_initial_scalars(&mut heap, &init)
                .expect("initial push 1");
            ring.push_initial_scalars(&mut heap, &init)
                .expect("initial push 2");
            (kernel, heap, ring, vec![0i64; width], vec![0i64; width])
        },
        |(kernel, mut heap, mut ring, mut prev_i64, mut next_i64)| {
            for _ in 0..8 {
                exec_stencil_1d_step_in_ring(
                    &kernel,
                    &mut ring,
                    &mut heap,
                    None,
                    &mut prev_i64,
                    &mut next_i64,
                )
                .expect("body-bound stencil step must succeed");
            }
            assert_eq!(next_i64[0], 800);
            black_box((next_i64[0], kernel, heap, ring, prev_i64, next_i64))
        },
    )?;
    assert_linear(
        &r_body_stencil,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 3. Multi-worker Cranelift JIT 1D stencil step (4 workers, 512 -> 4_096, 0 -> 0 B ExpectZero!).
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
            .expect("multiworker stencil plan setup must succeed");
            let kernel = compile_loop_kernel_jit(&plan, OptLevel::Speed)
                .expect("multiworker stencil compile must succeed");
            let mut heap = RtHeap::new();
            let mut ring =
                StencilRing1D::new(width, 2, halo_1d).expect("multiworker ring setup must succeed");
            let init = vec![Word::int(500); width];
            ring.push_initial_scalars(&mut heap, &init)
                .expect("push 1 must succeed");
            ring.push_initial_scalars(&mut heap, &init)
                .expect("push 2 must succeed");
            RefCell::new((kernel, heap, ring, vec![0i64; width], vec![0i64; width]))
        },
        |cell| {
            let mut state = cell.borrow_mut();
            let (ref kernel, ref mut heap, ref mut ring, ref mut prev_i64, ref mut next_i64) =
                *state;
            exec_stencil_1d_step_in_ring(kernel, ring, heap, Some(&sched4), prev_i64, next_i64)
                .expect("multiworker stencil step must succeed");
            assert_eq!(next_i64[0], 500);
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

    // 4. Corpus #3 Cranelift JIT wavefront edit distance (rows=16 fixed, cols=64 -> 512 => 8x!).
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
            let d = exec_edit_distance_jit(&edit_kernel, None, a, b)
                .expect("edit distance JIT must succeed");
            assert!(d >= 0);
            black_box(d)
        },
    )?;
    assert_linear(
        &r_edit,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 5. DirectRingBuffer Cranelift JIT execution scaling (256 -> 2_048 steps, pre-created heap!).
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
    let r_direct = check_scaling_fresh(
        "loop_gen_direct_ring_jit_steps_on",
        256,
        3,
        |steps| (steps, vec![vec![1i64, 2], vec![3, 4]], RtHeap::new()),
        |(steps, sentinels, mut heap)| {
            let out = exec_direct_ring_jit(&ring_kernel, &mut heap, &sentinels, steps)
                .expect("direct ring JIT must succeed");
            assert_eq!(out.len(), 2);
            assert_eq!(heap.live_objects(), 0);
            black_box((out, sentinels, heap))
        },
    )?;
    assert_linear(
        &r_direct,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        2.0,
    )?;

    // 6. Loop classification + validation + digest over `256 -> 2_048` carried variables.
    let r_cls = check_scaling(
        "loop_gen_classify_on",
        256,
        3,
        |vars| make_theta_frames(vars, 2, &interner).expect("theta/frames fixture must build"),
        |(t, f)| {
            let p = classify_loop_exec_plan(
                t,
                f,
                None,
                None,
                &LoopDependenceSpec::DirectRing { lookback: 2 },
                &interner,
            )
            .expect("classify_loop_exec_plan must succeed");
            assert!(p.verify_digest());
            black_box(p)
        },
    )?;
    assert_linear(&r_cls, BytesExpectation::MustAllocate, PREFERRED_RATIO, 2.0)?;

    // 7. Quadratic negative control MUST fail zed-benchkit's linear work cap.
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

    // 8. ExpectZero negative control MUST reject unexpected heap allocation.
    let neg_zero = check_scaling(
        "loop_gen_expect_zero_neg_control",
        128,
        3,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |xs| {
            let mut copy = Vec::with_capacity(xs.len());
            copy.extend_from_slice(xs);
            black_box(copy)
        },
    )?;
    assert!(
        matches!(
            neg_zero.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero negative control must reject allocation"
    );
    Ok(())
}
