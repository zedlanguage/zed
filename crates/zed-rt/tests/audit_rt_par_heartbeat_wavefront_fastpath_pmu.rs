//! Core-0 hardware-PMU scaling, before/after fast-path verification, soundness,
//! and fail-closed negative-control suite for `zed-rt` parallel work-stealing,
//! `CancelGroup`, `ParFold`/`ParBool`/`ParSearch`, `DagExec`, and tiled wavefronts.

#![forbid(unsafe_code)]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "PMU integration tests"
)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_rt::cancel_group::{
    CancelGroup, ParBoolLaneResult, ParBoolOutcome, RtParBoolOp, eval_par_bool_parallel,
    eval_par_bool_serial,
};
use zed_rt::dag_exec::{ParForkOutcome, SpecBranchResult, eval_par_fork_all};
use zed_rt::heartbeat::{HeartbeatConfig, HeartbeatScheduler, Steal, work_deque};
use zed_rt::par_fold::par_search::{ParSearchMode, ParSearchOutcome, par_search_chunks};
use zed_rt::par_fold::{
    F64ReduceOp, fold_canonical_serial, par_fold_canonical_tree, par_fold_f64_canonical,
    par_fold_f64_compensated, par_fold_f64_exact, try_par_fold_canonical_tree, try_par_fold_map,
};
use zed_rt::wavefront::{CellOutcome, SkewSchedule2D, StencilHalo1D};
use zed_rt::{
    RtHeap, SerialScheduler, TileBounds, TileSpec, par_stencil_1d_step_unswitched,
    wavefront_grid_step, wavefront_tiled_2d_run,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear_pmu(
    tag: &str,
    rep: &zed_benchkit::ScalingReport,
    bytes: BytesExpectation,
    max_ratio: f64,
) -> TestRes {
    eprintln!(
        "[rt_par_pmu] {tag}: {} ({:?}) work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.work_ratio <= max_ratio,
        "{} {:.2}x > {:.2}x",
        rep.name,
        rep.work_ratio,
        max_ratio
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.5 })?;
    rep.assert_bytes(bytes)?;
    Ok(())
}

fn tile_kernel(
    b: TileBounds,
    row: &mut [i64],
    left_in: &[i64],
    right_out: &mut [i64],
) -> Result<(), (usize, u32)> {
    let w = b.cols();
    for (li, (&l0, ro)) in left_in.iter().zip(right_out.iter_mut()).enumerate() {
        let (mut diag, mut lv) = (row[0], l0);
        row[0] = lv;
        for (j, cell) in row[1..=w].iter_mut().enumerate() {
            let up = *cell;
            let cost = i64::from(((b.r0 + li) ^ (b.c0 + j)) & 3 != 0);
            let v = (diag + cost).min(up + 1).min(lv + 1);
            (*cell, diag, lv) = (v, up, v);
        }
        *ro = lv;
    }
    Ok(())
}

#[test]
fn soundness_and_parity_par_heartbeat_cancel_dag_wavefront() -> TestRes {
    let sched = HeartbeatScheduler::new(HeartbeatConfig::with_workers(4).with_min_grain(64))?;
    let s1 = HeartbeatScheduler::new(HeartbeatConfig::with_workers(1).with_min_grain(64))?;

    // 1. par_fold & par_fold_f64 parity (empty, below & above min_grain)
    let small_i: Vec<i64> = (1..=48).collect();
    let large_i: Vec<i64> = (1..=1024).collect();
    let empty_i: [i64; 0] = [];
    for sl in [&small_i[..], &large_i[..]] {
        assert_eq!(
            par_fold_canonical_tree(&sched, sl, 0, &|a, b| a + b),
            fold_canonical_serial(sl, 0, &|a, b| a + b)
        );
    }
    assert_eq!(
        try_par_fold_canonical_tree(&sched, &empty_i, 0, &|a, b| Ok::<_, u32>(a + b)),
        Ok(0)
    );
    assert_eq!(
        try_par_fold_map(
            &sched,
            &empty_i,
            0,
            &|x| Ok::<_, u32>(*x),
            &|a, b| Ok(a + b)
        ),
        Ok(0)
    );

    let small_f: Vec<f64> = (1..=48).map(|i| (i as f64) * 0.25).collect();
    let large_f: Vec<f64> = (1..=512).map(|i| (i as f64) * 0.125 - 10.0).collect();
    assert_eq!(
        (
            par_fold_f64_canonical(&sched, &small_f, F64ReduceOp::Add).map(f64::to_bits),
            par_fold_f64_compensated(&sched, &large_f).to_bits(),
            par_fold_f64_exact(&sched, &large_f).to_bits(),
        ),
        (
            par_fold_f64_canonical(&s1, &small_f, F64ReduceOp::Add).map(f64::to_bits),
            par_fold_f64_compensated(&s1, &large_f).to_bits(),
            par_fold_f64_exact(&s1, &large_f).to_bits(),
        ),
    );

    // 2. HeartbeatDeque FIFO steal + LIFO pop + grow correctness
    let (worker, stealer) = work_deque::<usize>(4, 1024)?;
    for i in 0..32 {
        worker.push(i)?;
    }
    assert_eq!(stealer.steal(), Steal::Success(0));
    assert_eq!(worker.pop(), Some(31));
    let mut rem = 0usize;
    while worker.pop().is_some() {
        rem += 1;
    }
    assert_eq!(rem, 30);
    assert_eq!(stealer.steal(), Steal::Empty);

    // 3. CancelGroup, ParBool, DagExec fast paths & edge branches
    let g1 = CancelGroup::new(1);
    assert_eq!(
        g1.run_parallel(&sched, |idx, _, _| idx + 42),
        vec![Some(42)]
    );
    g1.cancel_all();
    assert_eq!(g1.run_parallel(&sched, |_, _, _| 1usize), vec![None]);
    let gs = CancelGroup::new(2);
    assert_eq!(
        gs.run_serial(&SerialScheduler, |i, _| i + 1),
        vec![Some(1), Some(2)]
    );

    let pb_ser = eval_par_bool_serial(RtParBoolOp::Or, false, &SerialScheduler, 8, |i, _| {
        ParBoolLaneResult::<u32>::Bool(i == 2)
    });
    let pb_par = eval_par_bool_parallel(RtParBoolOp::Or, false, &sched, 8, |i, _, _| {
        ParBoolLaneResult::<u32>::Bool(i == 2)
    });
    assert_eq!(
        (pb_ser, pb_par),
        (ParBoolOutcome::Bool(true), ParBoolOutcome::Bool(true))
    );
    assert_eq!(
        eval_par_bool_parallel(RtParBoolOp::Or, true, &sched, 3, |i, _, _| match i {
            0 => ParBoolLaneResult::Bool(true),
            1 => ParBoolLaneResult::Failure(9u32),
            _ => ParBoolLaneResult::Bool(false),
        }),
        ParBoolOutcome::Failure(9u32)
    );
    assert_eq!(
        eval_par_bool_serial(RtParBoolOp::Or, true, &SerialScheduler, 3, |i, _| match i {
            0 => ParBoolLaneResult::Bool(true),
            1 => ParBoolLaneResult::Failure(9u32),
            _ => ParBoolLaneResult::Cancelled,
        }),
        ParBoolOutcome::Failure(9u32)
    );
    assert_eq!(
        eval_par_bool_serial(RtParBoolOp::And, true, &SerialScheduler, 2, |i, _| {
            ParBoolLaneResult::<u32>::Bool(i == 0)
        }),
        ParBoolOutcome::Bool(false)
    );
    assert_eq!(
        eval_par_bool_serial(RtParBoolOp::And, false, &SerialScheduler, 2, |_, _| {
            ParBoolLaneResult::<u32>::Bool(true)
        }),
        ParBoolOutcome::Bool(true)
    );
    assert_eq!(
        eval_par_bool_serial(RtParBoolOp::And, false, &SerialScheduler, 2, |_, _| {
            ParBoolLaneResult::<u32>::Failure(5u32)
        }),
        ParBoolOutcome::Failure(5u32)
    );

    assert_eq!(
        eval_par_fork_all(1, &sched, None, |i, _, _| {
            SpecBranchResult::<usize, u32>::Ok(i + 7)
        }),
        ParForkOutcome::Values(vec![7])
    );

    // 4. ParSearch batched short-circuit cancellation parity
    assert_eq!(
        par_search_chunks(4096, 256, false, ParSearchMode::First, |i| {
            (i == 3500).then_some(i * 2)
        }),
        ParSearchOutcome::Found {
            index: 3500,
            value: 7000
        }
    );

    // 5. Wavefront tiled 2D + grid + 1D stencil parity & boundary failure
    let (m, n) = (40usize, 320usize);
    let top: Vec<i64> = (0..=n as i64).collect();
    let left: Vec<i64> = (0..=m as i64).collect();
    let (mut lr_ser, mut lc_ser) = (vec![0i64; n + 1], vec![0i64; m + 1]);
    let (mut lr_par, mut lc_par) = (vec![0i64; n + 1], vec![0i64; m + 1]);
    let tile = TileSpec::new(16, 64)?;
    let c_ser = wavefront_tiled_2d_run(
        None,
        m,
        n,
        tile,
        &top,
        &left,
        Some(&mut lr_ser),
        Some(&mut lc_ser),
        &tile_kernel,
    )?;
    let c_par = wavefront_tiled_2d_run(
        Some(&sched),
        m,
        n,
        tile,
        &top,
        &left,
        Some(&mut lr_par),
        Some(&mut lc_par),
        &tile_kernel,
    )?;
    assert_eq!((c_ser, &lr_ser, &lc_ser), (c_par, &lr_par, &lc_par));

    let mut grid = vec![0i64; 16 * 16];
    let skew = SkewSchedule2D {
        a: 1,
        b: 1,
        min_wave_step: 1,
        tile_rows: 4,
        tile_cols: 4,
    };
    wavefront_grid_step(None, 16, 16, skew, &mut grid, &|r, c, g| {
        let up = if r > 0 { g[(r - 1) * 16 + c] } else { 0 };
        let lf = if c > 0 { g[r * 16 + c - 1] } else { 0 };
        CellOutcome::Ok(up + lf + 1)
    })?;
    assert!(grid[15 * 16 + 15] > 0);

    let mut out1d = vec![0i64; 64];
    let halo = StencilHalo1D {
        max_lookback: 1,
        left_halo: 1,
        right_halo: 1,
    };
    par_stencil_1d_step_unswitched(
        None,
        &mut out1d,
        halo,
        0,
        &|i| CellOutcome::Ok(i as i64),
        &|i| CellOutcome::Ok((i * 2) as i64),
    )?;
    assert_eq!((out1d[0], out1d[10], out1d[63]), (0, 20, 63));
    assert!(
        par_stencil_1d_step_unswitched(
            None,
            &mut out1d,
            halo,
            0,
            &|i| CellOutcome::FailAtom(if i == 0 { 7 } else { 8 }),
            &|i| CellOutcome::Ok(i as i64),
        )
        .is_err()
    );

    let heap = RtHeap::new();
    assert_eq!(heap.live_objects(), 0);
    s1.shutdown();
    sched.shutdown();
    Ok(())
}

#[test]
fn pmu_fastpath_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    let sched = HeartbeatScheduler::new(HeartbeatConfig::with_workers(4).with_min_grain(64))?;

    // 1. Below-tau_fork par_fold_f64_canonical (64 elems <= min_grain, zero heap!)
    let f64_data: Vec<f64> = (1..=64).map(|i| (i as f64) * 0.5).collect();
    let rep_f64 = check_scaling(
        "rt_par_fold_f64_below_tau_fork",
        64,
        3,
        |n| n,
        |&iters| {
            let mut acc = 0.0f64;
            for _ in 0..iters {
                acc += par_fold_f64_canonical(&sched, black_box(&f64_data), F64ReduceOp::Add)
                    .unwrap_or(0.0);
            }
            black_box(acc)
        },
    )?;
    assert_linear_pmu(
        "f64_below_tau",
        &rep_f64,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
    )?;

    // 2. Below-tau_fork par_fold_canonical_tree (64 elems <= min_grain, zero heap!)
    let i64_data: Vec<i64> = (1..=64).collect();
    let rep_fold = check_scaling(
        "rt_par_fold_canonical_below_tau_fork",
        64,
        3,
        |n| n,
        |&iters| {
            let mut acc = 0i64;
            for _ in 0..iters {
                acc = acc.wrapping_add(par_fold_canonical_tree(
                    &sched,
                    black_box(&i64_data),
                    0,
                    &|a, b| a + b,
                ));
            }
            black_box(acc)
        },
    )?;
    assert_linear_pmu(
        "fold_below_tau",
        &rep_fold,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
    )?;

    // 3. eval_par_bool_serial short-circuit fast path (16 lanes, hit at lane 1)
    let rep_bool = check_scaling(
        "rt_par_bool_serial_short_circuit",
        64,
        3,
        |n| n,
        |&iters| {
            let mut hits = 0usize;
            for _ in 0..iters {
                let out =
                    eval_par_bool_serial(RtParBoolOp::Or, false, &SerialScheduler, 16, |i, _| {
                        ParBoolLaneResult::<u32>::Bool(i == 1)
                    });
                if out == ParBoolOutcome::Bool(true) {
                    hits += 1;
                }
            }
            black_box(hits)
        },
    )?;
    assert_linear_pmu(
        "par_bool_serial",
        &rep_bool,
        BytesExpectation::MustAllocate,
        10.5,
    )?;

    // 4. HeartbeatDeque local push/pop burst (64..512 items)
    let rep_deque = check_scaling(
        "rt_heartbeat_deque_local_push_pop",
        64,
        3,
        |n| {
            let (w, _s) = work_deque::<usize>(1024, 1024).expect("deque");
            (w, n)
        },
        |(w, n)| {
            let mut sum = 0usize;
            for i in 0..*n {
                w.push(black_box(i)).expect("push");
            }
            while let Some(v) = w.pop() {
                sum = sum.wrapping_add(v);
            }
            black_box(sum)
        },
    )?;
    assert_linear_pmu(
        "heartbeat_deque",
        &rep_deque,
        BytesExpectation::MustAllocate,
        10.5,
    )?;

    // 5. Wavefront tiled 2D serial strip sweep (m = 16 -> 128, n = 256, tile = 16x32, 0 B heap!)
    let wf_n = 256usize;
    let wf_tile = TileSpec::new(16, 32)?;
    let wf_top: Vec<i64> = (0..=wf_n as i64).collect();
    let wf_left: Vec<i64> = (0..=128i64).collect();
    let rep_wf = check_scaling(
        "rt_wavefront_tiled_serial_strips",
        16,
        3,
        |m| m,
        |&m| {
            let corner = wavefront_tiled_2d_run(
                None,
                m,
                wf_n,
                wf_tile,
                &wf_top,
                &wf_left[..=m],
                None,
                None,
                &tile_kernel,
            )
            .expect("wf");
            black_box(corner)
        },
    )?;
    assert_linear_pmu(
        "wavefront_tiled",
        &rep_wf,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
    )?;

    // 6. Fail-closed negative controls: WorkLimitExceeded, UnexpectedAllocation, UnexpectedZeroBytes
    let nq = check_scaling(
        "rt_par_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut a = 0u64;
            for i in 0..n {
                for j in 0..n {
                    a = a.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(a)
        },
    );
    assert!(matches!(nq, Err(BenchError::WorkLimitExceeded { .. })));
    let na = check_scaling(
        "rt_par_neg_alloc",
        64,
        3,
        |n| n,
        |&n| black_box((0..n as u64).map(black_box).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        na.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let nz = check_scaling(
        "rt_par_neg_zero",
        64,
        3,
        |n| n,
        |&n| black_box((0..n).fold(0usize, |a, i| a.wrapping_add(black_box(i)))),
    )?;
    assert!(matches!(
        nz.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    sched.shutdown();
    Ok(())
}
