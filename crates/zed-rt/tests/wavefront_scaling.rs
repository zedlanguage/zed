//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification for
//! `zed-rt::wavefront` (`R4-01b/par-seq-upd`).
//!
//! Enforces:
//! - `wavefront_tile_unswitch_o1`: `O(1)` (`<= 1.5x` work, `0 -> 0` B `ExpectZero`),
//! - `wavefront_stencil_ring_1d_steady_step_zero_alloc`: `O(n)` (`<= 9.0x` work,
//!   **`0 -> 0` B `ExpectZero`** steady-state `FrameRing` stencil step!),
//! - `wavefront_par_seq_update_multiworker_zero_alloc`: `O(n)` (`<= 9.0x` work,
//!   **`0 -> 0` B `ExpectZero`** on a live 4-worker `HeartbeatScheduler` with
//!   active promotions `promoted_tasks > 0`!),
//! - `wavefront_2d_grid_dp_on`: `O(n)` (`<= 9.0x` work & bytes across `8x` columns),
//! - Negative controls rejecting linear scan under `O(1)` and quadratic `O(n^2)` under `O(n)`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh, check_scaling_with_threads,
};
use zed_rt::{
    CellOutcome, DpDep2D, HeartbeatConfig, HeartbeatScheduler, RtHeap, SkewSchedule2D,
    StencilDep1D, StencilRing1D, Word, par_seq_update, plan_wavefront_skew_2d,
    tile_middle_unswitch_boundaries, validate_stencil_deps_1d, wavefront_grid_step,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

fn assert_o1_zero(rep: &ScalingReport) -> TestResult {
    eprintln!(
        "[wavefront_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= 1.5,
        "{} expected O(1) <= 1.5x, got {:.2}x",
        rep.name,
        rep.work_ratio
    );
    Ok(())
}

fn assert_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestResult {
    eprintln!(
        "[wavefront_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
fn wavefront_hardware_pmu_scaling_suite() -> TestResult {
    // 1. O(1) three-region boundary-unswitched tiling partition (len = 1_024 -> 8_192, 0 B alloc).
    let r_tile = check_scaling(
        "wavefront_tile_unswitch_o1",
        1_024,
        3,
        |len| len,
        |&len| {
            let mut acc = 0usize;
            for _ in 0..20_000 {
                let r = tile_middle_unswitch_boundaries(len, 2, 2);
                acc = acc.wrapping_add(r.middle.end.wrapping_sub(r.middle.start));
            }
            black_box(acc)
        },
    )?;
    assert_o1_zero(&r_tile)?;

    // 2. O(n) steady-state StencilRing1D step (512 -> 4_096 width, strictly 0 -> 0 B ExpectZero!).
    let halo = validate_stencil_deps_1d(&[
        StencilDep1D { dt: 1, dx: -1 },
        StencilDep1D { dt: 1, dx: 0 },
        StencilDep1D { dt: 1, dx: 1 },
    ])?;
    let r_ring = check_scaling_fresh(
        "wavefront_stencil_ring_1d_steady_step_zero_alloc",
        512,
        3,
        |width| {
            let mut heap = RtHeap::new();
            let mut ring = StencilRing1D::new(width, 2, halo).ok();
            let init = vec![Word::int(100); width];
            if let Some(ref mut r) = ring {
                // Warm up both FrameRing slots outside measurement!
                let _ = r.push_initial_scalars(&mut heap, &init);
                let _ = r.push_initial_scalars(&mut heap, &init);
            }
            (heap, ring)
        },
        |(mut heap, mut ring)| {
            let mut last = 0i64;
            if let Some(ref mut r) = ring {
                for _ in 0..8 {
                    let _ = r.step_unswitched(
                        &mut heap,
                        None,
                        &|i, fr| {
                            let v = fr
                                .latest_frame()
                                .ok()
                                .and_then(|s| s[i].as_int())
                                .unwrap_or(0);
                            CellOutcome::Ok(Word::int(v))
                        },
                        &|i, fr| {
                            let s = fr.latest_frame().ok();
                            let v = s.map_or(0, |row| {
                                (row[i - 1].as_int().unwrap_or(0)
                                    + 2 * row[i].as_int().unwrap_or(0)
                                    + row[i + 1].as_int().unwrap_or(0))
                                    / 4
                            });
                            CellOutcome::Ok(Word::int(v))
                        },
                    );
                }
                last = r
                    .ring()
                    .latest_slot(0)
                    .ok()
                    .and_then(Word::as_int)
                    .unwrap_or(0);
            }
            black_box((last, heap, ring))
        },
    )?;
    assert_linear(&r_ring, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0)?;

    // 3. O(n) multi-worker par_seq_update on live 4-worker HeartbeatScheduler (1_024 -> 8_192, 0 B!).
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 16))?;
    let r_par = check_scaling_with_threads(
        "wavefront_par_seq_update_multiworker_zero_alloc",
        1_024,
        3,
        |n| RefCell::new(vec![0i64; n]),
        |cell| {
            let mut out = cell.borrow_mut();
            let _ = par_seq_update(Some(&sched), &mut out, 0, &|i| {
                CellOutcome::Ok((i as i64).wrapping_mul(3).wrapping_add(1))
            });
            black_box(out[0].wrapping_add(out[out.len() - 1]))
        },
    )?;
    assert!(
        sched.stats().promoted_tasks > 0,
        "expected promoted_tasks > 0 on 4-worker par_seq_update"
    );
    sched.shutdown();
    assert_linear(&r_par, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0)?;

    // 4. O(n) 2D skewed wavefront DP grid (rows = 16 fixed, cols = 64 -> 512 => 8x cells!).
    let sched_dp = plan_wavefront_skew_2d(
        &[
            DpDep2D { di: 1, dj: 0 },
            DpDep2D { di: 0, dj: 1 },
            DpDep2D { di: 1, dj: 1 },
        ],
        8,
        8,
    )?;
    let r_dp = check_scaling_fresh(
        "wavefront_2d_grid_dp_on",
        64,
        3,
        |cols| {
            let rows = 16usize;
            (rows, cols, vec![0i64; rows * cols])
        },
        |(rows, cols, mut grid)| {
            let _ = wavefront_grid_step(None, rows, cols, sched_dp, &mut grid, &|r, c, g| {
                if r == 0 || c == 0 {
                    CellOutcome::Ok((r + c) as i64)
                } else {
                    let v = g[(r - 1) * cols + c]
                        .min(g[r * cols + (c - 1)])
                        .min(g[(r - 1) * cols + (c - 1)])
                        + 1;
                    CellOutcome::Ok(v)
                }
            });
            let ans = grid[(rows - 1) * cols + (cols - 1)];
            black_box((ans, grid))
        },
    )?;
    assert_linear(
        &r_dp,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 4b. Thin `r x 2` skewed grid with `dep = (1, -r)` growing
    //     `r = 128 -> 1_024` (skew slope `a = r + 1` creates `O(r^2)` empty hyperplane indices!).
    //     Direct occupied-wave jumping keeps work strictly linear `<= 9.0x` (NOT `~63x`)!
    let r_thin = check_scaling_fresh(
        "wavefront_thin_skewed_grid_128_to_1024",
        128,
        3,
        |rows| {
            let cols = 2usize;
            let sched = plan_wavefront_skew_2d(
                &[DpDep2D {
                    di: 1,
                    dj: -(rows as i32),
                }],
                4,
                2,
            )
            .unwrap();
            (rows, cols, sched, vec![0i64; rows * cols])
        },
        |(rows, cols, sched, mut grid)| {
            wavefront_grid_step(None, rows, cols, sched, &mut grid, &|r, c, g| {
                let prev = if r > 0 { g[(r - 1) * cols + c] } else { 0 };
                CellOutcome::Ok(prev + (r as i64) + (c as i64) + 1)
            })
            .unwrap();
            let ans = grid[(rows - 1) * cols + (cols - 1)];
            black_box((ans, grid))
        },
    )?;
    assert_linear(
        &r_thin,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 4c. Large coprime weights `(a = 1_000_003, b = 1_000_507)` on `64x64 -> 128x256` (`8x` cells):
    //     Euclidean `O(log min(a, b))` `next_occupied_wave` keeps work strictly `<= 9.0x` (NOT `~16x`)!
    let coprime_sched = SkewSchedule2D {
        a: 1_000_003,
        b: 1_000_507,
        min_wave_step: 1,
        tile_rows: 1,
        tile_cols: 1,
    };
    let r_coprime = check_scaling_fresh(
        "wavefront_2d_coprime_weights_64x64_to_128x256",
        64,
        3,
        |n| {
            // `n = 64` -> `64 x 64 = 4_096` cells; `n = 512` (`8x`) -> `128 x 256 = 32_768` cells (`8x`)!
            let (rows, cols) = if n == 64 {
                (64usize, 64usize)
            } else {
                (128usize, 256usize)
            };
            (rows, cols, vec![0i64; rows * cols])
        },
        |(rows, cols, mut grid)| {
            wavefront_grid_step(None, rows, cols, coprime_sched, &mut grid, &|r, c, g| {
                let up = if r > 0 { g[(r - 1) * cols + c] } else { 0 };
                let left = if c > 0 { g[r * cols + (c - 1)] } else { 0 };
                CellOutcome::Ok(up.wrapping_add(left).wrapping_add(1))
            })
            .unwrap();
            let corner = grid[(rows - 1) * cols + (cols - 1)];
            assert_ne!(corner, 0);
            black_box((corner, grid))
        },
    )?;
    assert_linear(
        &r_coprime,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 5. Negative control A: linear scan rejected by O(1) <= 1.5x bound.
    let neg_o1 = check_scaling(
        "wavefront_linear_neg_control_for_o1",
        512,
        3,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |xs| {
            let mut sum = 0i64;
            for &x in xs {
                sum = sum.wrapping_add(x);
            }
            black_box(sum)
        },
    )?;
    assert!(neg_o1.work_ratio > 5.0);

    // 6. Negative control B: O(n^2) loop rejected by zed-benchkit's linear work cap.
    let neg_quad = check_scaling(
        "wavefront_quadratic_neg_control",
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
    match neg_quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[wavefront_scaling] quadratic negative control rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    Ok(())
}
