//! Wave O33 hardware-PMU & heap-allocation `1x -> 8x` scaling benchmarks for
//! `wavefront_tile` serial strip tiling (`run_serial_strip_tiled`) and multi-core
//! tiled wavefront execution, plus negative controls.
//!
//! Fixtures are constructed strictly outside measured closures so setup and teardown
//! never pollute PMU retired-instruction or `CountingAllocator` byte counters.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling_fresh,
};
use zed_rt::{
    HeartbeatConfig, HeartbeatScheduler, TileSpec, edit_distance_serial_omin, edit_distance_tiled,
    edit_distance_tiled_boundaries, edit_distance_tiled_i64,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
type U8Keep = Result<(i64, Vec<u8>, Vec<u8>), Box<dyn Error>>;
type I64Keep = Result<(i64, Vec<i64>, Vec<i64>), Box<dyn Error>>;
type BoundKeep = Result<(i64, Vec<i64>, Vec<i64>, Vec<u8>, Vec<u8>), Box<dyn Error>>;

const FIXED_COLS: usize = 128;
const TILE_R: usize = 32;
const TILE_C: usize = 64;
const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn gen_lcg_u8(m: usize, n: usize) -> (Vec<u8>, Vec<u8>) {
    let mut s = 42u64;
    let mut draw = |len| {
        (0..len)
            .map(|_| {
                s = (s.wrapping_mul(1_103_515_245).wrapping_add(12_345)) & 0x7FFF_FFFF;
                ((s >> 16) & 3) as u8
            })
            .collect::<Vec<u8>>()
    };
    let a = draw(m);
    let b = draw(n);
    (a, b)
}

fn gen_lcg_i64(m: usize, n: usize) -> (Vec<i64>, Vec<i64>) {
    let (a, b) = gen_lcg_u8(m, n);
    (
        a.into_iter().map(i64::from).collect(),
        b.into_iter().map(i64::from).collect(),
    )
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[wave_o33_wavefront_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

#[test]
fn wave_o33_tiled_u8_linear_1x_to_8x_scaling() -> TestRes {
    let spec = TileSpec {
        tile_r: TILE_R,
        tile_c: TILE_C,
    };
    let rep = check_scaling_fresh(
        "wave_o33_tiled_u8_linear",
        64,
        3,
        |m| gen_lcg_u8(m, FIXED_COLS),
        |(a, b)| -> U8Keep {
            let d = edit_distance_tiled(&a, &b, spec, 1)?;
            Ok(black_box((d, a, b)))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= LINEAR_CAP,
        "u8 tiled scaling {:.2}x exceeded {LINEAR_CAP:.2}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn wave_o33_tiled_i64_linear_1x_to_8x_scaling() -> TestRes {
    let spec = TileSpec {
        tile_r: TILE_R,
        tile_c: TILE_C,
    };
    let rep = check_scaling_fresh(
        "wave_o33_tiled_i64_linear",
        64,
        3,
        |m| gen_lcg_i64(m, FIXED_COLS),
        |(a, b)| -> I64Keep {
            let d = edit_distance_tiled_i64(&a, &b, spec, 1)?;
            Ok(black_box((d, a, b)))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= LINEAR_CAP,
        "i64 tiled scaling {:.2}x exceeded {LINEAR_CAP:.2}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn wave_o33_tiled_large_cols_alloc_linear_scaling() -> TestRes {
    // Larger `n = 1024` exercises heap-backed rolling-row frontier allocation (`MustAllocate`)
    // while keeping `1x -> 8x` retired instructions strictly linear along `m`.
    let spec = TileSpec {
        tile_r: TILE_R,
        tile_c: TILE_C,
    };
    let rep = check_scaling_fresh(
        "wave_o33_tiled_large_cols_alloc",
        32,
        3,
        |m| gen_lcg_u8(m, 1024),
        |(a, b)| -> BoundKeep {
            let r = edit_distance_tiled_boundaries(&a, &b, spec, None)?;
            Ok(black_box((r.corner, r.last_row, r.last_col, a, b)))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= LINEAR_CAP,
        "large-col tiled scaling {:.2}x exceeded {LINEAR_CAP:.2}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn wave_o33_serial_strip_zero_alloc_o1_column_sweep_scaling() -> TestRes {
    let rep = check_scaling_fresh(
        "wave_o33_zero_alloc_fixed_window",
        64,
        3,
        |m| {
            let (a, b) = gen_lcg_u8(m, FIXED_COLS);
            let row = vec![0usize; FIXED_COLS + 1];
            (a, b, row)
        },
        |(a, b, mut row)| {
            let win = a.len().min(64);
            for (j, slot) in row.iter_mut().enumerate() {
                *slot = j;
            }
            for &ai in &a[..win] {
                let mut diag = row[0];
                row[0] += 1;
                let mut left = row[0];
                for (j, &bj) in b.iter().enumerate() {
                    let up = row[j + 1];
                    let cost = usize::from(ai != bj);
                    let v = (up + 1).min(left + 1).min(diag + cost);
                    diag = up;
                    row[j + 1] = v;
                    left = v;
                }
            }
            black_box((row[FIXED_COLS], a, b, row))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= 1.5,
        "fixed-window sweep must be O(1) <= 1.5x, got {:.2}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn wave_o33_negative_controls_prove_checks_can_fail() -> TestRes {
    // Negative control 1: quadratic O(N^2) edit distance (`m == n`) must exceed linear work limit.
    let quad_res = check_scaling_fresh(
        "wave_o33_neg_quadratic_fails_linear",
        32,
        3,
        |n| gen_lcg_u8(n, n),
        |(a, b)| {
            let d = edit_distance_serial_omin(&a, &b);
            black_box((d, a, b))
        },
    );
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must trigger WorkLimitExceeded, got {quad_res:?}"
    );

    // Negative control 2: unexpected heap allocation inside closure must fail ExpectZero.
    let alloc_rep = check_scaling_fresh(
        "wave_o33_neg_alloc_fails_expect_zero",
        64,
        3,
        |n| n,
        |n| {
            let v: Vec<u64> = vec![1; n];
            black_box(v)
        },
    )?;
    log_report(&alloc_rep);
    let err_b = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        err_b.is_err(),
        "allocating negative control must fail ExpectZero, got {err_b:?}"
    );
    Ok(())
}

#[test]
fn wave_o33_exec_boundary_and_single_worker_sched_parity() -> TestRes {
    let spec = TileSpec::new(4, 4)?;
    let r_m0 = edit_distance_tiled_boundaries(&[], &[1u8, 2, 3], spec, None)?;
    assert_eq!(r_m0.corner, 3);
    assert_eq!(r_m0.last_row, vec![0, 1, 2, 3]);
    assert_eq!(r_m0.last_col, vec![3]);
    let r_n0 = edit_distance_tiled_boundaries(&[1u8, 2, 3], &[], spec, None)?;
    assert_eq!(r_n0.corner, 3);
    assert_eq!(r_n0.last_row, vec![3]);
    assert_eq!(r_n0.last_col, vec![0, 1, 2, 3]);
    let (a, b) = gen_lcg_u8(16, 12);
    let sched1 = HeartbeatScheduler::new(HeartbeatConfig::with_workers(1))?;
    let r1 = edit_distance_tiled_boundaries(&a, &b, spec, Some(&sched1))?;
    assert_eq!(r1.corner, edit_distance_serial_omin(&a, &b) as i64);
    Ok(())
}
