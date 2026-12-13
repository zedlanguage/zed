//! Cache-resident `R x C` anti-diagonal tiled Levenshtein edit-distance kernels
//! and `O(min(m, n))` zero-scheduler serial fast path (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use crate::heartbeat::{HeartbeatConfig, HeartbeatScheduler};
use crate::wavefront::WavefrontError;
use crate::wavefront_tile::{
    STACK_ROW_CAP, TileBounds, TileGridLayout, TileSpec, TiledWavefrontResult,
    resolve_wavefront_workers, wavefront_tiled_2d_run,
};

/// Cache-resident single-row scalar Levenshtein kernel inside tile `bounds`.
#[inline]
pub(crate) fn run_edit_distance_tile(
    a: &[u8],
    b: &[u8],
    bounds: TileBounds,
    row_buf: &mut [i64],
    left_in: &[i64],
    right_out: &mut [i64],
) {
    let w = bounds.cols();
    let bt = &b[bounds.c0..bounds.c1];
    for (&ai, (&left_init, right_slot)) in a[bounds.r0..bounds.r1]
        .iter()
        .zip(left_in.iter().zip(right_out.iter_mut()))
    {
        let mut diag = row_buf[0];
        let mut left = left_init;
        row_buf[0] = left;
        for (cell, &bj) in row_buf[1..=w].iter_mut().zip(bt.iter()) {
            let up = *cell;
            let sub = diag + i64::from(ai != bj);
            let v = sub.min(up.min(left) + 1);
            *cell = v;
            diag = up;
            left = v;
        }
        *right_slot = left;
    }
}

/// Exact serial `O(min(m, n))`-memory Levenshtein edit distance with zero scheduler
/// and zero heap allocation whenever `min(m, n) <= 256`.
#[must_use]
pub fn edit_distance_serial_omin(a: &[u8], b: &[u8]) -> i64 {
    if a.is_empty() {
        return b.len() as i64;
    }
    if b.is_empty() {
        return a.len() as i64;
    }
    let (long, short) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let n = short.len();
    let mut stack_buf = [0i64; STACK_ROW_CAP + 1];
    let mut heap_buf: Vec<i64>;
    let row: &mut [i64] = if n <= STACK_ROW_CAP {
        &mut stack_buf[..=n]
    } else {
        heap_buf = vec![0i64; n + 1];
        &mut heap_buf
    };
    for (j, slot) in row.iter_mut().enumerate() {
        *slot = j as i64;
    }
    for (i, &ai) in long.iter().enumerate() {
        let mut diag = row[0];
        let mut left = (i + 1) as i64;
        row[0] = left;
        for (cell, &bj) in row[1..=n].iter_mut().zip(short.iter()) {
            let up = *cell;
            let sub = diag + i64::from(ai != bj);
            let v = sub.min(up.min(left) + 1);
            *cell = v;
            diag = up;
            left = v;
        }
    }
    row[n]
}

/// Computes exact Levenshtein edit distance using `R x C` anti-diagonal tiled
/// wavefront execution over a caller-supplied [`HeartbeatScheduler`], falling back
/// to [`edit_distance_serial_omin`] below `65_536` cells or when `workers <= 1`.
pub fn edit_distance_tiled_with_sched(
    a: &[u8],
    b: &[u8],
    tile: TileSpec,
    sched: Option<&HeartbeatScheduler>,
) -> Result<i64, WavefrontError> {
    let layout = TileGridLayout::plan(a.len(), b.len(), tile)?;
    let workers = sched.map_or(1, HeartbeatScheduler::worker_count);
    if !layout.should_parallelize(workers) {
        return Ok(edit_distance_serial_omin(a, b));
    }
    let top_row: Vec<i64> = (0..=b.len()).map(|j| j as i64).collect();
    let left_col: Vec<i64> = (0..=a.len()).map(|i| i as i64).collect();
    wavefront_tiled_2d_run(
        sched,
        a.len(),
        b.len(),
        tile,
        &top_row,
        &left_col,
        None,
        None,
        &|bounds, row_buf, left_in, right_out| {
            run_edit_distance_tile(a, b, bounds, row_buf, left_in, right_out);
            Ok(())
        },
    )
}

/// Computes exact Levenshtein edit distance resolving `workers` (`0` = `ZED_THREADS`
/// -> `ZED_RT_WORKERS` -> host `1..=16`), spawning zero threads below `65_536` cells
/// or when resolved `workers <= 1`.
pub fn edit_distance_tiled(
    a: &[u8],
    b: &[u8],
    tile: TileSpec,
    workers: usize,
) -> Result<i64, WavefrontError> {
    let layout = TileGridLayout::plan(a.len(), b.len(), tile)?;
    let eff_workers = resolve_wavefront_workers(workers)?;
    if !layout.should_parallelize(eff_workers) {
        return Ok(edit_distance_serial_omin(a, b));
    }
    let sched = HeartbeatScheduler::new(HeartbeatConfig::with_workers(eff_workers))
        .ok()
        .ok_or(WavefrontError::InvalidHyperplane {
            reason: "failed to create HeartbeatScheduler for tiled wavefront",
        })?;
    let res = edit_distance_tiled_with_sched(a, b, tile, Some(&sched));
    sched.shutdown();
    res
}

/// Computes exact Levenshtein edit distance along with both final boundary slices
/// (`last_row = D[m][0..=n]`, `last_col = D[0..=m][n]`) and scheduling metadata.
pub fn edit_distance_tiled_boundaries(
    a: &[u8],
    b: &[u8],
    tile: TileSpec,
    sched: Option<&HeartbeatScheduler>,
) -> Result<TiledWavefrontResult, WavefrontError> {
    let layout = TileGridLayout::plan(a.len(), b.len(), tile)?;
    let workers = sched.map_or(1, HeartbeatScheduler::worker_count);
    let used_parallel = layout.should_parallelize(workers);
    let top_row: Vec<i64> = (0..=b.len()).map(|j| j as i64).collect();
    let left_col: Vec<i64> = (0..=a.len()).map(|i| i as i64).collect();
    let mut last_row = vec![0i64; b.len() + 1];
    let mut last_col = vec![0i64; a.len() + 1];
    let corner = wavefront_tiled_2d_run(
        sched,
        a.len(),
        b.len(),
        tile,
        &top_row,
        &left_col,
        Some(&mut last_row),
        Some(&mut last_col),
        &|bounds, row_buf, left_in, right_out| {
            run_edit_distance_tile(a, b, bounds, row_buf, left_in, right_out);
            Ok(())
        },
    )?;
    Ok(TiledWavefrontResult {
        corner,
        last_row,
        last_col,
        used_parallel,
        workers_used: if used_parallel { workers } else { 1 },
        diagonals_executed: if used_parallel { layout.diagonals } else { 0 },
    })
}
