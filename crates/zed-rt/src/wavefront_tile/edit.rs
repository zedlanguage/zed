//! Cache-resident `R x C` anti-diagonal tiled Levenshtein edit-distance kernels
//! (4x-unrolled, critical-path-shortened, zero-bounds-check) for `u8` and dense
//! unboxed `FlatI64` (`i64`) sequences, plus `O(min(m, n))` zero-scheduler serial
//! fast paths (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use crate::heartbeat::HeartbeatScheduler;
use crate::wavefront::WavefrontError;
use crate::wavefront_tile::{
    STACK_ROW_CAP, TileBounds, TileGridLayout, TileSpec, TiledWavefrontResult,
    resolve_wavefront_workers, wavefront_tiled_2d_run,
};

/// 4x-unrolled, critical-path-shortened Levenshtein column sweep with zero in-loop
/// bounds checks (`min(min(diag + (ai != bj), up + 1), left + 1)`).
#[inline(always)]
fn sweep_edit_row<T: Copy + Eq>(ai: T, bt: &[T], row: &mut [i64], diag: &mut i64, left: &mut i64) {
    let mut d = *diag;
    let mut l = *left;
    let (r_chunks, r_rem) = row.as_chunks_mut::<4>();
    let (b_chunks, b_rem) = bt.as_chunks::<4>();
    for (rc, bc) in r_chunks.iter_mut().zip(b_chunks.iter()) {
        let [up0, up1, up2, up3] = *rc;
        let o0 = (d + i64::from(ai != bc[0])).min(up0 + 1);
        let o1 = (up0 + i64::from(ai != bc[1])).min(up1 + 1);
        let o2 = (up1 + i64::from(ai != bc[2])).min(up2 + 1);
        let o3 = (up2 + i64::from(ai != bc[3])).min(up3 + 1);
        let v0 = o0.min(l + 1);
        let v1 = o1.min(v0 + 1);
        let v2 = o2.min(v1 + 1);
        let v3 = o3.min(v2 + 1);
        *rc = [v0, v1, v2, v3];
        d = up3;
        l = v3;
    }
    for (cell, &bj) in r_rem.iter_mut().zip(b_rem.iter()) {
        let up = *cell;
        let off = (d + i64::from(ai != bj)).min(up + 1);
        let v = off.min(l + 1);
        *cell = v;
        d = up;
        l = v;
    }
    *diag = d;
    *left = l;
}

#[inline]
fn run_edit_distance_tile_generic<T: Copy + Eq>(
    a: &[T],
    b: &[T],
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
        sweep_edit_row(ai, bt, &mut row_buf[1..=w], &mut diag, &mut left);
        *right_slot = left;
    }
}

fn edit_distance_serial_omin_generic<T: Copy + Eq>(a: &[T], b: &[T]) -> i64 {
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
        sweep_edit_row(ai, short, &mut row[1..=n], &mut diag, &mut left);
    }
    row[n]
}

/// Exact serial `O(min(m, n))`-memory Levenshtein edit distance (`u8`) with zero scheduler
/// and zero heap allocation whenever `min(m, n) <= 256`.
#[must_use]
pub fn edit_distance_serial_omin(a: &[u8], b: &[u8]) -> i64 {
    edit_distance_serial_omin_generic(a, b)
}

/// Exact serial `O(min(m, n))`-memory Levenshtein edit distance over dense unboxed `i64`
/// (`FlatI64`) symbol sequences with zero scheduler and zero heap allocation for `min(m, n) <= 256`.
#[must_use]
pub fn edit_distance_serial_omin_i64(a: &[i64], b: &[i64]) -> i64 {
    edit_distance_serial_omin_generic(a, b)
}

fn edit_distance_tiled_with_sched_generic<T: Copy + Eq + Sync>(
    a: &[T],
    b: &[T],
    tile: TileSpec,
    sched: Option<&HeartbeatScheduler>,
) -> Result<i64, WavefrontError> {
    let layout = TileGridLayout::plan(a.len(), b.len(), tile)?;
    let workers = sched.map_or(1, HeartbeatScheduler::worker_count);
    if !layout.should_parallelize(workers) {
        return Ok(edit_distance_serial_omin_generic(a, b));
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
            run_edit_distance_tile_generic(a, b, bounds, row_buf, left_in, right_out);
            Ok(())
        },
    )
}

/// Computes exact Levenshtein edit distance (`u8`) using `R x C` anti-diagonal tiled
/// wavefront execution over a caller-supplied [`HeartbeatScheduler`], falling back
/// to [`edit_distance_serial_omin`] below `65_536` cells or when `workers <= 1`.
pub fn edit_distance_tiled_with_sched(
    a: &[u8],
    b: &[u8],
    tile: TileSpec,
    sched: Option<&HeartbeatScheduler>,
) -> Result<i64, WavefrontError> {
    edit_distance_tiled_with_sched_generic(a, b, tile, sched)
}

fn edit_distance_tiled_generic<T: Copy + Eq + Sync>(
    a: &[T],
    b: &[T],
    tile: TileSpec,
    workers: usize,
) -> Result<i64, WavefrontError> {
    let layout = TileGridLayout::plan(a.len(), b.len(), tile)?;
    let eff_workers = resolve_wavefront_workers(workers)?;
    if !layout.should_parallelize(eff_workers) {
        return Ok(edit_distance_serial_omin_generic(a, b));
    }
    match crate::shared_pool::with_shared_pool(eff_workers, |sched| {
        edit_distance_tiled_with_sched_generic(a, b, tile, sched)
    }) {
        Ok(res) => res,
        Err(_) => Err(WavefrontError::InvalidHyperplane {
            reason: "failed to acquire shared HeartbeatScheduler for tiled wavefront",
        }),
    }
}

/// Computes exact Levenshtein edit distance (`u8`) resolving `workers` (`0` = `ZED_THREADS`
/// -> `ZED_RT_WORKERS` -> host `1..=16`), spawning zero threads below `65_536` cells
/// or when resolved `workers <= 1`.
pub fn edit_distance_tiled(
    a: &[u8],
    b: &[u8],
    tile: TileSpec,
    workers: usize,
) -> Result<i64, WavefrontError> {
    edit_distance_tiled_generic(a, b, tile, workers)
}

/// Computes exact Levenshtein edit distance over dense unboxed `FlatI64` (`&[i64]`) symbol
/// sequences via `R x C` anti-diagonal tiled parallel wavefronts.
pub fn edit_distance_tiled_i64(
    a: &[i64],
    b: &[i64],
    tile: TileSpec,
    workers: usize,
) -> Result<i64, WavefrontError> {
    edit_distance_tiled_generic(a, b, tile, workers)
}

fn edit_distance_tiled_boundaries_generic<T: Copy + Eq + Sync>(
    a: &[T],
    b: &[T],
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
            run_edit_distance_tile_generic(a, b, bounds, row_buf, left_in, right_out);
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

/// Computes exact Levenshtein edit distance (`u8`) along with both final boundary slices
/// (`last_row = D[m][0..=n]`, `last_col = D[0..=m][n]`) and scheduling metadata.
pub fn edit_distance_tiled_boundaries(
    a: &[u8],
    b: &[u8],
    tile: TileSpec,
    sched: Option<&HeartbeatScheduler>,
) -> Result<TiledWavefrontResult, WavefrontError> {
    edit_distance_tiled_boundaries_generic(a, b, tile, sched)
}

/// Computes exact Levenshtein edit distance over dense unboxed `FlatI64` (`&[i64]`) symbol
/// sequences along with both final boundary slices (`last_row`, `last_col`) and metadata.
pub fn edit_distance_tiled_i64_boundaries(
    a: &[i64],
    b: &[i64],
    tile: TileSpec,
    sched: Option<&HeartbeatScheduler>,
) -> Result<TiledWavefrontResult, WavefrontError> {
    edit_distance_tiled_boundaries_generic(a, b, tile, sched)
}
