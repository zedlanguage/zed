//! Safe-delegating C-ABI (`extern "C"`) entrypoints for `R x C` anti-diagonal
//! tiled 2D hyperplane wavefront execution and tiled Levenshtein edit distance (`W7` / `O20`).

use crate::abi::{slice_from_raw, slice_from_raw_mut};
use crate::abi_gen_wave::{SyncEnvPtr, map_wavefront_result};
use crate::wavefront::{
    TileBounds, TileGridLayout, TileSpec, edit_distance_tiled, edit_distance_tiled_i64,
    resolve_wavefront_workers, wavefront_tiled_2d_run,
};

/// C-ABI tile-level callback for `R x C` anti-diagonal tiled 2D wavefront execution.
///
/// Computes interior cells `r0 + 1 ..= r1` x `c0 + 1 ..= c1`:
/// - `row_buf[0..=(c1 - c0)]` is pre-seeded with `D[r0][c0..=c1]` and receives `D[r1][c0+1..=c1]`
///   in `row_buf[1..=(c1 - c0)]`,
/// - `left_in[0..(r1 - r0)]` holds `D[r0+1..=r1][c0]`,
/// - `right_out[0..(r1 - r0)]` receives `D[r0+1..=r1][c1]`,
/// - returns `-1` on success, or bare failure `atom_id >= 0` (optionally writing exact
///   failing `cell_idx = r * (n + 1) + c` to `fail_cell_out`).
pub type WavefrontTile2DCb = unsafe extern "C" fn(
    r0: usize,
    r1: usize,
    c0: usize,
    c1: usize,
    row_buf: *mut i64,
    left_in: *const i64,
    right_out: *mut i64,
    env_ptr: *const u8,
    fail_cell_out: *mut usize,
) -> i64;

fn invoke_tile_cb(
    tile_fn: WavefrontTile2DCb,
    n: usize,
    bounds: TileBounds,
    row_buf: &mut [i64],
    left_in: &[i64],
    right_out: &mut [i64],
    env: SyncEnvPtr,
) -> Result<(), (usize, u32)> {
    let mut fail_cell = (bounds.r0 + 1) * (n + 1) + (bounds.c0 + 1);
    #[expect(
        unsafe_code,
        reason = "invoking caller-supplied WavefrontTile2DCb on disjoint tile boundary slices"
    )]
    // SAFETY: `row_buf`, `left_in`, and `right_out` are disjoint valid slices for `bounds`,
    // `env` is immutable read-only for the scoped call, and `fail_cell` is local.
    let rc = unsafe {
        tile_fn(
            bounds.r0,
            bounds.r1,
            bounds.c0,
            bounds.c1,
            row_buf.as_mut_ptr(),
            left_in.as_ptr(),
            right_out.as_mut_ptr(),
            env.0,
            &raw mut fail_cell,
        )
    };
    if rc >= 0 {
        Err((fail_cell, rc as u32))
    } else {
        Ok(())
    }
}

/// Executes an `m x n` 2D `(1, 1)` hyperplane wavefront DP via `R x C` anti-diagonal
/// parallel tiling with `O(m + n)` active-frontier boundary storage (`<= O((m/R)n + (n/C)m)`).
///
/// - `workers == 0` resolves via `ZED_THREADS` -> `ZED_RT_WORKERS` -> host `1..=16`.
/// - Below `m * n < 65_536` or when resolved `workers <= 1`, executes serially with
///   zero scheduler creation and zero background threads.
/// - Returns `-1` on success (writing `D[m][n]` to `result_out` if non-null),
///   `atom_id >= 0` on deterministic cell failure, or `-2` on invalid arguments.
///
/// # Safety
/// `top_row_ptr` (`n + 1` `i64`s) and `left_col_ptr` (`m + 1` `i64`s) must be valid
/// aligned slices; optional non-null `last_row_out`, `last_col_out`, `result_out`,
/// `fail_wave_out`, and `fail_cell_out` must be aligned, writable, and non-aliasing;
/// `tile_fn` must be thread-safe (`Sync`) when parallel execution is active.
#[expect(
    unsafe_code,
    reason = "C-ABI R x C tiled 2D anti-diagonal wavefront executor invoking WavefrontTile2DCb"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_wavefront_tiled_2d_run(
    m: usize,
    n: usize,
    tile_r: usize,
    tile_c: usize,
    top_row_ptr: *const i64,
    left_col_ptr: *const i64,
    last_row_out: *mut i64,
    last_col_out: *mut i64,
    workers: usize,
    tile_fn: WavefrontTile2DCb,
    env_ptr: *const u8,
    result_out: *mut i64,
    fail_wave_out: *mut usize,
    fail_cell_out: *mut usize,
) -> i64 {
    let (Ok(tile), Ok(eff_workers)) = (
        TileSpec::new(tile_r, tile_c),
        resolve_wavefront_workers(workers),
    ) else {
        return -2;
    };
    let Ok(layout) = TileGridLayout::plan(m, n, tile) else {
        return -2;
    };
    // SAFETY: Caller supplies valid aligned `top_row_ptr[0..=n]` and `left_col_ptr[0..=m]`.
    let (Some(top_row), Some(left_col)) = (unsafe { slice_from_raw(top_row_ptr, n + 1) }, unsafe {
        slice_from_raw(left_col_ptr, m + 1)
    }) else {
        return -2;
    };
    // SAFETY: Optional non-null out slices point to `n + 1` / `m + 1` writable aligned `i64`s.
    let (Some(last_row), Some(last_col)) =
        (unsafe { opt_slice_mut(last_row_out, n + 1) }, unsafe {
            opt_slice_mut(last_col_out, m + 1)
        })
    else {
        return -2;
    };
    let env = SyncEnvPtr(env_ptr);
    let req_workers = if layout.should_parallelize(eff_workers) {
        eff_workers
    } else {
        1
    };
    let Ok(res) = crate::shared_pool::with_shared_pool(req_workers, |sched| {
        wavefront_tiled_2d_run(
            sched,
            m,
            n,
            tile,
            top_row,
            left_col,
            last_row,
            last_col,
            &|bounds, row_buf, left_in, right_out| {
                invoke_tile_cb(tile_fn, n, bounds, row_buf, left_in, right_out, env)
            },
        )
    }) else {
        return -2;
    };
    match res {
        Ok(corner) => {
            if !result_out.is_null() && result_out.is_aligned() {
                // SAFETY: Non-null aligned `result_out` provided by caller.
                unsafe { *result_out = corner };
            }
            -1
        }
        Err(err) => map_wavefront_result(Err(err), fail_wave_out, fail_cell_out),
    }
}

#[expect(
    unsafe_code,
    reason = "converting optional nullable C-ABI out-slice pointer"
)]
unsafe fn opt_slice_mut<'a>(ptr: *mut i64, len: usize) -> Option<Option<&'a mut [i64]>> {
    if ptr.is_null() {
        Some(None)
    } else {
        // SAFETY: Forwarded to `slice_from_raw_mut` after null check.
        unsafe { slice_from_raw_mut(ptr, len) }.map(Some)
    }
}

/// Computes exact Levenshtein edit distance (`u8`) via `R x C` anti-diagonal tiled parallel
/// wavefronts (`O(m + n)` frontier storage; zero-scheduler `O(min(m, n))` serial path
/// below `65_536` cells or when `workers <= 1`).
///
/// - `tile_r == 0` / `tile_c == 0` defaults to `256`.
/// - `workers == 0` resolves via `ZED_THREADS` -> `ZED_RT_WORKERS` -> host `1..=16`.
/// - Returns edit distance `>= 0`, or `-2` on invalid input.
///
/// # Safety
/// Non-empty `(a_ptr, a_len)` and `(b_ptr, b_len)` must point to readable bytes.
#[expect(
    unsafe_code,
    reason = "C-ABI tiled anti-diagonal wavefront edit-distance entrypoint"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_wavefront_tiled_edit_distance(
    a_ptr: *const u8,
    a_len: usize,
    b_ptr: *const u8,
    b_len: usize,
    tile_r: usize,
    tile_c: usize,
    workers: usize,
) -> i64 {
    // SAFETY: Caller supplies valid byte slices `(a_ptr, a_len)` and `(b_ptr, b_len)`.
    let (Some(a), Some(b)) = (unsafe { slice_from_raw(a_ptr, a_len) }, unsafe {
        slice_from_raw(b_ptr, b_len)
    }) else {
        return -2;
    };
    let tile = TileSpec::or_default(tile_r, tile_c);
    edit_distance_tiled(a, b, tile, workers).unwrap_or(-2)
}

/// Computes exact Levenshtein edit distance over dense unboxed `FlatI64` (`*const i64`)
/// symbol sequences via `R x C` anti-diagonal tiled parallel wavefronts.
///
/// - `tile_r == 0` / `tile_c == 0` defaults to `256`.
/// - `workers == 0` resolves via `ZED_THREADS` -> `ZED_RT_WORKERS` -> host `1..=16`.
/// - Returns edit distance `>= 0`, or `-2` on invalid input.
///
/// # Safety
/// Non-empty `(a_ptr, a_len)` and `(b_ptr, b_len)` must point to aligned readable `i64` slices.
#[expect(
    unsafe_code,
    reason = "C-ABI dense FlatI64 tiled anti-diagonal wavefront edit-distance entrypoint"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_wavefront_tiled_edit_distance_i64(
    a_ptr: *const i64,
    a_len: usize,
    b_ptr: *const i64,
    b_len: usize,
    tile_r: usize,
    tile_c: usize,
    workers: usize,
) -> i64 {
    // SAFETY: Caller supplies valid aligned `i64` slices `(a_ptr, a_len)` and `(b_ptr, b_len)`.
    let (Some(a), Some(b)) = (unsafe { slice_from_raw(a_ptr, a_len) }, unsafe {
        slice_from_raw(b_ptr, b_len)
    }) else {
        return -2;
    };
    let tile = TileSpec::or_default(tile_r, tile_c);
    edit_distance_tiled_i64(a, b, tile, workers).unwrap_or(-2)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[expect(unsafe_code, reason = "test tile callback for C-ABI coverage")]
    unsafe extern "C" fn ok_tile_cb(
        r0: usize,
        r1: usize,
        c0: usize,
        c1: usize,
        row_buf: *mut i64,
        left_in: *const i64,
        right_out: *mut i64,
        _env_ptr: *const u8,
        _fail_cell_out: *mut usize,
    ) -> i64 {
        let w = c1 - c0;
        let h = r1 - r0;
        for k in 0..h {
            // SAFETY: Test passes valid disjoint slices for tile bounds.
            let left = unsafe { *left_in.add(k) };
            // SAFETY: Valid `row_buf[0..=w]`.
            unsafe { *row_buf = left };
            for x in 1..=w {
                // SAFETY: Valid `row_buf[x]`.
                unsafe { *row_buf.add(x) = left + x as i64 };
            }
            if !right_out.is_null() {
                // SAFETY: Valid `right_out[k]`.
                unsafe { *right_out.add(k) = left + w as i64 };
            }
        }
        -1
    }

    #[expect(unsafe_code, reason = "failing test tile callback for C-ABI coverage")]
    unsafe extern "C" fn fail_tile_cb(
        _r0: usize,
        _r1: usize,
        _c0: usize,
        _c1: usize,
        _row_buf: *mut i64,
        _left_in: *const i64,
        _right_out: *mut i64,
        _env_ptr: *const u8,
        fail_cell_out: *mut usize,
    ) -> i64 {
        if !fail_cell_out.is_null() {
            // SAFETY: Local out pointer passed by `invoke_tile_cb`.
            unsafe { *fail_cell_out = 42 };
        }
        5
    }

    #[test]
    fn abi_tiled_edit_and_2d_run_cover_all_paths() {
        let au = [0u8, 1, 2, 3, 1, 0, 2, 3];
        let bu = [0u8, 2, 2, 1, 1, 0, 3, 3];
        let ai: Vec<i64> = au.iter().copied().map(i64::from).collect();
        let bi: Vec<i64> = bu.iter().copied().map(i64::from).collect();
        #[expect(
            unsafe_code,
            reason = "exercising C-ABI tiled edit distance entrypoints"
        )]
        // SAFETY: Valid slice pointers paired with exact element counts, plus explicit null-check cases.
        unsafe {
            assert_eq!(
                zed_rt_wavefront_tiled_edit_distance(std::ptr::null(), 4, bu.as_ptr(), 4, 0, 0, 1),
                -2
            );
            let du = zed_rt_wavefront_tiled_edit_distance(
                au.as_ptr(),
                au.len(),
                bu.as_ptr(),
                bu.len(),
                0,
                0,
                1,
            );
            assert_eq!(
                zed_rt_wavefront_tiled_edit_distance_i64(
                    std::ptr::null(),
                    4,
                    bi.as_ptr(),
                    4,
                    0,
                    0,
                    1
                ),
                -2
            );
            let di = zed_rt_wavefront_tiled_edit_distance_i64(
                ai.as_ptr(),
                ai.len(),
                bi.as_ptr(),
                bi.len(),
                0,
                0,
                1,
            );
            assert_eq!(du, di);
        }
    }

    #[test]
    fn abi_tiled_2d_run_rejects_invalid_inputs() {
        let top = [0i64; 16];
        let left = [0i64; 16];
        let (mut res, mut fw, mut fc) = (0i64, 0usize, 0usize);
        let unaligned = std::ptr::without_provenance_mut::<i64>(1);
        let cases = [
            (4, 0, top.as_ptr(), std::ptr::null_mut()),
            (usize::MAX, 4, top.as_ptr(), std::ptr::null_mut()),
            (4, 4, std::ptr::null(), std::ptr::null_mut()),
            (4, 4, top.as_ptr(), unaligned),
        ];
        #[expect(unsafe_code, reason = "exercising C-ABI tiled 2D error paths")]
        // SAFETY: Testing fail-closed validation of invalid dimensions, null, and unaligned pointers.
        unsafe {
            for (m, tr, tp, lr) in cases {
                assert_eq!(
                    zed_rt_wavefront_tiled_2d_run(
                        m,
                        4,
                        tr,
                        4,
                        tp,
                        left.as_ptr(),
                        lr,
                        std::ptr::null_mut(),
                        1,
                        ok_tile_cb,
                        std::ptr::null(),
                        &raw mut res,
                        &raw mut fw,
                        &raw mut fc,
                    ),
                    -2
                );
            }
        }
    }

    #[test]
    fn abi_tiled_2d_run_parallel_and_failure_atom() {
        #[expect(
            unsafe_code,
            reason = "exercising C-ABI tiled 2D parallel & fail paths"
        )]
        // SAFETY: `top` and `left` have length 261 >= m + 1 / n + 1; out pointers are stack locals.
        unsafe {
            let top = [0i64; 261];
            let left = [0i64; 261];
            let (mut res, mut fw, mut fc) = (0i64, 0usize, 0usize);
            // Parallel run with null optional out slices (hits HeartbeatScheduler + opt_slice_mut None).
            assert_eq!(
                zed_rt_wavefront_tiled_2d_run(
                    260,
                    260,
                    64,
                    64,
                    top.as_ptr(),
                    left.as_ptr(),
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                    2,
                    ok_tile_cb,
                    std::ptr::null(),
                    &raw mut res,
                    &raw mut fw,
                    &raw mut fc
                ),
                -1
            );
            // Failing tile callback -> returns atom_id 5 and writes fail_cell_out = 42.
            assert_eq!(
                zed_rt_wavefront_tiled_2d_run(
                    8,
                    8,
                    4,
                    4,
                    top.as_ptr(),
                    left.as_ptr(),
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                    1,
                    fail_tile_cb,
                    std::ptr::null(),
                    &raw mut res,
                    &raw mut fw,
                    &raw mut fc
                ),
                5
            );
            assert_eq!(fc, 42);
        }
    }
}
