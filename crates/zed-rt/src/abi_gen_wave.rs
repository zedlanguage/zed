//! Safe-delegating C-ABI (`extern "C"`) runtime entrypoints for generalized
//! `d`-D hyperplane wavefronts, 2D skewed wavefront grids, 1D boundary-unswitched
//! stencils, and Levenshtein edit distance (`R4-01b/par-seq-upd`, `R5-03/ddg-rt-wave`).

use crate::abi::{slice_from_raw, slice_from_raw_mut};
use crate::heap::RtHeap;
use crate::heartbeat::HeartbeatScheduler;
use crate::wavefront::{
    CellOutcome, DpDep2D, HyperplanePlan, HyperplaneSchedule, HyperplaneWorkspace, StencilDep1D,
    StencilRing1D, WavefrontError, edit_distance_wavefront, plan_wavefront_skew_2d,
    resolve_wavefront_workers, validate_stencil_deps_1d, wavefront_grid_step,
};
use crate::word::Word;

pub use crate::abi_gen_wave_affine::{
    WF_AFFINE_FLAG_NO_THREADS, WF_AFFINE_FLAG_SIMD, WavefrontAffineStripCb, zed_rt_wf_affine_nd_run,
};
pub use crate::abi_gen_wave_family::{
    WF_FAM_A_IS_U8, WF_FAM_B_IS_U8, WF_FAM_HAS_A, WF_FAM_HAS_A_DEFAULT, WF_FAM_HAS_B,
    WF_FAM_HAS_B_DEFAULT, WF_FAM_NEEDS_LAST_COL, WF_FAM_UNBOXED_PROVEN, WavefrontCol0Cb,
    WavefrontFamily2DCallArgs, WavefrontFamilyEnv, WavefrontTiledDispCb,
    zed_rt_wavefront_tiled_2d_family_run,
};
pub use crate::abi_gen_wave_tiled::{
    WavefrontTile2DCb, zed_rt_wavefront_tiled_2d_run, zed_rt_wavefront_tiled_edit_distance,
    zed_rt_wavefront_tiled_edit_distance_i64,
};

/// C-ABI cell evaluation callback for wavefront hyperplane / 2D grid execution.
pub type WavefrontCellCb = unsafe extern "C" fn(
    coords_ptr: *const usize,
    dims: usize,
    flat_idx: usize,
    grid_ptr: *const i64,
    env_ptr: *const u8,
    fail_atom_out: *mut i64,
) -> i64;

#[derive(Clone, Copy)]
pub(crate) struct SyncEnvPtr(pub(crate) *const u8);

#[expect(
    unsafe_code,
    reason = "SyncEnvPtr shares a caller-guaranteed read-only env buffer across scoped workers"
)]
// SAFETY: `zed_rt_wavefront_*` joins all workers before returning, and `env_ptr`
// is strictly read-only for the duration of the synchronous wave call.
unsafe impl Sync for SyncEnvPtr {}

#[expect(
    unsafe_code,
    reason = "SyncEnvPtr shares a caller-guaranteed read-only env buffer across scoped workers"
)]
// SAFETY: Read-only pointer valid across the scoped synchronous wavefront call.
unsafe impl Send for SyncEnvPtr {}

pub(crate) fn with_optional_sched<R>(
    workers: usize,
    f: impl FnOnce(Option<&HeartbeatScheduler>) -> R,
) -> Result<R, i64> {
    let eff = resolve_wavefront_workers(workers).map_err(|_| -2)?;
    crate::shared_pool::with_shared_pool(eff, f).map_err(|_| -2)
}

fn write_fail_outputs(
    fail_wave_out: *mut usize,
    fail_cell_out: *mut usize,
    wave: usize,
    cell: usize,
) {
    #[expect(
        unsafe_code,
        reason = "writing optional non-null failure coordinates to caller out-pointers"
    )]
    // SAFETY: Null and alignment checked before writing caller-provided out pointers.
    unsafe {
        if !fail_wave_out.is_null() && fail_wave_out.is_aligned() {
            *fail_wave_out = wave;
        }
        if !fail_cell_out.is_null() && fail_cell_out.is_aligned() {
            *fail_cell_out = cell;
        }
    }
}

pub(crate) fn map_wavefront_result(
    res: Result<(), WavefrontError>,
    fail_wave_out: *mut usize,
    fail_cell_out: *mut usize,
) -> i64 {
    match res {
        Ok(()) => -1,
        Err(WavefrontError::FailureAtom {
            wave,
            cell_idx,
            atom_id,
        }) => {
            write_fail_outputs(fail_wave_out, fail_cell_out, wave, cell_idx);
            i64::from(atom_id)
        }
        Err(_) => -2,
    }
}

fn invoke_wave_cb(
    cell_fn: WavefrontCellCb,
    coords: &[usize],
    flat_idx: usize,
    grid: &[i64],
    env: SyncEnvPtr,
) -> CellOutcome<i64> {
    let mut fail_atom = -1i64;
    #[expect(
        unsafe_code,
        reason = "invoking caller-supplied WavefrontCellCb on live wave slices"
    )]
    // SAFETY: `coords` and `grid` are valid read-only slices for the wave; `fail_atom` is local.
    let val = unsafe {
        cell_fn(
            coords.as_ptr(),
            coords.len(),
            flat_idx,
            grid.as_ptr(),
            env.0,
            &raw mut fail_atom,
        )
    };
    if fail_atom >= 0 {
        CellOutcome::FailAtom(fail_atom as u32)
    } else {
        CellOutcome::Ok(val)
    }
}

/// Executes a general `d`-D hyperplane wavefront (`n · d_k >= 1`) over `grid_ptr[0..grid_len]`,
/// returning `-1` on success, `atom_id >= 0` on deterministic cell failure, or `-2` on error.
///
/// # Safety
/// All non-empty slice pointers must be valid, aligned, and non-aliasing; `cell_fn`
/// must be thread-safe (`Sync`) when `workers > 1`.
#[expect(
    unsafe_code,
    reason = "C-ABI d-D hyperplane wavefront driver invoking verified WavefrontCellCb"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_wavefront_hyperplane_run(
    dims_ptr: *const usize,
    dims_len: usize,
    normal_ptr: *const i64,
    deps_ptr: *const i32,
    dep_count: usize,
    grid_ptr: *mut i64,
    grid_len: usize,
    workers: usize,
    cell_fn: WavefrontCellCb,
    env_ptr: *const u8,
    fail_wave_out: *mut usize,
    fail_cell_out: *mut usize,
) -> i64 {
    let Some(dep_flat_len) = dep_count.checked_mul(dims_len) else {
        return -2;
    };
    // SAFETY: Caller supplies valid aligned slices for dims, normal, and deps.
    let (Some(dims), Some(normal), Some(deps_flat)) = (
        unsafe { slice_from_raw(dims_ptr, dims_len) },
        unsafe { slice_from_raw(normal_ptr, dims_len) },
        unsafe { slice_from_raw(deps_ptr, dep_flat_len) },
    ) else {
        return -2;
    };
    if grid_len == 0 {
        return -2;
    }
    // SAFETY: Caller supplies valid aligned mutable `grid_ptr` of length `grid_len`.
    let Some(grid) = (unsafe { slice_from_raw_mut(grid_ptr, grid_len) }) else {
        return -2;
    };
    let dep_slices: Vec<&[i32]> = (0..dep_count)
        .map(|k| &deps_flat[k * dims_len..(k + 1) * dims_len])
        .collect();
    let Ok(schedule) = HyperplaneSchedule::plan(normal, &dep_slices) else {
        return -2;
    };
    let Ok(plan) = HyperplanePlan::build(dims, &schedule) else {
        return -2;
    };
    let mut ws = HyperplaneWorkspace::for_plan(&plan);
    let env = SyncEnvPtr(env_ptr);
    let run = with_optional_sched(workers, |sched| {
        plan.execute_coords_with_workspace(sched, grid, &mut ws, &|coords, flat_idx, g| {
            invoke_wave_cb(cell_fn, coords, flat_idx, g, env)
        })
    });
    match run {
        Ok(res) => map_wavefront_result(res, fail_wave_out, fail_cell_out),
        Err(code) => code,
    }
}

/// Executes a tiled 2D skewed wavefront DP grid (`w(r, c) = a * r + b * c`),
/// returning `-1` on success, `atom_id >= 0` on deterministic cell failure, or `-2` on error.
///
/// # Safety
/// `deps_ptr` must hold `2 * dep_count` `i32`s (`[di0, dj0, ...]`), `grid_ptr` must
/// hold `grid_len == rows * cols` `i64`s, and `cell_fn` must be thread-safe for `workers > 1`.
#[expect(
    unsafe_code,
    reason = "C-ABI 2D skewed wavefront grid driver invoking verified WavefrontCellCb"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_wavefront_grid_2d_run(
    rows: usize,
    cols: usize,
    deps_ptr: *const i32,
    dep_count: usize,
    tile_rows: usize,
    tile_cols: usize,
    grid_ptr: *mut i64,
    grid_len: usize,
    workers: usize,
    cell_fn: WavefrontCellCb,
    env_ptr: *const u8,
    fail_wave_out: *mut usize,
    fail_cell_out: *mut usize,
) -> i64 {
    let Some(flat_deps) = dep_count.checked_mul(2) else {
        return -2;
    };
    // SAFETY: Caller supplies valid aligned `deps_ptr` for `2 * dep_count` entries.
    let Some(raw_deps) = (unsafe { slice_from_raw(deps_ptr, flat_deps) }) else {
        return -2;
    };
    if grid_len == 0 {
        return -2;
    }
    // SAFETY: Caller supplies valid aligned mutable `grid_ptr` of length `grid_len`.
    let Some(grid) = (unsafe { slice_from_raw_mut(grid_ptr, grid_len) }) else {
        return -2;
    };
    let deps: Vec<DpDep2D> = raw_deps
        .as_chunks::<2>()
        .0
        .iter()
        .map(|c| DpDep2D { di: c[0], dj: c[1] })
        .collect();
    let Ok(schedule) = plan_wavefront_skew_2d(&deps, tile_rows, tile_cols) else {
        return -2;
    };
    let env = SyncEnvPtr(env_ptr);
    let run = with_optional_sched(workers, |sched| {
        wavefront_grid_step(sched, rows, cols, schedule, grid, &|r, c, g| {
            invoke_wave_cb(cell_fn, &[r, c], r * cols + c, g, env)
        })
    });
    match run {
        Ok(res) => map_wavefront_result(res, fail_wave_out, fail_cell_out),
        Err(code) => code,
    }
}

fn stencil_sum_div_clamp(weights: [i64; 3], vals: [i64; 3], divisor: i64) -> i64 {
    let mut terms = [
        i128::from(weights[0]) * i128::from(vals[0]),
        i128::from(weights[1]) * i128::from(vals[1]),
        i128::from(weights[2]) * i128::from(vals[2]),
    ];
    terms.sort_unstable();
    let sum = terms[0].saturating_add(terms[2]).saturating_add(terms[1]);
    sum.div_euclid(i128::from(divisor))
        .clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64
}

fn run_stencil_1d_steps(
    ring: &mut StencilRing1D,
    heap: &mut RtHeap,
    steps: usize,
    weights: [i64; 3],
    divisor: i64,
    buf: &mut [i64],
    sched: Option<&HeartbeatScheduler>,
) -> Result<(), WavefrontError> {
    let [wl, wc, wr] = weights;
    for _ in 0..steps {
        ring.step_unswitched(
            heap,
            sched,
            &|i, prev| {
                let row = prev.latest_frame().unwrap_or(&[]);
                CellOutcome::Ok(Word::int(row.get(i).and_then(|x| x.as_int()).unwrap_or(0)))
            },
            &|i, prev| {
                let row = prev.latest_frame().unwrap_or(&[]);
                let l = row.get(i - 1).and_then(|x| x.as_int()).unwrap_or(0);
                let c = row.get(i).and_then(|x| x.as_int()).unwrap_or(0);
                let r = row.get(i + 1).and_then(|x| x.as_int()).unwrap_or(0);
                let q = stencil_sum_div_clamp([wl, wc, wr], [l, c, r], divisor);
                CellOutcome::Ok(Word::int(q))
            },
        )?;
    }
    let latest = ring.ring().latest_frame()?;
    for (dst, &src) in buf.iter_mut().zip(latest.iter()) {
        *dst = src.as_int().unwrap_or(0);
    }
    Ok(())
}

/// Runs `steps` generations of a 3-point boundary-unswitched 1D stencil in place
/// over `buf_ptr[0..width]` using [`StencilRing1D`] and optional multi-worker
/// [`HeartbeatScheduler`], returning `0` on success or `-2` on invalid input.
///
/// # Safety
/// `weights_ptr` must point to 3 `i64`s (`[w_left, w_center, w_right]`);
/// `buf_ptr` must point to `width` mutable `i64`s.
#[expect(
    unsafe_code,
    reason = "C-ABI 1D boundary-unswitched stencil driver over StencilRing1D"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_wavefront_stencil_1d_run(
    width: usize,
    steps: usize,
    weights_ptr: *const i64,
    divisor: i64,
    left_halo: usize,
    right_halo: usize,
    buf_ptr: *mut i64,
    workers: usize,
) -> i64 {
    // SAFETY: Caller supplies valid aligned 3-element `weights_ptr`.
    let Some(w) = (unsafe { slice_from_raw(weights_ptr, 3) }) else {
        return -2;
    };
    if width == 0 || divisor <= 0 {
        return -2;
    }
    let (Ok(l_dx), Ok(r_dx)) = (
        i32::try_from(left_halo.max(1)),
        i32::try_from(right_halo.max(1)),
    ) else {
        return -2;
    };
    let deps = [
        StencilDep1D { dt: 1, dx: -l_dx },
        StencilDep1D { dt: 1, dx: 0 },
        StencilDep1D { dt: 1, dx: r_dx },
    ];
    let Ok(halo) = validate_stencil_deps_1d(&deps) else {
        return -2;
    };
    // SAFETY: Caller supplies valid aligned mutable `buf_ptr` of length `width`.
    let Some(buf) = (unsafe { slice_from_raw_mut(buf_ptr, width) }) else {
        return -2;
    };
    let mut heap = RtHeap::new();
    let Ok(mut ring) = StencilRing1D::new(width, 2, halo) else {
        return -2;
    };
    let init_words: Vec<Word> = buf.iter().copied().map(Word::int).collect();
    if ring.push_initial_scalars(&mut heap, &init_words).is_err() {
        let _ = ring.release_into(&mut heap);
        return -2;
    }
    let run = with_optional_sched(workers, |sched| {
        run_stencil_1d_steps(
            &mut ring,
            &mut heap,
            steps,
            [w[0], w[1], w[2]],
            divisor,
            buf,
            sched,
        )
    });
    let _ = ring.release_into(&mut heap);
    match run {
        Ok(Ok(())) => 0,
        _ => -2,
    }
}

/// Computes exact Levenshtein edit distance via skewed anti-diagonal wavefront DP
/// (`zed_rt::edit_distance_wavefront`), returning distance `>= 0` or `-2` on error.
///
/// # Safety
/// Non-empty `(a_ptr, a_len)` and `(b_ptr, b_len)` must point to readable bytes.
#[expect(unsafe_code, reason = "C-ABI wavefront edit-distance entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_wavefront_edit_distance(
    a_ptr: *const u8,
    a_len: usize,
    b_ptr: *const u8,
    b_len: usize,
    workers: usize,
) -> i64 {
    // SAFETY: Caller supplies valid byte slices `(a_ptr, a_len)` and `(b_ptr, b_len)`.
    let (Some(a), Some(b)) = (unsafe { slice_from_raw(a_ptr, a_len) }, unsafe {
        slice_from_raw(b_ptr, b_len)
    }) else {
        return -2;
    };
    let run = with_optional_sched(workers, |sched| edit_distance_wavefront(a, b, sched));
    match run {
        Ok(Ok(d)) => d,
        _ => -2,
    }
}
