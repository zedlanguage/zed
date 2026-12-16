//! Safe-delegating C-ABI (`extern "C"`) runtime entrypoint for the general `d`-D tiled
//! integer-affine hyperplane wavefront engine with SIMD strips across each hyperplane
//! (`Wave O22B`), re-exported from [`crate::abi_gen_wave`].

use crate::abi::{slice_from_raw, slice_from_raw_mut};
use crate::abi_gen_wave::{SyncEnvPtr, map_wavefront_result, with_optional_sched};
use crate::wavefront::{
    AFFINE_MAX_SIMD_LANES, AffineCellKernel, AffineDispatchMode, AffineExecMode, AffineGridView,
    AffineSimdTarget, AffineStrip, AffineTilePlan, AffineTilePolicy, AffineWavefrontSpec,
    CellOutcome,
};

/// C-ABI `W`-wide SIMD-strip callback for [`zed_rt_wf_affine_nd_run`]: evaluates lanes
/// `base + j * step` (`j < lanes`, flat `base_flat + j * lane_stride`) reading earlier
/// waves from the row-major `grid_ptr`, writing `out_ptr[j]` and `fail_ptr[j]`
/// (`-1` = success, `>= 0` = failure atom). `step_ptr` may be null when `lanes == 1`.
pub type WavefrontAffineStripCb = unsafe extern "C" fn(
    base_ptr: *const usize,
    step_ptr: *const i64,
    dims: usize,
    base_flat: usize,
    lane_stride: i64,
    lanes: usize,
    grid_ptr: *const i64,
    env_ptr: *const u8,
    out_ptr: *mut i64,
    fail_ptr: *mut i64,
) -> i64;

/// `zed_rt_wf_affine_nd_run` flag bit selecting `W`-wide SIMD-strip batches.
pub const WF_AFFINE_FLAG_SIMD: u64 = 1;

/// `zed_rt_wf_affine_nd_run` flag bit forcing `--no-threads` serial dispatch.
pub const WF_AFFINE_FLAG_NO_THREADS: u64 = 2;

struct CabiAffineKernel {
    cb: WavefrontAffineStripCb,
    env: SyncEnvPtr,
}

impl CabiAffineKernel {
    fn call(
        &self,
        strip: &AffineStrip<'_>,
        step: *const i64,
        view: &AffineGridView<'_>,
        out: &mut [CellOutcome<i64>],
    ) {
        let lanes = strip.lanes.min(out.len()).min(AFFINE_MAX_SIMD_LANES);
        let mut vals = [0i64; AFFINE_MAX_SIMD_LANES];
        let mut fails = [-1i64; AFFINE_MAX_SIMD_LANES];
        #[expect(
            unsafe_code,
            reason = "invoking caller-supplied WavefrontAffineStripCb on live strip buffers"
        )]
        // SAFETY: `base`/`step` are live slices of `d` entries, the grid pointer covers the
        // full row-major volume, and `vals`/`fails` hold `AFFINE_MAX_SIMD_LANES >= lanes`.
        let _ = unsafe {
            (self.cb)(
                strip.base.as_ptr(),
                step,
                strip.base.len(),
                strip.base_flat,
                strip.lane_stride,
                lanes,
                view.cells_ptr(),
                self.env.0,
                vals.as_mut_ptr(),
                fails.as_mut_ptr(),
            )
        };
        for ((slot, &v), &f) in out.iter_mut().zip(&vals).zip(&fails).take(lanes) {
            *slot = if f >= 0 {
                CellOutcome::FailAtom(u32::try_from(f).unwrap_or(u32::MAX))
            } else {
                CellOutcome::Ok(v)
            };
        }
    }
}

impl AffineCellKernel for CabiAffineKernel {
    fn eval_cell(
        &self,
        coords: &[usize],
        flat: usize,
        view: &AffineGridView<'_>,
    ) -> CellOutcome<i64> {
        let strip = AffineStrip {
            wave: 0,
            base: coords,
            step: &[],
            base_flat: flat,
            lane_stride: 0,
            lanes: 1,
        };
        let mut out = [CellOutcome::Ok(0)];
        self.call(&strip, std::ptr::null(), view, &mut out);
        out[0]
    }

    fn eval_strip(
        &self,
        strip: &AffineStrip<'_>,
        view: &AffineGridView<'_>,
        out: &mut [CellOutcome<i64>],
    ) {
        self.call(strip, strip.step.as_ptr(), view, out);
    }
}

/// Decodes `zed_rt_wf_affine_nd_run` flags into an [`AffineTilePolicy`].
fn affine_policy_from_flags(workers: usize, flags: u64) -> AffineTilePolicy {
    let simd = match (flags >> 8) & 0xFF {
        2 => AffineSimdTarget::I64X2,
        8 => AffineSimdTarget::AVX2_I32X8,
        _ => AffineSimdTarget::I32X4,
    };
    let mut policy = AffineTilePolicy::for_threads(workers).with_simd(simd);
    policy.no_threads = flags & WF_AFFINE_FLAG_NO_THREADS != 0;
    if flags & WF_AFFINE_FLAG_SIMD == 0 {
        policy.exec = AffineExecMode::Scalar;
    }
    let quantum = ((flags >> 16) & 0xFFFF_FFFF) as usize;
    if quantum != 0 {
        policy.min_work_quantum = quantum;
    }
    policy
}

/// Executes a general `d`-D tiled integer-affine hyperplane wavefront (unimodular-skewed
/// tiles in parallel over the heartbeat scheduler, `W`-wide SIMD strips across every
/// hyperplane) and copies the row-major grid into `grid_ptr[0..grid_len]`, returning
/// `-1` on success, `atom_id >= 0` on the deterministic minimum-`(w, flat)` cell
/// failure, or `-2` on error.
///
/// `flags`: bit `0` = SIMD strips (else scalar cells), bit `1` = `--no-threads`,
/// bits `8..16` = strip width `W in {2, 4, 8}` (other values select `4`), bits
/// `16..48` = parallel work quantum override (`0` keeps the default `65_536`).
///
/// # Safety
/// All slice pointers must be valid, aligned, and non-aliasing (`deps_ptr` holds
/// `dep_count * dims_len` entries, `grid_len == prod(dims)`); `strip_fn` must be
/// thread-safe when `workers != 1`.
#[expect(
    unsafe_code,
    reason = "C-ABI d-D affine tiled wavefront driver invoking WavefrontAffineStripCb"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_wf_affine_nd_run(
    dims_ptr: *const usize,
    dims_len: usize,
    normal_ptr: *const i64,
    deps_ptr: *const i32,
    dep_count: usize,
    grid_ptr: *mut i64,
    grid_len: usize,
    workers: usize,
    flags: u64,
    strip_fn: WavefrontAffineStripCb,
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
    let dep_slices: Vec<&[i32]> = deps_flat.chunks(dims_len.max(1)).collect();
    let Ok(spec) = AffineWavefrontSpec::new(dims, normal, &dep_slices) else {
        return -2;
    };
    if grid_len != spec.volume() {
        return -2;
    }
    // SAFETY: Caller supplies valid aligned mutable `grid_ptr` of length `grid_len`.
    let Some(grid) = (unsafe { slice_from_raw_mut(grid_ptr, grid_len) }) else {
        return -2;
    };
    let Ok(plan) = AffineTilePlan::build(&spec, &affine_policy_from_flags(workers, flags)) else {
        return -2;
    };
    let kernel = CabiAffineKernel {
        cb: strip_fn,
        env: SyncEnvPtr(env_ptr),
    };
    let eff = if plan.mode() == AffineDispatchMode::ParallelTiled {
        plan.workers()
    } else {
        1
    };
    let run = with_optional_sched(eff, |sched| plan.run(sched, &kernel));
    match run {
        Ok(Ok(out)) => {
            grid.copy_from_slice(&out.grid);
            -1
        }
        Ok(Err(e)) => map_wavefront_result(Err(e), fail_wave_out, fail_cell_out),
        Err(code) => code,
    }
}
