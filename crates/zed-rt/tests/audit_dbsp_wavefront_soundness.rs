//! Regression tests for pre-v0.0.1 adversarial audit findings in `zed-rt` DBSP
//! and affine/stencil wavefront subsystems.

use zed_rt::abi_dbsp::{
    zed_rt_dbsp_handle_free, zed_rt_zset_count, zed_rt_zset_insert, zed_rt_zset_new,
};
use zed_rt::abi_dbsp_fix::{zed_rt_dbsp_fix_new, zed_rt_dbsp_fix_step_reach};
use zed_rt::abi_dbsp_plan::zed_rt_dbsp_fix_step_reach_edges;
use zed_rt::abi_dbsp_state::SlidingWindowState;
use zed_rt::abi_dbsp_wave::{
    zed_rt_dbsp_sliding_window_new, zed_rt_dbsp_sliding_window_push, zed_rt_dbsp_window_new,
    zed_rt_dbsp_window_push,
};
use zed_rt::abi_gen_wave::{zed_rt_wavefront_stencil_1d_run, zed_rt_wf_affine_nd_run};
use zed_rt::dbsp::DbspError;
use zed_rt::wavefront::WavefrontError;
use zed_rt::zset::ZSetError;
use zed_rt::{
    AffineCellKernel, AffineGridView, AffineTilePlan, AffineTilePolicy, AffineWavefrontSpec,
    CellOutcome, RtContext,
};

#[test]
fn sliding_window_push_is_atomic_on_weight_overflow() {
    // Seed [0, 10) with weight (i64::MAX - 1) and [5, 15) with weight i64::MAX:
    //   t = 4, weight = -1  -> [-5, 5): -1, [0, 10): -1
    //   t = 6, weight = MAX -> closes [-5, 5); [0, 10): MAX - 1, [5, 15): MAX
    let mut win = SlidingWindowState::new(10, 5).expect("valid sliding window");
    assert!(win.push(4, 1, 1, -1).expect("seed t=4").is_empty());
    let closed = win
        .push(6, 1, 1, i64::MAX)
        .expect("fill [5,15) to i64::MAX and [0,10) to i64::MAX-1");
    assert_eq!(closed.len(), 1);
    // Push t = 9, weight = 1: [0, 10) would succeed (MAX - 1 + 1 = MAX),
    // while [5, 15) MUST overflow (MAX + 1).
    let err = win
        .push(9, 1, 1, 1)
        .expect_err("second window must overflow");
    assert_eq!(err, DbspError::ZSet(ZSetError::WeightOverflow));
    // Strong exception safety: [0, 10) must remain unchanged at i64::MAX - 1.
    let remaining = win.finish();
    assert_eq!(remaining.len(), 2);
    assert_eq!(remaining[0].start, 0);
    assert_eq!(remaining[0].entries.weight_of(&1, &1), i64::MAX - 1);
    assert_eq!(remaining[1].start, 5);
    assert_eq!(remaining[1].entries.weight_of(&1, &1), i64::MAX);
}

#[test]
fn sliding_window_push_classifies_overflow_before_lateness_and_zero_weight() {
    let mut win = SlidingWindowState::new(10, 5).expect("valid sliding window");
    // Zero-weight push at i64::MAX must still fail closed with WindowTimeOverflow.
    assert_eq!(
        win.push(i64::MAX, 1, 1, 0),
        Err(DbspError::WindowTimeOverflow)
    );
    // Advance watermark near i64::MAX, then overflow last_start + width.
    let _ = win
        .push(i64::MAX - 10, 1, 1, 1)
        .expect("valid high timestamp");
    assert_eq!(
        win.push(i64::MAX, 1, 1, 1),
        Err(DbspError::WindowTimeOverflow)
    );
    // Cancelling weight back to zero cleanly removes the empty open window bucket.
    let mut cancel_win = SlidingWindowState::new(10, 5).expect("valid sliding window");
    assert!(cancel_win.push(0, 1, 1, 5).expect("insert").is_empty());
    assert!(cancel_win.active_windows() > 0);
    assert!(cancel_win.push(0, 1, 1, -5).expect("cancel").is_empty());
    assert_eq!(cancel_win.active_windows(), 0);
}

struct WideWaveKernel {
    fail_at: Option<(usize, usize, usize, u32)>,
}

impl AffineCellKernel for WideWaveKernel {
    fn eval_cell(
        &self,
        coords: &[usize],
        _flat: usize,
        view: &AffineGridView<'_>,
    ) -> CellOutcome<i64> {
        if let Some((fi, fj, fk, atom)) = self.fail_at
            && coords[0] == fi
            && coords[1] == fj
            && coords[2] == fk
        {
            return CellOutcome::FailAtom(atom);
        }
        let base = (coords[0] * 100 + coords[1] * 10 + coords[2] + 1) as i64;
        if coords[2] > 0 {
            let prev = view
                .get(&[coords[0], coords[1], coords[2] - 1])
                .unwrap_or(0);
            CellOutcome::Ok(prev + base)
        } else {
            CellOutcome::Ok(base)
        }
    }
}

#[test]
fn affine_wavefront_wide_wave_span_exceeding_i64_max_does_not_overflow() {
    // normal = [3e18, -2e18, 1], dims = [3, 3, 2], deps = [[0, 0, 1]]:
    //   lag = 1 (ring depth = 2), gcd(3e18, 2e18) = 1e18 (tiny SIMD step [2, 3, 0]),
    //   w_min = -4e18, w_max = +6e18 + 1, so w_max - w_min = 10e18 + 1 > i64::MAX.
    let g: i64 = 1_000_000_000_000_000_000;
    let spec = AffineWavefrontSpec::new(&[3, 3, 2], &[3 * g, -2 * g, 1], &[&[0, 0, 1]])
        .expect("valid spec");
    let (w_min, w_max) = spec.wave_bounds();
    assert!(w_max.checked_sub(w_min).is_none());

    // Frontier ring evaluation exercises RingLayout::slot across the full wide wave span.
    let plan = AffineTilePlan::build(&spec, &AffineTilePolicy::for_threads(1)).expect("valid plan");
    let ring_out = plan
        .run_ring(None, &WideWaveKernel { fail_at: None })
        .expect("frontier ring must not overflow on wide wave span");
    // Corner (2, 2, 1) = (221) + (222) = 443.
    assert_eq!(ring_out.corner, 221 + 222);

    // Trigger FailAtom at (2, 0, 1) where w == w_max so FailState::into_result uses abs_diff.
    let err = plan
        .run(
            None,
            &WideWaveKernel {
                fail_at: Some((2, 0, 1, 42)),
            },
        )
        .expect_err("must propagate fail atom without i64 subtraction overflow");
    assert_eq!(
        err,
        WavefrontError::FailureAtom {
            wave: usize::try_from(w_max.abs_diff(w_min)).expect("fits usize"),
            cell_idx: spec.flat_index(&[2, 0, 1]).expect("valid flat index"),
            atom_id: 42,
        }
    );
}

#[test]
fn stencil_1d_cabi_does_not_overflow_i128_on_extreme_weights_and_values() {
    let weights = [i64::MIN, i64::MIN, i64::MIN];
    let mut buf = [i64::MIN, i64::MIN, i64::MIN];
    #[expect(unsafe_code, reason = "calling C-ABI 1D stencil driver in test")]
    // SAFETY: `weights` has 3 valid `i64`s and `buf` has 3 valid mutable `i64`s.
    let rc = unsafe {
        zed_rt_wavefront_stencil_1d_run(
            buf.len(),
            1,
            weights.as_ptr(),
            1,
            1,
            1,
            buf.as_mut_ptr(),
            1,
        )
    };
    assert_eq!(rc, 0);
    assert_eq!(buf[1], i64::MAX);

    // Exact cancellation: (+2^126) + (-2^126 + 2^63) + 0 = 2^63, divided by 2 == 2^62.
    let cancel_weights = [i64::MIN, i64::MIN, 0];
    let mut cancel_buf = [i64::MIN, i64::MAX, 0];
    #[expect(unsafe_code, reason = "calling C-ABI 1D stencil driver in test")]
    // SAFETY: `cancel_weights` has 3 valid `i64`s and `cancel_buf` has 3 valid mutable `i64`s.
    let rc2 = unsafe {
        zed_rt_wavefront_stencil_1d_run(
            cancel_buf.len(),
            1,
            cancel_weights.as_ptr(),
            2,
            1,
            1,
            cancel_buf.as_mut_ptr(),
            1,
        )
    };
    assert_eq!(rc2, 0);
    assert_eq!(cancel_buf[1], 1_i64 << 62);
}

#[expect(
    unsafe_code,
    reason = "C-ABI affine callback returning > u32::MAX fail atom"
)]
unsafe extern "C" fn high_fail_atom_cb(
    _base_ptr: *const usize,
    _step_ptr: *const i64,
    _dim: usize,
    _base_flat: usize,
    _lane_stride: i64,
    lanes: usize,
    _grid_ptr: *const i64,
    _env_ptr: *const u8,
    vals_out: *mut i64,
    fails_out: *mut i64,
) -> i64 {
    for i in 0..lanes {
        // SAFETY: Caller guarantees `vals_out` and `fails_out` hold `lanes` writable `i64`s.
        unsafe {
            *vals_out.add(i) = 123;
            *fails_out.add(i) = i64::from(u32::MAX) + 7;
        }
    }
    0
}

#[test]
fn affine_cabi_does_not_swallow_fail_atom_above_u32_max() {
    let dims = [2usize, 2usize];
    let normal = [1i64, 1i64];
    let deps = [1i32, 0i32, 0i32, 1i32];
    let mut grid = [0i64; 4];
    let mut fail_wave = 999usize;
    let mut fail_cell = 999usize;
    #[expect(unsafe_code, reason = "calling C-ABI affine wavefront driver in test")]
    // SAFETY: All slice and out pointers are valid, aligned, and non-aliasing.
    let rc = unsafe {
        zed_rt_wf_affine_nd_run(
            dims.as_ptr(),
            dims.len(),
            normal.as_ptr(),
            deps.as_ptr(),
            2,
            grid.as_mut_ptr(),
            grid.len(),
            1,
            0,
            high_fail_atom_cb,
            std::ptr::null(),
            &raw mut fail_wave,
            &raw mut fail_cell,
        )
    };
    assert_eq!(rc, i64::from(u32::MAX));
    assert_eq!(fail_wave, 0);
    assert_eq!(fail_cell, 0);
}

#[test]
fn dbsp_cabi_out_pointers_reject_unaligned_without_ub() {
    let mut ctx = RtContext::new(zed_rt::DEFAULT_STACK_LIMIT);
    let ctx_ptr: *mut RtContext = &raw mut ctx;
    let mut raw_buf = [0xA5u8; 32];
    #[expect(
        unsafe_code,
        reason = "constructing deliberately misaligned non-null pointer"
    )]
    // SAFETY: `raw_buf` has 32 bytes; offset 1 is within the same allocation.
    let unaligned_i64 = unsafe { raw_buf.as_mut_ptr().add(1).cast::<i64>() };
    #[expect(
        unsafe_code,
        reason = "constructing deliberately misaligned non-null pointer"
    )]
    // SAFETY: `raw_buf` has 32 bytes; offset 1 is within the same allocation.
    let unaligned_usize = unsafe { raw_buf.as_mut_ptr().add(1).cast::<usize>() };

    #[expect(
        unsafe_code,
        reason = "calling DBSP C-ABI functions with unaligned out pointers"
    )]
    // SAFETY: `ctx_ptr` is valid and exclusively owned; unaligned out pointers must be ignored/rejected.
    unsafe {
        let z = zed_rt_zset_new(ctx_ptr);
        assert_ne!(z, 0);
        assert_eq!(zed_rt_zset_insert(ctx_ptr, z, 1, 2, 3), 0);
        assert_eq!(zed_rt_zset_count(ctx_ptr, z, unaligned_i64), -1);

        let edges = zed_rt_zset_new(ctx_ptr);
        assert_eq!(zed_rt_zset_insert(ctx_ptr, edges, 1, 2, 1), 0);
        let fix = zed_rt_dbsp_fix_new(ctx_ptr, edges, 16);
        assert_ne!(fix, 0);
        let seed = zed_rt_zset_new(ctx_ptr);
        assert_eq!(zed_rt_zset_insert(ctx_ptr, seed, 1, 1, 1), 0);
        let d1 = zed_rt_dbsp_fix_step_reach(ctx_ptr, fix, 0, seed, unaligned_usize);
        assert_ne!(d1, 0);
        let empty = zed_rt_zset_new(ctx_ptr);
        let d2 = zed_rt_dbsp_fix_step_reach_edges(ctx_ptr, fix, 1, empty, empty, unaligned_usize);
        assert_ne!(d2, 0);

        let win = zed_rt_dbsp_window_new(ctx_ptr, 10, 0, 0);
        assert_ne!(win, 0);
        assert_eq!(
            zed_rt_dbsp_window_push(ctx_ptr, win, 5, 1, 1, 1, unaligned_usize),
            0
        );
        let swin = zed_rt_dbsp_sliding_window_new(ctx_ptr, 10, 5);
        assert_ne!(swin, 0);
        assert_eq!(
            zed_rt_dbsp_sliding_window_push(ctx_ptr, swin, 5, 1, 1, 1, unaligned_usize),
            0
        );

        for h in [d2, d1, empty, seed, fix, edges, z, win, swin] {
            assert_eq!(zed_rt_dbsp_handle_free(ctx_ptr, h), 1);
        }
    }
    // Unaligned buffer must remain completely untouched.
    assert!(raw_buf.iter().all(|&b| b == 0xA5));
}
