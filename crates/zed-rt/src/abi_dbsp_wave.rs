//! Safe-delegating C-ABI (`extern "C"`) entrypoints for bounded DBSP `Z^-1`
//! delay, integrate (`I`), differentiate (`D`), tumbling/sliding `.window(...)`,
//! scoped `EnterScope`/`LeaveScope` wave tracking, `Delta(C) > 0` graph
//! validation, and 2D nested fixpoints (`R5-02a/delay-op`, `R5-03/ddg-rt-wave`).

use crate::abi::{ctx_mut, ctx_ref};
use crate::abi_dbsp_ops::{DbspRegistry, DbspSlot, decode_late_policy};
use crate::abi_dbsp_state::SlidingWindowState;
use crate::dbsp::{TumblingWindow, ZDelay, ZDifferentiator, ZIntegrator};
use crate::stack::RtContext;

#[expect(
    unsafe_code,
    reason = "shared C-ABI handle slot allocator for valid ctx"
)]
unsafe fn alloc_slot(ctx: *mut RtContext, make: impl FnOnce() -> Option<DbspSlot>) -> u64 {
    // SAFETY: Caller passes null or an exclusively borrowed live `RtContext`.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return 0;
    };
    make().map_or(0, |slot| c.dbsp_mut().insert(slot))
}

#[expect(unsafe_code, reason = "shared C-ABI read-only DbspRegistry query")]
unsafe fn with_reg<R>(
    ctx: *const RtContext,
    default: R,
    f: impl FnOnce(&DbspRegistry) -> Option<R>,
) -> R {
    // SAFETY: Caller passes null or a valid live `RtContext`.
    unsafe { ctx_ref(ctx) }
        .and_then(|c| c.dbsp_ref())
        .and_then(f)
        .unwrap_or(default)
}

/// Creates a bounded `Z^{-depth}` delay handle (`depth >= 1`; returns `0` if `depth == 0`).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI bounded ZDelay constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_delay_new(ctx: *mut RtContext, depth: usize) -> u64 {
    // SAFETY: Forwarded with caller's `RtContext` precondition.
    unsafe { alloc_slot(ctx, || ZDelay::new(depth).ok().map(DbspSlot::Delay)) }
}

/// Steps `delay_handle` with `batch_handle`, returning a new `ZSet` handle for `s[t - k]` (`0` on error).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI bounded ZDelay wave step")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_delay_step(
    ctx: *mut RtContext,
    delay_handle: u64,
    batch_handle: u64,
) -> u64 {
    // SAFETY: Caller supplies exclusively borrowed `RtContext` or null.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return 0;
    };
    let reg = c.dbsp_mut();
    let Some((DbspSlot::Delay(delay), DbspSlot::ZSet(batch))) =
        reg.get_pair_mut(delay_handle, batch_handle)
    else {
        return 0;
    };
    let out = delay.step(batch.clone());
    reg.insert(DbspSlot::ZSet(out))
}

/// Creates an empty persistent PAM-backed DBSP integrator `I` handle (`0` on null `ctx`).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI persistent ZIntegrator constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_integrator_new(ctx: *mut RtContext) -> u64 {
    // SAFETY: Forwarded with caller's `RtContext` precondition.
    unsafe { alloc_slot(ctx, || Some(DbspSlot::Integrator(ZIntegrator::new()))) }
}

/// Integrates `delta_handle` into `int_handle` in `O(|Delta| log n)` (`0` = ok, `-1` = invalid,
/// `-2` = overflow/OOM). Empty deltas short-circuit in **`O(1)` with zero heap allocations**.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI persistent ZIntegrator incremental step")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_integrator_step(
    ctx: *mut RtContext,
    int_handle: u64,
    delta_handle: u64,
) -> i32 {
    // SAFETY: Caller supplies exclusively borrowed `RtContext` or null.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return -1;
    };
    let Some((DbspSlot::Integrator(integ), DbspSlot::ZSet(delta))) =
        c.dbsp_mut().get_pair_mut(int_handle, delta_handle)
    else {
        return -1;
    };
    if delta.is_empty() {
        return 0;
    }
    match integ.step(delta) {
        Ok(()) => 0,
        Err(_) => -2,
    }
}

/// Returns the number of distinct non-zero entries in `int_handle` (`-1` if invalid).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI ZIntegrator cardinality query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_integrator_len(ctx: *const RtContext, int_handle: u64) -> i64 {
    // SAFETY: Forwarded with caller's `RtContext` precondition.
    unsafe {
        with_reg(ctx, -1, |r| match r.get(int_handle)? {
            DbspSlot::Integrator(i) => i64::try_from(i.state().len()).ok(),
            _ => None,
        })
    }
}

/// Looks up `(key, val)` weight in `int_handle` in `O(log n)` zero-alloc (`0` if absent/invalid).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI ZIntegrator weight lookup")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_integrator_weight_of(
    ctx: *const RtContext,
    int_handle: u64,
    key: i64,
    val: i64,
) -> i64 {
    // SAFETY: Forwarded with caller's `RtContext` precondition.
    unsafe {
        with_reg(ctx, 0, |r| match r.get(int_handle)? {
            DbspSlot::Integrator(i) => Some(i.state().weight_of(&key, &val)),
            _ => None,
        })
    }
}

/// Creates a DBSP stream differentiator `D` handle (`0` on null `ctx`).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI ZDifferentiator constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_differentiator_new(ctx: *mut RtContext) -> u64 {
    // SAFETY: Forwarded with caller's `RtContext` precondition.
    unsafe {
        alloc_slot(ctx, || {
            Some(DbspSlot::Differentiator(ZDifferentiator::new()))
        })
    }
}

/// Steps `diff_handle` with snapshot `batch_handle`, returning a fresh `ZSet` delta (`0` on error).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI ZDifferentiator wave step")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_differentiator_step(
    ctx: *mut RtContext,
    diff_handle: u64,
    batch_handle: u64,
) -> u64 {
    // SAFETY: Caller supplies exclusively borrowed `RtContext` or null.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return 0;
    };
    let reg = c.dbsp_mut();
    let Some((DbspSlot::Differentiator(diff), DbspSlot::ZSet(batch))) =
        reg.get_pair_mut(diff_handle, batch_handle)
    else {
        return 0;
    };
    let Ok(delta) = diff.step(batch.clone()) else {
        return 0;
    };
    reg.insert(DbspSlot::ZSet(delta))
}

/// Creates a tumbling window handle (`width > 0`, `allowed_lateness >= 0`, `late_policy in 0..=3`).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI TumblingWindow constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_window_new(
    ctx: *mut RtContext,
    width: i64,
    allowed_lateness: i64,
    late_policy: u8,
) -> u64 {
    // SAFETY: Forwarded with caller's `RtContext` precondition.
    unsafe {
        alloc_slot(ctx, || {
            let p = decode_late_policy(late_policy)?;
            TumblingWindow::new(width, allowed_lateness, p)
                .ok()
                .map(DbspSlot::TumblingWindow)
        })
    }
}

#[expect(
    unsafe_code,
    reason = "writing count into optional aligned caller-owned C-ABI out-pointer"
)]
unsafe fn write_usize(out: *mut usize, val: usize) {
    if out.is_aligned() {
        // SAFETY: Caller guarantees non-null aligned `out` is writable.
        if let Some(dst) = unsafe { out.as_mut() } {
            *dst = val;
        }
    }
}

/// Pushes `(event_time, key, val, weight)` into a tumbling window (`0` = ok, `-1` = invalid, `-2` = err).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `out_closed` must be null or writable and aligned.
#[expect(unsafe_code, reason = "C-ABI TumblingWindow push")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_window_push(
    ctx: *mut RtContext,
    win_handle: u64,
    event_time: i64,
    key: i64,
    val: i64,
    weight: i64,
    out_closed: *mut usize,
) -> i32 {
    // SAFETY: Caller supplies exclusively borrowed `ctx` and optional writable `out_closed`.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return -1;
    };
    let Some(DbspSlot::TumblingWindow(win)) = c.dbsp_mut().get_mut(win_handle) else {
        return -1;
    };
    match win.push(event_time, key, val, weight) {
        Ok(outcome) => {
            // SAFETY: Caller guarantees non-null `out_closed` is writable and aligned.
            unsafe { write_usize(out_closed, outcome.closed.len()) };
            0
        }
        Err(_) => -2,
    }
}

/// Returns active open window count for a tumbling or sliding window handle (`-1` if invalid).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI window active count query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_window_active(ctx: *const RtContext, win_handle: u64) -> i64 {
    // SAFETY: Forwarded with caller's `RtContext` precondition.
    unsafe {
        with_reg(ctx, -1, |r| match r.get(win_handle)? {
            DbspSlot::TumblingWindow(w) => i64::try_from(w.active_windows()).ok(),
            DbspSlot::SlidingWindow(w) => i64::try_from(w.active_windows()).ok(),
            _ => None,
        })
    }
}

/// Creates a bounded sliding window handle (`width > 0`, `slide > 0`; `0` on invalid config).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI SlidingWindow constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_sliding_window_new(
    ctx: *mut RtContext,
    width: i64,
    slide: i64,
) -> u64 {
    // SAFETY: Forwarded with caller's `RtContext` precondition.
    unsafe {
        alloc_slot(ctx, || {
            SlidingWindowState::new(width, slide)
                .ok()
                .map(DbspSlot::SlidingWindow)
        })
    }
}

/// Pushes `(event_time, key, val, weight)` into a sliding window (`0` = ok, `-1` = invalid, `-2` = err).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `out_closed` must be null or writable and aligned.
#[expect(unsafe_code, reason = "C-ABI SlidingWindow push")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_sliding_window_push(
    ctx: *mut RtContext,
    win_handle: u64,
    event_time: i64,
    key: i64,
    val: i64,
    weight: i64,
    out_closed: *mut usize,
) -> i32 {
    // SAFETY: Caller supplies exclusively borrowed `ctx` and optional writable `out_closed`.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return -1;
    };
    let Some(DbspSlot::SlidingWindow(win)) = c.dbsp_mut().get_mut(win_handle) else {
        return -1;
    };
    match win.push(event_time, key, val, weight) {
        Ok(closed) => {
            // SAFETY: Caller guarantees non-null `out_closed` is writable and aligned.
            unsafe { write_usize(out_closed, closed.len()) };
            0
        }
        Err(_) => -2,
    }
}
