//! Narrow C-ABI (`extern "C"`) entrypoints for the capability-gated hardware
//! PMU and heap-allocation port (`R8-00/pmu-port`).
//!
//! All six symbols enforce [`crate::PortCaps::pmu`] (failing closed with
//! `#pmuUnavailable` when denied or absent) and preserve zero heap allocations
//! during measurement (`start`, `stop_read`, `close`, `heap_alloc_bytes`,
//! `heap_live_objects`).

use crate::abi::{ctx_mut, ctx_ref};
use crate::pmu_port::PmuError;
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

#[inline]
fn require_pmu_cap(ctx: &RtContext) -> Result<(), Word> {
    if ctx.has_pmu_cap() {
        Ok(())
    } else {
        Err(Word::atom(builtin_atom::PMU_UNAVAILABLE))
    }
}

#[inline]
fn u64_to_int_word(val: u64) -> Word {
    i64::try_from(val).map_or_else(|_| Word::atom(builtin_atom::INT_OVERFLOW), Word::int)
}

/// Opens a Linux `PERF_TYPE_HARDWARE / PERF_COUNT_HW_INSTRUCTIONS` counter
/// (`exclude_kernel = 1`, `TOTAL_TIME_ENABLED | TOTAL_TIME_RUNNING`) on `ctx`.
///
/// Returns an inline positive `Word::int(handle)` on success, `#pmuUnavailable`
/// on capability denial / unsupported platform / kernel denial, or `#typeMismatch`
/// if `ctx` is null.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI PMU counter open entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmu_open(ctx: *mut RtContext) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = require_pmu_cap(c) {
        return atom;
    }
    match c.pmu.open() {
        Ok(handle) => Word::int(handle),
        Err(err) => err.to_atom(),
    }
}

/// Resets and enables the hardware PMU counter `handle` (`O(1)`, zero heap alloc).
///
/// Returns `Word::unit()` on success, `#pmuUnavailable` on capability denial or
/// invalid/closed handle, or `#typeMismatch` on null `ctx` or non-integer `handle`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI PMU counter start entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmu_start(ctx: *mut RtContext, handle: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let Some(h) = handle.as_int() else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = require_pmu_cap(c) {
        return atom;
    }
    match c.pmu.start(h) {
        Ok(()) => Word::unit(),
        Err(err) => err.to_atom(),
    }
}

/// Disables `handle`, reads `(count, time_enabled, time_running)`, and validates
/// zero multiplexing (`time_running > 0 && time_running == time_enabled`) in `O(1)`
/// with zero heap allocations.
///
/// Returns `Word::int(count)` on success, `#pmuMultiplexed` whenever
/// `time_running == 0 || time_running != time_enabled`, `#pmuUnavailable` on
/// capability denial / invalid handle / I/O failure, or `#typeMismatch` on null
/// `ctx` or non-integer `handle`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI PMU counter stop-and-read entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmu_stop_read(ctx: *mut RtContext, handle: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let Some(h) = handle.as_int() else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = require_pmu_cap(c) {
        return atom;
    }
    match c.pmu.stop_read(h) {
        Ok(reading) => u64_to_int_word(reading.count),
        Err(err) => err.to_atom(),
    }
}

/// Closes `handle` idempotently, releasing its kernel FD immediately with zero leaks.
///
/// Double-closing a previously valid handle returns `Word::unit()`; invalid or
/// never-opened handles fail closed with `#pmuUnavailable`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI PMU counter close entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmu_close(ctx: *mut RtContext, handle: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let Some(h) = handle.as_int() else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = require_pmu_cap(c) {
        return atom;
    }
    match c.pmu.close(h) {
        Ok(()) => Word::unit(),
        Err(err) => err.to_atom(),
    }
}

/// Returns cumulative allocated heap bytes on `ctx` as `Word::int(bytes)` (`O(1)`,
/// zero heap allocation), failing closed with `#pmuUnavailable` when `PortCaps::pmu`
/// is not granted.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI cumulative heap-bytes query entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_heap_alloc_bytes(ctx: *const RtContext) -> Word {
    // SAFETY: Forwarded to `ctx_ref` with caller's shared context precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match require_pmu_cap(c) {
        Ok(()) => u64_to_int_word(c.heap.total_alloc_bytes()),
        Err(atom) => atom,
    }
}

/// Returns `ctx.heap.live_objects()` as `Word::int(count)` (`O(1)`, zero heap
/// allocation), failing closed with `#pmuUnavailable` when `PortCaps::pmu` is
/// not granted.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI live heap-objects query entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_heap_live_objects(ctx: *const RtContext) -> Word {
    // SAFETY: Forwarded to `ctx_ref` with caller's shared context precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match require_pmu_cap(c) {
        Ok(()) => u64_to_int_word(c.heap.live_objects()),
        Err(atom) => atom,
    }
}

/// Maps any [`PmuError`] into its canonical runtime failure atom (re-exported helper).
#[must_use]
pub const fn pmu_error_atom(err: PmuError) -> Word {
    err.to_atom()
}
