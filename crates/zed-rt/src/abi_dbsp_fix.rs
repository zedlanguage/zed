//! Safe-delegating C-ABI (`extern "C"`) entrypoints for scoped `EnterScope` /
//! `LeaveScope` wave tracking, `Delta(C) > 0` graph validation, and 2D DBSP
//! nested fixpoint execution (`R5-03/ddg-rt-wave`, `design/03-05 §§5.1–5.3`).

use crate::abi::{ctx_mut, ctx_ref, slice_from_raw};
use crate::abi_dbsp_ops::DbspSlot;
use crate::abi_dbsp_state::{NestedReachHandle, WaveScopeState, validate_scoped_graph_edges};
use crate::stack::RtContext;

/// Creates a scoped wave handle initialized at root `(epoch)` (`0` on null `ctx`).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI WaveScope constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_wave_new(ctx: *mut RtContext, epoch: u64) -> u64 {
    // SAFETY: Caller supplies exclusively borrowed `RtContext` or null.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return 0;
    };
    c.dbsp_mut()
        .insert(DbspSlot::WaveScope(WaveScopeState::new(epoch)))
}

/// Enters a nested wave scope (`depth -> depth + 1`, `0` = ok, `-1` = invalid handle).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI WaveScope EnterScope")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_wave_enter_scope(
    ctx: *mut RtContext,
    wave_handle: u64,
    inner: u64,
) -> i32 {
    // SAFETY: Caller supplies exclusively borrowed `RtContext` or null.
    unsafe { ctx_mut(ctx) }
        .and_then(|c| match c.dbsp_mut().get_mut(wave_handle)? {
            DbspSlot::WaveScope(w) => {
                w.enter_scope(inner);
                Some(0)
            }
            _ => None,
        })
        .unwrap_or(-1)
}

/// Exits the innermost wave scope (`depth -> depth - 1`, `0` = ok, `-1` = root or invalid handle).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI WaveScope LeaveScope")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_wave_leave_scope(
    ctx: *mut RtContext,
    wave_handle: u64,
) -> i32 {
    // SAFETY: Caller supplies exclusively borrowed `RtContext` or null.
    unsafe { ctx_mut(ctx) }
        .and_then(|c| match c.dbsp_mut().get_mut(wave_handle)? {
            DbspSlot::WaveScope(w) => Some(if w.leave_scope().is_ok() { 0 } else { -1 }),
            _ => None,
        })
        .unwrap_or(-1)
}

/// Advances the innermost wave coordinate by `delta` (`0` = ok, `-1` = invalid/overflow).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI WaveScope coordinate advance")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_wave_advance(
    ctx: *mut RtContext,
    wave_handle: u64,
    delta: u64,
) -> i32 {
    // SAFETY: Caller supplies exclusively borrowed `RtContext` or null.
    unsafe { ctx_mut(ctx) }
        .and_then(|c| match c.dbsp_mut().get_mut(wave_handle)? {
            DbspSlot::WaveScope(w) => Some(if w.advance(delta).is_ok() { 0 } else { -1 }),
            _ => None,
        })
        .unwrap_or(-1)
}

/// Returns total coordinate depth (`1 + inner_coords.len()`) of `wave_handle` (`-1` if invalid).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI WaveScope depth query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_wave_depth(ctx: *const RtContext, wave_handle: u64) -> i64 {
    // SAFETY: Caller supplies valid live `RtContext` or null.
    unsafe { ctx_ref(ctx) }
        .and_then(|c| c.dbsp_ref())
        .and_then(|r| match r.get(wave_handle)? {
            DbspSlot::WaveScope(w) => i64::try_from(w.stamp.depth()).ok(),
            _ => None,
        })
        .unwrap_or(-1)
}

/// Validates a scoped streaming operator graph against `EnterScope`/`LeaveScope` depth
/// rules and strict `Delta(C) > 0` cycle positivity (`0` = valid, `-1` = rejected fail-closed).
///
/// # Safety
/// When `node_count > 0`, `node_depths` must point to `node_count` readable `usize` values;
/// when `edge_count > 0`, all five edge arrays must each point to `edge_count` readable entries.
#[expect(
    unsafe_code,
    reason = "C-ABI ScopedPathGraph Delta(C) > 0 cycle validator"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_wave_validate_graph(
    node_depths: *const usize,
    node_count: usize,
    edges_from: *const usize,
    edges_to: *const usize,
    edge_kinds: *const u8,
    edge_levels: *const usize,
    edge_deltas: *const u64,
    edge_count: usize,
) -> i32 {
    // SAFETY: Caller supplies readable aligned slices matching `node_count` and `edge_count`.
    let (Some(depths), Some(froms), Some(tos), Some(kinds), Some(levels), Some(deltas)) = (
        unsafe { slice_from_raw(node_depths, node_count) },
        unsafe { slice_from_raw(edges_from, edge_count) },
        unsafe { slice_from_raw(edges_to, edge_count) },
        unsafe { slice_from_raw(edge_kinds, edge_count) },
        unsafe { slice_from_raw(edge_levels, edge_count) },
        unsafe { slice_from_raw(edge_deltas, edge_count) },
    ) else {
        return -1;
    };
    if validate_scoped_graph_edges(depths, froms, tos, kinds, levels, deltas).is_ok() {
        0
    } else {
        -1
    }
}

/// Creates a witnessed 2D DBSP `NestedFixRunner` handle over static directed edges in
/// `edges_handle` with explicit `@fuel(max_steps)` (`0` on invalid handle or `max_steps == 0`).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI NestedFixRunner constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_fix_new(
    ctx: *mut RtContext,
    edges_handle: u64,
    max_steps: usize,
) -> u64 {
    // SAFETY: Caller supplies exclusively borrowed `RtContext` or null.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return 0;
    };
    let reg = c.dbsp_mut();
    let Some(edges) = reg.zset(edges_handle) else {
        return 0;
    };
    let Ok(runner) = NestedReachHandle::new(edges, max_steps) else {
        return 0;
    };
    reg.insert(DbspSlot::NestedFix(runner))
}

/// Steps `fix_handle` at outer wave `epoch` with `seed_delta_handle`, returning a fresh `ZSet`
/// handle for the exact 2D DBSP distinct output delta (`0` on error or fuel exhaustion).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `out_iters` must be null or writable and aligned.
#[expect(unsafe_code, reason = "C-ABI NestedFixRunner incremental wave step")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_fix_step_reach(
    ctx: *mut RtContext,
    fix_handle: u64,
    epoch: u64,
    seed_delta_handle: u64,
    out_iters: *mut usize,
) -> u64 {
    // SAFETY: Caller supplies exclusively borrowed `ctx` and optional writable `out_iters`.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return 0;
    };
    let reg = c.dbsp_mut();
    let Some((DbspSlot::NestedFix(runner), DbspSlot::ZSet(seed_delta))) =
        reg.get_pair_mut(fix_handle, seed_delta_handle)
    else {
        return 0;
    };
    let Ok((delta_out, iters)) = runner.step(epoch, seed_delta) else {
        return 0;
    };
    if out_iters.is_aligned() {
        // SAFETY: Caller guarantees non-null aligned `out_iters` is writable.
        if let Some(dst) = unsafe { out_iters.as_mut() } {
            *dst = iters;
        }
    }
    reg.insert(DbspSlot::ZSet(delta_out))
}
