//! Safe-delegating C-ABI (`extern "C"`) entrypoints for long-lived multi-output
//! DBSP plan handles with atomic two-phase prepare / commit / rollback
//! (`ZedPL/zedc#7`) and simultaneous seed + edge `nested_fix` waves
//! (`ZedPL/zedc#8`).
//!
//! Plans are decoded from the flat record spec of [`crate::dbsp::decode_plan_spec`] and
//! live in the per-context generational DBSP handle table, so compiled Zed
//! programs retain operator state and indexes across calls.

use crate::abi::{ctx_mut, ctx_ref, slice_from_raw};
use crate::abi_dbsp_ops::{DbspRegistry, DbspSlot};
use crate::dbsp::{DbspPlanHandle, InputPort, OutputPort};
use crate::dbsp_plan_spec::decode_plan_spec;
use crate::stack::RtContext;
use crate::zset::ZBatch;

/// Borrows the `ZSet` addressed by `handle`, treating handle `0` as the empty delta.
fn batch_or_empty(reg: &DbspRegistry, handle: u64) -> Option<ZBatch<i64, i64>> {
    if handle == 0 {
        Some(ZBatch::empty())
    } else {
        reg.zset(handle).cloned()
    }
}

fn plan_mut(reg: &mut DbspRegistry, handle: u64) -> Option<&mut DbspPlanHandle> {
    match reg.get_mut(handle)? {
        DbspSlot::Plan(p) => Some(p),
        _ => None,
    }
}

/// Steps `fix_handle` at outer wave `epoch` applying seed delta `seed_delta_handle` and
/// edge delta `edge_delta_handle` simultaneously (handle `0` = empty delta), returning a
/// fresh `ZSet` handle with the consolidated reachable-set delta (`0` on any error, in
/// which case edges and traces are unmodified).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `out_iters` must be null or writable and aligned.
#[expect(
    unsafe_code,
    reason = "C-ABI simultaneous seed and edge nested fix wave"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_fix_step_reach_edges(
    ctx: *mut RtContext,
    fix_handle: u64,
    epoch: u64,
    seed_delta_handle: u64,
    edge_delta_handle: u64,
    out_iters: *mut usize,
) -> u64 {
    // SAFETY: Caller supplies exclusively borrowed `ctx` or null.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return 0;
    };
    let reg = c.dbsp_mut();
    let (Some(seed), Some(edge)) = (
        batch_or_empty(reg, seed_delta_handle),
        batch_or_empty(reg, edge_delta_handle),
    ) else {
        return 0;
    };
    let Some(DbspSlot::NestedFix(runner)) = reg.get_mut(fix_handle) else {
        return 0;
    };
    let Ok((delta_out, iters)) = runner.step_with_edges(epoch, &seed, &edge) else {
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

/// Decodes `spec_len` flat plan-spec words and instantiates a long-lived plan handle
/// (`0` on null `ctx`, unreadable spec, or invalid plan).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; when `spec_len > 0`, `spec` must point to
/// `spec_len` readable aligned `i64` values.
#[expect(unsafe_code, reason = "C-ABI DBSP plan handle constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_plan_new(
    ctx: *mut RtContext,
    spec: *const i64,
    spec_len: usize,
) -> u64 {
    // SAFETY: Caller supplies exclusively borrowed `ctx` or null.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return 0;
    };
    // SAFETY: Caller supplies `spec_len` readable aligned words at `spec`.
    let Some(words) = (unsafe { slice_from_raw(spec, spec_len) }) else {
        return 0;
    };
    let Ok(handle) = decode_plan_spec(words).and_then(|plan| plan.instantiate()) else {
        return 0;
    };
    c.dbsp_mut().insert(DbspSlot::Plan(Box::new(handle)))
}

/// Accumulates `ZSet` `delta_handle` into input `port` of the plan's open epoch
/// (`0` = ok, `-1` = invalid handle/port, phase violation, or overflow).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI DBSP plan input staging")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_plan_stage(
    ctx: *mut RtContext,
    plan_handle: u64,
    port: u32,
    delta_handle: u64,
) -> i32 {
    // SAFETY: Caller supplies exclusively borrowed `ctx` or null.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return -1;
    };
    let reg = c.dbsp_mut();
    let Some(delta) = batch_or_empty(reg, delta_handle) else {
        return -1;
    };
    let Some(plan) = plan_mut(reg, plan_handle) else {
        return -1;
    };
    if plan.stage_port(InputPort(port), &delta).is_ok() {
        0
    } else {
        -1
    }
}

/// Phase-1 evaluation of the open epoch (`0` = prepared, `-1` = failed and fully rolled back).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI DBSP plan prepare")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_plan_prepare(ctx: *mut RtContext, plan_handle: u64) -> i32 {
    // SAFETY: Caller supplies exclusively borrowed `ctx` or null.
    unsafe { ctx_mut(ctx) }
        .and_then(|c| plan_mut(c.dbsp_mut(), plan_handle))
        .and_then(|p| p.prepare().ok().map(|_| 0))
        .unwrap_or(-1)
}

/// Phase-2 atomic publish of the prepared step (`0` = committed, `-1` = not prepared/invalid).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI DBSP plan commit")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_plan_commit(ctx: *mut RtContext, plan_handle: u64) -> i32 {
    // SAFETY: Caller supplies exclusively borrowed `ctx` or null.
    unsafe { ctx_mut(ctx) }
        .and_then(|c| plan_mut(c.dbsp_mut(), plan_handle))
        .and_then(|p| p.commit().ok().map(|_| 0))
        .unwrap_or(-1)
}

/// Discards staged state and pending inputs (`0` = rolled back, `-1` = invalid handle).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI DBSP plan rollback")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_plan_rollback(ctx: *mut RtContext, plan_handle: u64) -> i32 {
    // SAFETY: Caller supplies exclusively borrowed `ctx` or null.
    unsafe { ctx_mut(ctx) }
        .and_then(|c| plan_mut(c.dbsp_mut(), plan_handle))
        .map(|p| {
            p.rollback();
            0
        })
        .unwrap_or(-1)
}

/// Returns a fresh `ZSet` handle holding output `port`'s delta from the last prepared or
/// committed step (`0` on invalid handle or port).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI DBSP plan output delta read")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_plan_output(
    ctx: *mut RtContext,
    plan_handle: u64,
    port: u32,
) -> u64 {
    // SAFETY: Caller supplies exclusively borrowed `ctx` or null.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return 0;
    };
    let reg = c.dbsp_mut();
    let Some(plan) = plan_mut(reg, plan_handle) else {
        return 0;
    };
    let Some(delta) = plan.outputs().get(OutputPort(port)).cloned() else {
        return 0;
    };
    reg.insert(DbspSlot::ZSet(delta))
}

/// Returns the number of committed epochs of `plan_handle` (`-1` if invalid).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI DBSP plan epoch query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_plan_epoch(ctx: *const RtContext, plan_handle: u64) -> i64 {
    // SAFETY: Caller supplies valid live `RtContext` or null.
    unsafe { ctx_ref(ctx) }
        .and_then(|c| c.dbsp_ref())
        .and_then(|r| match r.get(plan_handle)? {
            DbspSlot::Plan(p) => i64::try_from(p.epoch()).ok(),
            _ => None,
        })
        .unwrap_or(-1)
}
