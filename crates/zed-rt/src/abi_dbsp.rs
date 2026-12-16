//! Safe-delegating C-ABI (`extern "C"`) entrypoints for universal DBSP
//! evaluation (`zed_rt_dbsp_apply`), handle lifecycle, and `ZSet` operators
//! (`R5-02a/zset`). Temporal/wave/fix entrypoints live in [`crate::abi_dbsp_wave`].

use crate::abi::{ctx_mut, ctx_ref, slice_from_raw};
use crate::abi_dbsp_ops::{
    DbspSlot, eval_zset_filter, eval_zset_map, read_dbsp_word, write_dbsp_word,
};
use crate::abi_dbsp_word::{DbspFail, eval_dbsp_value};
use crate::heap::ObjTag;
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};
use crate::zset::{ZBatch, ZEntry};

pub use crate::abi_dbsp_fix::{
    zed_rt_dbsp_fix_new, zed_rt_dbsp_fix_step_reach, zed_rt_dbsp_wave_advance,
    zed_rt_dbsp_wave_depth, zed_rt_dbsp_wave_enter_scope, zed_rt_dbsp_wave_leave_scope,
    zed_rt_dbsp_wave_new, zed_rt_dbsp_wave_validate_graph,
};
pub use crate::abi_dbsp_plan::{
    zed_rt_dbsp_fix_step_reach_edges, zed_rt_dbsp_plan_commit, zed_rt_dbsp_plan_epoch,
    zed_rt_dbsp_plan_new, zed_rt_dbsp_plan_output, zed_rt_dbsp_plan_prepare,
    zed_rt_dbsp_plan_rollback, zed_rt_dbsp_plan_stage,
};
pub use crate::abi_dbsp_wave::{
    zed_rt_dbsp_delay_new, zed_rt_dbsp_delay_step, zed_rt_dbsp_differentiator_new,
    zed_rt_dbsp_differentiator_step, zed_rt_dbsp_integrator_len, zed_rt_dbsp_integrator_new,
    zed_rt_dbsp_integrator_step, zed_rt_dbsp_integrator_weight_of, zed_rt_dbsp_sliding_window_new,
    zed_rt_dbsp_sliding_window_push, zed_rt_dbsp_window_active, zed_rt_dbsp_window_new,
    zed_rt_dbsp_window_push,
};

/// Lowest reserved internal `ObjTag::AtomPayload` tag (`INTERNAL_RESOURCE_TAG`).
const RESERVED_INTERNAL_ATOM_MIN: u32 = u32::MAX - 5;

/// Universal compiled-Zed C-ABI entrypoint applying one pure DBSP operation to
/// borrowed `(op, a, b, c)` register-half `Word`s (`atoms_lo = invalid | (overflow << 32)`,
/// `atoms_hi = fuel_exhausted | (alloc_failed << 32)`).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; any heap-tagged `(tag, payload)` pair must
/// refer to a live object owned by `ctx`.
#[expect(
    unsafe_code,
    reason = "exporting unmangled C-ABI DBSP operator entrypoint for JIT and AOT"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_apply(
    ctx: *mut RtContext,
    atoms_lo: u64,
    atoms_hi: u64,
    op_tag: u64,
    op_pay: u64,
    a_tag: u64,
    a_pay: u64,
    b_tag: u64,
    b_pay: u64,
    c_tag: u64,
    c_pay: u64,
) -> Word {
    // SAFETY: Caller supplies an exclusively borrowed live `RtContext` or null.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let (invalid, overflow) = (atoms_lo as u32, (atoms_lo >> 32) as u32);
    let (fuel, alloc_failed) = (atoms_hi as u32, (atoms_hi >> 32) as u32);
    // SAFETY: Caller guarantees every heap-tagged `(tag, pay)` pair is live in `c.heap`.
    let words = unsafe {
        [
            Word::from_raw_parts(op_tag, op_pay),
            Word::from_raw_parts(a_tag, a_pay),
            Word::from_raw_parts(b_tag, b_pay),
            Word::from_raw_parts(c_tag, c_pay),
        ]
    };
    let heap = &mut c.heap;
    for w in words {
        if is_user_atom(heap, w) {
            return match heap.inc_rc_inner(w) {
                Ok(()) => w,
                Err(_) => Word::atom(alloc_failed),
            };
        }
    }
    let Some(op_code) = words[0].as_int() else {
        return Word::atom(invalid);
    };
    let (Some(av), Some(bv), Some(cv)) = (
        read_dbsp_word(heap, words[1], 0),
        read_dbsp_word(heap, words[2], 0),
        read_dbsp_word(heap, words[3], 0),
    ) else {
        return Word::atom(invalid);
    };
    match eval_dbsp_value(op_code, &av, &bv, &cv) {
        Ok(out) => write_dbsp_word(heap, &out).unwrap_or_else(|_| Word::atom(alloc_failed)),
        Err(DbspFail::Invalid) => Word::atom(invalid),
        Err(DbspFail::Overflow) => Word::atom(overflow),
        Err(DbspFail::FuelExhausted) => Word::atom(fuel),
    }
}

fn is_user_atom(heap: &crate::RtHeap, w: Word) -> bool {
    w.as_atom().is_some()
        || heap
            .header_inner(w)
            .is_ok_and(|h| h.tag == ObjTag::AtomPayload && h.len < RESERVED_INTERNAL_ATOM_MIN)
}

/// Returns the number of live DBSP handles registered on `ctx` (`0` if `ctx` is null).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI DBSP handle leak counter query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_live_handles(ctx: *const RtContext) -> u64 {
    // SAFETY: Caller supplies a valid live `RtContext` or null.
    unsafe { ctx_ref(ctx) }
        .and_then(|c| c.dbsp_ref())
        .map_or(0, |r| r.live_handles())
}

/// Releases any DBSP handle allocated on `ctx` (`1` if freed, `0` if null or stale).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI DBSP handle teardown")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dbsp_handle_free(ctx: *mut RtContext, handle: u64) -> u8 {
    // SAFETY: Caller supplies an exclusively borrowed live `RtContext` or null.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return 0;
    };
    u8::from(c.dbsp_mut().free(handle))
}

/// Creates a new empty `ZSet` handle (`0` on null `ctx`).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI ZSet handle constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_zset_new(ctx: *mut RtContext) -> u64 {
    // SAFETY: Caller supplies an exclusively borrowed live `RtContext` or null.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return 0;
    };
    c.dbsp_mut().insert(DbspSlot::ZSet(ZBatch::empty()))
}

/// Inserts signed delta `(key, val, weight)` into a `ZSet` handle (`0` = ok, `-1` = bad handle,
/// `-2` = checked `i64` weight overflow). Zero-weight insertions are `O(1)` zero-alloc no-ops.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI ZSet signed delta insert")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_zset_insert(
    ctx: *mut RtContext,
    handle: u64,
    key: i64,
    val: i64,
    weight: i64,
) -> i32 {
    // SAFETY: Caller supplies an exclusively borrowed live `RtContext` or null.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return -1;
    };
    let Some(batch) = c.dbsp_mut().zset_mut(handle) else {
        return -1;
    };
    if weight == 0 {
        return 0;
    }
    match batch.add(&ZBatch::singleton(key, val, weight)) {
        Ok(next) => {
            *batch = next;
            0
        }
        Err(_) => -2,
    }
}

/// Bulk-inserts `len` `(key, val, weight)` deltas into a `ZSet` handle in `O(len log len + |self|)`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; when `len > 0`, `keys`, `vals`, and `weights`
/// must each point to `len` readable `i64` values.
#[expect(unsafe_code, reason = "C-ABI ZSet bulk delta insert")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_zset_insert_batch(
    ctx: *mut RtContext,
    handle: u64,
    keys: *const i64,
    vals: *const i64,
    weights: *const i64,
    len: usize,
) -> i32 {
    // SAFETY: Caller supplies valid exclusive `ctx` and readable input slices of length `len`.
    let (Some(c), Some(ks), Some(vs), Some(ws)) = (
        unsafe { ctx_mut(ctx) },
        unsafe { slice_from_raw(keys, len) },
        unsafe { slice_from_raw(vals, len) },
        unsafe { slice_from_raw(weights, len) },
    ) else {
        return -1;
    };
    let Some(batch) = c.dbsp_mut().zset_mut(handle) else {
        return -1;
    };
    if len == 0 {
        return 0;
    }
    let Ok(delta) = ZBatch::from_unsorted((0..len).map(|i| ZEntry::new(ks[i], vs[i], ws[i])))
    else {
        return -2;
    };
    if delta.is_empty() {
        return 0;
    }
    match batch.add(&delta) {
        Ok(next) => {
            *batch = next;
            0
        }
        Err(_) => -2,
    }
}

/// Computes `lhs + rhs` into a fresh `ZSet` handle (`0` on invalid handle or overflow).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI ZSet group addition")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_zset_add(ctx: *mut RtContext, lhs: u64, rhs: u64) -> u64 {
    // SAFETY: Caller supplies an exclusively borrowed live `RtContext` or null.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return 0;
    };
    let reg = c.dbsp_mut();
    let (Some(a), Some(b)) = (reg.zset(lhs), reg.zset(rhs)) else {
        return 0;
    };
    let Ok(sum) = a.add(b) else {
        return 0;
    };
    reg.insert(DbspSlot::ZSet(sum))
}

/// Computes `-handle` into a fresh `ZSet` handle (`0` on invalid handle or `i64::MIN` overflow).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI ZSet group negation")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_zset_negate(ctx: *mut RtContext, handle: u64) -> u64 {
    // SAFETY: Caller supplies an exclusively borrowed live `RtContext` or null.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return 0;
    };
    let reg = c.dbsp_mut();
    let Some(b) = reg.zset(handle) else {
        return 0;
    };
    let Ok(neg) = b.negate() else {
        return 0;
    };
    reg.insert(DbspSlot::ZSet(neg))
}

/// Applies linear filter `(pred_tag, param)` into a fresh `ZSet` handle (`0` on error).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI ZSet linear filter")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_zset_filter(
    ctx: *mut RtContext,
    handle: u64,
    pred_tag: u32,
    param: i64,
) -> u64 {
    // SAFETY: Caller supplies an exclusively borrowed live `RtContext` or null.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return 0;
    };
    let reg = c.dbsp_mut();
    let Some(b) = reg.zset(handle) else {
        return 0;
    };
    let Ok(out) = eval_zset_filter(b, pred_tag, param) else {
        return 0;
    };
    reg.insert(DbspSlot::ZSet(out))
}

/// Applies linear map `(map_tag, param)` into a fresh `ZSet` handle (`0` on error).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI ZSet linear map")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_zset_map(
    ctx: *mut RtContext,
    handle: u64,
    map_tag: u32,
    param: i64,
) -> u64 {
    // SAFETY: Caller supplies an exclusively borrowed live `RtContext` or null.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return 0;
    };
    let reg = c.dbsp_mut();
    let Some(b) = reg.zset(handle) else {
        return 0;
    };
    let Ok(out) = eval_zset_map(b, map_tag, param) else {
        return 0;
    };
    reg.insert(DbspSlot::ZSet(out))
}

/// Computes bilinear equijoin `lhs ⋈ rhs` on key `k`, summing matched values (`v1 + v2`)
/// with checked weight multiplication `w1 * w2` into a fresh `ZSet` handle (`0` on error).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI ZSet bilinear equijoin")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_zset_join(ctx: *mut RtContext, lhs: u64, rhs: u64) -> u64 {
    // SAFETY: Caller supplies an exclusively borrowed live `RtContext` or null.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return 0;
    };
    let reg = c.dbsp_mut();
    let (Some(a), Some(b)) = (reg.zset(lhs), reg.zset(rhs)) else {
        return 0;
    };
    let Ok(joined) = a.bilinear_join(b) else {
        return 0;
    };
    let mut flat = Vec::with_capacity(joined.len());
    for e in joined.entries() {
        let Some(v) = e.val.0.checked_add(e.val.1) else {
            return 0;
        };
        flat.push(ZEntry::new(e.key, v, e.weight));
    }
    let Ok(out) = ZBatch::from_unsorted(flat) else {
        return 0;
    };
    reg.insert(DbspSlot::ZSet(out))
}

/// Computes exact set projection `distinct(handle)` into a fresh `ZSet` handle (`0` on error).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI ZSet distinct projection")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_zset_distinct(ctx: *mut RtContext, handle: u64) -> u64 {
    // SAFETY: Caller supplies an exclusively borrowed live `RtContext` or null.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return 0;
    };
    let reg = c.dbsp_mut();
    let Some(b) = reg.zset(handle) else {
        return 0;
    };
    let out = b.distinct_batch();
    reg.insert(DbspSlot::ZSet(out))
}

/// Computes total signed weight `Σ weight` into `*out_weight` (`0` = ok, `-1` = invalid, `-2` = overflow).
///
/// # Safety
/// `ctx` must be null or valid; `out_weight` must be null or writable and aligned.
#[expect(unsafe_code, reason = "C-ABI ZSet total weight query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_zset_count(
    ctx: *const RtContext,
    handle: u64,
    out_weight: *mut i64,
) -> i32 {
    let dst_opt = if out_weight.is_aligned() {
        // SAFETY: Caller supplies writable aligned `out_weight` or null.
        unsafe { out_weight.as_mut() }
    } else {
        None
    };
    // SAFETY: Caller supplies valid live `RtContext` or null.
    let (Some(c), Some(dst)) = (unsafe { ctx_ref(ctx) }, dst_opt) else {
        return -1;
    };
    let Some(b) = c.dbsp_ref().and_then(|r| r.zset(handle)) else {
        return -1;
    };
    match b.total_weight() {
        Ok(total) => {
            *dst = total;
            0
        }
        Err(_) => -2,
    }
}

/// Returns the number of distinct non-zero entries in a `ZSet` handle (`-1` if invalid).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI ZSet cardinality query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_zset_len(ctx: *const RtContext, handle: u64) -> i64 {
    // SAFETY: Caller supplies valid live `RtContext` or null.
    unsafe { ctx_ref(ctx) }
        .and_then(|c| c.dbsp_ref())
        .and_then(|r| r.zset(handle))
        .and_then(|b| i64::try_from(b.len()).ok())
        .unwrap_or(-1)
}

/// Looks up the signed weight of `(key, val)` in `O(log n)` zero-alloc (`0` if absent/invalid).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI ZSet weight lookup")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_zset_weight_of(
    ctx: *const RtContext,
    handle: u64,
    key: i64,
    val: i64,
) -> i64 {
    // SAFETY: Caller supplies valid live `RtContext` or null.
    unsafe { ctx_ref(ctx) }
        .and_then(|c| c.dbsp_ref())
        .and_then(|r| r.zset(handle))
        .map_or(0, |b| b.weight_of(&key, &val))
}
