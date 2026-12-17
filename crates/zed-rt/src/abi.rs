//! C-ABI (`extern "C"`) runtime entrypoints for context lifecycle, RC, stack guard,
//! and UTF-8 rope strings (see [`crate::abi_objects`] for tuples, arrays, atoms, and closures).

use crate::heap::RtError;
use crate::stack::{DEFAULT_STACK_LIMIT, RtContext};
use crate::word::{Word, builtin_atom};

pub use crate::abi_codecs::zed_rt_codec_apply;
pub use crate::abi_collections::{
    zed_rt_bytes_cmp, zed_rt_bytes_concat, zed_rt_bytes_get, zed_rt_bytes_len, zed_rt_bytes_new,
    zed_rt_bytes_slice, zed_rt_pvec_empty, zed_rt_pvec_get, zed_rt_pvec_len, zed_rt_pvec_new,
    zed_rt_pvec_pop, zed_rt_pvec_push, zed_rt_pvec_set, zed_rt_pvec_slice, zed_rt_range_contains,
    zed_rt_range_get, zed_rt_range_len, zed_rt_range_len_word, zed_rt_range_new, zed_rt_range_open,
    zed_rt_range_slice, zed_rt_word_cmp,
};
pub use crate::abi_dbsp::{
    zed_rt_dbsp_apply, zed_rt_dbsp_delay_new, zed_rt_dbsp_delay_step,
    zed_rt_dbsp_differentiator_new, zed_rt_dbsp_differentiator_step, zed_rt_dbsp_fix_new,
    zed_rt_dbsp_fix_step_reach, zed_rt_dbsp_handle_free, zed_rt_dbsp_integrator_len,
    zed_rt_dbsp_integrator_new, zed_rt_dbsp_integrator_step, zed_rt_dbsp_integrator_weight_of,
    zed_rt_dbsp_live_handles, zed_rt_dbsp_sliding_window_new, zed_rt_dbsp_sliding_window_push,
    zed_rt_dbsp_wave_advance, zed_rt_dbsp_wave_depth, zed_rt_dbsp_wave_enter_scope,
    zed_rt_dbsp_wave_leave_scope, zed_rt_dbsp_wave_new, zed_rt_dbsp_wave_validate_graph,
    zed_rt_dbsp_window_active, zed_rt_dbsp_window_new, zed_rt_dbsp_window_push, zed_rt_zset_add,
    zed_rt_zset_count, zed_rt_zset_distinct, zed_rt_zset_filter, zed_rt_zset_insert,
    zed_rt_zset_insert_batch, zed_rt_zset_join, zed_rt_zset_len, zed_rt_zset_map,
    zed_rt_zset_negate, zed_rt_zset_new, zed_rt_zset_weight_of,
};
pub use crate::abi_fuel::{zed_rt_cpu_features_mask, zed_rt_fuel_enter, zed_rt_fuel_exit};
pub use crate::abi_gen::{
    WF_FAM_A_IS_U8, WF_FAM_B_IS_U8, WF_FAM_HAS_A, WF_FAM_HAS_A_DEFAULT, WF_FAM_HAS_B,
    WF_FAM_HAS_B_DEFAULT, WF_FAM_NEEDS_LAST_COL, WF_FAM_UNBOXED_PROVEN, WavefrontCellCb,
    WavefrontCol0Cb, WavefrontFamily2DCallArgs, WavefrontFamilyEnv, WavefrontTile2DCb,
    WavefrontTiledDispCb, zed_rt_frame_bank_free, zed_rt_frame_bank_get_abs,
    zed_rt_frame_bank_get_rel, zed_rt_frame_bank_new, zed_rt_frame_bank_push,
    zed_rt_frame_ring_free, zed_rt_frame_ring_get_abs, zed_rt_frame_ring_get_rel,
    zed_rt_frame_ring_len, zed_rt_frame_ring_new, zed_rt_frame_ring_push,
    zed_rt_frame_ring_push_sentinel, zed_rt_frame_ring_retained, zed_rt_frame_ring_snapshot,
    zed_rt_pmap_patch, zed_rt_pvec_patch, zed_rt_pvec_splice, zed_rt_wavefront_edit_distance,
    zed_rt_wavefront_grid_2d_run, zed_rt_wavefront_hyperplane_run, zed_rt_wavefront_stencil_1d_run,
    zed_rt_wavefront_tiled_2d_family_run, zed_rt_wavefront_tiled_2d_run,
    zed_rt_wavefront_tiled_edit_distance, zed_rt_wf_affine_nd_run,
};
pub use crate::abi_keypath::{
    zed_rt_keypath_entries, zed_rt_keypath_origin, zed_rt_keypath_origin_show,
    zed_rt_keypath_shard, zed_rt_keypath_show,
};
pub use crate::abi_maps::{
    zed_rt_pmap_contains, zed_rt_pmap_diff, zed_rt_pmap_empty, zed_rt_pmap_get, zed_rt_pmap_insert,
    zed_rt_pmap_intersect, zed_rt_pmap_len, zed_rt_pmap_remove, zed_rt_pmap_union,
    zed_rt_pset_contains, zed_rt_pset_diff, zed_rt_pset_empty, zed_rt_pset_insert,
    zed_rt_pset_intersect, zed_rt_pset_len, zed_rt_pset_remove, zed_rt_pset_union,
};
pub use crate::abi_memo::{
    MEMO_CUTOFF_ERROR, MEMO_CUTOFF_UNCHANGED, MEMO_CUTOFF_UPDATED, MEMO_STATUS_HIT,
    MEMO_STATUS_MISS, MEMO_STATUS_SKIP, zed_rt_concurrent_memo_free, zed_rt_concurrent_memo_insert,
    zed_rt_concurrent_memo_lookup, zed_rt_concurrent_memo_new, zed_rt_memo_arena_free,
    zed_rt_memo_arena_new, zed_rt_memo_arena_stats, zed_rt_memo_ctx_insert, zed_rt_memo_ctx_lookup,
    zed_rt_memo_cutoff_update, zed_rt_memo_insert, zed_rt_memo_lookup, zed_rt_memo_scope_enter,
    zed_rt_memo_scope_exit,
};
pub use crate::abi_objects::{
    zed_rt_array_get, zed_rt_array_len, zed_rt_array_make, zed_rt_array_new, zed_rt_array_push,
    zed_rt_array_set_reuse, zed_rt_array_slice, zed_rt_atom_payload_get, zed_rt_atom_payload_new,
    zed_rt_atom_payload_tag, zed_rt_closure_arity, zed_rt_closure_capture, zed_rt_closure_fn_ptr,
    zed_rt_closure_new, zed_rt_record_get, zed_rt_record_new, zed_rt_record_with, zed_rt_tuple_get,
    zed_rt_tuple_len, zed_rt_tuple_new, zed_rt_tuple_set_reuse,
};
pub use crate::abi_par_fold::{
    zed_rt_fold_seq_serial, zed_rt_par_fold_canonical_tree, zed_rt_par_fold_f64_canonical,
    zed_rt_par_fold_f64_compensated, zed_rt_par_fold_f64_exact, zed_rt_par_fold_pam_cached,
    zed_rt_par_fold_seq_canonical, zed_rt_par_fold_seq_f64_canonical,
    zed_rt_par_fold_seq_f64_compensated, zed_rt_par_fold_seq_f64_exact,
    zed_rt_par_fold_set_workers,
};
pub use crate::abi_persist_store::zed_rt_persist_store_op;
pub use crate::abi_ports::{
    zed_rt_check_limits, zed_rt_ctx_new_with_limits, zed_rt_port_clock_monotonic_ns,
    zed_rt_port_clock_now, zed_rt_port_clock_wall_ns, zed_rt_port_file_read,
    zed_rt_port_file_read_bytes, zed_rt_port_file_write, zed_rt_port_file_write_bytes,
    zed_rt_port_stderr_write, zed_rt_port_stdin_read_line, zed_rt_port_stdout_write,
};
pub use crate::abi_ports_ext::{
    zed_rt_port_file_exists, zed_rt_port_file_list, zed_rt_port_log_write, zed_rt_port_proc_run,
    zed_rt_port_stdin_read_bytes,
};
pub use crate::abi_ports_net::{
    zed_rt_port_net_close, zed_rt_port_net_local_addr, zed_rt_port_net_tcp_accept,
    zed_rt_port_net_tcp_connect, zed_rt_port_net_tcp_listen, zed_rt_port_net_tcp_recv,
    zed_rt_port_net_tcp_recv_bytes, zed_rt_port_net_tcp_send, zed_rt_port_net_tcp_send_bytes,
    zed_rt_port_net_udp_bind, zed_rt_port_net_udp_recv_from, zed_rt_port_net_udp_send_to,
};
pub use crate::abi_ports_resilience::{
    zed_rt_port_policy_bound_new, zed_rt_port_policy_bound_pop, zed_rt_port_policy_bound_push,
    zed_rt_port_policy_breaker_call, zed_rt_port_policy_breaker_new, zed_rt_port_policy_hedge,
    zed_rt_port_policy_rate_allow, zed_rt_port_policy_rate_new, zed_rt_port_policy_retry,
    zed_rt_port_policy_timeout,
};
pub use crate::abi_ports_store::{
    zed_rt_port_store_begin, zed_rt_port_store_commit, zed_rt_port_store_delete,
    zed_rt_port_store_gen, zed_rt_port_store_get, zed_rt_port_store_new, zed_rt_port_store_put,
    zed_rt_port_store_rollback,
};
pub use crate::abi_reactive::{
    REACTIVE_FLAG_SECRET, REACTIVE_FLAG_UNTRUSTED, RtReactiveMemo, RtRetainedPortPool,
    zed_rt_reactive_lut_index, zed_rt_reactive_memo_free, zed_rt_reactive_memo_lookup,
    zed_rt_reactive_memo_new, zed_rt_reactive_memo_store, zed_rt_retained_port_free,
    zed_rt_retained_port_live_handles, zed_rt_retained_port_new, zed_rt_retained_port_release,
    zed_rt_retained_port_retain, zed_rt_retained_port_submit_imm, zed_rt_retained_port_wave,
};
pub use crate::abi_resource::{
    zed_rt_resource_acquire, zed_rt_resource_close, zed_rt_resource_is_closed,
    zed_rt_resource_on_error, zed_rt_resource_stats,
};
pub use crate::abi_rpc_split::{zed_rt_rpc_call, zed_rt_rpc_frame_decode, zed_rt_rpc_frame_encode};
pub use crate::abi_rt_compile::zed_rt_compile_bind;
pub use crate::abi_str::{
    zed_rt_str_char_at, zed_rt_str_codepoints, zed_rt_str_from_bytes, zed_rt_str_from_codepoint,
    zed_rt_str_join, zed_rt_str_lower, zed_rt_str_nfc, zed_rt_str_nfd, zed_rt_str_nfkc,
    zed_rt_str_nfkd, zed_rt_str_slice, zed_rt_str_split_sep, zed_rt_str_to_bytes, zed_rt_str_trim,
    zed_rt_str_upper,
};
pub use crate::abi_tls::{
    zed_rt_tls_match_hostname, zed_rt_tls_seal_record, zed_rt_tls_verify_chain,
};
pub use crate::abi_user_grammar::{
    zed_rt_user_grammar_parse, zed_rt_user_grammar_parse_recover, zed_rt_user_grammar_serialize,
};
pub use crate::cancel_group_abi::{
    PAR_BOOL_CANCELLED_ATOM, ParBoolLaneFn, zed_rt_ctx_is_cancelled,
    zed_rt_par_bool_combine_full_scan, zed_rt_par_bool_run,
};
pub use crate::dag_exec_abi::{zed_rt_par_fork_all, zed_rt_par_fork_spec_select};
pub use crate::dag_exec_abi_dag::{DagChunkFn, RtDagScheduleDesc, zed_rt_dag_schedule_run};
pub use crate::ffi_runtime_dl::{
    ExportInvokeArg, zed_rt_export_invoke, zed_rt_ffi_call_direct, zed_rt_ffi_call_isolated,
    zed_rt_ffi_handle_release,
};
pub use crate::heap::{heap_unique_drop::*, region_arena::*};
pub use crate::math_fast::{
    zed_rt_fma_f64, zed_rt_math_cos_f64, zed_rt_math_exp_f64, zed_rt_math_ln_f64,
    zed_rt_math_sin_f64,
};
pub use crate::pmu_abi::{
    zed_rt_heap_alloc_bytes, zed_rt_heap_live_objects, zed_rt_pmu_close, zed_rt_pmu_open,
    zed_rt_pmu_start, zed_rt_pmu_stop_read,
};

pub(crate) fn error_atom(err: &RtError) -> Word {
    let id = match err {
        RtError::NotHeapPtr { .. } | RtError::TagMismatch { .. } | RtError::RefCount { .. } => {
            builtin_atom::TYPE_MISMATCH
        }
        RtError::OutOfBounds { .. } => builtin_atom::OUT_OF_BOUNDS,
        RtError::InvalidUtf8 { .. } => builtin_atom::INVALID_UTF8,
        RtError::OutOfMemory { .. } => builtin_atom::ALLOC_FAILED,
        RtError::InvalidRange { .. } => builtin_atom::INVALID_LIMIT,
    };
    Word::atom(id)
}

#[expect(
    unsafe_code,
    reason = "converting non-null C-ABI *mut RtContext into exclusive &mut RtContext for call duration"
)]
pub(crate) unsafe fn ctx_mut<'a>(ctx: *mut RtContext) -> Option<&'a mut RtContext> {
    // SAFETY: Caller guarantees `ctx` was created by `zed_rt_ctx_new`, has not
    // been freed, and is not aliased concurrently on another thread.
    unsafe { ctx.as_mut() }
}

#[expect(
    unsafe_code,
    reason = "converting non-null C-ABI *const RtContext into shared &RtContext for call duration"
)]
pub(crate) unsafe fn ctx_ref<'a>(ctx: *const RtContext) -> Option<&'a RtContext> {
    // SAFETY: Caller guarantees `ctx` was created by `zed_rt_ctx_new` and remains live.
    unsafe { ctx.as_ref() }
}

#[expect(
    unsafe_code,
    reason = "borrowing C-ABI (ptr, len) slice argument after null, alignment, and size checks"
)]
pub(crate) unsafe fn slice_from_raw<'a, T>(ptr: *const T, len: usize) -> Option<&'a [T]> {
    if len == 0 {
        return Some(&[]);
    }
    let bytes = len.checked_mul(std::mem::size_of::<T>())?;
    if ptr.is_null() || !ptr.is_aligned() || bytes > isize::MAX as usize {
        return None;
    }
    // SAFETY: Caller passed a non-null aligned pointer to `len` initialized `T` values
    // whose total byte span fits within `isize::MAX`.
    Some(unsafe { std::slice::from_raw_parts(ptr, len) })
}

#[expect(
    unsafe_code,
    reason = "borrowing mutable C-ABI (ptr, len) slice argument after null, alignment, and size checks"
)]
pub(crate) unsafe fn slice_from_raw_mut<'a, T>(ptr: *mut T, len: usize) -> Option<&'a mut [T]> {
    if len == 0 {
        return Some(&mut []);
    }
    let bytes = len.checked_mul(std::mem::size_of::<T>())?;
    if ptr.is_null() || !ptr.is_aligned() || bytes > isize::MAX as usize {
        return None;
    }
    // SAFETY: Caller passed a non-null aligned exclusively writable pointer to `len`
    // initialized `T` values whose total byte span fits within `isize::MAX`.
    Some(unsafe { std::slice::from_raw_parts_mut(ptr, len) })
}

/// Allocates a new [`RtContext`] with the given recursion depth limit
/// (`0` selects [`DEFAULT_STACK_LIMIT`], matching [`zed_rt_ctx_new_with_limits`]).
#[expect(
    unsafe_code,
    reason = "exporting unmangled C-ABI symbol for Cranelift JIT/AOT linkage"
)]
#[unsafe(no_mangle)]
pub extern "C" fn zed_rt_ctx_new(stack_limit: u32) -> *mut RtContext {
    let limit = if stack_limit == 0 {
        DEFAULT_STACK_LIMIT
    } else {
        stack_limit
    };
    let mut ctx = RtContext::new(limit);
    ctx.heap
        .set_assert_unique_poison(crate::heap::heap_unique_drop::env_assert_unique_enabled());
    Box::into_raw(Box::new(ctx))
}

/// Frees an [`RtContext`] created by [`zed_rt_ctx_new`] (no-op if null).
///
/// # Safety
/// `ctx` must be either null or a live pointer returned by [`zed_rt_ctx_new`]
/// that is freed at most once and not concurrently accessed.
#[expect(
    unsafe_code,
    reason = "reclaiming heap-allocated RtContext owned by C-ABI caller"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_ctx_free(ctx: *mut RtContext) {
    // SAFETY: Forwarded to `zed_rt_ctx_free_checked` with identical pointer contract.
    let _ = unsafe { zed_rt_ctx_free_checked(ctx) };
}

/// Frees an [`RtContext`] and returns the count of still-live leaked heap objects
/// (`0` on null or clean leak-free teardown).
///
/// Always frees `ctx` itself; any still-live RC blocks remain leaked unless released
/// first. Prefer [`zed_rt_ctx_try_free`] when callers want to inspect leaks and retry
/// cleanup before reclaiming `ctx`.
///
/// # Safety
/// `ctx` must be either null or a live pointer returned by [`zed_rt_ctx_new`]
/// that is freed at most once and not concurrently accessed.
#[expect(
    unsafe_code,
    reason = "inspecting live object count and reclaiming heap-allocated RtContext"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_ctx_free_checked(ctx: *mut RtContext) -> u64 {
    if ctx.is_null() {
        return 0;
    }
    // SAFETY: `ctx` was returned by `zed_rt_ctx_new` and is freed at most once.
    let boxed = unsafe { Box::from_raw(ctx) };
    boxed.heap.live_objects()
}

/// Frees an [`RtContext`] only when `live_objects == 0`, returning `0` on null or
/// clean teardown, or the positive count of still-live objects while keeping `ctx`
/// alive so the caller can release remaining handles and retry.
///
/// # Safety
/// `ctx` must be either null or a live pointer returned by [`zed_rt_ctx_new`]
/// that is not concurrently accessed; once this returns `0`, `ctx` must not be used again.
#[expect(
    unsafe_code,
    reason = "conditionally reclaiming RtContext only when zero RC objects remain live"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_ctx_try_free(ctx: *mut RtContext) -> u64 {
    // SAFETY: Caller guarantees `ctx` is null or exclusively owned and live.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return 0;
    };
    let live = c.heap.live_objects();
    if live > 0 {
        return live;
    }
    // SAFETY: `live == 0`, `ctx` is non-null, and caller transferred exclusive ownership.
    drop(unsafe { Box::from_raw(ctx) });
    0
}

/// Returns the number of live RC heap objects in `ctx` (`0` if `ctx` is null).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI entrypoint inspecting RtContext")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_live_objects(ctx: *const RtContext) -> u64 {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    unsafe { ctx_ref(ctx) }.map_or(0, |c| c.heap.live_objects())
}

/// Returns the cumulative Perceus in-place reuse count in `ctx` (`0` if null).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI entrypoint inspecting RtContext")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_total_reuses(ctx: *const RtContext) -> u64 {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    unsafe { ctx_ref(ctx) }.map_or(0, |c| c.heap.stats().total_reuses)
}

/// Increments the reference count of `word` (no-op for scalars or null `ctx`).
///
/// If `word`'s reference count is already saturated at `u64::MAX`, it stays immortal
/// so subsequent decrements never prematurely free it; use [`zed_rt_inc_rc_checked`]
/// to observe overflow or invalid handles explicitly.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer, and
/// `word` must be either a scalar or a live heap word from `ctx`.
#[expect(unsafe_code, reason = "C-ABI RC retain entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_inc_rc(ctx: *mut RtContext, word: Word) {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    if let Some(c) = unsafe { ctx_mut(ctx) } {
        let _ = c.heap.inc_rc_inner(word);
    }
}

/// Transitively promotes `word` and its reachable heap subgraph to atomic RC
/// (`RC_ATOMIC_BIT`, idempotent `O(1)` on already-promoted objects).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer, and
/// `word` must be either a scalar or a live heap word from `ctx`.
#[expect(unsafe_code, reason = "C-ABI atomic RC promotion entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_promote_rc_atomic(ctx: *mut RtContext, word: Word) {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    if let Some(c) = unsafe { ctx_mut(ctx) } {
        let _ = c.heap.promote_rc_atomic_inner(word);
    }
}

/// Atomically increments the reference count of `word` (no-op for scalars or null `ctx`).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer, and `word` must be
/// either a scalar or a live heap word from `ctx`.
#[expect(unsafe_code, reason = "C-ABI atomic RC retain entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_inc_rc_atomic(ctx: *const RtContext, word: Word) {
    // SAFETY: Forwarded to `ctx_ref` with caller's shared context precondition.
    if let Some(c) = unsafe { ctx_ref(ctx) } {
        let _ = c.heap.inc_rc_atomic_inner(word);
    }
}

/// Atomically decrements the reference count of `word`, iteratively reclaiming
/// subtrees whose count hits zero after an `Acquire` fence.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer, and `word` must be
/// either a scalar or a live heap word from `ctx` with one owned ref transferred.
#[expect(unsafe_code, reason = "C-ABI atomic RC release entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dec_rc_atomic(ctx: *const RtContext, word: Word) {
    // SAFETY: Forwarded to `ctx_ref` with caller's shared context precondition.
    if let Some(c) = unsafe { ctx_ref(ctx) } {
        let _ = c.heap.dec_rc_atomic_inner(word);
    }
}

/// Checked RC retain returning `Word::unit()` on success or an error atom on null
/// `ctx`, zero-RC handle, or `u64::MAX` reference-count overflow.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer, and
/// `word` must be either a scalar or a live heap word from `ctx`.
#[expect(unsafe_code, reason = "C-ABI checked RC retain entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_inc_rc_checked(ctx: *mut RtContext, word: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.inc_rc_inner(word) {
        Ok(()) => Word::unit(),
        Err(ref err) => error_atom(err),
    }
}

/// Decrements the reference count of `word`, iteratively freeing when zero.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer, and
/// `word` must be either a scalar or a live heap word from `ctx`.
#[expect(unsafe_code, reason = "C-ABI RC release entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_dec_rc(ctx: *mut RtContext, word: Word) {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    if let Some(c) = unsafe { ctx_mut(ctx) } {
        let _ = c.heap.dec_rc_inner(word);
    }
}

/// Returns `1` iff `word` is a uniquely-owned heap object (`refcount == 1`), else `0`.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI Perceus uniqueness check entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_is_unique(ctx: *const RtContext, word: Word) -> u8 {
    // SAFETY: Forwarded to `ctx_ref` with caller's context precondition.
    u8::from(unsafe { ctx_ref(ctx) }.is_some_and(|c| c.heap.is_unique_inner(word)))
}

/// Enters one guarded stack frame, returning `Word::unit()` on success or `#stackOverflow`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI stack guard enter entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_stack_enter(ctx: *mut RtContext) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if c.is_cancelled() {
        return Word::atom(crate::cancel_group_abi::PAR_BOOL_CANCELLED_ATOM);
    }
    match c.stack.enter() {
        Ok(()) => Word::unit(),
        Err(atom) => atom,
    }
}

/// Leaves one guarded stack frame (no-op if `ctx` is null).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI stack guard leave entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_stack_leave(ctx: *mut RtContext) {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    if let Some(c) = unsafe { ctx_mut(ctx) } {
        c.stack.leave();
    }
}

/// Allocates a UTF-8 rope leaf from `(ptr, len)`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; when `len > 0`, `ptr` must point
/// to `len` readable bytes.
#[expect(unsafe_code, reason = "C-ABI UTF-8 string constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_str_new(ctx: *mut RtContext, ptr: *const u8, len: usize) -> Word {
    // SAFETY: `ctx` and `(ptr, len)` satisfy C-ABI caller preconditions.
    let (Some(c), Some(bytes)) = (unsafe { ctx_mut(ctx) }, unsafe { slice_from_raw(ptr, len) })
    else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.alloc_rope_utf8(bytes) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Concatenates two UTF-8 ropes into a balanced immutable rope.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `left` and `right` must be live
/// words belonging to `ctx`.
#[expect(unsafe_code, reason = "C-ABI rope concatenation entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_str_concat(ctx: *mut RtContext, left: Word, right: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.rope_concat_inner(left, right) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

pub use crate::abi_str::{
    zed_rt_str_byte_at, zed_rt_str_byte_len, zed_rt_str_char_len, zed_rt_str_split,
};
