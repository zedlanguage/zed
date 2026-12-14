//! C-ABI runtime entrypoints bridging Cranelift JIT/AOT `NodeKind::ParBool`
//! lowering with [`crate::CancelGroup`] and [`crate::HeartbeatScheduler`].

use crate::abi::{ctx_mut, ctx_ref, slice_from_raw};
use crate::cancel_group::{
    CancelGroup, CancelToken, ParBoolLaneResult, ParBoolOutcome, RtParBoolOp, TaskPriority,
    eval_par_bool_with_group,
};
use crate::cancel_group_clone::{ClonedWord, materialize_word, snapshot_word};
use crate::heartbeat::resolve_executor_workers;
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom, tag};

/// Reserved internal bare-atom identifier returned by a cancelled `ParBool`
/// lane while unwinding cleanly through Perceus RC drops.
pub const PAR_BOOL_CANCELLED_ATOM: u32 = u32::MAX - 7;

/// C-ABI signature of one compiled Cranelift `ParBool` branch thunk:
/// `(ctx, env_ptr, cancel_flag_ptr) -> Word`.
pub type ParBoolLaneFn = unsafe extern "C" fn(*mut RtContext, *const Word, *const u8) -> Word;

/// Returns `1` iff `ctx` is currently running inside a cancelled `ParBool` lane.
///
/// Purely read-only and lock-free (`O(1)` atomic load on [`RtContext`]).
///
/// # Safety
/// `ctx` must be null or a live [`RtContext`] pointer.
#[expect(
    unsafe_code,
    reason = "C-ABI read-only cooperative cancellation check on RtContext"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_ctx_is_cancelled(ctx: *mut RtContext) -> u8 {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    let Some(c) = (unsafe { ctx_ref(ctx.cast_const()) }) else {
        return 0;
    };
    u8::from(c.is_cancelled())
}

/// Executes compiled `ParBool` branch thunks concurrently under a scoped
/// [`crate::CancelGroup`] and [`crate::heartbeat::HeartbeatScheduler`] with nested parent-to-child
/// temporal cancellation, `@fuel(k)` preservation, and exact Perceus cleanup
/// (`live_objects() == 0`).
///
/// # Safety
/// `ctx` must be a valid exclusively-borrowed [`RtContext`], `lanes_ptr` must
/// point to `lane_count` valid [`ParBoolLaneFn`] pointers, and `env_ptr` must
/// point to `env_len` live, atomically-promoted captured [`Word`]s valid for
/// the duration of this call.
#[expect(unsafe_code, reason = "C-ABI parallel boolean CancelGroup executor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_par_bool_run(
    ctx: *mut RtContext,
    op_raw: u8,
    lanes_ptr: *const ParBoolLaneFn,
    lane_count: usize,
    env_ptr: *const Word,
    env_len: usize,
) -> Word {
    // SAFETY: Caller upholds C-ABI pointer validity for `ctx`, `lanes_ptr`, and `env_ptr`.
    let (Some(lanes), Some(env)) = (unsafe { slice_from_raw(lanes_ptr, lane_count) }, unsafe {
        slice_from_raw(env_ptr, env_len)
    }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    // SAFETY: Caller guarantees `ctx` is null or exclusively borrowed.
    let (cancelled, has_active_fuel, flag_ptr) = match unsafe { ctx_ref(ctx.cast_const()) } {
        Some(c) => (c.is_cancelled(), !c.fuel.is_empty(), c.cancel_flag_ptr()),
        None => return Word::atom(builtin_atom::TYPE_MISMATCH),
    };
    let op = match op_raw {
        0 => RtParBoolOp::And,
        1 => RtParBoolOp::Or,
        _ => return Word::atom(builtin_atom::TYPE_MISMATCH),
    };
    if lanes.is_empty() {
        return Word::bool(op.identity());
    }
    if cancelled {
        return Word::atom(PAR_BOOL_CANCELLED_ATOM);
    }
    if has_active_fuel {
        // SAFETY: `ctx` is exclusively owned and no `&mut RtContext` aliases across lane calls.
        return unsafe { run_par_bool_serial_fueled(ctx, op, lanes, env) };
    }
    if lanes.len() == 1 {
        // SAFETY: `lanes[0]` is a compiled Cranelift branch thunk valid for `(ctx, env_ptr, flag)`.
        return unsafe { (lanes[0])(ctx, env.as_ptr(), flag_ptr) };
    }
    let workers = resolve_executor_workers(0, None, lanes.len(), 2, 2, 4).min(lanes.len());
    if workers <= 1 || crate::shared_pool::is_nested_parallel_context() {
        // SAFETY: `ctx` is exclusively owned; single-worker env (`ZED_THREADS=1`) skips pool spawn.
        return unsafe { run_par_bool_serial_fueled(ctx, op, lanes, env) };
    }
    // SAFETY: `ctx` was validated non-null and exclusively borrowed above.
    let Some(parent) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    run_par_bool_multi(parent, op, lanes, env)
}

#[expect(
    unsafe_code,
    reason = "reading tripped flag at offset 8 of active C-ABI stack-pinned [remaining, tripped] fuel slots"
)]
unsafe fn any_active_fuel_tripped(c: &RtContext) -> bool {
    for counter_ptr in c.fuel.active_live_slots() {
        let slot_ptr = std::ptr::with_exposed_provenance::<u64>(counter_ptr);
        // SAFETY: Every `active_live_slots()` pointer was registered via `unsafe fn zed_rt_fuel_enter`
        // pointing to a live caller stack slot `[remaining: u64, tripped: u64]` on this thread.
        let tripped = unsafe { *slot_ptr.add(1) };
        if tripped != 0 {
            return true;
        }
    }
    false
}

#[expect(
    unsafe_code,
    reason = "invoking compiled ParBool thunks serially on caller RtContext to preserve active @fuel scopes"
)]
unsafe fn run_par_bool_serial_fueled(
    ctx: *mut RtContext,
    op: RtParBoolOp,
    lanes: &[ParBoolLaneFn],
    env: &[Word],
) -> Word {
    for &lane_fn in lanes {
        let (cancelled, tripped, flag_ptr) = {
            // SAFETY: `ctx` was validated non-null by `zed_rt_par_bool_run` and no alias is held across `lane_fn`.
            let c = unsafe { &*ctx };
            (
                c.is_cancelled(),
                // SAFETY: Active fuel slots on `c.fuel` remain live on the current thread stack.
                unsafe { any_active_fuel_tripped(c) },
                c.cancel_flag_ptr(),
            )
        };
        if cancelled {
            return Word::atom(PAR_BOOL_CANCELLED_ATOM);
        }
        if tripped {
            return Word::bool(op.identity());
        }
        // SAFETY: `lane_fn` is a valid compiled thunk invoked with exclusive `ctx`.
        let res = unsafe { lane_fn(ctx, env.as_ptr(), flag_ptr) };
        // SAFETY: `lane_fn` has returned; re-borrowing non-null `ctx` exclusively is sound.
        let c = unsafe { &mut *ctx };
        if c.is_cancelled() || res == Word::atom(PAR_BOOL_CANCELLED_ATOM) {
            let _ = c.heap.dec_rc_atomic_inner(res);
            return Word::atom(PAR_BOOL_CANCELLED_ATOM);
        }
        if let Some(b) = res.as_bool() {
            if b == op.absorbing() {
                return Word::bool(b);
            }
        } else {
            return res;
        }
    }
    Word::bool(op.identity())
}

fn run_par_bool_multi(
    parent: &mut RtContext,
    op: RtParBoolOp,
    lanes: &[ParBoolLaneFn],
    env: &[Word],
) -> Word {
    let Ok(sched) = crate::shared_pool::shared_pool() else {
        return Word::atom(builtin_atom::ALLOC_FAILED);
    };
    let _depth = crate::shared_pool::enter_depth_guard();
    let stack_limit = parent.stack.limit();
    let mem_budget = parent.heap.remaining_budget().map(|b| b as u64);
    let group = match parent.cancel_token() {
        Some(parent_tok) => {
            let prios = vec![TaskPriority::Mandatory; lanes.len()];
            CancelGroup::with_parent(parent_tok, &prios)
        }
        None => CancelGroup::new(lanes.len()),
    };
    let env_addr = env.as_ptr().expose_provenance();

    let outcome = eval_par_bool_with_group(op, false, sched, &group, |idx, tok, _wctx| {
        if tok.is_cancelled() {
            return ParBoolLaneResult::Cancelled;
        }
        let mut lane_ctx = match mem_budget {
            Some(cap) => RtContext::with_limits(stack_limit, cap),
            None => RtContext::new(stack_limit),
        };
        let _ = lane_ctx.set_cancel_token(Some(tok.clone()));
        let flag_ptr = lane_ctx.cancel_flag_ptr();
        #[expect(
            unsafe_code,
            reason = "invoking compiled Cranelift ParBool branch thunk on exclusive lane RtContext"
        )]
        // SAFETY: `lane_ctx` is exclusively owned by this lane, `env_addr`
        // points to immutable atomically-promoted `Word`s alive for the scoped
        // join, and `flag_ptr` points to `tok`'s live `AtomicBool`.
        let res = unsafe {
            let env_raw = std::ptr::with_exposed_provenance::<Word>(env_addr);
            (lanes[idx])(&raw mut lane_ctx, env_raw, flag_ptr)
        };
        classify_lane_word(&mut lane_ctx, tok, res)
    });
    match outcome {
        ParBoolOutcome::Bool(b) => Word::bool(b),
        ParBoolOutcome::Failure(cloned) => materialize_word(&mut parent.heap, cloned),
        ParBoolOutcome::Cancelled => Word::atom(PAR_BOOL_CANCELLED_ATOM),
    }
}

fn classify_lane_word(
    lane_ctx: &mut RtContext,
    tok: &CancelToken,
    res: Word,
) -> ParBoolLaneResult<ClonedWord> {
    if tok.is_cancelled() || res == Word::atom(PAR_BOOL_CANCELLED_ATOM) {
        let _ = lane_ctx.heap.dec_rc_atomic_inner(res);
        debug_assert_eq!(lane_ctx.heap.live_objects(), 0);
        return ParBoolLaneResult::Cancelled;
    }
    if let Some(b) = res.as_bool() {
        debug_assert_eq!(lane_ctx.heap.live_objects(), 0);
        return ParBoolLaneResult::Bool(b);
    }
    let cloned = snapshot_word(&lane_ctx.heap, res);
    let _ = lane_ctx.heap.dec_rc_atomic_inner(res);
    debug_assert_eq!(lane_ctx.heap.live_objects(), 0);
    ParBoolLaneResult::Failure(cloned)
}

/// Combines all `len` eagerly evaluated `@cryptosafe` `full_scan` `ParBool`
/// branch results without early exit, propagating the first failure atom (if
/// any) using branchless selection and releasing every losing heap-allocated
/// atom cleanly (`live_objects() == 0`).
///
/// # Safety
/// `ctx` must be a live exclusively-borrowed [`RtContext`], and `words_ptr`
/// must point to `len` live owned [`Word`]s belonging to `ctx`.
#[expect(
    unsafe_code,
    reason = "C-ABI constant-time full-scan ParBool combiner with Perceus cleanup"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_par_bool_combine_full_scan(
    ctx: *mut RtContext,
    op_raw: u8,
    words_ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Caller guarantees valid `ctx` and `len` initialized `Word`s at `words_ptr`.
    let (Some(c), Some(words)) = (unsafe { ctx_mut(ctx) }, unsafe {
        slice_from_raw(words_ptr, len)
    }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let is_and = match op_raw {
        0 => true,
        1 => false,
        _ => return Word::atom(builtin_atom::TYPE_MISMATCH),
    };
    let mut acc: u64 = u64::from(is_and);
    let mut found_atom: u64 = 0;
    let mut winner_idx: usize = usize::MAX;
    for (idx, &w) in words.iter().enumerate() {
        let is_bool = u64::from(w.tag == tag::BOOL);
        let bool_mask = 0u64.wrapping_sub(is_bool);
        let bit = u64::from(w.payload != 0);
        let eff_bit = (bit & bool_mask) | (u64::from(is_and) & !bool_mask);
        acc = if is_and { acc & eff_bit } else { acc | eff_bit };
        let is_non_bool = 1 - is_bool;
        let take_winner = is_non_bool & (1 - found_atom);
        let idx_mask = 0usize.wrapping_sub(take_winner as usize);
        winner_idx = (idx & idx_mask) | (winner_idx & !idx_mask);
        found_atom |= is_non_bool;
    }
    let out = if winner_idx < words.len() {
        words[winner_idx]
    } else {
        Word::bool(acc != 0)
    };
    for (idx, &w) in words.iter().enumerate() {
        if idx != winner_idx {
            let _ = c.heap.dec_rc_inner(w);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[expect(unsafe_code, reason = "test thunk inspecting env counter word")]
    unsafe extern "C" fn trip_fuel_and_return_true(
        _ctx: *mut RtContext,
        env_ptr: *const Word,
        _cancel: *const u8,
    ) -> Word {
        // SAFETY: `env_ptr` points to 2 initialized test words: `[fuel_slot_addr, lane_calls_addr]`.
        let (slot_addr, calls_addr) = unsafe {
            (
                (*env_ptr).payload as usize,
                (*env_ptr.add(1)).payload as usize,
            )
        };
        let slot = std::ptr::with_exposed_provenance_mut::<u64>(slot_addr);
        let calls = std::ptr::with_exposed_provenance_mut::<u64>(calls_addr);
        // SAFETY: Test owns both stack locations exclusively for the duration of the serial call.
        unsafe {
            *calls += 1;
            *slot.add(1) = 1;
        }
        Word::bool(true)
    }

    #[expect(unsafe_code, reason = "test thunk recording whether lane 1 ran")]
    unsafe extern "C" fn bump_lane_calls(
        _ctx: *mut RtContext,
        env_ptr: *const Word,
        _cancel: *const u8,
    ) -> Word {
        // SAFETY: `env_ptr` points to 2 initialized test words: `[fuel_slot_addr, lane_calls_addr]`.
        let calls_addr = unsafe { (*env_ptr.add(1)).payload as usize };
        let calls = std::ptr::with_exposed_provenance_mut::<u64>(calls_addr);
        // SAFETY: Test owns `calls` exclusively for the duration of the serial call.
        unsafe {
            *calls += 1;
        }
        Word::bool(true)
    }

    #[test]
    #[expect(
        unsafe_code,
        reason = "calling C-ABI zed_rt_par_bool_run directly with stack fuel slot"
    )]
    fn serial_fueled_par_bool_exits_early_when_fuel_pre_tripped_or_tripped_in_lane0() {
        let mut ctx = RtContext::default();
        let mut fuel_slot = [0u64, 1u64];
        let mut calls = 0u64;
        let slot_addr = fuel_slot.as_mut_ptr().expose_provenance();
        let calls_addr = std::ptr::addr_of_mut!(calls).expose_provenance();
        let env = [Word::int(slot_addr as i64), Word::int(calls_addr as i64)];
        let lanes: [ParBoolLaneFn; 2] = [trip_fuel_and_return_true, bump_lane_calls];

        // SAFETY: `ctx` is live and `slot_addr` points to live stack `[u64; 2]`.
        let _ = unsafe { crate::abi_fuel::zed_rt_fuel_enter(&mut ctx, 1, slot_addr) };
        // 1. Pre-tripped fuel skips even lane 0 cleanly.
        // SAFETY: `ctx`, `lanes`, and `env` are valid for the duration of the C-ABI call.
        let pre = unsafe {
            zed_rt_par_bool_run(
                &mut ctx,
                0,
                lanes.as_ptr(),
                lanes.len(),
                env.as_ptr(),
                env.len(),
            )
        };
        assert_eq!(pre, Word::bool(true));
        assert_eq!(calls, 0);

        // 2. Lane 0 trips fuel mid-execution: lane 1 must NOT execute.
        fuel_slot[1] = 0;
        // SAFETY: `ctx`, `lanes`, and `env` are valid for the duration of the C-ABI call.
        let mid = unsafe {
            zed_rt_par_bool_run(
                &mut ctx,
                0,
                lanes.as_ptr(),
                lanes.len(),
                env.as_ptr(),
                env.len(),
            )
        };
        assert_eq!(mid, Word::bool(true));
        assert_eq!(calls, 1);
        assert_eq!(fuel_slot[1], 1);
        // 3. Untripped fuel runs both lanes serially to completion.
        fuel_slot[1] = 0;
        let both: [ParBoolLaneFn; 2] = [bump_lane_calls, bump_lane_calls];
        // SAFETY: `ctx`, `both`, and `env` are valid for the duration of the C-ABI call.
        let ok = unsafe {
            zed_rt_par_bool_run(
                &mut ctx,
                0,
                both.as_ptr(),
                both.len(),
                env.as_ptr(),
                env.len(),
            )
        };
        assert_eq!(ok, Word::bool(true));
        assert_eq!(calls, 3);
        assert_eq!(fuel_slot[1], 0);
        // SAFETY: `ctx` is live and matches the preceding `zed_rt_fuel_enter(1)`.
        unsafe { crate::abi_fuel::zed_rt_fuel_exit(&mut ctx, 1) };
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}
