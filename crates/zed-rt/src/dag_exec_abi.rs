//! C-ABI runtime entrypoints bridging Cranelift JIT/AOT `NodeKind::ParFork`
//! lowering with [`crate::HeartbeatScheduler`] and [`crate::CancelGroup`]
//! (`R7-02b/par-fork-plan`).

use std::sync::Arc;

use crate::abi::{ctx_mut, ctx_ref, slice_from_raw, slice_from_raw_mut};
use crate::cancel_group::{CancelToken, TaskPriority};
use crate::cancel_group_abi::{PAR_BOOL_CANCELLED_ATOM, ParBoolLaneFn};
use crate::cancel_group_clone::{ClonedWord, materialize_word, snapshot_word};
use crate::dag_exec::{
    ParForkOutcome, SpecBranchResult, SpecPolicyRuntime, eval_par_fork_all, eval_speculative_select,
};
use crate::heap::RtHeap;
use crate::heap::budget::{BudgetHold, SharedMemBudget};
use crate::heartbeat::resolve_executor_workers;
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom, tag};

/// Executes `lane_count` compiled `ParFork` (`JoinMode::All`) branch thunks
/// concurrently, writing all `lane_count` owned [`Word`]s into `out_ptr` and
/// returning `Word::unit()` on success or the lowest-index failure atom on error
/// (`live_objects() == 0` guaranteed on failure).
///
/// # Safety
/// `ctx` must be a valid exclusively-borrowed [`RtContext`]; `lanes_ptr` must
/// point to `lane_count` valid [`ParBoolLaneFn`] pointers; `env_ptr` must point
/// to `env_len` live atomically-promoted [`Word`]s; `out_ptr` must be writable
/// for `lane_count` [`Word`]s.
#[expect(unsafe_code, reason = "C-ABI ParFork JoinMode::All executor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_par_fork_all(
    ctx: *mut RtContext,
    lanes_ptr: *const ParBoolLaneFn,
    lane_count: usize,
    env_ptr: *const Word,
    env_len: usize,
    out_ptr: *mut Word,
) -> Word {
    // SAFETY: Caller guarantees valid C-ABI slices and writable aligned `out_ptr`.
    let Some(out_slice) = (unsafe { slice_from_raw_mut(out_ptr, lane_count) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    // Pre-filling with `Word::unit()` prevents uninitialized reads on any early error/cancel exit.
    out_slice.fill(Word::unit());
    // SAFETY: Caller guarantees valid aligned `lanes_ptr[..lane_count]` and `env_ptr[..env_len]`.
    let (Some(lanes), Some(env)) = (unsafe { slice_from_raw(lanes_ptr, lane_count) }, unsafe {
        slice_from_raw(env_ptr, env_len)
    }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    // SAFETY: Caller guarantees exclusively owned non-null `ctx`.
    let (cancelled, has_fuel) = match unsafe { ctx_ref(ctx.cast_const()) } {
        Some(c) => (c.is_cancelled(), !c.fuel.is_empty()),
        None => return Word::atom(builtin_atom::TYPE_MISMATCH),
    };
    if cancelled {
        return Word::atom(PAR_BOOL_CANCELLED_ATOM);
    }
    if has_fuel
        || lane_count <= 1
        || pool_worker_count(lane_count) <= 1
        || crate::shared_pool::is_nested_parallel_context()
    {
        let out_raw = if out_slice.is_empty() {
            std::ptr::null_mut()
        } else {
            out_slice.as_mut_ptr()
        };
        // SAFETY: Exclusive `ctx`, valid `lanes`, `env`, and `out_raw[..lane_count]`.
        return unsafe { run_all_serial(ctx, lanes, env, out_raw) };
    }
    // SAFETY: `ctx` validated non-null and exclusively borrowed above.
    let Some(parent) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    run_all_parallel(parent, lanes, env, out_slice)
}

/// Executes a compiled `JoinMode::SpeculativeSelect` `ParFork` node (`lanes[0]`
/// = condition thunk returning `Bool` or `Int` arm index; `lanes[1..]` = arm
/// thunks) with spare-worker admission, heap headroom cap, live winner promotion,
/// buffered non-taken failure suppression, and exact Perceus cleanup.
///
/// # Safety
/// `ctx` must be a valid exclusively-borrowed [`RtContext`]; `lanes_ptr` must
/// point to `lane_count >= 3` valid [`ParBoolLaneFn`] pointers; `env_ptr` must
/// point to `env_len` live atomically-promoted [`Word`]s.
#[expect(
    unsafe_code,
    reason = "C-ABI ParFork JoinMode::SpeculativeSelect executor"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_par_fork_spec_select(
    ctx: *mut RtContext,
    lanes_ptr: *const ParBoolLaneFn,
    lane_count: usize,
    spec_arm_mask: u32,
    headroom_pct: u8,
    env_ptr: *const Word,
    env_len: usize,
) -> Word {
    // SAFETY: Caller guarantees valid C-ABI slices.
    let (Some(lanes), Some(env)) = (unsafe { slice_from_raw(lanes_ptr, lane_count) }, unsafe {
        slice_from_raw(env_ptr, env_len)
    }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if lanes.len() < 3 {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    }
    // SAFETY: Caller guarantees exclusively owned non-null `ctx`.
    let (cancelled, has_fuel) = match unsafe { ctx_ref(ctx.cast_const()) } {
        Some(c) => (c.is_cancelled(), !c.fuel.is_empty()),
        None => return Word::atom(builtin_atom::TYPE_MISMATCH),
    };
    if cancelled {
        return Word::atom(PAR_BOOL_CANCELLED_ATOM);
    }
    if has_fuel
        || spec_arm_mask == 0
        || headroom_pct == 0
        || headroom_pct > 50
        || pool_worker_count(lanes.len()) <= 1
        || crate::shared_pool::is_nested_parallel_context()
    {
        // SAFETY: Exclusive `ctx` and valid `lanes`/`env`.
        return unsafe { run_spec_select_serial(ctx, lanes, env) };
    }
    // SAFETY: `ctx` validated non-null above.
    let Some(parent) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    run_spec_select_parallel(parent, lanes, spec_arm_mask, headroom_pct, env)
}

#[expect(unsafe_code, reason = "serial C-ABI ParFork::All invocation")]
unsafe fn run_all_serial(
    ctx: *mut RtContext,
    lanes: &[ParBoolLaneFn],
    env: &[Word],
    out_ptr: *mut Word,
) -> Word {
    for (idx, &lane_fn) in lanes.iter().enumerate() {
        // SAFETY: `ctx` exclusively owned between thunk invocations.
        let flag = unsafe { (&*ctx).cancel_flag_ptr() };
        // SAFETY: `lane_fn` is a valid compiled thunk.
        let res = unsafe { lane_fn(ctx, env.as_ptr(), flag) };
        // SAFETY: `ctx` exclusively owned after `lane_fn` returns.
        let is_fail = unsafe { is_failure_word(&(&*ctx).heap, res) };
        if is_fail {
            // SAFETY: Releasing already-completed lane results on `ctx` prevents leaks.
            let c = unsafe { &mut *ctx };
            for i in 0..idx {
                // SAFETY: `i < idx < lanes.len()`, so `out_ptr.add(i)` is initialized and in-bounds.
                let prev = unsafe { *out_ptr.add(i) };
                let _ = c.heap.dec_rc_atomic_inner(prev);
                // SAFETY: `i < idx < lanes.len()`, exclusive write access to `out_ptr.add(i)`.
                unsafe { *out_ptr.add(i) = Word::unit() };
            }
            return res;
        }
        // SAFETY: `idx < lanes.len()`, `out_ptr` has room for `lanes.len()` words.
        unsafe { *out_ptr.add(idx) = res };
    }
    Word::unit()
}

fn run_all_parallel(
    parent: &mut RtContext,
    lanes: &[ParBoolLaneFn],
    env: &[Word],
    out_slice: &mut [Word],
) -> Word {
    let Ok(sched) = crate::shared_pool::shared_pool() else {
        return Word::atom(builtin_atom::ALLOC_FAILED);
    };
    let _depth = crate::shared_pool::enter_depth_guard();
    let stack_limit = parent.stack.limit();
    let shared_budget = SharedMemBudget::from_heap(&parent.heap);
    let env_addr = env.as_ptr().expose_provenance();
    let parent_tok = parent.cancel_token().cloned();

    let outcome = eval_par_fork_all(lanes.len(), sched, parent_tok.as_ref(), |idx, tok, _| {
        let mut lane_ctx = make_lane_ctx_shared(stack_limit, shared_budget.as_ref(), tok);
        let flag = lane_ctx.cancel_flag_ptr();
        #[expect(
            unsafe_code,
            reason = "invoking compiled ParFork lane thunk on exclusive lane_ctx"
        )]
        // SAFETY: `lane_ctx` is exclusively owned, `env_addr` points to immutable live `Word`s.
        let res = unsafe {
            let env_raw = std::ptr::with_exposed_provenance::<Word>(env_addr);
            (lanes[idx])(&raw mut lane_ctx, env_raw, flag)
        };
        snapshot_and_hold_lane(&mut lane_ctx, tok, res)
    });
    match outcome {
        ParForkOutcome::Values(held_vals) => {
            let mut vals = Vec::with_capacity(held_vals.len());
            for (cw, hold) in held_vals {
                drop(hold);
                vals.push(cw);
            }
            materialize_outputs_atomic(&mut parent.heap, vals, out_slice)
        }
        ParForkOutcome::Failure(cw) => {
            out_slice.fill(Word::unit());
            materialize_word(&mut parent.heap, cw)
        }
        ParForkOutcome::Cancelled | ParForkOutcome::Selected { .. } => {
            out_slice.fill(Word::unit());
            Word::atom(PAR_BOOL_CANCELLED_ATOM)
        }
    }
}

/// Materializes `vals` into `out_slice`, rolling back any already-materialized
/// prefix and returning `#alloc_failed` if `heap` hits its memory budget.
pub(crate) fn materialize_outputs_atomic(
    heap: &mut RtHeap,
    vals: Vec<ClonedWord>,
    out_slice: &mut [Word],
) -> Word {
    for (i, (dst, cw)) in out_slice.iter_mut().zip(vals).enumerate() {
        let w = materialize_word(heap, cw);
        if w == Word::atom(builtin_atom::ALLOC_FAILED) {
            for prev in &mut out_slice[..i] {
                let _ = heap.dec_rc_atomic_inner(*prev);
                *prev = Word::unit();
            }
            for rest in &mut out_slice[i..] {
                *rest = Word::unit();
            }
            return Word::atom(builtin_atom::ALLOC_FAILED);
        }
        *dst = w;
    }
    Word::unit()
}

#[expect(unsafe_code, reason = "serial C-ABI SpeculativeSelect fallback")]
unsafe fn run_spec_select_serial(
    ctx: *mut RtContext,
    lanes: &[ParBoolLaneFn],
    env: &[Word],
) -> Word {
    // SAFETY: `ctx` is exclusively owned.
    let flag = unsafe { (&*ctx).cancel_flag_ptr() };
    // SAFETY: `lanes[0]` is a valid compiled condition thunk.
    let cond_w = unsafe { (lanes[0])(ctx, env.as_ptr(), flag) };
    // SAFETY: `ctx` exclusively owned after condition thunk returns.
    if unsafe { is_failure_word(&(&*ctx).heap, cond_w) } {
        return cond_w;
    }
    let Some(arm_idx) = decode_select_arm_index(cond_w, lanes.len() - 1) else {
        // SAFETY: `ctx` is exclusively owned; release non-scalar condition word before failing.
        unsafe {
            let _ = (&mut *ctx).heap.dec_rc_atomic_inner(cond_w);
        }
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    // SAFETY: `1 + arm_idx < lanes.len()`.
    unsafe { (lanes[1 + arm_idx])(ctx, env.as_ptr(), flag) }
}

fn run_spec_select_parallel(
    parent: &mut RtContext,
    lanes: &[ParBoolLaneFn],
    spec_arm_mask: u32,
    headroom_pct: u8,
    env: &[Word],
) -> Word {
    let arm_count = lanes.len() - 1;
    let Ok(sched) = crate::shared_pool::shared_pool() else {
        return Word::atom(builtin_atom::ALLOC_FAILED);
    };
    let _depth = crate::shared_pool::enter_depth_guard();
    let stack_limit = parent.stack.limit();
    let shared_budget = SharedMemBudget::from_heap(&parent.heap);
    let mem_budget = shared_budget.as_ref().map(|sb| sb.limit());
    let spec_shared = shared_budget.as_ref().map(|root| {
        let cap = root
            .limit()
            .saturating_mul(u64::from(headroom_pct.min(100)))
            / 100;
        SharedMemBudget::with_parent(cap, Arc::clone(root))
    });
    let no_spec = spec_shared.as_ref().is_some_and(|s| s.limit() == 0);
    let env_addr = env.as_ptr().expose_provenance();
    let parent_tok = parent.cancel_token().cloned();
    let policy = SpecPolicyRuntime {
        no_speculate: no_spec,
        spec_mem_headroom_pct: headroom_pct,
        spec_arm_mask,
        remaining_mem_bytes: mem_budget,
        spec_alloc_estimate_bytes: 0,
    };
    let mut dummy_sink: Vec<u8> = Vec::new();
    let (outcome, _) = eval_speculative_select(
        arm_count,
        policy,
        sched,
        parent_tok.as_ref(),
        |tok| {
            run_spec_cond_lane(
                lanes[0],
                arm_count,
                stack_limit,
                shared_budget.as_ref(),
                env_addr,
                tok,
            )
        },
        |arm_idx, tok, _tx| {
            run_spec_arm_lane(
                lanes[1 + arm_idx],
                stack_limit,
                shared_budget.as_ref(),
                spec_shared.as_ref(),
                env_addr,
                tok,
            )
        },
        &mut dummy_sink,
    );
    match outcome {
        ParForkOutcome::Selected {
            value: (cw, hold), ..
        } => {
            drop(hold);
            materialize_word(&mut parent.heap, cw)
        }
        ParForkOutcome::Failure(value) => materialize_word(&mut parent.heap, value),
        ParForkOutcome::Cancelled | ParForkOutcome::Values(_) => {
            Word::atom(PAR_BOOL_CANCELLED_ATOM)
        }
    }
}

fn run_spec_cond_lane(
    cond_fn: ParBoolLaneFn,
    arm_count: usize,
    stack_limit: u32,
    shared_budget: Option<&Arc<SharedMemBudget>>,
    env_addr: usize,
    tok: &CancelToken,
) -> SpecBranchResult<usize, ClonedWord> {
    let mut lane_ctx = make_lane_ctx_shared(stack_limit, shared_budget, tok);
    let flag = lane_ctx.cancel_flag_ptr();
    #[expect(
        unsafe_code,
        reason = "invoking compiled condition thunk on exclusive lane_ctx"
    )]
    // SAFETY: Exclusive `lane_ctx`, valid `cond_fn`, and immutable `env`.
    let w = unsafe {
        let env_raw = std::ptr::with_exposed_provenance::<Word>(env_addr);
        cond_fn(&raw mut lane_ctx, env_raw, flag)
    };
    if tok.is_cancelled() || w == Word::atom(PAR_BOOL_CANCELLED_ATOM) {
        let _ = lane_ctx.heap.dec_rc_atomic_inner(w);
        return SpecBranchResult::Cancelled;
    }
    if is_failure_word(&lane_ctx.heap, w) {
        let cw = snapshot_word(&lane_ctx.heap, w);
        let _ = lane_ctx.heap.dec_rc_atomic_inner(w);
        return SpecBranchResult::Err(cw);
    }
    match decode_select_arm_index(w, arm_count) {
        Some(idx) => SpecBranchResult::Ok(idx),
        None => {
            let _ = lane_ctx.heap.dec_rc_atomic_inner(w);
            SpecBranchResult::Err(snapshot_word(
                &lane_ctx.heap,
                Word::atom(builtin_atom::TYPE_MISMATCH),
            ))
        }
    }
}

fn run_spec_arm_lane(
    arm_fn: ParBoolLaneFn,
    stack_limit: u32,
    shared_budget: Option<&Arc<SharedMemBudget>>,
    spec_shared: Option<&Arc<SharedMemBudget>>,
    env_addr: usize,
    tok: &CancelToken,
) -> SpecBranchResult<(ClonedWord, BudgetHold), ClonedWord> {
    let is_spec = tok.priority() == TaskPriority::Speculative;
    let arm_spec = if is_spec {
        spec_shared.map(|sp| SharedMemBudget::with_parent(sp.limit(), Arc::clone(sp)))
    } else {
        None
    };
    let active_pool = if is_spec {
        arm_spec.as_ref().or(shared_budget)
    } else {
        shared_budget
    };
    let mut lane_ctx = make_lane_ctx_shared(stack_limit, active_pool, tok);
    let flag = lane_ctx.cancel_flag_ptr();
    #[expect(
        unsafe_code,
        reason = "invoking compiled speculative arm thunk on exclusive lane_ctx"
    )]
    // SAFETY: Exclusive `lane_ctx`, valid `arm_fn`, and immutable `env`.
    let w = unsafe {
        let env_raw = std::ptr::with_exposed_provenance::<Word>(env_addr);
        arm_fn(&raw mut lane_ctx, env_raw, flag)
    };
    if is_spec
        && arm_spec.as_ref().is_some_and(|ab| ab.tripped())
        && w == Word::atom(builtin_atom::ALLOC_FAILED)
    {
        let _ = lane_ctx.heap.dec_rc_atomic_inner(w);
        return SpecBranchResult::Cancelled;
    }
    snapshot_and_hold_lane(&mut lane_ctx, tok, w)
}

pub(crate) fn make_lane_ctx_shared(
    stack_limit: u32,
    shared_budget: Option<&Arc<SharedMemBudget>>,
    tok: &CancelToken,
) -> RtContext {
    let mut lane_ctx = match shared_budget {
        Some(sb) => {
            let mut ctx = RtContext::with_limits(stack_limit, sb.limit());
            ctx.heap.set_shared_budget(Arc::clone(sb));
            ctx
        }
        None => RtContext::new(stack_limit),
    };
    let _ = lane_ctx.set_cancel_token(Some(tok.clone()));
    lane_ctx
}

fn snapshot_and_hold_lane(
    lane_ctx: &mut RtContext,
    tok: &CancelToken,
    res: Word,
) -> SpecBranchResult<(ClonedWord, BudgetHold), ClonedWord> {
    if tok.is_cancelled() || res == Word::atom(PAR_BOOL_CANCELLED_ATOM) {
        let _ = lane_ctx.heap.dec_rc_atomic_inner(res);
        return SpecBranchResult::Cancelled;
    }
    let fail = is_failure_word(&lane_ctx.heap, res);
    let cw = snapshot_word(&lane_ctx.heap, res);
    if fail {
        let _ = lane_ctx.heap.dec_rc_atomic_inner(res);
        SpecBranchResult::Err(cw)
    } else {
        let hold = lane_ctx.heap.hold_and_release_word(res);
        SpecBranchResult::Ok((cw, hold))
    }
}

const RESERVED_INTERNAL_TAG_MIN: u32 = u32::MAX - 3;

#[inline]
pub(crate) fn is_failure_word(heap: &RtHeap, w: Word) -> bool {
    w.tag == tag::ATOM
        || (w.tag == tag::HEAP_PTR
            && w.payload != 0
            && heap
                .atom_payload_parts_inner(w)
                .is_ok_and(|(id, _)| id < RESERVED_INTERNAL_TAG_MIN))
}

#[inline]
fn decode_select_arm_index(cond: Word, arm_count: usize) -> Option<usize> {
    if let Some(b) = cond.as_bool() {
        let idx = if b { 0 } else { 1 };
        (idx < arm_count).then_some(idx)
    } else if let Some(i) = cond.as_int() {
        let idx = usize::try_from(i).ok()?;
        (idx < arm_count).then_some(idx)
    } else {
        None
    }
}

#[inline]
pub(crate) fn pool_worker_count(work_items: usize) -> usize {
    if work_items <= 1 {
        return 1;
    }
    resolve_executor_workers(0, None, work_items, 2, 2, 4).min(work_items)
}
