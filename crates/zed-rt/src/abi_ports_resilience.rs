//! C-ABI (`extern "C"`) runtime entrypoints for port resilience policies
//! (`timeout`, `retry`, `hedge`, `breaker`, `rate`, `bound`) (`R5-01a/resilience`).

use crate::abi::{ctx_mut, error_atom};
use crate::abi_ports_store::{decode_u64, u64_to_word};
use crate::port_policy::{PolicyError, QueuePushOutcome};
use crate::rt_state_ext::RtPolicyTable;
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

fn decode_i64(w: Word) -> Result<i64, Word> {
    w.as_int().ok_or(Word::atom(builtin_atom::TYPE_MISMATCH))
}

fn decode_bool(w: Word) -> Result<bool, Word> {
    w.as_bool().ok_or(Word::atom(builtin_atom::TYPE_MISMATCH))
}

fn policy_err_word(err: &PolicyError) -> Word {
    match err {
        PolicyError::RateLimited { .. } => Word::atom(builtin_atom::RATE_LIMITED),
        other => other.to_atom_word(),
    }
}

/// Checks `@timeout(budget_ns)` against `elapsed_ns`, returning `#ok`, `#timeout`, or `#invalidLimit`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI timeout resilience policy entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_policy_timeout(
    ctx: *mut RtContext,
    budget_ns: Word,
    elapsed_ns: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = c.check_limits(1) {
        return atom;
    }
    let (Ok(b), Ok(e)) = (decode_i64(budget_ns), decode_i64(elapsed_ns)) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match RtPolicyTable::check_timeout(b, e) {
        Ok(()) => Word::atom(builtin_atom::OK),
        Err(ref err) => policy_err_word(err),
    }
}

/// Executes deterministic `retry(max_retries, backoff:)` returning `(attempts, total_backoff_ns)`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI retry resilience policy entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_policy_retry(
    ctx: *mut RtContext,
    mr_t: u64,
    mr_p: u64,
    bd_t: u64,
    bd_p: u64,
    fc_t: u64,
    fc_p: u64,
    id_t: u64,
    id_p: u64,
) -> Word {
    // SAFETY: Caller passes valid boxed Word raw parts belonging to `ctx`.
    let (max_retries, base_delay_ns, fail_count, idempotent) = unsafe {
        (
            Word::from_raw_parts(mr_t, mr_p),
            Word::from_raw_parts(bd_t, bd_p),
            Word::from_raw_parts(fc_t, fc_p),
            Word::from_raw_parts(id_t, id_p),
        )
    };
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = c.check_limits(1) {
        return atom;
    }
    let (Ok(mr), Ok(bd), Ok(fc), Ok(idem)) = (
        decode_i64(max_retries),
        decode_i64(base_delay_ns),
        decode_i64(fail_count),
        decode_bool(idempotent),
    ) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let (attempts, backoff) = match RtPolicyTable::run_retry(mr, bd, fc, idem) {
        Ok(pair) => pair,
        Err(ref err) => return policy_err_word(err),
    };
    let Ok(b_i64) = i64::try_from(backoff) else {
        return Word::atom(builtin_atom::INT_OVERFLOW);
    };
    match c
        .heap
        .alloc_tuple_inner(&[Word::int(i64::from(attempts)), Word::int(b_i64)])
    {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Executes deterministic `hedge(timeout:)` racing two legs, returning `(winner_code, elapsed_ns)`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI hedge resilience policy entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_policy_hedge(
    ctx: *mut RtContext,
    ha_t: u64,
    ha_p: u64,
    pr_t: u64,
    pr_p: u64,
    sc_t: u64,
    sc_p: u64,
    id_t: u64,
    id_p: u64,
) -> Word {
    // SAFETY: Caller passes valid boxed Word raw parts belonging to `ctx`.
    let (hedge_after_ns, primary_ns, secondary_ns, idempotent) = unsafe {
        (
            Word::from_raw_parts(ha_t, ha_p),
            Word::from_raw_parts(pr_t, pr_p),
            Word::from_raw_parts(sc_t, sc_p),
            Word::from_raw_parts(id_t, id_p),
        )
    };
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = c.check_limits(1) {
        return atom;
    }
    let (Ok(ha), Ok(p), Ok(s), Ok(idem)) = (
        decode_i64(hedge_after_ns),
        decode_i64(primary_ns),
        decode_i64(secondary_ns),
        decode_bool(idempotent),
    ) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let (winner, elapsed) = match RtPolicyTable::run_hedge(ha, p, s, idem) {
        Ok(pair) => pair,
        Err(ref err) => return policy_err_word(err),
    };
    let Ok(e_i64) = i64::try_from(elapsed) else {
        return Word::atom(builtin_atom::INT_OVERFLOW);
    };
    match c
        .heap
        .alloc_tuple_inner(&[Word::int(winner), Word::int(e_i64)])
    {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Allocates a [`crate::port_policy::CircuitBreaker`] handle.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI circuit breaker creation entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_policy_breaker_new(
    ctx: *mut RtContext,
    threshold: Word,
    cooldown_ns: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = c.check_limits(1) {
        return atom;
    }
    let (Ok(t), Ok(cd)) = (decode_i64(threshold), decode_i64(cooldown_ns)) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.policies_mut().new_breaker(t, cd) {
        Ok(id) => u64_to_word(id),
        Err(ref err) => policy_err_word(err),
    }
}

/// Evaluates one call through circuit breaker `handle` at `now_ns`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI circuit breaker call entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_policy_breaker_call(
    ctx: *mut RtContext,
    h_t: u64,
    h_p: u64,
    ok_t: u64,
    ok_p: u64,
    now_t: u64,
    now_p: u64,
) -> Word {
    // SAFETY: Caller passes valid boxed Word raw parts belonging to `ctx`.
    let (handle, ok, now_ns) = unsafe {
        (
            Word::from_raw_parts(h_t, h_p),
            Word::from_raw_parts(ok_t, ok_p),
            Word::from_raw_parts(now_t, now_p),
        )
    };
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = c.check_limits(1) {
        return atom;
    }
    let (Ok(id), Ok(is_ok), Ok(now)) = (decode_u64(handle), decode_bool(ok), decode_i64(now_ns))
    else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.policies_mut().breaker_call(id, is_ok, now) {
        Ok(true) => Word::atom(builtin_atom::OK),
        Ok(false) => Word::atom(builtin_atom::IO_ERROR),
        Err(ref err) => policy_err_word(err),
    }
}

/// Allocates a [`crate::port_policy::RateLimiter`] handle.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI rate limiter creation entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_policy_rate_new(
    ctx: *mut RtContext,
    b_t: u64,
    b_p: u64,
    p_t: u64,
    p_p: u64,
    s_t: u64,
    s_p: u64,
) -> Word {
    // SAFETY: Caller passes valid boxed Word raw parts belonging to `ctx`.
    let (burst, period_ns, start_ns) = unsafe {
        (
            Word::from_raw_parts(b_t, b_p),
            Word::from_raw_parts(p_t, p_p),
            Word::from_raw_parts(s_t, s_p),
        )
    };
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = c.check_limits(1) {
        return atom;
    }
    let (Ok(b), Ok(p), Ok(s)) = (
        decode_i64(burst),
        decode_i64(period_ns),
        decode_i64(start_ns),
    ) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.policies_mut().new_rate(b, p, s) {
        Ok(id) => u64_to_word(id),
        Err(ref err) => policy_err_word(err),
    }
}

/// Acquires one token from rate limiter `handle` at `now_ns` (`#ok` or `#rateLimited`).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI rate limiter acquire entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_policy_rate_allow(
    ctx: *mut RtContext,
    handle: Word,
    now_ns: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = c.check_limits(1) {
        return atom;
    }
    let (Ok(id), Ok(now)) = (decode_u64(handle), decode_i64(now_ns)) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.policies_mut().rate_allow(id, now) {
        Ok(()) => Word::atom(builtin_atom::OK),
        Err(ref err) => policy_err_word(err),
    }
}

/// Allocates a [`crate::port_policy::BoundedPortQueue`] handle (`mode`: 0..=3).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI bounded port queue creation entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_policy_bound_new(
    ctx: *mut RtContext,
    capacity: Word,
    mode: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = c.check_limits(1) {
        return atom;
    }
    let (Ok(cap), Ok(m)) = (decode_i64(capacity), decode_i64(mode)) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.policies_mut().new_bound(cap, m) {
        Ok(id) => u64_to_word(id),
        Err(ref err) => policy_err_word(err),
    }
}

/// Pushes an integer item into bounded queue `handle`, returning `#ok` or `#full`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI bounded port queue push entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_policy_bound_push(
    ctx: *mut RtContext,
    handle: Word,
    item: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = c.check_limits(1) {
        return atom;
    }
    let (Ok(id), Ok(val)) = (decode_u64(handle), decode_i64(item)) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.policies_mut().bound_push(id, val) {
        Ok(QueuePushOutcome::Enqueued | QueuePushOutcome::DroppedOldest(_)) => {
            Word::atom(builtin_atom::OK)
        }
        Ok(
            QueuePushOutcome::Full(_)
            | QueuePushOutcome::DroppedNewest(_)
            | QueuePushOutcome::Blocked(_),
        ) => Word::atom(builtin_atom::FULL),
        Err(ref err) => policy_err_word(err),
    }
}

/// Pops the oldest integer item from bounded queue `handle`, or `#empty` when empty.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI bounded port queue pop entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_policy_bound_pop(ctx: *mut RtContext, handle: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = c.check_limits(1) {
        return atom;
    }
    let id = match decode_u64(handle) {
        Ok(v) => v,
        Err(atom) => return atom,
    };
    match c.policies_mut().bound_pop(id) {
        Ok(Some(v)) => Word::int(v),
        Ok(None) => Word::atom(builtin_atom::EMPTY),
        Err(ref err) => policy_err_word(err),
    }
}
