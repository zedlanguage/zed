//! Bit-identical parallel tree reduction and prefix-scan runtime over
//! [`HeartbeatScheduler`] (`design/03-03 §3.4`, `design/05-05 §2`).
//!
//! Guarantees:
//! - **Exact canonical binary-decomposition tree** (`p = max 2^k < n`): outputs
//!   are **bit-for-bit identical** across `1..=256` worker threads, `Timed` vs
//!   `DeterministicTicks` vs `Manual` heartbeat modes, and sequential reducers
//!   even for non-associative IEEE-754 `f64` operations (`-0.0`, `+0.0`,
//!   signaling/payload NaNs canonicalized to `CANON_NAN_BITS`, `±Inf`,
//!   subnormals, and catastrophic cancellation).
//! - **Zero `unsafe`**, **zero process globals**, and **zero heap allocations**
//!   on inline sequential canonical-tree reductions (fixed 65-slot stack bound
//!   covering any slice length `< 2^64`).
//! - **Strict left-most error and panic determinism** across all worker counts.

#![forbid(unsafe_code)]

pub mod par_search;

use crate::heartbeat::{HeartbeatScheduler, WorkerCtx, canonical_tree_split};
pub use crate::par_fold_f64::{
    F64ReduceOp, NeumaierPair, f64_max_ieee, f64_min_ieee, par_fold_f64_canonical,
    par_fold_f64_canonical_with_init, par_fold_f64_compensated, par_fold_f64_compensated_with_init,
    par_fold_f64_exact, par_fold_f64_exact_acc,
};
pub use crate::par_fold_scan::{
    ScanKind, par_scan_canonical, par_scan_canonical_with_total, try_par_scan_canonical,
};
pub use crate::par_fold_seq::{
    par_fold_pam, par_fold_pam_cached, par_fold_pam_map, par_fold_seq, par_fold_seq_cached,
    par_fold_seq_canonical, par_fold_seq_exact_cached, par_fold_seq_f64_canonical,
    par_fold_seq_f64_compensated, par_fold_seq_f64_exact, par_fold_seq_map,
    par_fold_seq_range_summary, try_par_fold_seq_canonical,
};

/// Upper bound on canonical binary-decomposition tree height for any 64-bit slice.
///
/// Any slice length `n <= usize::MAX < 2^64` has canonical tree height `<= 64`,
/// so 65 stack slots suffice with zero heap allocations.
pub(crate) const MAX_CANON_DEPTH: usize = 65;

/// Reduces `slice` on Zed's exact canonical balanced binary-decomposition tree
/// (`p = max 2^k < n`) over `sched`.
///
/// Returns `identity` when `slice` is empty. Outputs are bit-identical across
/// any worker count and heartbeat schedule.
pub fn par_fold_canonical_tree<T, C>(
    sched: &HeartbeatScheduler,
    slice: &[T],
    identity: T,
    combine: &C,
) -> T
where
    T: Clone + Send + Sync,
    C: Fn(T, T) -> T + Sync,
{
    par_fold_map(sched, slice, identity, &Clone::clone, combine)
}

/// Reduces `slice` on Zed's exact canonical binary-decomposition tree strictly
/// inline on the caller thread (zero scheduler, zero task spawns, zero heap
/// allocation), bit-identical to [`par_fold_canonical_tree`] at every worker
/// count. Returns `identity` when `slice` is empty.
pub fn fold_canonical_serial<T, C>(slice: &[T], identity: T, combine: &C) -> T
where
    T: Clone,
    C: Fn(T, T) -> T,
{
    if slice.is_empty() {
        return identity;
    }
    reduce_canonical_leaf(slice, &Clone::clone, combine)
}

/// Fused parallel map-reduce on Zed's canonical binary-decomposition tree with
/// zero intermediate collection materialization.
///
/// Applies `map` to each element at its leaf and combines partial results at
/// exact canonical split points `p = max 2^k < n`. Returns `identity` on empty
/// input.
pub fn par_fold_map<T, R, M, C>(
    sched: &HeartbeatScheduler,
    slice: &[T],
    identity: R,
    map: &M,
    combine: &C,
) -> R
where
    T: Sync,
    R: Send,
    M: Fn(&T) -> R + Sync,
    C: Fn(R, R) -> R + Sync,
{
    if slice.is_empty() {
        return identity;
    }
    if slice.len() <= sched.config().min_grain || sched.worker_count() <= 1 {
        return reduce_canonical_leaf(slice, map, combine);
    }
    sched.scope(|ctx| par_fold_map_nonempty(ctx, slice, map, combine))
}

/// Fallible canonical-tree reduction over `slice` with **strictly left-most
/// error and panic determinism** across all worker counts and schedules.
///
/// Returns `Ok(identity)` when `slice` is empty.
pub fn try_par_fold_canonical_tree<T, E, C>(
    sched: &HeartbeatScheduler,
    slice: &[T],
    identity: T,
    combine: &C,
) -> Result<T, E>
where
    T: Clone + Send + Sync,
    E: Send,
    C: Fn(T, T) -> Result<T, E> + Sync,
{
    try_par_fold_map(sched, slice, identity, &|x: &T| Ok(x.clone()), combine)
}

/// Fallible fused parallel map-reduce on Zed's canonical tree with **strictly
/// left-most error and panic determinism** across all worker counts and
/// schedules.
///
/// Returns `Ok(identity)` when `slice` is empty.
pub fn try_par_fold_map<T, R, E, M, C>(
    sched: &HeartbeatScheduler,
    slice: &[T],
    identity: R,
    map: &M,
    combine: &C,
) -> Result<R, E>
where
    T: Sync,
    R: Send,
    E: Send,
    M: Fn(&T) -> Result<R, E> + Sync,
    C: Fn(R, R) -> Result<R, E> + Sync,
{
    if slice.is_empty() {
        return Ok(identity);
    }
    if slice.len() <= sched.config().min_grain || sched.worker_count() <= 1 {
        return try_reduce_canonical_leaf(slice, map, combine);
    }
    sched.scope(|ctx| try_par_fold_map_nonempty(ctx, slice, map, combine))
}

/// Scoped fused parallel map-reduce executing inside an existing [`WorkerCtx`].
///
/// Uses a fixed 65-slot stack array on inline paths (**zero heap allocation**)
/// and promotes siblings via [`WorkerCtx`] strictly when heartbeat pulses fire.
pub fn par_fold_map_ctx<T, R, M, C>(
    ctx: &WorkerCtx<'_>,
    slice: &[T],
    identity: R,
    map: &M,
    combine: &C,
) -> R
where
    T: Sync,
    R: Send,
    M: Fn(&T) -> R + Sync,
    C: Fn(R, R) -> R + Sync,
{
    if slice.is_empty() {
        return identity;
    }
    par_fold_map_nonempty(ctx, slice, map, combine)
}

enum CanonFrame<'a, T, R> {
    RightPending(&'a [T]),
    LeftReady(R),
}

/// Zero-atomic, zero-allocation sequential canonical binary-decomposition leaf
/// reducer (`p = max 2^k < n`), bit-identical to recursive canonical splitting.
pub(crate) fn reduce_canonical_leaf<T, R, M, C>(slice: &[T], map: &M, combine: &C) -> R
where
    M: Fn(&T) -> R,
    C: Fn(R, R) -> R,
{
    let mut blocks: [Option<R>; MAX_CANON_DEPTH] = [const { None }; MAX_CANON_DEPTH];
    let mut mask = 0u64;
    let last_idx = slice.len() - 1;
    let push_carry = |mut cur: R, blocks: &mut [Option<R>; MAX_CANON_DEPTH], mask: &mut u64| {
        let mut h = 0usize;
        while (*mask >> h) & 1 != 0 {
            *mask &= !(1u64 << h);
            if let Some(prev) = blocks[h].take() {
                cur = combine(prev, cur);
            }
            h += 1;
        }
        (cur, h)
    };
    for item in &slice[..last_idx] {
        let (cur, h) = push_carry(map(item), &mut blocks, &mut mask);
        blocks[h] = Some(cur);
        mask |= 1u64 << h;
    }
    let (mut cur, _) = push_carry(map(&slice[last_idx]), &mut blocks, &mut mask);
    while mask != 0 {
        let k = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        if let Some(prev) = blocks[k].take() {
            cur = combine(prev, cur);
        }
    }
    cur
}

/// Zero-atomic, zero-allocation fallible canonical leaf reducer executing in
/// exact left-to-right canonical post-order (preserving leftmost error/panic).
pub(crate) fn try_reduce_canonical_leaf<T, R, E, M, C>(
    slice: &[T],
    map: &M,
    combine: &C,
) -> Result<R, E>
where
    M: Fn(&T) -> Result<R, E>,
    C: Fn(R, R) -> Result<R, E>,
{
    let mut blocks: [Option<R>; MAX_CANON_DEPTH] = [const { None }; MAX_CANON_DEPTH];
    let mut mask = 0u64;
    let last_idx = slice.len() - 1;
    let push_carry = |mut cur: R,
                      blocks: &mut [Option<R>; MAX_CANON_DEPTH],
                      mask: &mut u64|
     -> Result<(R, usize), E> {
        let mut h = 0usize;
        while (*mask >> h) & 1 != 0 {
            *mask &= !(1u64 << h);
            if let Some(prev) = blocks[h].take() {
                cur = combine(prev, cur)?;
            }
            h += 1;
        }
        Ok((cur, h))
    };
    for item in &slice[..last_idx] {
        let (cur, h) = push_carry(map(item)?, &mut blocks, &mut mask)?;
        blocks[h] = Some(cur);
        mask |= 1u64 << h;
    }
    let (mut cur, _) = push_carry(map(&slice[last_idx])?, &mut blocks, &mut mask)?;
    while mask != 0 {
        let k = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        if let Some(prev) = blocks[k].take() {
            cur = combine(prev, cur)?;
        }
    }
    Ok(cur)
}

pub(crate) fn par_fold_map_nonempty<T, R, M, C>(
    ctx: &WorkerCtx<'_>,
    slice: &[T],
    map: &M,
    combine: &C,
) -> R
where
    T: Sync,
    R: Send,
    M: Fn(&T) -> R + Sync,
    C: Fn(R, R) -> R + Sync,
{
    let grain = ctx.min_grain();
    let mut frames: [Option<CanonFrame<'_, T, R>>; MAX_CANON_DEPTH] =
        [const { None }; MAX_CANON_DEPTH];
    let mut sp = 0usize;
    let mut cur_slice = slice;
    loop {
        let mut cur_val = loop {
            if cur_slice.len() <= grain {
                break if cur_slice.len() == 1 {
                    map(&cur_slice[0])
                } else {
                    reduce_canonical_leaf(cur_slice, map, combine)
                };
            }
            let p = canonical_tree_split(cur_slice.len());
            let (left, right) = cur_slice.split_at(p);
            if ctx.should_promote_coarse(right.len()) {
                let (lo, ro) = ctx.join_forced_promote(
                    |c| par_fold_map_nonempty(c, left, map, combine),
                    |c| par_fold_map_nonempty(c, right, map, combine),
                );
                break combine(lo, ro);
            }
            ctx.record_inline_join();
            frames[sp] = Some(CanonFrame::RightPending(right));
            sp += 1;
            cur_slice = left;
        };
        loop {
            if sp == 0 {
                return cur_val;
            }
            sp -= 1;
            if let Some(frame) = frames[sp].take() {
                match frame {
                    CanonFrame::LeftReady(left_val) => {
                        cur_val = combine(left_val, cur_val);
                    }
                    CanonFrame::RightPending(right_slice) => {
                        frames[sp] = Some(CanonFrame::LeftReady(cur_val));
                        sp += 1;
                        cur_slice = right_slice;
                        break;
                    }
                }
            }
        }
    }
}

/// Scoped fallible fused parallel map-reduce executing inside an existing
/// [`WorkerCtx`] with strictly left-most error propagation.
pub fn try_par_fold_map_ctx<T, R, E, M, C>(
    ctx: &WorkerCtx<'_>,
    slice: &[T],
    identity: R,
    map: &M,
    combine: &C,
) -> Result<R, E>
where
    T: Sync,
    R: Send,
    E: Send,
    M: Fn(&T) -> Result<R, E> + Sync,
    C: Fn(R, R) -> Result<R, E> + Sync,
{
    if slice.is_empty() {
        return Ok(identity);
    }
    try_par_fold_map_nonempty(ctx, slice, map, combine)
}

#[inline]
pub(crate) fn combine_left_most_err<R, E, C>(
    left: Result<R, E>,
    right: Result<R, E>,
    combine: &C,
) -> Result<R, E>
where
    C: Fn(R, R) -> Result<R, E>,
{
    match (left, right) {
        (Err(left_err), _) => Err(left_err),
        (Ok(_), Err(right_err)) => Err(right_err),
        (Ok(l), Ok(r)) => combine(l, r),
    }
}

fn try_par_fold_map_nonempty<T, R, E, M, C>(
    ctx: &WorkerCtx<'_>,
    slice: &[T],
    map: &M,
    combine: &C,
) -> Result<R, E>
where
    T: Sync,
    R: Send,
    E: Send,
    M: Fn(&T) -> Result<R, E> + Sync,
    C: Fn(R, R) -> Result<R, E> + Sync,
{
    try_par_fold_map_scaled(ctx, slice, ctx.min_grain(), 1, map, combine)
}

/// Fallible canonical-tree reduction with explicit leaf grain and per-item
/// element weight `elem_scale` (e.g., `32` for radix-32 `PVec` leaf slices).
pub(crate) fn try_par_fold_map_scaled<T, R, E, M, C>(
    ctx: &WorkerCtx<'_>,
    slice: &[T],
    grain: usize,
    elem_scale: usize,
    map: &M,
    combine: &C,
) -> Result<R, E>
where
    T: Sync,
    R: Send,
    E: Send,
    M: Fn(&T) -> Result<R, E> + Sync,
    C: Fn(R, R) -> Result<R, E> + Sync,
{
    let mut frames: [Option<CanonFrame<'_, T, R>>; MAX_CANON_DEPTH] =
        [const { None }; MAX_CANON_DEPTH];
    let mut sp = 0usize;
    let mut cur_slice = slice;
    loop {
        let mut cur_res: Result<R, E> = loop {
            if cur_slice.len() <= grain {
                break if cur_slice.len() == 1 {
                    map(&cur_slice[0])
                } else {
                    try_reduce_canonical_leaf(cur_slice, map, combine)
                };
            }
            let p = canonical_tree_split(cur_slice.len());
            let (left, right) = cur_slice.split_at(p);
            if ctx.should_promote_coarse(right.len().saturating_mul(elem_scale)) {
                let (lr, rr_opt) = ctx.join_forced_promote_fallible(
                    |c| try_par_fold_map_scaled(c, left, grain, elem_scale, map, combine),
                    |c| try_par_fold_map_scaled(c, right, grain, elem_scale, map, combine),
                    Result::is_err,
                );
                break match rr_opt {
                    Some(rr) => combine_left_most_err(lr, rr, combine),
                    None => lr,
                };
            }
            ctx.record_inline_join();
            frames[sp] = Some(CanonFrame::RightPending(right));
            sp += 1;
            cur_slice = left;
        };
        loop {
            if sp == 0 {
                return cur_res;
            }
            sp -= 1;
            if let Some(frame) = frames[sp].take() {
                match frame {
                    CanonFrame::LeftReady(left_val) => {
                        cur_res = match cur_res {
                            Ok(right_val) => combine(left_val, right_val),
                            Err(right_err) => Err(right_err),
                        };
                    }
                    CanonFrame::RightPending(right_slice) => {
                        if let Ok(left_val) = cur_res {
                            frames[sp] = Some(CanonFrame::LeftReady(left_val));
                            sp += 1;
                            cur_slice = right_slice;
                            break;
                        }
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{combine_left_most_err, try_reduce_canonical_leaf};

    #[test]
    fn combine_leftmost_err_and_tail_combine_err_paths() {
        let add = |a: i64, b: i64| Ok::<i64, i64>(a + b);
        assert_eq!(combine_left_most_err(Ok(1), Ok(2), &add), Ok(3));
        assert_eq!(combine_left_most_err(Err(1), Ok(2), &add), Err(1));
        assert_eq!(
            try_reduce_canonical_leaf(&[1, 2, 3], &|&x| Ok(x), &|a, b| if a + b > 4 {
                Err(-9)
            } else {
                Ok(a + b)
            },),
            Err(-9)
        );
    }
}
