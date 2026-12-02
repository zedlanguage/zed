//! Parallel canonical binary-tree prefix scan (`Inclusive` and `Exclusive`)
//! over [`HeartbeatScheduler`] with zero `unsafe`, exact canonical binary
//! decomposition (`split = max 2^k < n`), and strict leftmost error precedence.
//!
//! For every index `i` in `0..n`, `Inclusive[i]` equals the exact canonical
//! binary-tree reduction of `slice[0..=i]` and `Exclusive[i]` equals the exact
//! canonical binary-tree reduction of `slice[0..i]` (`identity()` at `i = 0`),
//! guaranteeing `Inclusive[n - 1] == grand_total` bit-for-bit across all worker
//! counts (`1..=256`) even for non-associative IEEE-754 `f64` operations.

#![forbid(unsafe_code)]

use crate::heartbeat::{HeartbeatScheduler, WorkerCtx, canonical_tree_split};

/// Leaf chunk size for parallel right-half prefix application (`combine(lt, r[j])`).
const COMBINE_LEAF_CHUNK: usize = 64;

/// Prefix-scan inclusion mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ScanKind {
    /// Output at index `i` includes element `i` (`reduce_canon(0..=i)`).
    Inclusive,
    /// Output at index `i` excludes element `i` (`identity` at `0`,
    /// `reduce_canon(0..i)` for `i > 0`).
    Exclusive,
}

/// Computes a parallel canonical binary-tree prefix scan over `slice`.
///
/// Returns a `Vec<R>` of the same length as `slice` (`Vec::new()` when empty).
/// Outputs are bit-identical across any worker count and heartbeat schedule.
pub fn par_scan_canonical<T, R, I, M, C>(
    sched: &HeartbeatScheduler,
    slice: &[T],
    kind: ScanKind,
    identity: &I,
    map: &M,
    combine: &C,
) -> Vec<R>
where
    T: Sync,
    R: Clone + Send + Sync,
    I: Fn() -> R + Sync,
    M: Fn(&T) -> R + Sync,
    C: Fn(R, R) -> R + Sync,
{
    par_scan_canonical_with_total(sched, slice, kind, identity, map, combine).0
}

/// Computes a parallel canonical binary-tree prefix scan over `slice`,
/// returning `(prefixes, total_reduction)`.
///
/// Guarantees `prefixes[n - 1] == total_reduction` bit-for-bit in `Inclusive`
/// mode and `combine(prefixes[n - 1], map(slice[n - 1]))` matches canonical
/// decomposition across all worker counts (`1..=256`).
pub fn par_scan_canonical_with_total<T, R, I, M, C>(
    sched: &HeartbeatScheduler,
    slice: &[T],
    kind: ScanKind,
    identity: &I,
    map: &M,
    combine: &C,
) -> (Vec<R>, R)
where
    T: Sync,
    R: Clone + Send + Sync,
    I: Fn() -> R + Sync,
    M: Fn(&T) -> R + Sync,
    C: Fn(R, R) -> R + Sync,
{
    if slice.is_empty() {
        return (Vec::new(), identity());
    }
    let mut out: Vec<R> = (0..slice.len()).map(|_| identity()).collect();
    sched.scope(|ctx| sklansky_scan_infallible(ctx, slice, &mut out, map, combine));
    let total = out[slice.len() - 1].clone();
    if kind == ScanKind::Exclusive {
        out.rotate_right(1);
        out[0] = identity();
    }
    (out, total)
}

/// Fallible parallel canonical binary-tree prefix scan returning
/// `Ok((prefixes, total_reduction))` or the **strictly left-most error** ordered
/// by `(end_idx, phase_span)` across all worker counts and schedules.
pub fn try_par_scan_canonical<T, R, E, I, M, C>(
    sched: &HeartbeatScheduler,
    slice: &[T],
    kind: ScanKind,
    identity: &I,
    map: &M,
    combine: &C,
) -> Result<(Vec<R>, R), E>
where
    T: Sync,
    R: Clone + Send + Sync,
    E: Send,
    I: Fn() -> R + Sync,
    M: Fn(&T) -> Result<R, E> + Sync,
    C: Fn(R, R) -> Result<R, E> + Sync,
{
    if slice.is_empty() {
        return Ok((Vec::new(), identity()));
    }
    let mut slots: Vec<Option<Result<R, E>>> = (0..slice.len()).map(|_| None).collect();
    let first_err = sched.scope(|ctx| sklansky_try_scan(ctx, slice, &mut slots, map, combine));
    if let Some(err_idx) = first_err
        && let Some(Err(err)) = slots[err_idx].take()
    {
        return Err(err);
    }
    let mut out: Vec<R> = Vec::with_capacity(slice.len());
    for slot in slots {
        if let Some(Ok(val)) = slot {
            out.push(val);
        }
    }
    let total = out[slice.len() - 1].clone();
    if kind == ScanKind::Exclusive {
        out.rotate_right(1);
        out[0] = identity();
    }
    Ok((out, total))
}

/// Canonical recursive Sklansky prefix scan: `out[i] = reduce_canon(0..=i)`.
fn sklansky_scan_infallible<T, R, M, C>(
    ctx: &WorkerCtx<'_>,
    slice: &[T],
    out: &mut [R],
    map: &M,
    combine: &C,
) where
    T: Sync,
    R: Clone + Send + Sync,
    M: Fn(&T) -> R + Sync,
    C: Fn(R, R) -> R + Sync,
{
    if slice.len() <= 1 {
        out[0] = map(&slice[0]);
        return;
    }
    let p = canonical_tree_split(slice.len());
    let (sl, sr) = slice.split_at(p);
    let (ol, or) = out.split_at_mut(p);
    ctx.join(
        |c| sklansky_scan_infallible(c, sl, ol, map, combine),
        |c| sklansky_scan_infallible(c, sr, or, map, combine),
    );
    let left_total = &ol[p - 1];
    par_combine_right_infallible(ctx, left_total, or, combine);
}

fn par_combine_right_infallible<R, C>(
    ctx: &WorkerCtx<'_>,
    left_total: &R,
    right_out: &mut [R],
    combine: &C,
) where
    R: Clone + Send + Sync,
    C: Fn(R, R) -> R + Sync,
{
    if right_out.len() <= COMBINE_LEAF_CHUNK {
        for dst in right_out {
            let next = combine(left_total.clone(), dst.clone());
            *dst = next;
        }
        return;
    }
    let p = canonical_tree_split(right_out.len());
    let (rl, rr) = right_out.split_at_mut(p);
    ctx.join(
        |c| par_combine_right_infallible(c, left_total, rl, combine),
        |c| par_combine_right_infallible(c, left_total, rr, combine),
    );
}

/// Fallible canonical Sklansky scan returning the strictly leftmost local error
/// index (`0..slice.len()`), guaranteeing that any error at index `i` (whether
/// from `map(slice[i])`, an inner combine ending at `i`, or an outer prefix
/// combine ending at `i`) strictly precedes any error at index `j > i`.
fn sklansky_try_scan<T, R, E, M, C>(
    ctx: &WorkerCtx<'_>,
    slice: &[T],
    slots: &mut [Option<Result<R, E>>],
    map: &M,
    combine: &C,
) -> Option<usize>
where
    T: Sync,
    R: Clone + Send + Sync,
    E: Send,
    M: Fn(&T) -> Result<R, E> + Sync,
    C: Fn(R, R) -> Result<R, E> + Sync,
{
    if slice.len() <= 1 {
        let res = map(&slice[0]);
        let failed = res.is_err();
        slots[0] = Some(res);
        return failed.then_some(0);
    }
    let p = canonical_tree_split(slice.len());
    let (sl, sr) = slice.split_at(p);
    let (ol, or) = slots.split_at_mut(p);
    let (left_err, right_err_opt) = ctx.join_fallible_scoped(
        |c| sklansky_try_scan(c, sl, ol, map, combine),
        |c| sklansky_try_scan(c, sr, or, map, combine),
        Option::is_some,
    );
    if let Some(le) = left_err {
        return Some(le);
    }
    let right_err = right_err_opt.flatten();
    let valid_r = right_err.unwrap_or(or.len());
    let Some(Ok(left_total)) = ol[p - 1].as_ref() else {
        return Some(p - 1);
    };
    let merge_err = par_combine_right_fallible(ctx, left_total, &mut or[..valid_r], combine);
    merge_err.or(right_err).map(|j| p + j)
}

fn par_combine_right_fallible<R, E, C>(
    ctx: &WorkerCtx<'_>,
    left_total: &R,
    right_slots: &mut [Option<Result<R, E>>],
    combine: &C,
) -> Option<usize>
where
    R: Clone + Send + Sync,
    E: Send,
    C: Fn(R, R) -> Result<R, E> + Sync,
{
    if right_slots.is_empty() {
        return None;
    }
    if right_slots.len() <= COMBINE_LEAF_CHUNK {
        for (j, slot) in right_slots.iter_mut().enumerate() {
            if let Some(Ok(rv)) = slot.take() {
                match combine(left_total.clone(), rv) {
                    Ok(combined) => *slot = Some(Ok(combined)),
                    Err(err) => {
                        *slot = Some(Err(err));
                        return Some(j);
                    }
                }
            }
        }
        return None;
    }
    let p = canonical_tree_split(right_slots.len());
    let (rl, rr) = right_slots.split_at_mut(p);
    let (le, re_opt) = ctx.join_fallible_scoped(
        |c| par_combine_right_fallible(c, left_total, rl, combine),
        |c| par_combine_right_fallible(c, left_total, rr, combine),
        Option::is_some,
    );
    le.or_else(|| re_opt.flatten().map(|j| p + j))
}
