//! Parallel Blelloch-style canonical prefix scan (`Inclusive` and `Exclusive`)
//! over [`HeartbeatScheduler`] with zero `unsafe` and strict left-most error
//! determinism.

#![forbid(unsafe_code)]

use crate::heartbeat::{HeartbeatScheduler, WorkerCtx, canonical_tree_split};
use crate::par_fold::combine_left_most_err;

/// Fixed leaf block size for work-efficient parallel Blelloch prefix scans.
///
/// Kept constant regardless of worker count so scan evaluation order is
/// bit-identical across `1..=256` workers and all heartbeat schedules.
const SCAN_BLOCK_SIZE: usize = 64;

/// Prefix-scan inclusion mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ScanKind {
    /// Output at index `i` includes element `i` (`x[0] ⊕ ... ⊕ x[i]`).
    Inclusive,
    /// Output at index `i` excludes element `i` (`identity` at `0`,
    /// `x[0] ⊕ ... ⊕ x[i - 1]` for `i > 0`).
    Exclusive,
}

/// Computes a parallel Blelloch-style canonical prefix scan over `slice`.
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

/// Computes a parallel Blelloch-style canonical prefix scan over `slice`,
/// returning `(prefixes, total_reduction)`.
///
/// Returns `(Vec::new(), identity())` when `slice` is empty.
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
    match try_par_scan_canonical(
        sched,
        slice,
        kind,
        identity,
        &|x: &T| Ok::<R, std::convert::Infallible>(map(x)),
        &|a, b| Ok::<R, std::convert::Infallible>(combine(a, b)),
    ) {
        Ok(res) => res,
        Err(never) => match never {},
    }
}

/// Fallible parallel Blelloch-style canonical prefix scan returning
/// `Ok((prefixes, total_reduction))` or the **strictly left-most error** across
/// all worker counts and schedules.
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
    if slice.len() <= SCAN_BLOCK_SIZE {
        return scan_single_block(slice, kind, identity, map, combine);
    }
    sched.scope(|ctx| try_par_scan_multi_block(ctx, slice, kind, identity, map, combine))
}

fn scan_single_block<T, R, E, I, M, C>(
    slice: &[T],
    kind: ScanKind,
    identity: &I,
    map: &M,
    combine: &C,
) -> Result<(Vec<R>, R), E>
where
    R: Clone,
    I: Fn() -> R,
    M: Fn(&T) -> Result<R, E>,
    C: Fn(R, R) -> Result<R, E>,
{
    let mut out: Vec<R> = (0..slice.len()).map(|_| identity()).collect();
    let total = fill_one_scan_block(slice, None, &mut out, kind, identity, map, combine)?;
    Ok((out, total.unwrap_or_else(identity)))
}

fn try_par_scan_multi_block<T, R, E, I, M, C>(
    ctx: &WorkerCtx<'_>,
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
    let num_blocks = slice.len().div_ceil(SCAN_BLOCK_SIZE);
    let mut block_res: Vec<Option<Result<R, E>>> = (0..num_blocks).map(|_| None).collect();
    par_reduce_blocks(ctx, slice, &mut block_res, map, combine);

    let mut totals = Vec::with_capacity(num_blocks);
    for res in block_res.into_iter().flatten() {
        totals.push(res?);
    }

    let mut left_totals: Vec<R> = (0..num_blocks).map(|_| identity()).collect();
    let grand_total = blelloch_upsweep(ctx, &totals, &mut left_totals, combine)?;

    let mut block_prefixes: Vec<Option<R>> = vec![None; num_blocks];
    blelloch_downsweep(ctx, None, &left_totals, &mut block_prefixes, combine)?;

    let mut out: Vec<R> = (0..slice.len()).map(|_| identity()).collect();
    par_fill_scan_blocks(
        ctx,
        slice,
        &block_prefixes,
        &mut out,
        kind,
        identity,
        map,
        combine,
    )?;
    Ok((out, grand_total))
}

fn reduce_one_block<T, R, E, M, C>(block: &[T], map: &M, combine: &C) -> Result<R, E>
where
    M: Fn(&T) -> Result<R, E>,
    C: Fn(R, R) -> Result<R, E>,
{
    let mut acc = map(&block[0])?;
    for item in &block[1..] {
        let val = map(item)?;
        acc = combine(acc, val)?;
    }
    Ok(acc)
}

fn par_reduce_blocks<T, R, E, M, C>(
    ctx: &WorkerCtx<'_>,
    slice: &[T],
    out_blocks: &mut [Option<Result<R, E>>],
    map: &M,
    combine: &C,
) where
    T: Sync,
    R: Send,
    E: Send,
    M: Fn(&T) -> Result<R, E> + Sync,
    C: Fn(R, R) -> Result<R, E> + Sync,
{
    if out_blocks.len() <= 1 {
        out_blocks[0] = Some(reduce_one_block(slice, map, combine));
        return;
    }
    let p = canonical_tree_split(out_blocks.len());
    let elem_split = p.saturating_mul(SCAN_BLOCK_SIZE).min(slice.len());
    let (sl, sr) = slice.split_at(elem_split);
    let (ol, or) = out_blocks.split_at_mut(p);
    ctx.join(
        |c| par_reduce_blocks(c, sl, ol, map, combine),
        |c| par_reduce_blocks(c, sr, or, map, combine),
    );
}

fn blelloch_upsweep<R, E, C>(
    ctx: &WorkerCtx<'_>,
    totals: &[R],
    left_slots: &mut [R],
    combine: &C,
) -> Result<R, E>
where
    R: Clone + Send + Sync,
    E: Send,
    C: Fn(R, R) -> Result<R, E> + Sync,
{
    if totals.len() <= 1 {
        return Ok(totals[0].clone());
    }
    let p = canonical_tree_split(totals.len());
    let (tl, tr) = totals.split_at(p);
    let (sl, sr) = left_slots.split_at_mut(p);
    let (lr, rr) = ctx.join(
        |c| blelloch_upsweep(c, tl, sl, combine),
        |c| blelloch_upsweep(c, tr, sr, combine),
    );
    match (lr, rr) {
        (Err(e), _) => Err(e),
        (Ok(_), Err(e)) => Err(e),
        (Ok(lv), Ok(rv)) => {
            sr[0] = lv.clone();
            combine(lv, rv)
        }
    }
}

fn blelloch_downsweep<R, E, C>(
    ctx: &WorkerCtx<'_>,
    prefix: Option<R>,
    left_slots: &[R],
    out_prefixes: &mut [Option<R>],
    combine: &C,
) -> Result<(), E>
where
    R: Clone + Send + Sync,
    E: Send,
    C: Fn(R, R) -> Result<R, E> + Sync,
{
    if out_prefixes.len() <= 1 {
        out_prefixes[0] = prefix;
        return Ok(());
    }
    let p = canonical_tree_split(out_prefixes.len());
    let (sl, sr) = left_slots.split_at(p);
    let (ol, or) = out_prefixes.split_at_mut(p);
    let prefix_r = prefix.clone();
    let (lr, rr) = ctx.join(
        |c| blelloch_downsweep(c, prefix, sl, ol, combine),
        |c| {
            let rp = match prefix_r {
                None => Some(sr[0].clone()),
                Some(pf) => Some(combine(pf, sr[0].clone())?),
            };
            blelloch_downsweep(c, rp, sr, or, combine)
        },
    );
    combine_left_most_err(lr, rr, &|(), ()| Ok(()))
}

#[expect(
    clippy::too_many_arguments,
    reason = "block down-sweep needs worker ctx, input slice, block prefixes, output slice, scan kind, identity, map, and combine"
)]
fn par_fill_scan_blocks<T, R, E, I, M, C>(
    ctx: &WorkerCtx<'_>,
    slice: &[T],
    block_prefixes: &[Option<R>],
    out: &mut [R],
    kind: ScanKind,
    identity: &I,
    map: &M,
    combine: &C,
) -> Result<(), E>
where
    T: Sync,
    R: Clone + Send + Sync,
    E: Send,
    I: Fn() -> R + Sync,
    M: Fn(&T) -> Result<R, E> + Sync,
    C: Fn(R, R) -> Result<R, E> + Sync,
{
    if block_prefixes.len() <= 1 {
        let _ = fill_one_scan_block(
            slice,
            block_prefixes[0].clone(),
            out,
            kind,
            identity,
            map,
            combine,
        )?;
        return Ok(());
    }
    let p = canonical_tree_split(block_prefixes.len());
    let elem_split = p.saturating_mul(SCAN_BLOCK_SIZE).min(slice.len());
    let (sl, sr) = slice.split_at(elem_split);
    let (pl, pr) = block_prefixes.split_at(p);
    let (ol, or) = out.split_at_mut(elem_split);
    let (lr, rr) = ctx.join(
        |c| par_fill_scan_blocks(c, sl, pl, ol, kind, identity, map, combine),
        |c| par_fill_scan_blocks(c, sr, pr, or, kind, identity, map, combine),
    );
    combine_left_most_err(lr, rr, &|(), ()| Ok(()))
}

fn fill_one_scan_block<T, R, E, I, M, C>(
    block: &[T],
    mut acc: Option<R>,
    out: &mut [R],
    kind: ScanKind,
    identity: &I,
    map: &M,
    combine: &C,
) -> Result<Option<R>, E>
where
    R: Clone,
    I: Fn() -> R,
    M: Fn(&T) -> Result<R, E>,
    C: Fn(R, R) -> Result<R, E>,
{
    for (item, dst) in block.iter().zip(out.iter_mut()) {
        let val = map(item)?;
        match kind {
            ScanKind::Exclusive => {
                *dst = acc.clone().unwrap_or_else(identity);
                acc = Some(match acc {
                    None => val,
                    Some(prev) => combine(prev, val)?,
                });
            }
            ScanKind::Inclusive => {
                let next = match acc {
                    None => val,
                    Some(prev) => combine(prev, val)?,
                };
                *dst = next.clone();
                acc = Some(next);
            }
        }
    }
    Ok(acc)
}
