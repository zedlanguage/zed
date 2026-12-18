//! Canonical-tree fold executors backing [`crate::par_fold_rt`]: the
//! zero-scheduler serial quantum path ([`SerialFold`]) and the heartbeat
//! work-stealing pooled path ([`HeartbeatScheduler`]) (GitHub Issue #6).
//!
//! # Equal-output crossover proof
//!
//! Both executors evaluate the exact canonical binary-decomposition tree
//! (`p = max 2^k < n`). The pooled path splits at canonical points until a
//! sub-slice is `<= min_grain` and then calls [`try_reduce_canonical_leaf`];
//! the binary-carry leaf reducer combines blocks of height `h` exactly when two
//! complete `2^h` blocks are adjacent, which is the canonical subtree shape of
//! every aligned power-of-two prefix, and folds the residual blocks right to
//! left exactly as the canonical recursion combines its left power-of-two
//! subtree with its right remainder. Therefore `serial(x) == pooled(x)` bit for
//! bit for every input and every grain, so selecting [`SerialFold`] below the
//! work quantum never changes any result, ordering, or left-most error.

#![forbid(unsafe_code)]

use crate::heartbeat::{HeartbeatScheduler, WorkerCtx, canonical_tree_split};
use crate::par_fold::{MAX_CANON_DEPTH, try_par_fold_map_scaled, try_reduce_canonical_leaf};
use crate::pvec::PVEC_BRANCH;
use crate::word::Word;

/// Borrowed flat `&[Word]` slice or radix-32 `PVec` leaf chunks to reduce.
#[derive(Clone, Copy)]
pub(crate) enum WordSliceSource<'a> {
    Flat(&'a [Word]),
    Chunks(&'a [&'a [Word]]),
}

/// Executor evaluating Zed's canonical reduction tree over a [`WordSliceSource`]
/// or an arithmetic `Range` body.
pub(crate) trait FoldExec {
    /// Fallible canonical-tree map-reduce over non-empty `src` with strictly
    /// left-most error propagation.
    fn try_fold<R, E, M, C>(&self, src: WordSliceSource<'_>, map: &M, combine: &C) -> Result<R, E>
    where
        R: Send,
        E: Send,
        M: Fn(&Word) -> Result<R, E> + Sync,
        C: Fn(R, R) -> Result<R, E> + Sync;

    /// Fallible canonical-tree reduction over the `len >= 1` range elements
    /// `start + i * step` mapped through `leaf`.
    fn try_fold_range<R, L, C>(
        &self,
        start: i128,
        step: i128,
        len: usize,
        leaf: &L,
        combine: &C,
    ) -> Result<R, ()>
    where
        R: Copy + Send,
        L: Fn(i128) -> R + Sync,
        C: Fn(R, R) -> Result<R, ()> + Sync;
}

/// Zero-scheduler executor: runs the whole canonical tree inline on the caller
/// thread with zero task spawns, deque traffic, atomics, or heap allocation.
pub(crate) struct SerialFold;

impl FoldExec for SerialFold {
    fn try_fold<R, E, M, C>(&self, src: WordSliceSource<'_>, map: &M, combine: &C) -> Result<R, E>
    where
        R: Send,
        E: Send,
        M: Fn(&Word) -> Result<R, E> + Sync,
        C: Fn(R, R) -> Result<R, E> + Sync,
    {
        match src {
            WordSliceSource::Flat(items) => try_reduce_canonical_leaf(items, map, combine),
            WordSliceSource::Chunks(leaves) => try_reduce_canonical_leaf(
                leaves,
                &|chunk: &&[Word]| try_reduce_canonical_leaf(chunk, map, combine),
                combine,
            ),
        }
    }

    fn try_fold_range<R, L, C>(
        &self,
        start: i128,
        step: i128,
        len: usize,
        leaf: &L,
        combine: &C,
    ) -> Result<R, ()>
    where
        R: Copy + Send,
        L: Fn(i128) -> R + Sync,
        C: Fn(R, R) -> Result<R, ()> + Sync,
    {
        reduce_range_leaf(start, step, len, leaf, combine)
    }
}

impl FoldExec for HeartbeatScheduler {
    fn try_fold<R, E, M, C>(&self, src: WordSliceSource<'_>, map: &M, combine: &C) -> Result<R, E>
    where
        R: Send,
        E: Send,
        M: Fn(&Word) -> Result<R, E> + Sync,
        C: Fn(R, R) -> Result<R, E> + Sync,
    {
        let min_grain = self.config().min_grain;
        let is_small = match src {
            WordSliceSource::Flat(items) => items.len() <= min_grain,
            WordSliceSource::Chunks(leaves) => {
                leaves.len() <= min_grain.div_ceil(PVEC_BRANCH).max(1)
            }
        };
        if is_small || self.worker_count() <= 1 {
            return SerialFold.try_fold(src, map, combine);
        }
        self.scope(|ctx| match src {
            WordSliceSource::Flat(items) => {
                try_par_fold_map_scaled(ctx, items, ctx.min_grain(), 1, map, combine)
            }
            WordSliceSource::Chunks(leaves) => {
                let chunk_grain = ctx.min_grain().div_ceil(PVEC_BRANCH).max(1);
                try_par_fold_map_scaled(
                    ctx,
                    leaves,
                    chunk_grain,
                    PVEC_BRANCH,
                    &|chunk| try_reduce_canonical_leaf(chunk, map, combine),
                    combine,
                )
            }
        })
    }

    fn try_fold_range<R, L, C>(
        &self,
        start: i128,
        step: i128,
        len: usize,
        leaf: &L,
        combine: &C,
    ) -> Result<R, ()>
    where
        R: Copy + Send,
        L: Fn(i128) -> R + Sync,
        C: Fn(R, R) -> Result<R, ()> + Sync,
    {
        if len <= self.config().min_grain || self.worker_count() <= 1 {
            return reduce_range_leaf(start, step, len, leaf, combine);
        }
        self.scope(|ctx| par_fold_range_ctx(ctx, start, step, len, leaf, combine))
    }
}

#[derive(Clone, Copy)]
enum RangeFrame<R: Copy> {
    RightPending(i128, usize),
    LeftReady(R),
}

/// Zero-allocation binary-carry canonical leaf reducer over `len >= 1` range
/// elements (bit-identical to recursive canonical splitting).
fn reduce_range_leaf<R, L, C>(
    start: i128,
    step: i128,
    len: usize,
    leaf: &L,
    combine: &C,
) -> Result<R, ()>
where
    R: Copy,
    L: Fn(i128) -> R,
    C: Fn(R, R) -> Result<R, ()>,
{
    let mut blocks: [Option<R>; MAX_CANON_DEPTH] = [None; MAX_CANON_DEPTH];
    let mut mask = 0u64;
    let mut val = start;
    for _ in 0..len - 1 {
        let mut cur = leaf(val);
        val += step;
        let mut h = 0usize;
        while (mask >> h) & 1 != 0 {
            mask &= !(1u64 << h);
            if let Some(prev) = blocks[h].take() {
                cur = combine(prev, cur)?;
            }
            h += 1;
        }
        blocks[h] = Some(cur);
        mask |= 1u64 << h;
    }
    let mut cur = leaf(val);
    let mut h = 0usize;
    while (mask >> h) & 1 != 0 {
        mask &= !(1u64 << h);
        if let Some(prev) = blocks[h].take() {
            cur = combine(prev, cur)?;
        }
        h += 1;
    }
    while mask != 0 {
        let k = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        if let Some(prev) = blocks[k].take() {
            cur = combine(prev, cur)?;
        }
    }
    Ok(cur)
}

fn par_fold_range_ctx<R, L, C>(
    ctx: &WorkerCtx<'_>,
    start: i128,
    step: i128,
    len: usize,
    leaf: &L,
    combine: &C,
) -> Result<R, ()>
where
    R: Copy + Send,
    L: Fn(i128) -> R + Sync,
    C: Fn(R, R) -> Result<R, ()> + Sync,
{
    let grain = ctx.min_grain();
    let mut frames: [Option<RangeFrame<R>>; MAX_CANON_DEPTH] = [None; MAX_CANON_DEPTH];
    let mut sp = 0usize;
    let (mut cur_start, mut cur_len) = (start, len);
    loop {
        let mut cur_val = loop {
            if cur_len <= grain {
                break reduce_range_leaf(cur_start, step, cur_len, leaf, combine)?;
            }
            let p = canonical_tree_split(cur_len);
            let r_start = cur_start + step * (p as i128);
            let r_len = cur_len - p;
            if ctx.should_promote_coarse(r_len) {
                let (lo, ro) = ctx.join_forced_promote(
                    |c| par_fold_range_ctx(c, cur_start, step, p, leaf, combine),
                    |c| par_fold_range_ctx(c, r_start, step, r_len, leaf, combine),
                );
                break combine(lo?, ro?)?;
            }
            ctx.record_inline_join();
            frames[sp] = Some(RangeFrame::RightPending(r_start, r_len));
            sp += 1;
            cur_len = p;
        };
        loop {
            if sp == 0 {
                return Ok(cur_val);
            }
            sp -= 1;
            if let Some(frame) = frames[sp].take() {
                match frame {
                    RangeFrame::LeftReady(lv) => cur_val = combine(lv, cur_val)?,
                    RangeFrame::RightPending(rs, rl) => {
                        frames[sp] = Some(RangeFrame::LeftReady(cur_val));
                        sp += 1;
                        cur_start = rs;
                        cur_len = rl;
                        break;
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::heartbeat_clock::HeartbeatConfig;

    #[test]
    fn par_fold_range_combine_err_hits_left_ready_and_promoted_join() {
        let sched = HeartbeatScheduler::new(HeartbeatConfig::with_workers(4).with_min_grain(8))
            .expect("sched");
        // Combine fails only once accumulated count crosses 30, so leaves (<= 8) succeed
        // and combine errors trigger both LeftReady and promoted join paths.
        let res = sched.try_fold_range(0, 1, 256, &|_| 1i64, &|a, b| {
            if a + b > 30 { Err(()) } else { Ok(a + b) }
        });
        assert_eq!(res, Err(()));
        // Promoted-join right-branch error: left half stays <= 20, right half triggers leaf err.
        let res2 = sched.try_fold_range(
            0,
            1,
            512,
            &|x| if x >= 300 { 100i64 } else { 0i64 },
            &|a, b| if a + b >= 200 { Err(()) } else { Ok(a + b) },
        );
        assert_eq!(res2, Err(()));
        sched.shutdown();
    }
}
