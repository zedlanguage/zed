//! Perceus RC allocation, reuse, projection, and iterative teardown for compact
//! 24-byte [`crate::pair_slab::NichedPairNode`] trees (`Wave O3-A` / `Wave O21`).

use std::ptr::NonNull;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::heap::{RtError, RtHeap};
use crate::heap_atomic::{
    RC_COUNT_MASK, RC_FRAME_IMMORTAL, check_rc_live, rc_count_of, rc_is_atomic,
};
use crate::pair_slab::{
    NICHED_PAIR_NODE_BYTES, NichedPairNode, niched_ptr_of, niched_raw_from_ptr,
    niched_raw_is_sentinel, pop_niched_free, push_niched_free,
};

impl RtHeap {
    #[cold]
    #[inline(never)]
    fn alloc_niched_budget_slow(&mut self) -> Result<u64, RtError> {
        self.ensure_heap_id();
        self.budget_check_with_retire_relief(NICHED_PAIR_NODE_BYTES)
    }

    /// Allocates a compact 24-byte [`NichedPairNode`] from the `O(1)` slab bump/freelist pool,
    /// taking ownership of niched children `(left, right)`.
    #[inline]
    pub fn alloc_niched_pair(&mut self, left: u64, right: u64) -> Result<u64, RtError> {
        let size_u64 = NICHED_PAIR_NODE_BYTES as u64;
        let cur_live = if self.max_live_bytes.is_none() && self.shared_budget.is_none() {
            let af = self.atomic_freed_bytes.load(Ordering::Relaxed);
            self.stats.live_bytes.saturating_sub(af)
        } else {
            self.alloc_niched_budget_slow()?
        };
        let ptr = match self.ensure_pair_slab().pop_niched() {
            Ok(p) => p,
            Err(err) => {
                if let Some(sb) = &self.shared_budget {
                    sb.credit(size_u64);
                }
                return Err(err);
            }
        };
        #[expect(
            unsafe_code,
            reason = "initializing freshly popped 24-byte NichedPairNode"
        )]
        // SAFETY: `ptr` is 8-byte aligned, exclusively owned, and sized for `NichedPairNode`.
        unsafe {
            ptr.as_ptr().write(NichedPairNode {
                refcount: AtomicU64::new(1),
                left,
                right,
            });
        }
        self.record_slab_alloc(size_u64, cur_live);
        Ok(niched_raw_from_ptr(ptr))
    }

    /// Perceus in-place reuse for a 24-byte [`NichedPairNode`]: overwrites `(left, right)` in
    /// place when `old` is non-sentinel and uniquely owned (`rc == 1`), dropping old children.
    ///
    /// # Safety
    /// - `old` must be either a sentinel (`0` or `(old & 7) == 1`) or a valid, aligned, live
    ///   [`NichedPairNode`] pointer previously allocated on `self`, whose transitively reachable
    ///   non-sentinel children are also live [`NichedPairNode`]s on `self`.
    /// - The caller transfers ownership of one reference to `old` (plus `left` and `right`) and
    ///   must not access `old` again unless it is returned as the `Ok` result.
    /// - No other thread may concurrently free or non-atomically mutate `old` or its children.
    #[expect(
        unsafe_code,
        reason = "dereferences caller-supplied raw NichedPairNode pointer for Perceus reuse"
    )]
    pub unsafe fn reuse_niched_pair(
        &mut self,
        old: u64,
        left: u64,
        right: u64,
    ) -> Result<u64, RtError> {
        if let Some(ptr) = niched_ptr_of(old) {
            // SAFETY: `ptr` is a live `NichedPairNode` owned by `&mut self`.
            let rc = unsafe { ptr.as_ref().refcount.load(Ordering::Relaxed) };
            if rc == 1 && old != left && old != right {
                // SAFETY: `rc == 1` and `&mut self` guarantee exclusive ownership.
                let (old_l, old_r) = unsafe {
                    let n = ptr.as_ptr();
                    let prev = ((*n).left, (*n).right);
                    (*n).left = left;
                    (*n).right = right;
                    prev
                };
                self.stats.total_reuses = self.stats.total_reuses.saturating_add(1);
                // SAFETY: Caller guarantees `old` and its children `(old_l, old_r)` are valid
                // sentinels or live `NichedPairNode` pointers owned by `self`.
                let (res_l, res_r) = unsafe {
                    (
                        self.dec_rc_niched_pair(old_l),
                        self.dec_rc_niched_pair(old_r),
                    )
                };
                res_l.and(res_r)?;
                return Ok(old);
            }
        }
        let fresh = self.alloc_niched_pair(left, right)?;
        // SAFETY: Caller guarantees `old` is a sentinel or live `NichedPairNode` on `self`;
        // `fresh` was just allocated on `self` with `rc == 1`.
        let dec_res = unsafe { self.dec_rc_niched_pair(old) };
        if let Err(err) = dec_res {
            // SAFETY: `fresh` was just allocated on `self` with `rc == 1` and valid children.
            unsafe {
                let _ = self.dec_rc_niched_pair(fresh);
            }
            return Err(err);
        }
        Ok(fresh)
    }

    /// Increments the refcount of a [`NichedPairNode`], skipping sentinels (`0` or low-bit tag).
    ///
    /// # Safety
    /// - `raw` must be either a sentinel (`0` or `(raw & 7) == 1`) or a valid, aligned, live
    ///   [`NichedPairNode`] pointer previously allocated on `self`.
    /// - No other thread may concurrently free or non-atomically mutate `raw`.
    #[expect(
        unsafe_code,
        reason = "dereferences caller-supplied raw NichedPairNode pointer to increment RC"
    )]
    pub unsafe fn inc_rc_niched_pair(&mut self, raw: u64) -> Result<(), RtError> {
        let Some(ptr) = niched_ptr_of(raw) else {
            return Ok(());
        };
        // SAFETY: `ptr` is a live `NichedPairNode` belonging to `self`.
        let node = unsafe { ptr.as_ref() };
        let rc = node.refcount.load(Ordering::Relaxed);
        check_rc_live(rc, "incremented niched pair with zero refcount")?;
        if rc_is_atomic(rc) {
            let mut cur = rc;
            loop {
                if rc_count_of(cur) >= RC_COUNT_MASK - 1 {
                    return Err(RtError::RefCount {
                        reason: "niched pair refcount overflowed",
                    });
                }
                match node.refcount.compare_exchange_weak(
                    cur,
                    cur + 1,
                    Ordering::Relaxed,
                    Ordering::Relaxed,
                ) {
                    Ok(_) => return Ok(()),
                    Err(next) => cur = next,
                }
            }
        }
        if rc >= RC_COUNT_MASK - 1 {
            return Err(RtError::RefCount {
                reason: "niched pair refcount overflowed",
            });
        }
        node.refcount.store(rc + 1, Ordering::Relaxed);
        Ok(())
    }

    /// Decrements a [`NichedPairNode`] with `O(1)`-stack register-stepped iterative teardown,
    /// skipping sentinels, short-circuiting leaf pairs, and batching slab freelist/stat updates.
    ///
    /// # Safety
    /// - `raw` must be either a sentinel (`0` or `(raw & 7) == 1`) or a valid, aligned, live
    ///   [`NichedPairNode`] pointer previously allocated on `self` whose transitively reachable
    ///   non-sentinel children are also live [`NichedPairNode`]s on `self`.
    /// - The caller transfers ownership of one reference to `raw` and must not dereference it
    ///   afterwards if its refcount reaches zero.
    /// - No other thread may concurrently free or non-atomically mutate nodes reachable from `raw`.
    #[inline(always)]
    #[expect(
        unsafe_code,
        reason = "dereferences caller-supplied raw NichedPairNode pointer for iterative drop"
    )]
    pub unsafe fn dec_rc_niched_pair(&mut self, raw: u64) -> Result<(), RtError> {
        let Some(first) = niched_ptr_of(raw) else {
            return Ok(());
        };
        if !dec_niched_to_dead_fast(first)? {
            return Ok(());
        }
        // SAFETY: `first` reached `rc == 0` with exclusive ownership and is not yet recycled.
        let (l0, r0) = unsafe { ((*first.as_ptr()).left, (*first.as_ptr()).right) };
        if niched_raw_is_sentinel(l0) && niched_raw_is_sentinel(r0) {
            self.ensure_pair_slab().push_niched(first);
            self.record_slab_free_batch(1, NICHED_PAIR_NODE_BYTES as u64);
            return Ok(());
        }
        self.drop_niched_subtree(first, l0, r0)
    }

    #[inline(never)]
    fn drop_niched_subtree(
        &mut self,
        first: NonNull<NichedPairNode>,
        l0: u64,
        r0: u64,
    ) -> Result<(), RtError> {
        let mut slab_head = self.ensure_pair_slab().niched_free_head;
        let mut work: Option<NonNull<NichedPairNode>> = None;
        let mut freed: u64 = 1;
        push_niched_free(&mut slab_head, first);
        let mut cur_opt = next_dead_pair(l0, r0, &mut work);
        let mut cur = match cur_opt {
            Ok(Some(c)) => c,
            Ok(None) => {
                self.finish_niched_drop_batch(slab_head, freed);
                return Ok(());
            }
            Err(e) => {
                drain_niched_work(&mut work, &mut slab_head, &mut freed);
                self.finish_niched_drop_batch(slab_head, freed);
                return Err(e);
            }
        };
        loop {
            #[expect(
                unsafe_code,
                reason = "reading children of dead NichedPairNode before recycle"
            )]
            // SAFETY: `cur` reached `rc == 0` with exclusive ownership and is not yet recycled.
            let (left, right) = unsafe { ((*cur.as_ptr()).left, (*cur.as_ptr()).right) };
            push_niched_free(&mut slab_head, cur);
            freed += 1;
            cur_opt = next_dead_pair(left, right, &mut work);
            match cur_opt {
                Ok(Some(next)) => cur = next,
                Ok(None) => match pop_niched_free(&mut work) {
                    Some(next) => cur = next,
                    None => {
                        self.finish_niched_drop_batch(slab_head, freed);
                        return Ok(());
                    }
                },
                Err(e) => {
                    drain_niched_work(&mut work, &mut slab_head, &mut freed);
                    self.finish_niched_drop_batch(slab_head, freed);
                    return Err(e);
                }
            }
        }
    }

    #[inline(always)]
    fn finish_niched_drop_batch(&mut self, slab_head: Option<NonNull<NichedPairNode>>, freed: u64) {
        self.ensure_pair_slab().niched_free_head = slab_head;
        self.record_slab_free_batch(freed, freed * (NICHED_PAIR_NODE_BYTES as u64));
    }

    /// Reads child `idx` (`0` = left, `1` = right) of a live [`NichedPairNode`] (unretained).
    ///
    /// # Safety
    /// - `raw` must be either a sentinel (`0` or `(raw & 7) == 1`) or a valid, aligned, live
    ///   [`NichedPairNode`] pointer previously allocated on `self`.
    /// - No other thread may concurrently free or non-atomically mutate `raw`.
    #[expect(
        unsafe_code,
        reason = "dereferences caller-supplied raw NichedPairNode pointer to read child"
    )]
    pub unsafe fn niched_pair_get(&self, raw: u64, idx: usize) -> Result<u64, RtError> {
        let Some(ptr) = niched_ptr_of(raw) else {
            return Err(RtError::NotHeapPtr { tag: 0 });
        };
        // SAFETY: `ptr` is a live `NichedPairNode`.
        let node = unsafe { ptr.as_ref() };
        check_rc_live(
            node.refcount.load(Ordering::Relaxed),
            "niched pair accessed after refcount reached zero",
        )?;
        match idx {
            0 => Ok(node.left),
            1 => Ok(node.right),
            _ => Err(RtError::OutOfBounds { index: idx, len: 2 }),
        }
    }
}

#[cold]
#[inline(never)]
fn drain_niched_work(
    work: &mut Option<NonNull<NichedPairNode>>,
    slab_head: &mut Option<NonNull<NichedPairNode>>,
    freed: &mut u64,
) {
    while let Some(node) = pop_niched_free(work) {
        push_niched_free(slab_head, node);
        *freed += 1;
    }
}

#[inline(always)]
fn next_dead_pair(
    left: u64,
    right: u64,
    work: &mut Option<NonNull<NichedPairNode>>,
) -> Result<Option<NonNull<NichedPairNode>>, RtError> {
    let l_dead = if let Some(lp) = niched_ptr_of(left)
        && dec_niched_to_dead_fast(lp)?
    {
        Some(lp)
    } else {
        None
    };
    let r_dead = match niched_ptr_of(right) {
        Some(rp) => match dec_niched_to_dead_fast(rp) {
            Ok(true) => Some(rp),
            Ok(false) => None,
            Err(e) => {
                if let Some(lp) = l_dead {
                    push_niched_free(work, lp);
                }
                return Err(e);
            }
        },
        None => None,
    };
    match (l_dead, r_dead) {
        (Some(lp), Some(rp)) => {
            push_niched_free(work, rp);
            Ok(Some(lp))
        }
        (Some(lp), None) => Ok(Some(lp)),
        (None, Some(rp)) => Ok(Some(rp)),
        (None, None) => Ok(None),
    }
}

#[inline(always)]
fn dec_niched_to_dead_fast(ptr: NonNull<NichedPairNode>) -> Result<bool, RtError> {
    #[expect(unsafe_code, reason = "decrementing NichedPairNode refcount")]
    // SAFETY: `ptr` is a live `NichedPairNode`.
    let node = unsafe { ptr.as_ref() };
    let rc = node.refcount.load(Ordering::Relaxed);
    if rc == RC_FRAME_IMMORTAL {
        return Ok(false);
    }
    if rc == 1 {
        return Ok(true);
    }
    if rc > 1 && !rc_is_atomic(rc) {
        node.refcount.store(rc - 1, Ordering::Relaxed);
        return Ok(false);
    }
    dec_niched_to_dead_slow(node, rc)
}

#[cold]
#[inline(never)]
fn dec_niched_to_dead_slow(node: &NichedPairNode, rc: u64) -> Result<bool, RtError> {
    check_rc_live(rc, "double free detected on niched pair")?;
    let prev = node.refcount.fetch_sub(1, Ordering::AcqRel);
    if rc_count_of(prev) != 1 {
        return Ok(false);
    }
    std::sync::atomic::fence(Ordering::Acquire);
    node.refcount.store(0, Ordering::Relaxed);
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::heap_atomic::RC_ATOMIC_BIT;

    #[test]
    #[expect(
        unsafe_code,
        reason = "unit-testing atomic RC and overflow error branches of NichedPairNode"
    )]
    fn niched_pair_atomic_rc_and_overflow_branches() {
        let mut heap = RtHeap::new();
        let raw = heap.alloc_niched_pair(0, 0).unwrap_or(0);
        let ptr = niched_ptr_of(raw).expect("live niched pair");
        // SAFETY: `ptr` is a live NichedPairNode owned by `heap`.
        unsafe {
            ptr.as_ref()
                .refcount
                .store(RC_ATOMIC_BIT | 1, Ordering::Relaxed);
            assert!(heap.inc_rc_niched_pair(raw).is_ok());
            assert_eq!(
                rc_count_of(ptr.as_ref().refcount.load(Ordering::Relaxed)),
                2
            );
            assert!(heap.dec_rc_niched_pair(raw).is_ok());
            assert_eq!(heap.live_objects(), 1);
            let at_limit = RC_ATOMIC_BIT | (RC_COUNT_MASK - 1);
            ptr.as_ref().refcount.store(at_limit, Ordering::Relaxed);
            assert!(heap.inc_rc_niched_pair(raw).is_err());
            assert_eq!(ptr.as_ref().refcount.load(Ordering::Relaxed), at_limit);
            assert!(heap.inc_rc_niched_pair(raw).is_err());
            assert_eq!(ptr.as_ref().refcount.load(Ordering::Relaxed), at_limit);
            ptr.as_ref()
                .refcount
                .store(RC_COUNT_MASK, Ordering::Relaxed);
            assert!(heap.inc_rc_niched_pair(raw).is_err());
            ptr.as_ref()
                .refcount
                .store(RC_ATOMIC_BIT | 1, Ordering::Relaxed);
            assert!(heap.dec_rc_niched_pair(raw).is_ok());
            assert_eq!(heap.live_objects(), 0);
            assert!(heap.niched_pair_get(0, 0).is_err());
            assert!(heap.inc_rc_niched_pair(0).is_ok());
            assert!(heap.dec_rc_niched_pair(0).is_ok());
            let l = heap.alloc_niched_pair(0, 0).expect("l");
            let r = heap.alloc_niched_pair(0, 0).expect("r");
            let root = heap.alloc_niched_pair(l, r).expect("root");
            assert_eq!(heap.niched_pair_get(root, 0).expect("g0"), l);
            assert_eq!(heap.niched_pair_get(root, 1).expect("g1"), r);
            assert!(heap.niched_pair_get(root, 2).is_err());
            let reused = heap.reuse_niched_pair(root, 0, 0).expect("reuse uniq");
            assert_eq!(reused, root);
            heap.inc_rc_niched_pair(reused).expect("inc");
            let fresh = heap.reuse_niched_pair(reused, 0, 0).expect("reuse shared");
            assert_ne!(fresh, reused);
            let from_sent = heap.reuse_niched_pair(0, 0, 0).expect("reuse sentinel");
            heap.dec_rc_niched_pair(reused).expect("dec reused");
            heap.dec_rc_niched_pair(fresh).expect("dec fresh");
            heap.dec_rc_niched_pair(from_sent).expect("dec sent");
        }
        assert_eq!(heap.live_objects(), 0);
    }
}

#[cfg(test)]
#[path = "pair_slab_ops_tests.rs"]
mod cov_tests;
