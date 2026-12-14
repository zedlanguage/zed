//! Perceus RC allocation, reuse, projection, and iterative teardown for compact
//! 24-byte [`crate::pair_slab::NichedPairNode`] trees.

use std::ptr::NonNull;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::heap::{RtError, RtHeap};
use crate::heap_atomic::{RC_COUNT_MASK, check_rc_live, rc_count_of, rc_is_atomic};
use crate::pair_slab::{
    NICHED_PAIR_NODE_BYTES, NichedPairNode, niched_ptr_of, niched_raw_from_ptr, pop_niched_free,
    push_niched_free,
};

impl RtHeap {
    /// Allocates a compact 24-byte [`NichedPairNode`] from the `O(1)` slab freelist, taking
    /// ownership of niched children `(left, right)`.
    pub fn alloc_niched_pair(&mut self, left: u64, right: u64) -> Result<u64, RtError> {
        self.ensure_heap_id();
        let size_u64 = NICHED_PAIR_NODE_BYTES as u64;
        let cur_live = self.budget_check_with_retire_relief(NICHED_PAIR_NODE_BYTES)?;
        let ptr = self.ensure_pair_slab().pop_niched()?;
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
    pub fn reuse_niched_pair(&mut self, old: u64, left: u64, right: u64) -> Result<u64, RtError> {
        if let Some(ptr) = niched_ptr_of(old) {
            #[expect(
                unsafe_code,
                reason = "inspecting NichedPairNode refcount for Perceus reuse"
            )]
            // SAFETY: `ptr` is a live `NichedPairNode` owned by `&mut self`.
            let rc = unsafe { ptr.as_ref().refcount.load(Ordering::Relaxed) };
            if rc == 1 {
                #[expect(
                    unsafe_code,
                    reason = "overwriting unique NichedPairNode children in place"
                )]
                // SAFETY: `rc == 1` and `&mut self` guarantee exclusive ownership.
                let (old_l, old_r) = unsafe {
                    let n = ptr.as_ptr();
                    let prev = ((*n).left, (*n).right);
                    (*n).left = left;
                    (*n).right = right;
                    prev
                };
                self.stats.total_reuses = self.stats.total_reuses.saturating_add(1);
                self.dec_rc_niched_pair(old_l)?;
                self.dec_rc_niched_pair(old_r)?;
                return Ok(old);
            }
        }
        let fresh = self.alloc_niched_pair(left, right)?;
        self.dec_rc_niched_pair(old)?;
        Ok(fresh)
    }

    /// Increments the refcount of a [`NichedPairNode`], skipping sentinels (`0` or low-bit tag).
    pub fn inc_rc_niched_pair(&mut self, raw: u64) -> Result<(), RtError> {
        let Some(ptr) = niched_ptr_of(raw) else {
            return Ok(());
        };
        #[expect(
            unsafe_code,
            reason = "incrementing live NichedPairNode refcount under &mut self"
        )]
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
        if rc >= RC_COUNT_MASK {
            return Err(RtError::RefCount {
                reason: "niched pair refcount overflowed",
            });
        }
        node.refcount.store(rc + 1, Ordering::Relaxed);
        Ok(())
    }

    /// Decrements a [`NichedPairNode`] with `O(1)`-stack iterative teardown, skipping sentinels
    /// and recycling dead 24-byte slots straight onto `PairSlab`'s freelist.
    pub fn dec_rc_niched_pair(&mut self, raw: u64) -> Result<(), RtError> {
        let Some(first) = niched_ptr_of(raw) else {
            return Ok(());
        };
        if !dec_niched_to_dead(first)? {
            return Ok(());
        }
        let mut work: Option<NonNull<NichedPairNode>> = None;
        push_niched_free(&mut work, first);
        let bytes = NICHED_PAIR_NODE_BYTES as u64;
        while let Some(dead) = pop_niched_free(&mut work) {
            #[expect(
                unsafe_code,
                reason = "reading children of dead NichedPairNode before recycle"
            )]
            // SAFETY: `dead` reached `rc == 0` with exclusive ownership and is not yet recycled.
            let (left, right) = unsafe { ((*dead.as_ptr()).left, (*dead.as_ptr()).right) };
            self.ensure_pair_slab().push_niched(dead);
            self.record_direct_free(bytes);
            if let Some(lp) = niched_ptr_of(left)
                && dec_niched_to_dead(lp)?
            {
                push_niched_free(&mut work, lp);
            }
            if let Some(rp) = niched_ptr_of(right)
                && dec_niched_to_dead(rp)?
            {
                push_niched_free(&mut work, rp);
            }
        }
        Ok(())
    }

    /// Reads child `idx` (`0` = left, `1` = right) of a live [`NichedPairNode`] (unretained).
    pub fn niched_pair_get(&self, raw: u64, idx: usize) -> Result<u64, RtError> {
        let Some(ptr) = niched_ptr_of(raw) else {
            return Err(RtError::NotHeapPtr { tag: 0 });
        };
        #[expect(unsafe_code, reason = "reading child field of live NichedPairNode")]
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

fn dec_niched_to_dead(ptr: NonNull<NichedPairNode>) -> Result<bool, RtError> {
    #[expect(unsafe_code, reason = "decrementing NichedPairNode refcount")]
    // SAFETY: `ptr` is a live `NichedPairNode`.
    let node = unsafe { ptr.as_ref() };
    let rc = node.refcount.load(Ordering::Relaxed);
    check_rc_live(rc, "double free detected on niched pair")?;
    if rc_is_atomic(rc) {
        let prev = node.refcount.fetch_sub(1, Ordering::AcqRel);
        if rc_count_of(prev) != 1 {
            return Ok(false);
        }
        std::sync::atomic::fence(Ordering::Acquire);
        node.refcount.store(0, Ordering::Relaxed);
        return Ok(true);
    }
    if rc > 1 {
        node.refcount.store(rc - 1, Ordering::Relaxed);
        return Ok(false);
    }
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
            // 1. Atomic RC inc/dec (`rc: 1 -> 2 -> 1 -> 0`).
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
            // 2. Atomic RC overflow error branch must NOT mutate or wrap to zero (BUG-3).
            let at_limit = RC_ATOMIC_BIT | (RC_COUNT_MASK - 1);
            ptr.as_ref().refcount.store(at_limit, Ordering::Relaxed);
            assert!(heap.inc_rc_niched_pair(raw).is_err());
            assert_eq!(ptr.as_ref().refcount.load(Ordering::Relaxed), at_limit);
            assert!(heap.inc_rc_niched_pair(raw).is_err());
            assert_eq!(ptr.as_ref().refcount.load(Ordering::Relaxed), at_limit);
            // 3. Non-atomic RC overflow error branch.
            ptr.as_ref()
                .refcount
                .store(RC_COUNT_MASK, Ordering::Relaxed);
            assert!(heap.inc_rc_niched_pair(raw).is_err());
            // 4. Restore to atomic rc == 1 and drop cleanly to 0.
            ptr.as_ref()
                .refcount
                .store(RC_ATOMIC_BIT | 1, Ordering::Relaxed);
        }
        assert!(heap.dec_rc_niched_pair(raw).is_ok());
        assert_eq!(heap.live_objects(), 0);
        // Exercise alloc, reuse (unique/shared/sentinel), get (0/1/oob/sentinel), and iterative teardown.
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
        assert_eq!(heap.live_objects(), 0);
    }
}

#[cfg(test)]
#[path = "pair_slab_ops_tests.rs"]
mod cov_tests;
