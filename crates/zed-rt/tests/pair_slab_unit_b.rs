//! Additional unit & concurrency coverage tests for `pair_slab.rs` and `pair_slab_ops.rs`
//! (`RetireQueue` slab/non-slab teardown, multi-thread atomic recycle contention, OOM,
//! atomic RC / overflow / double-free / shared-child branches, and `Debug` formatting).

use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;

use zed_rt::pair_slab::{NichedPairNode, TUPLE2_SLOT_BYTES};
use zed_rt::{RetireQueue, RtError, RtHeap, Word};

const ATOMIC_BIT: u64 = 1u64 << 63;
const COUNT_MASK: u64 = !ATOMIC_BIT;

#[test]
#[expect(
    unsafe_code,
    reason = "testing RetireQueue and atomic teardown across slab 2-tuples and non-slab 3-tuples"
)]
fn pair_slab_retire_queue_atomic_fallback_debug_and_oom() -> Result<(), RtError> {
    // 1. OOM on budget-limited heap for both Tuple2 slab and NichedPairNode slab.
    let mut oom = RtHeap::with_memory_limit(0);
    // SAFETY: Scalar words require no heap ownership.
    unsafe {
        assert!(matches!(
            oom.alloc_tuple_pair_owned(Word::int(1), Word::int(2)),
            Err(RtError::OutOfMemory { .. })
        ));
    }
    assert!(matches!(
        oom.alloc_niched_pair(0, 0),
        Err(RtError::OutOfMemory { .. })
    ));
    assert!(matches!(
        // SAFETY: `0` is the sentinel niched pair.
        unsafe { oom.reuse_niched_pair(0, 0, 0) },
        Err(RtError::OutOfMemory { .. })
    ));

    // 2. Debug formatting for both `NichedPairNode` and `PairSlab` (via `RtHeap`).
    let dummy_node = NichedPairNode {
        refcount: AtomicU64::new(1),
        left: 0,
        right: 0,
    };
    assert!(format!("{dummy_node:?}").contains("NichedPairNode"));

    let mut heap = RtHeap::new();
    let mut rq = RetireQueue::new();
    // SAFETY: All tuples belong to `heap` and every reference is balanced.
    unsafe {
        let p_first = heap.alloc_tuple_pair_owned(Word::int(1), Word::int(2))?;
        let p_second = heap.alloc_tuple_pair_owned(Word::int(3), Word::int(4))?;
        // Dropping `p_first` then allocating hits `new_live <= peak_live_bytes`.
        heap.dec_rc(p_first)?;
        let p_reuse = heap.alloc_tuple_pair_owned(Word::int(5), Word::int(6))?;
        assert!(format!("{heap:?}").contains("PairSlab"));

        // RetireQueue drains both slab 2-tuples (`free_dead_node_mut` -> recycle)
        // and non-slab 3-tuples (`free_dead_node_mut` -> dealloc).
        let t3 = heap.alloc_tuple(&[Word::int(7), Word::int(8), Word::int(9)])?;
        rq.retire_word(&mut heap, p_second)?;
        rq.retire_word(&mut heap, p_reuse)?;
        rq.retire_word(&mut heap, t3)?;
        let drained = rq.drain_all(&mut heap)?;
        assert_eq!(drained.freed_objects, 3);

        // Atomic drop on BOTH a slab 2-tuple and a non-slab 3-tuple (`free_dead_node_atomic`).
        let a2 = heap.alloc_tuple_pair_owned(Word::int(11), Word::int(12))?;
        let a3 = heap.alloc_tuple(&[Word::int(13), Word::int(14), Word::int(15)])?;
        heap.promote_rc_atomic(a2)?;
        heap.promote_rc_atomic(a3)?;
        heap.dec_rc_atomic(a2)?;
        heap.dec_rc_atomic(a3)?;
        assert_eq!(heap.live_objects(), 0);
    }

    // Tight budget allowing 1 niched node (24 B) then failing `reuse_niched_pair` on shared node.
    let mut tight = RtHeap::with_memory_limit(TUPLE2_SLOT_BYTES as u64 - 24);
    let n = tight.alloc_niched_pair(0, 0)?;
    // SAFETY: `n` is a live `NichedPairNode` owned by `tight`.
    unsafe {
        tight.inc_rc_niched_pair(n)?;
        assert!(matches!(
            tight.reuse_niched_pair(n, 0, 0),
            Err(RtError::OutOfMemory { .. })
        ));
        tight.dec_rc_niched_pair(n)?;
        tight.dec_rc_niched_pair(n)?;
    }
    assert_eq!(tight.live_objects(), 0);
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "testing multi-threaded atomic recycle CAS contention via SharedHeapView"
)]
fn pair_slab_atomic_recycle_multithread_contention() -> Result<(), RtError> {
    let mut heap = RtHeap::new();
    // SAFETY: All 2-tuples are allocated on `heap`, promoted to atomic RC, then dropped across workers.
    unsafe {
        // Fill full 2048-slot chunk so `tuple2_free_head` becomes empty.
        let mut items = Vec::with_capacity(2048);
        for i in 0..2048i64 {
            items.push(heap.alloc_tuple_pair_owned(Word::int(i), Word::int(i + 1))?);
        }
        let split_at = 2048 - 512;
        let to_workers = items.split_off(split_at);
        for &w in &to_workers {
            heap.promote_rc_atomic(w)?;
        }
        let view = heap.shared_view();
        thread::scope(|s| {
            for chunk in to_workers.chunks(128) {
                s.spawn(move || {
                    for &w in chunk {
                        assert!(view.dec_rc_atomic(w).is_ok());
                    }
                });
            }
        });
        // Reallocate from drained atomic freelist (`drain_atomic_tuple2`).
        for i in 0..64i64 {
            items.push(heap.alloc_tuple_pair_owned(Word::int(i), Word::int(i))?);
        }
        for w in items {
            heap.dec_rc(w)?;
        }
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "testing atomic RC, overflow, double-free, and shared-child branches on NichedPairNode"
)]
fn niched_pair_ops_atomic_overflow_double_free_and_shared_children() -> Result<(), RtError> {
    let mut heap = RtHeap::new();
    let raw = heap.alloc_niched_pair(0, 0)?;
    let ptr = std::ptr::with_exposed_provenance_mut::<NichedPairNode>(raw as usize);
    // SAFETY: `ptr` is a live `NichedPairNode` owned by `heap`; refcount is restored before drop.
    unsafe {
        // 1. Atomic RC inc/dec (`1 -> 2 -> 1 -> 0`) and atomic/non-atomic overflow errors.
        (*ptr).refcount.store(ATOMIC_BIT | 1, Ordering::Relaxed);
        heap.inc_rc_niched_pair(raw)?;
        assert_eq!((*ptr).refcount.load(Ordering::Relaxed) & COUNT_MASK, 2);
        heap.dec_rc_niched_pair(raw)?;
        assert_eq!(heap.live_objects(), 1);
        (*ptr)
            .refcount
            .store(ATOMIC_BIT | (COUNT_MASK - 1), Ordering::Relaxed);
        assert!(matches!(
            heap.inc_rc_niched_pair(raw),
            Err(RtError::RefCount { .. })
        ));
        (*ptr).refcount.store(COUNT_MASK, Ordering::Relaxed);
        assert!(matches!(
            heap.inc_rc_niched_pair(raw),
            Err(RtError::RefCount { .. })
        ));

        // 2. Zero-RC double-free / dead-access errors across inc, dec, and get.
        (*ptr).refcount.store(0, Ordering::Relaxed);
        assert!(matches!(
            heap.inc_rc_niched_pair(raw),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap.dec_rc_niched_pair(raw),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap.niched_pair_get(raw, 0),
            Err(RtError::RefCount { .. })
        ));

        // Restore to atomic rc == 1 and drop cleanly (`Acquire` fence + free path).
        (*ptr).refcount.store(ATOMIC_BIT | 1, Ordering::Relaxed);
        heap.dec_rc_niched_pair(raw)?;
        assert_eq!(heap.live_objects(), 0);

        // 3. Iterative teardown when both `left` and `right` children remain live (`rc == 2 -> 1`).
        let l = heap.alloc_niched_pair(0, 0)?;
        let r = heap.alloc_niched_pair(0, 0)?;
        heap.inc_rc_niched_pair(l)?;
        heap.inc_rc_niched_pair(r)?;
        let parent = heap.alloc_niched_pair(l, r)?;
        heap.dec_rc_niched_pair(parent)?;
        assert_eq!(heap.live_objects(), 2);
        heap.dec_rc_niched_pair(l)?;
        heap.dec_rc_niched_pair(r)?;
    }
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "testing corrupt zero-RC child error propagation in dec_rc_niched_pair and reuse_niched_pair"
)]
fn niched_pair_ops_corrupt_child_error_paths() -> Result<(), RtError> {
    let mut heap = RtHeap::new();
    // SAFETY: Corrupted zero-RC children are restored to refcount 1 and freed before exit.
    unsafe {
        // Corrupt left child during `dec_rc_niched_pair`.
        let cl = heap.alloc_niched_pair(0, 0)?;
        let pl = heap.alloc_niched_pair(cl, 0)?;
        let cl_ptr = std::ptr::with_exposed_provenance_mut::<NichedPairNode>(cl as usize);
        (*cl_ptr).refcount.store(0, Ordering::Relaxed);
        assert!(matches!(
            heap.dec_rc_niched_pair(pl),
            Err(RtError::RefCount { .. })
        ));
        (*cl_ptr).refcount.store(1, Ordering::Relaxed);
        heap.dec_rc_niched_pair(cl)?;

        // Corrupt right child during `dec_rc_niched_pair`.
        let cr = heap.alloc_niched_pair(0, 0)?;
        let pr = heap.alloc_niched_pair(0, cr)?;
        let cr_ptr = std::ptr::with_exposed_provenance_mut::<NichedPairNode>(cr as usize);
        (*cr_ptr).refcount.store(0, Ordering::Relaxed);
        assert!(matches!(
            heap.dec_rc_niched_pair(pr),
            Err(RtError::RefCount { .. })
        ));
        (*cr_ptr).refcount.store(1, Ordering::Relaxed);
        heap.dec_rc_niched_pair(cr)?;

        // Corrupt old_l and old_r during unique `reuse_niched_pair`.
        let ul = heap.alloc_niched_pair(0, 0)?;
        let ur = heap.alloc_niched_pair(0, 0)?;
        let p1 = heap.alloc_niched_pair(ul, 0)?;
        let ul_ptr = std::ptr::with_exposed_provenance_mut::<NichedPairNode>(ul as usize);
        (*ul_ptr).refcount.store(0, Ordering::Relaxed);
        assert!(matches!(
            heap.reuse_niched_pair(p1, 0, 0),
            Err(RtError::RefCount { .. })
        ));
        (*ul_ptr).refcount.store(1, Ordering::Relaxed);
        heap.dec_rc_niched_pair(ul)?;
        heap.dec_rc_niched_pair(p1)?;

        let p2 = heap.alloc_niched_pair(0, ur)?;
        let ur_ptr = std::ptr::with_exposed_provenance_mut::<NichedPairNode>(ur as usize);
        (*ur_ptr).refcount.store(0, Ordering::Relaxed);
        assert!(matches!(
            heap.reuse_niched_pair(p2, 0, 0),
            Err(RtError::RefCount { .. })
        ));
        (*ur_ptr).refcount.store(1, Ordering::Relaxed);
        heap.dec_rc_niched_pair(ur)?;
        heap.dec_rc_niched_pair(p2)?;
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}
