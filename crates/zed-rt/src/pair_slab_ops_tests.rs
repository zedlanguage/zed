//! Exhaustive unit and concurrency coverage tests for [`super`] (`pair_slab_ops.rs`).

use std::sync::Barrier;
use std::sync::atomic::AtomicBool;

use super::*;
use crate::heap_atomic::{RC_ATOMIC_BIT, RC_FRAME_IMMORTAL};

#[test]
#[expect(
    unsafe_code,
    reason = "testing atomic RC saturation, CAS retry contention, and sentinel guards on NichedPairNode"
)]
fn niched_pair_atomic_cas_retry_saturation_and_immortal_edges() {
    let mut heap = RtHeap::new();

    // Sentinel `0` and low-bit tagged sentinels skip RC and reject `niched_pair_get`.
    for sent in [0u64, 1, 3, 7] {
        assert_eq!(heap.inc_rc_niched_pair(sent), Ok(()));
        assert_eq!(heap.dec_rc_niched_pair(sent), Ok(()));
        assert_eq!(
            heap.niched_pair_get(sent, 0),
            Err(RtError::NotHeapPtr { tag: 0 })
        );
    }
    let from_tagged = heap
        .reuse_niched_pair(5, 1, 3)
        .expect("reuse from tagged sentinel");
    assert_eq!(heap.niched_pair_get(from_tagged, 0), Ok(1));
    assert_eq!(heap.niched_pair_get(from_tagged, 1), Ok(3));
    assert_eq!(
        heap.niched_pair_get(from_tagged, usize::MAX),
        Err(RtError::OutOfBounds {
            index: usize::MAX,
            len: 2,
        })
    );
    assert_eq!(heap.dec_rc_niched_pair(from_tagged), Ok(()));
    assert_eq!(heap.live_objects(), 0);

    let raw = heap.alloc_niched_pair(0, 0).expect("alloc niched pair");
    let ptr = niched_ptr_of(raw).expect("non-sentinel niched pointer");

    // SAFETY: `ptr` points to a live `NichedPairNode` owned by `heap`; only `refcount` is mutated.
    unsafe {
        let rc_ref = &ptr.as_ref().refcount;

        // Non-atomic boundary: `RC_COUNT_MASK - 1 -> RC_COUNT_MASK` succeeds, next overflows.
        rc_ref.store(RC_COUNT_MASK - 1, Ordering::Relaxed);
        assert_eq!(heap.inc_rc_niched_pair(raw), Ok(()));
        assert_eq!(rc_ref.load(Ordering::Relaxed), RC_COUNT_MASK);
        assert_eq!(
            heap.inc_rc_niched_pair(raw),
            Err(RtError::RefCount {
                reason: "niched pair refcount overflowed",
            })
        );
        assert_eq!(rc_ref.load(Ordering::Relaxed), RC_COUNT_MASK);

        // `RC_FRAME_IMMORTAL` (`u64::MAX`) rejects `inc_rc_niched_pair` without wrapping.
        rc_ref.store(RC_FRAME_IMMORTAL, Ordering::Relaxed);
        assert_eq!(
            heap.inc_rc_niched_pair(raw),
            Err(RtError::RefCount {
                reason: "niched pair refcount overflowed",
            })
        );
        assert_eq!(rc_ref.load(Ordering::Relaxed), RC_FRAME_IMMORTAL);

        // Atomic boundary: `RC_COUNT_MASK - 2 -> RC_COUNT_MASK - 1` succeeds, next fails closed.
        let below_limit = RC_ATOMIC_BIT | (RC_COUNT_MASK - 2);
        let at_limit = RC_ATOMIC_BIT | (RC_COUNT_MASK - 1);
        rc_ref.store(below_limit, Ordering::Relaxed);
        assert_eq!(heap.inc_rc_niched_pair(raw), Ok(()));
        assert_eq!(rc_ref.load(Ordering::Relaxed), at_limit);
        assert_eq!(
            heap.inc_rc_niched_pair(raw),
            Err(RtError::RefCount {
                reason: "niched pair refcount overflowed",
            })
        );
        assert_eq!(rc_ref.load(Ordering::Relaxed), at_limit);

        // Multi-threaded contention exercises `compare_exchange_weak` `Err(next) => cur = next`.
        rc_ref.store(RC_ATOMIC_BIT | 1, Ordering::Relaxed);
    }

    // SAFETY: `ptr` remains live across the scoped threads and only `AtomicU64` `refcount` is shared.
    let rc_atomic = unsafe { &ptr.as_ref().refcount };
    let start = Barrier::new(3);
    let done = AtomicBool::new(false);
    let worker_adds = AtomicU64::new(0);
    std::thread::scope(|s| {
        for _ in 0..2 {
            s.spawn(|| {
                start.wait();
                let mut local = 0u64;
                while !done.load(Ordering::Relaxed) {
                    rc_atomic.fetch_add(1, Ordering::Relaxed);
                    local += 1;
                }
                worker_adds.fetch_add(local, Ordering::Relaxed);
            });
        }
        start.wait();
        for _ in 0..8_192u64 {
            assert_eq!(heap.inc_rc_niched_pair(raw), Ok(()));
        }
        done.store(true, Ordering::Release);
    });

    let observed = rc_atomic.load(Ordering::Acquire);
    assert!(rc_is_atomic(observed));
    assert_eq!(
        rc_count_of(observed),
        1 + 8_192 + worker_adds.load(Ordering::Relaxed)
    );

    // Atomic node with count 1 (`RC_ATOMIC_BIT | 1 != 1`) must NOT reuse in place.
    rc_atomic.store(RC_ATOMIC_BIT | 1, Ordering::Relaxed);
    let fresh = heap
        .reuse_niched_pair(raw, 1, 3)
        .expect("atomic reuse allocates fresh and drops old");
    assert_eq!(heap.live_objects(), 1);
    assert_eq!(heap.dec_rc_niched_pair(fresh), Ok(()));
    assert_eq!(heap.live_objects(), 0);
}

#[test]
#[expect(
    unsafe_code,
    reason = "testing zero-RC guards, corrupt-child error propagation, OOM, and multi-chunk teardown"
)]
fn niched_pair_zero_rc_corrupt_child_oom_and_iterative_teardown_edges() {
    // 1. Zero-budget OOM on `alloc_niched_pair` and `reuse_niched_pair`.
    let mut oom = RtHeap::with_memory_limit(0);
    assert_eq!(
        oom.alloc_niched_pair(0, 0),
        Err(RtError::OutOfMemory {
            bytes: NICHED_PAIR_NODE_BYTES,
        })
    );
    assert_eq!(
        oom.reuse_niched_pair(0, 0, 0),
        Err(RtError::OutOfMemory {
            bytes: NICHED_PAIR_NODE_BYTES,
        })
    );

    // 2. Tight-budget OOM on shared `reuse_niched_pair` fallback allocation.
    let mut tight = RtHeap::with_memory_limit(NICHED_PAIR_NODE_BYTES as u64);
    let shared = tight.alloc_niched_pair(0, 0).expect("tight alloc");
    assert_eq!(tight.inc_rc_niched_pair(shared), Ok(()));
    assert_eq!(
        tight.reuse_niched_pair(shared, 0, 0),
        Err(RtError::OutOfMemory {
            bytes: NICHED_PAIR_NODE_BYTES,
        })
    );
    assert_eq!(tight.dec_rc_niched_pair(shared), Ok(()));
    assert_eq!(tight.dec_rc_niched_pair(shared), Ok(()));
    assert_eq!(tight.live_objects(), 0);

    // 3. `reuse_niched_pair` when non-sentinel `old` has corrupted `rc == 0` (line 68 `?` Err).
    {
        let mut dead_old_heap = RtHeap::new();
        let dead_old = dead_old_heap.alloc_niched_pair(0, 0).expect("alloc old");
        let dead_ptr = niched_ptr_of(dead_old).expect("ptr");
        // SAFETY: `dead_ptr` is a live `NichedPairNode` on `dead_old_heap`.
        unsafe {
            dead_ptr.as_ref().refcount.store(0, Ordering::Relaxed);
        }
        assert_eq!(
            dead_old_heap.reuse_niched_pair(dead_old, 0, 0),
            Err(RtError::RefCount {
                reason: "double free detected on niched pair",
            })
        );
        // SAFETY: Restoring `dead_ptr` refcount to 1 so `dec_rc_niched_pair` recycles it cleanly.
        unsafe {
            dead_ptr.as_ref().refcount.store(1, Ordering::Relaxed);
        }
        assert_eq!(dead_old_heap.dec_rc_niched_pair(dead_old), Ok(()));
    }

    let mut heap = RtHeap::new();
    let probe = heap.alloc_niched_pair(0, 0).expect("probe");
    let probe_ptr = niched_ptr_of(probe).expect("probe ptr");

    // 4. Zero-RC (`0` and `RC_ATOMIC_BIT`) fail-closed errors across `inc`, `dec`, and `get`.
    for zero_bits in [0u64, RC_ATOMIC_BIT] {
        // SAFETY: `probe_ptr` is owned by `heap` and restored before drop.
        unsafe {
            probe_ptr
                .as_ref()
                .refcount
                .store(zero_bits, Ordering::Relaxed);
        }
        assert_eq!(
            heap.inc_rc_niched_pair(probe),
            Err(RtError::RefCount {
                reason: "incremented niched pair with zero refcount",
            })
        );
        assert_eq!(
            heap.dec_rc_niched_pair(probe),
            Err(RtError::RefCount {
                reason: "double free detected on niched pair",
            })
        );
        assert_eq!(
            heap.niched_pair_get(probe, 0),
            Err(RtError::RefCount {
                reason: "niched pair accessed after refcount reached zero",
            })
        );
    }
    // SAFETY: Restoring `probe_ptr` refcount to 1 before normal drop.
    unsafe {
        probe_ptr.as_ref().refcount.store(1, Ordering::Relaxed);
    }
    assert_eq!(heap.dec_rc_niched_pair(probe), Ok(()));
    assert_eq!(heap.live_objects(), 0);

    // 5. Corrupt `old_l` and `old_r` in unique `reuse_niched_pair`, and corrupt `left` / `right`
    // in `dec_rc_niched_pair`.
    let ul = heap.alloc_niched_pair(0, 0).expect("ul");
    let p_ul = heap.alloc_niched_pair(ul, 0).expect("p_ul");
    let ul_ptr = niched_ptr_of(ul).expect("ul ptr");
    // SAFETY: `ul_ptr` is live on `heap` and restored to `rc == 1` immediately after error check.
    unsafe {
        ul_ptr.as_ref().refcount.store(0, Ordering::Relaxed);
    }
    assert!(heap.reuse_niched_pair(p_ul, 0, 0).is_err());
    // SAFETY: Restore `ul_ptr` refcount to 1 so both `ul` and `p_ul` release cleanly.
    unsafe {
        ul_ptr.as_ref().refcount.store(1, Ordering::Relaxed);
    }
    assert_eq!(heap.dec_rc_niched_pair(ul), Ok(()));
    assert_eq!(heap.dec_rc_niched_pair(p_ul), Ok(()));

    let ur = heap.alloc_niched_pair(0, 0).expect("ur");
    let p_ur = heap.alloc_niched_pair(0, ur).expect("p_ur");
    let ur_ptr = niched_ptr_of(ur).expect("ur ptr");
    // SAFETY: `ur_ptr` is live on `heap` and restored to `rc == 1` immediately after error check.
    unsafe {
        ur_ptr.as_ref().refcount.store(0, Ordering::Relaxed);
    }
    assert!(heap.reuse_niched_pair(p_ur, 0, 0).is_err());
    // SAFETY: Restore `ur_ptr` refcount to 1 so both `ur` and `p_ur` release cleanly.
    unsafe {
        ur_ptr.as_ref().refcount.store(1, Ordering::Relaxed);
    }
    assert_eq!(heap.dec_rc_niched_pair(ur), Ok(()));
    assert_eq!(heap.dec_rc_niched_pair(p_ur), Ok(()));

    let cl = heap.alloc_niched_pair(0, 0).expect("cl");
    let p_cl = heap.alloc_niched_pair(cl, 0).expect("p_cl");
    let cl_ptr = niched_ptr_of(cl).expect("cl ptr");
    // SAFETY: `cl_ptr` is live on `heap` and restored to `rc == 1` after `dec_rc_niched_pair`.
    unsafe {
        cl_ptr.as_ref().refcount.store(0, Ordering::Relaxed);
    }
    assert!(heap.dec_rc_niched_pair(p_cl).is_err());
    // SAFETY: Restore `cl_ptr` refcount to 1 for clean reclamation.
    unsafe {
        cl_ptr.as_ref().refcount.store(1, Ordering::Relaxed);
    }
    assert_eq!(heap.dec_rc_niched_pair(cl), Ok(()));

    let cr = heap.alloc_niched_pair(0, 0).expect("cr");
    let p_cr = heap.alloc_niched_pair(0, cr).expect("p_cr");
    let cr_ptr = niched_ptr_of(cr).expect("cr ptr");
    // SAFETY: `cr_ptr` is live on `heap` and restored to `rc == 1` after `dec_rc_niched_pair`.
    unsafe {
        cr_ptr.as_ref().refcount.store(0, Ordering::Relaxed);
    }
    assert!(heap.dec_rc_niched_pair(p_cr).is_err());
    // SAFETY: Restore `cr_ptr` refcount to 1 for clean reclamation.
    unsafe {
        cr_ptr.as_ref().refcount.store(1, Ordering::Relaxed);
    }
    assert_eq!(heap.dec_rc_niched_pair(cr), Ok(()));
    assert_eq!(heap.live_objects(), 0);

    // 6. Iterative teardown across unique `(left, right)`, shared `(left, right)` (non-atomic and
    // atomic), and multi-chunk slab growth (`> 4096` live nodes).
    let shared_l = heap.alloc_niched_pair(0, 0).expect("shared_l");
    assert_eq!(heap.inc_rc_niched_pair(shared_l), Ok(()));
    let shared_atomic_r = heap.alloc_niched_pair(0, 0).expect("shared_atomic_r");
    let sar_ptr = niched_ptr_of(shared_atomic_r).expect("sar ptr");
    // SAFETY: Promoting `shared_atomic_r` to atomic RC with count 2.
    unsafe {
        sar_ptr
            .as_ref()
            .refcount
            .store(RC_ATOMIC_BIT | 2, Ordering::Relaxed);
    }
    let uniq_l = heap.alloc_niched_pair(shared_l, 0).expect("uniq_l");
    let uniq_r = heap.alloc_niched_pair(0, shared_atomic_r).expect("uniq_r");
    let tree = heap.alloc_niched_pair(uniq_l, uniq_r).expect("tree");
    assert_eq!(heap.dec_rc_niched_pair(tree), Ok(()));
    assert_eq!(heap.live_objects(), 2);
    assert_eq!(heap.dec_rc_niched_pair(shared_l), Ok(()));
    assert_eq!(heap.dec_rc_niched_pair(shared_atomic_r), Ok(()));
    assert_eq!(heap.live_objects(), 0);

    let mut chain = 0u64;
    for _ in 0..4_200 {
        chain = heap.alloc_niched_pair(chain, 0).expect("chain node");
    }
    assert_eq!(heap.live_objects(), 4_200);
    assert_eq!(heap.dec_rc_niched_pair(chain), Ok(()));
    assert_eq!(heap.live_objects(), 0);
}
