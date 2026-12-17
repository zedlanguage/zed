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
    // SAFETY: Sentinels and `from_tagged` are valid niched-pair values on `heap`.
    unsafe {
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
    }
    assert_eq!(heap.live_objects(), 0);

    let raw = heap.alloc_niched_pair(0, 0).expect("alloc niched pair");
    let ptr = niched_ptr_of(raw).expect("non-sentinel niched pointer");

    // SAFETY: `ptr` points to a live `NichedPairNode` owned by `heap`; only `refcount` is mutated.
    unsafe {
        let rc_ref = &ptr.as_ref().refcount;

        // Non-atomic boundary: `RC_COUNT_MASK - 2 -> RC_COUNT_MASK - 1` succeeds, next overflows
        // so atomic promotion (`| RC_ATOMIC_BIT`) can never collide with `RC_FRAME_IMMORTAL`.
        rc_ref.store(RC_COUNT_MASK - 2, Ordering::Relaxed);
        assert_eq!(heap.inc_rc_niched_pair(raw), Ok(()));
        assert_eq!(rc_ref.load(Ordering::Relaxed), RC_COUNT_MASK - 1);
        assert_eq!(
            heap.inc_rc_niched_pair(raw),
            Err(RtError::RefCount {
                reason: "niched pair refcount overflowed",
            })
        );
        assert_eq!(rc_ref.load(Ordering::Relaxed), RC_COUNT_MASK - 1);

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
        // SAFETY: `raw` is live on `heap` with `RC_ATOMIC_BIT` set.
        unsafe {
            for _ in 0..8_192u64 {
                assert_eq!(heap.inc_rc_niched_pair(raw), Ok(()));
            }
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
    // SAFETY: `raw` and `fresh` are live `NichedPairNode`s owned by `heap`.
    unsafe {
        let fresh = heap
            .reuse_niched_pair(raw, 1, 3)
            .expect("atomic reuse allocates fresh and drops old");
        assert_eq!(heap.live_objects(), 1);
        assert_eq!(heap.dec_rc_niched_pair(fresh), Ok(()));
    }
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
    // SAFETY: Sentinel `0` and `shared` are valid niched-pair values on their heaps.
    unsafe {
        assert_eq!(
            oom.reuse_niched_pair(0, 0, 0),
            Err(RtError::OutOfMemory {
                bytes: NICHED_PAIR_NODE_BYTES,
            })
        );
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
    }

    // 3. `reuse_niched_pair` when non-sentinel `old` has corrupted `rc == 0` (line 68 `?` Err).
    {
        let mut dead_old_heap = RtHeap::new();
        let dead_old = dead_old_heap.alloc_niched_pair(0, 0).expect("alloc old");
        let dead_ptr = niched_ptr_of(dead_old).expect("ptr");
        // SAFETY: `dead_ptr` is a live `NichedPairNode` on `dead_old_heap`.
        unsafe {
            dead_ptr.as_ref().refcount.store(0, Ordering::Relaxed);
        }
        // SAFETY: `dead_old` is allocated on `dead_old_heap`; restored to rc=1 before drop.
        unsafe {
            assert_eq!(
                dead_old_heap.reuse_niched_pair(dead_old, 0, 0),
                Err(RtError::RefCount {
                    reason: "double free detected on niched pair",
                })
            );
            dead_ptr.as_ref().refcount.store(1, Ordering::Relaxed);
            assert_eq!(dead_old_heap.dec_rc_niched_pair(dead_old), Ok(()));
        }
    }

    let mut heap = RtHeap::new();
    let probe = heap.alloc_niched_pair(0, 0).expect("probe");
    let probe_ptr = niched_ptr_of(probe).expect("probe ptr");

    // SAFETY: All niched-pair nodes below are live on `heap`; corrupted RCs are restored before drop.
    unsafe {
        // 4. Zero-RC (`0` and `RC_ATOMIC_BIT`) fail-closed errors across `inc`, `dec`, and `get`.
        for zero_bits in [0u64, RC_ATOMIC_BIT] {
            probe_ptr
                .as_ref()
                .refcount
                .store(zero_bits, Ordering::Relaxed);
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
        probe_ptr.as_ref().refcount.store(1, Ordering::Relaxed);
        assert_eq!(heap.dec_rc_niched_pair(probe), Ok(()));
        assert_eq!(heap.live_objects(), 0);

        // 5. Corrupt `old_l` and `old_r` in unique `reuse_niched_pair`, and corrupt `left` / `right`
        // in `dec_rc_niched_pair`.
        let ul = heap.alloc_niched_pair(0, 0).expect("ul");
        let p_ul = heap.alloc_niched_pair(ul, 0).expect("p_ul");
        let ul_ptr = niched_ptr_of(ul).expect("ul ptr");
        ul_ptr.as_ref().refcount.store(0, Ordering::Relaxed);
        assert!(heap.reuse_niched_pair(p_ul, 0, 0).is_err());
        ul_ptr.as_ref().refcount.store(1, Ordering::Relaxed);
        assert_eq!(heap.dec_rc_niched_pair(ul), Ok(()));
        assert_eq!(heap.dec_rc_niched_pair(p_ul), Ok(()));

        let ur = heap.alloc_niched_pair(0, 0).expect("ur");
        let p_ur = heap.alloc_niched_pair(0, ur).expect("p_ur");
        let ur_ptr = niched_ptr_of(ur).expect("ur ptr");
        ur_ptr.as_ref().refcount.store(0, Ordering::Relaxed);
        assert!(heap.reuse_niched_pair(p_ur, 0, 0).is_err());
        ur_ptr.as_ref().refcount.store(1, Ordering::Relaxed);
        assert_eq!(heap.dec_rc_niched_pair(ur), Ok(()));
        assert_eq!(heap.dec_rc_niched_pair(p_ur), Ok(()));

        let cl = heap.alloc_niched_pair(0, 0).expect("cl");
        let p_cl = heap.alloc_niched_pair(cl, 0).expect("p_cl");
        let cl_ptr = niched_ptr_of(cl).expect("cl ptr");
        cl_ptr.as_ref().refcount.store(0, Ordering::Relaxed);
        assert!(heap.dec_rc_niched_pair(p_cl).is_err());
        cl_ptr.as_ref().refcount.store(1, Ordering::Relaxed);
        assert_eq!(heap.dec_rc_niched_pair(cl), Ok(()));

        let cr = heap.alloc_niched_pair(0, 0).expect("cr");
        let p_cr = heap.alloc_niched_pair(0, cr).expect("p_cr");
        let cr_ptr = niched_ptr_of(cr).expect("cr ptr");
        cr_ptr.as_ref().refcount.store(0, Ordering::Relaxed);
        assert!(heap.dec_rc_niched_pair(p_cr).is_err());
        cr_ptr.as_ref().refcount.store(1, Ordering::Relaxed);
        assert_eq!(heap.dec_rc_niched_pair(cr), Ok(()));
        assert_eq!(heap.live_objects(), 0);

        // 6. Iterative teardown across unique `(left, right)`, shared `(left, right)` (non-atomic and
        // atomic), and multi-chunk slab growth (`> 4096` live nodes).
        let shared_l = heap.alloc_niched_pair(0, 0).expect("shared_l");
        assert_eq!(heap.inc_rc_niched_pair(shared_l), Ok(()));
        let shared_atomic_r = heap.alloc_niched_pair(0, 0).expect("shared_atomic_r");
        let sar_ptr = niched_ptr_of(shared_atomic_r).expect("sar ptr");
        sar_ptr
            .as_ref()
            .refcount
            .store(RC_ATOMIC_BIT | 2, Ordering::Relaxed);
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
    }
    assert_eq!(heap.live_objects(), 0);
}

#[test]
#[expect(
    unsafe_code,
    reason = "testing unsafe dec_rc_niched_pair batched drop and corrupt-child error path"
)]
fn o21_bump_chunk_rollover_lifo_reuse_and_batched_drop_accounting() {
    use crate::heap::budget::SharedMemBudget;
    use crate::pair_slab::{NICHED_CHUNK_CAP, NICHED_PAIR_NODE_BYTES};
    use std::sync::Arc;

    let budget = Arc::new(SharedMemBudget::new(1024 * 1024));
    let mut heap = RtHeap::new();
    heap.set_shared_budget(Arc::clone(&budget));
    // Allocate > NICHED_CHUNK_CAP nodes to exercise bump cursor + second chunk growth.
    let count = NICHED_CHUNK_CAP + 32;
    let mut root = 0u64;
    for _ in 0..count {
        root = heap.alloc_niched_pair(root, 0).expect("bump alloc");
    }
    assert_eq!(heap.live_objects(), count as u64);
    assert_eq!(
        heap.stats().live_bytes,
        (count * NICHED_PAIR_NODE_BYTES) as u64
    );
    // SAFETY: `root` is a live niched-pair spine allocated on `heap`.
    unsafe { heap.dec_rc_niched_pair(root) }.expect("batched spine drop");
    assert_eq!(heap.live_objects(), 0);
    assert_eq!(heap.stats().live_bytes, 0);
    assert_eq!(budget.remaining(), 1024 * 1024);

    // Build balanced depth-4 tree (both children live -> exercises worklist push + right-only).
    let l1 = heap.alloc_niched_pair(0, 0).expect("l1");
    let r1 = heap.alloc_niched_pair(0, 0).expect("r1");
    let top = heap.alloc_niched_pair(l1, r1).expect("top");
    let r_only = heap.alloc_niched_pair(0, top).expect("r_only");
    // SAFETY: `r_only` is a live niched-pair tree allocated on `heap`.
    unsafe { heap.dec_rc_niched_pair(r_only) }.expect("drop balanced");
    assert_eq!(heap.live_objects(), 0);

    // Double-free error on child mid-subtree must still flush batch stats cleanly.
    let child = heap.alloc_niched_pair(0, 0).expect("child");
    let parent = heap.alloc_niched_pair(child, 0).expect("parent");
    // SAFETY: `parent` and `child` are allocated on `heap`; `child` RC is restored to 1 before drop.
    unsafe {
        let cp = niched_ptr_of(child).expect("ptr");
        cp.as_ref().refcount.store(0, Ordering::Relaxed);
        assert!(heap.dec_rc_niched_pair(parent).is_err());
        cp.as_ref().refcount.store(1, Ordering::Relaxed);
        assert!(heap.dec_rc_niched_pair(child).is_ok());
    }
    assert_eq!(heap.live_objects(), 0);
}

#[test]
fn o21_tuple2_slab_local_and_atomic_recycle_drain_and_drop() {
    use crate::word::Word;

    let mut heap = RtHeap::new();
    let mut live = Vec::with_capacity(2048);
    for i in 0..2048i64 {
        let w = heap
            .alloc_tuple_pair_owned_inner(Word::int(i), Word::int(i + 1))
            .expect("tuple2 slab alloc");
        live.push(w);
    }
    // Local recycle + immediate LIFO reuse (`recycle_tuple2_mut`, `pop_hdr_free`).
    let last = live.pop().expect("non-empty");
    heap.dec_rc_inner(last).expect("local tuple2 drop");
    let reused = heap
        .alloc_tuple_pair_owned_inner(Word::int(9), Word::int(10))
        .expect("reused tuple2");
    live.push(reused);

    // Atomic recycle of 2 slots while `tuple2_free_head` is empty, then drain via `pop_tuple2`.
    let a0 = live.pop().expect("a0");
    let a1 = live.pop().expect("a1");
    heap.promote_rc_atomic_inner(a0).expect("promote a0");
    heap.promote_rc_atomic_inner(a1).expect("promote a1");
    heap.dec_rc_atomic_inner(a0).expect("atomic drop a0");
    heap.dec_rc_atomic_inner(a1).expect("atomic drop a1");
    let drained = heap
        .alloc_tuple_pair_owned_inner(Word::int(11), Word::int(12))
        .expect("drained atomic tuple2");
    live.push(drained);

    // Non-slab object exercises fallback `dealloc_dead_node` on local + atomic paths.
    let non_slab_a = heap.alloc_bytes(b"o21-non-slab-a").expect("bytes a");
    let non_slab_b = heap.alloc_bytes(b"o21-non-slab-b").expect("bytes b");
    heap.dec_rc_inner(non_slab_a).expect("local non-slab drop");
    heap.promote_rc_atomic_inner(non_slab_b)
        .expect("promote non-slab");
    heap.dec_rc_atomic_inner(non_slab_b)
        .expect("atomic non-slab drop");

    for w in live {
        heap.dec_rc_inner(w).expect("cleanup tuple2");
    }
    assert_eq!(heap.live_objects(), 0);
}

#[test]
#[expect(
    unsafe_code,
    reason = "whitebox test mutates niched pair refcount and calls unsafe niched helpers"
)]
fn niched_drop_error_drains_dead_work_and_reuse_guards_self_alias() {
    let mut heap = RtHeap::new();
    let left_leaf = heap.alloc_niched_pair(0, 0).expect("left");
    let bad_right = heap.alloc_niched_pair(0, 0).expect("right");
    let root = heap.alloc_niched_pair(left_leaf, bad_right).expect("root");

    // Corrupt `bad_right`'s refcount to 0 so `next_dead_pair` errors AFTER `left_leaf` dies,
    // exercising `push_niched_free(work, lp)` and `drain_niched_work`.
    let bad_ptr = niched_ptr_of(bad_right).expect("ptr");
    // SAFETY: `bad_ptr` is a live `NichedPairNode` owned by `heap`; only `refcount` is mutated.
    unsafe {
        bad_ptr.as_ref().refcount.store(0, Ordering::Relaxed);
        assert!(heap.dec_rc_niched_pair(root).is_err());
        // Restore `bad_right` refcount to 1 and free it so `live_objects()` drops cleanly to 0.
        bad_ptr.as_ref().refcount.store(1, Ordering::Relaxed);
        assert_eq!(heap.dec_rc_niched_pair(bad_right), Ok(()));
    }
    assert_eq!(heap.live_objects(), 0);

    // Self-alias `reuse_niched_pair(node, node, 0)` must take the non-in-place branch cleanly.
    let node = heap.alloc_niched_pair(0, 0).expect("node");
    // SAFETY: `node` is a live `NichedPairNode` owned by `heap`.
    unsafe {
        assert_eq!(heap.inc_rc_niched_pair(node), Ok(()));
        let wrapped = heap.reuse_niched_pair(node, node, 0).expect("wrap");
        assert_ne!(wrapped, node);
        assert_eq!(heap.dec_rc_niched_pair(wrapped), Ok(()));
    }
    assert_eq!(heap.live_objects(), 0);
}
