//! Comprehensive functional, concurrency, OOM-safety, stack-safety, and negative-control
//! tests for zero-allocation intrusive teardown, amortized `RetireQueue`, and
//! `EXIT-nofree` / DAG-postorder explicit-resource finalization (`design/05-01 §2.9`).

use std::thread;

use zed_rt::{
    CYCLIC_TAG_COUNT, ExitReclaimError, ExitReclaimPolicy, IntrusiveDropQueue, LimitTracker,
    MainLimits, ObjTag, OwnedWord, RcHeader, ResourceFinalizerRegistry, RetireEnqueueOutcome,
    RetireQueue, RtError, RtHeap, Word, exit_reclaim_owned, exit_reclaim_raw, layout_on_cycle, tag,
};

#[test]
fn layout_on_cycle_classifies_all_tags_exhaustively() {
    let acyclic = [
        ObjTag::BigInt,
        ObjTag::RopeLeaf,
        ObjTag::BytesBuf,
        ObjTag::Range,
    ];
    for t in acyclic {
        assert!(!layout_on_cycle(t), "{t:?} must be classified as acyclic");
    }
    let cyclic = [
        ObjTag::RopeConcat,
        ObjTag::Tuple,
        ObjTag::Array,
        ObjTag::AtomPayload,
        ObjTag::Closure,
        ObjTag::Record,
        ObjTag::PVecRoot,
        ObjTag::PVecNode,
        ObjTag::PMapNode,
        ObjTag::PMap,
        ObjTag::PSet,
        ObjTag::BytesSlice,
        ObjTag::PamSeq,
        ObjTag::PamSeqNode,
        ObjTag::FlatMap,
    ];
    assert_eq!(cyclic.len(), CYCLIC_TAG_COUNT);
    for t in cyclic {
        assert!(layout_on_cycle(t), "{t:?} must be classified as cyclic");
    }
    let empty_q = IntrusiveDropQueue::new();
    assert!(empty_q.is_empty());
    assert_eq!(empty_q.len(), 0);
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap APIs")]
fn acyclic_leaf_tags_bypass_intrusive_queue_with_zero_depth() {
    // SAFETY: All Words in this test are freshly allocated on `heap` and released once.
    unsafe {
        let mut heap = RtHeap::new();

        // Scalar drop is a zero-work no-op.
        let scalar_tel = heap.dec_rc_with_telemetry(Word::int(42)).unwrap();
        assert_eq!(scalar_tel.freed_objects, 0);
        assert_eq!(scalar_tel.max_outer_depth, 0);

        // BigInt leaf bypasses the intrusive queue completely.
        let bi = heap.alloc_bigint(1, &[0xDEAD_BEEF, 0xCAFE_BABE]).unwrap();
        heap.inc_rc(bi).unwrap();
        let still_live = heap.dec_rc_with_telemetry(bi).unwrap();
        assert_eq!(still_live.freed_objects, 0);
        let bi_tel = heap.dec_rc_with_telemetry(bi).unwrap();
        assert_eq!(bi_tel.freed_objects, 1);
        assert_eq!(bi_tel.acyclic_bypassed, 1);
        assert_eq!(bi_tel.queued_nodes, 0);
        assert_eq!(bi_tel.max_outer_depth, 0);

        // RopeLeaf bypasses the intrusive queue completely.
        let rl = heap.alloc_rope_str("acyclic-leaf-bytes").unwrap();
        let rl_tel = heap.dec_rc_with_telemetry(rl).unwrap();
        assert_eq!(rl_tel.freed_objects, 1);
        assert_eq!(rl_tel.acyclic_bypassed, 1);
        assert_eq!(rl_tel.queued_nodes, 0);
        assert_eq!(rl_tel.max_outer_depth, 0);

        // Range bypasses the intrusive queue completely.
        let rng = heap.alloc_range(0, 100, 2, true).unwrap();
        let rng_tel = heap.dec_rc_with_telemetry(rng).unwrap();
        assert_eq!(rng_tel.freed_objects, 1);
        assert_eq!(rng_tel.acyclic_bypassed, 1);
        assert_eq!(rng_tel.queued_nodes, 0);
        assert_eq!(rng_tel.max_outer_depth, 0);

        // BytesSlice (cyclic) holding BytesBuf (acyclic leaf) frees BytesBuf directly.
        let bs = heap.alloc_bytes(b"raw-byte-buffer").unwrap();
        let bs_tel = heap.dec_rc_with_telemetry(bs).unwrap();
        assert_eq!(bs_tel.freed_objects, 2);
        assert_eq!(bs_tel.acyclic_bypassed, 1);
        assert_eq!(bs_tel.queued_nodes, 0);
        assert_eq!(bs_tel.max_outer_depth, 1);

        // Acyclic Perceus reuse path: 16-byte RopeLeaf has identical 40-byte layout to AtomPayload.
        let leaf16 = heap.alloc_rope_str("0123456789abcdef").unwrap();
        let reused_from_leaf = heap
            .atom_payload_or_reuse(leaf16, 77, Word::int(9))
            .unwrap();
        assert_eq!(heap.stats().total_reuses, 1);
        heap.dec_rc(reused_from_leaf).unwrap();

        // Cyclic Perceus reuse path: replacing an AtomPayload holding a cyclic Tuple child.
        let inner_tup = heap.alloc_tuple(&[Word::int(1), Word::int(2)]).unwrap();
        let atom_w = heap.alloc_atom_payload(5, inner_tup).unwrap();
        heap.dec_rc(inner_tup).unwrap();
        let replaced = heap
            .atom_payload_or_reuse(atom_w, 6, Word::int(10))
            .unwrap();
        assert_eq!(heap.stats().total_reuses, 2);
        heap.dec_rc(replaced).unwrap();

        // Immortal sentinel (`u64::MAX`) is ignored by both non-atomic and atomic drops.
        let immortal = heap.alloc_bigint(1, &[123]).unwrap();
        let imm_ptr =
            std::ptr::with_exposed_provenance_mut::<RcHeader>(immortal.payload_bits() as usize);
        (*imm_ptr)
            .refcount
            .store(u64::MAX, std::sync::atomic::Ordering::Relaxed);
        assert_eq!(
            heap.dec_rc_with_telemetry(immortal).unwrap().freed_objects,
            0
        );
        assert_eq!(
            heap.dec_rc_atomic_with_telemetry(immortal)
                .unwrap()
                .freed_objects,
            0
        );
        // Restore refcount to 1 and free cleanly so test leaks 0 bytes.
        (*imm_ptr)
            .refcount
            .store(1, std::sync::atomic::Ordering::Relaxed);
        heap.dec_rc(immortal).unwrap();

        assert_eq!(heap.live_objects(), 0);
        assert_eq!(heap.stats().live_bytes, 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap APIs")]
fn all_cyclic_and_acyclic_tags_teardown_cleanly_in_nested_graph() {
    // SAFETY: All Words belong to `heap` and every intermediate reference is balanced.
    unsafe {
        let mut heap = RtHeap::new();

        let bi = heap.alloc_bigint(1, &[999]).unwrap();
        let rng = heap.alloc_range(1, 50, 1, false).unwrap();
        let bs = heap.alloc_bytes(b"hello-iter-drop").unwrap();
        let s1 = "L".repeat(300);
        let s2 = "R".repeat(300);
        let r1 = heap.alloc_rope_str(&s1).unwrap();
        let r2 = heap.alloc_rope_str(&s2).unwrap();
        let rc = heap.rope_concat(r1, r2).unwrap();
        assert_eq!(heap.header(rc).unwrap().tag, ObjTag::RopeConcat);
        heap.dec_rc(r1).unwrap();
        heap.dec_rc(r2).unwrap();

        let mut pv = heap.alloc_pvec_empty().unwrap();
        for i in 0..40i64 {
            pv = heap.pvec_push(pv, Word::int(i)).unwrap();
        }
        let mut pm = heap.alloc_pmap_empty().unwrap();
        for k in 0..16i64 {
            pm = heap
                .pmap_insert(pm, Word::int(k), Word::int(k * 3))
                .unwrap();
        }
        let mut ps = heap.alloc_pset_empty().unwrap();
        for k in 0..12i64 {
            ps = heap.pset_insert(ps, Word::int(k)).unwrap();
        }
        let pseq_items: Vec<Word> = (0..16i64).map(Word::int).collect();
        let pseq = heap.alloc_pam_seq(&pseq_items).unwrap();

        let arr = heap.alloc_array(&[bi, rng, bs, rc]).unwrap();
        let cl = heap.alloc_closure(0x1234, 2, &[pv, pm, ps, pseq]).unwrap();
        let rec = heap.alloc_record(&[(1, arr), (2, cl)]).unwrap();
        let atom = heap.alloc_atom_payload(9, rec).unwrap();
        let root = heap.alloc_tuple(&[atom, Word::int(7)]).unwrap();

        for w in [bi, rng, bs, rc, pv, pm, ps, pseq, arr, cl, rec, atom] {
            heap.dec_rc(w).unwrap();
        }
        assert!(heap.live_objects() > 40);

        let tel = heap.dec_rc_with_telemetry(root).unwrap();
        assert!(tel.freed_objects > 40);
        assert!(tel.acyclic_bypassed >= 5);
        assert!(usize::from(tel.max_outer_depth) <= CYCLIC_TAG_COUNT);
        assert_eq!(heap.live_objects(), 0);
        assert_eq!(heap.stats().live_bytes, 0);

        // Promote a second all-tag nested graph (including RopeConcat, Closure, BytesSlice)
        // to atomic RC and tear it down via zero-alloc intrusive atomic drop.
        let r1 = heap.alloc_rope_str(&s1).unwrap();
        let r2 = heap.alloc_rope_str(&s2).unwrap();
        let rc2 = heap.rope_concat(r1, r2).unwrap();
        heap.dec_rc(r1).unwrap();
        heap.dec_rc(r2).unwrap();
        let bs2 = heap.alloc_bytes(b"atomic-bytes-slice").unwrap();
        let cl2 = heap.alloc_closure(0x5678, 1, &[rc2, bs2]).unwrap();
        heap.dec_rc(rc2).unwrap();
        heap.dec_rc(bs2).unwrap();
        heap.promote_rc_atomic(cl2).unwrap();
        let atel = heap.dec_rc_atomic_with_telemetry(cl2).unwrap();
        assert_eq!(atel.freed_objects, 6);
        assert_eq!(atel.acyclic_bypassed, 3);
        assert_eq!(heap.live_objects(), 0);
        assert_eq!(heap.stats().live_bytes, 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap APIs")]
fn deep_100k_homogeneous_and_heterogeneous_drop_on_128kib_stack() {
    let handle = thread::Builder::new()
        .name("iter-drop-128k-stack".to_owned())
        .stack_size(128 * 1024)
        .spawn(|| {
            // SAFETY: All Words belong to each local `RtHeap` and are released cleanly.
            unsafe {
                // 1. Homogeneous 100,000-deep Tuple chain (max_outer_depth == 1).
                let mut heap = RtHeap::new();
                let mut cur = Word::int(0);
                for i in 1..=100_000i64 {
                    let next = heap.alloc_tuple(&[cur, Word::int(i)]).unwrap();
                    heap.dec_rc(cur).unwrap();
                    cur = next;
                }
                assert_eq!(heap.live_objects(), 100_000);
                let tel = heap.dec_rc_with_telemetry(cur).unwrap();
                assert_eq!(tel.freed_objects, 100_000);
                assert_eq!(tel.max_outer_depth, 1);
                assert_eq!(tel.queued_nodes, 99_999);
                assert_eq!(heap.live_objects(), 0);
                assert_eq!(heap.stats().live_bytes, 0);

                // 2. Heterogeneous 100,000-deep mutual cycle:
                //    Tuple -> Record -> AtomPayload -> Array -> Closure -> Tuple ...
                let mut cur = Word::int(0);
                for i in 0..20_000i64 {
                    let cl = heap.alloc_closure(0x1000, 1, &[cur]).unwrap();
                    heap.dec_rc(cur).unwrap();
                    let arr = heap.alloc_array(&[cl]).unwrap();
                    heap.dec_rc(cl).unwrap();
                    let atom = heap.alloc_atom_payload(3, arr).unwrap();
                    heap.dec_rc(arr).unwrap();
                    let rec = heap.alloc_record(&[(1, atom), (2, Word::int(i))]).unwrap();
                    heap.dec_rc(atom).unwrap();
                    let tup = heap.alloc_tuple(&[rec, Word::int(i)]).unwrap();
                    heap.dec_rc(rec).unwrap();
                    cur = tup;
                }
                assert_eq!(heap.live_objects(), 100_000);
                let het_tel = heap.dec_rc_with_telemetry(cur).unwrap();
                assert_eq!(het_tel.freed_objects, 100_000);
                assert_eq!(het_tel.max_outer_depth, 5);
                assert!(usize::from(het_tel.max_outer_depth) <= CYCLIC_TAG_COUNT);
                assert_eq!(heap.live_objects(), 0);
                assert_eq!(heap.stats().live_bytes, 0);

                // 3. Inline-child 100,000-deep AtomPayload chain (immediate dealloc path).
                let mut cur = Word::int(0);
                for _ in 0..100_000 {
                    let next = heap.alloc_atom_payload(11, cur).unwrap();
                    heap.dec_rc(cur).unwrap();
                    cur = next;
                }
                let atom_tel = heap.dec_rc_with_telemetry(cur).unwrap();
                assert_eq!(atom_tel.freed_objects, 100_000);
                assert_eq!(atom_tel.max_outer_depth, 1);
                assert_eq!(heap.live_objects(), 0);
                assert_eq!(heap.stats().live_bytes, 0);
            }
        })
        .unwrap();
    handle.join().unwrap();
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap APIs")]
fn oom_exhausted_heap_teardown_succeeds_with_zero_allocs() {
    // SAFETY: All Words belong to `heap` and are dropped once.
    unsafe {
        // Measure exact bytes required for 1,500 heterogeneous nodes.
        let mut probe = RtHeap::new();
        let mut cur = probe.alloc_bigint(1, &[7]).unwrap();
        for i in 0..500i64 {
            let a = probe.alloc_atom_payload(1, cur).unwrap();
            probe.dec_rc(cur).unwrap();
            let r = probe.alloc_record(&[(1, a)]).unwrap();
            probe.dec_rc(a).unwrap();
            let t = probe.alloc_tuple(&[r, Word::int(i)]).unwrap();
            probe.dec_rc(r).unwrap();
            cur = t;
        }
        let exact_bytes = probe.stats().live_bytes;
        probe.dec_rc(cur).unwrap();
        assert_eq!(probe.live_objects(), 0);

        // Now fill a memory-limited heap to 100% exhaustion (0 bytes headroom!).
        let mut tight = RtHeap::with_memory_limit(exact_bytes);
        let mut cur = tight.alloc_bigint(1, &[7]).unwrap();
        for i in 0..500i64 {
            let a = tight.alloc_atom_payload(1, cur).unwrap();
            tight.dec_rc(cur).unwrap();
            let r = tight.alloc_record(&[(1, a)]).unwrap();
            tight.dec_rc(a).unwrap();
            let t = tight.alloc_tuple(&[r, Word::int(i)]).unwrap();
            tight.dec_rc(r).unwrap();
            cur = t;
        }
        assert_eq!(tight.remaining_budget(), Some(0));
        assert!(matches!(
            tight.alloc_tuple(&[Word::int(1)]),
            Err(RtError::OutOfMemory { .. })
        ));

        // Eager intrusive drop succeeds under 0-byte headroom!
        let tel = tight.dec_rc_with_telemetry(cur).unwrap();
        assert_eq!(tel.freed_objects, 1_501);
        assert_eq!(tel.acyclic_bypassed, 1);
        assert_eq!(tight.live_objects(), 0);
        assert_eq!(tight.stats().live_bytes, 0);

        // Refill to 0-byte headroom and retire + drain under RetireQueue!
        let mut cur2 = tight.alloc_bigint(1, &[9]).unwrap();
        for i in 0..500i64 {
            let a = tight.alloc_atom_payload(2, cur2).unwrap();
            tight.dec_rc(cur2).unwrap();
            let r = tight.alloc_record(&[(1, a)]).unwrap();
            tight.dec_rc(a).unwrap();
            let t = tight.alloc_tuple(&[r, Word::int(i)]).unwrap();
            tight.dec_rc(r).unwrap();
            cur2 = t;
        }
        assert_eq!(tight.remaining_budget(), Some(0));
        let mut retire = RetireQueue::new();
        assert!(matches!(
            retire.retire_word(&mut tight, cur2).unwrap(),
            RetireEnqueueOutcome::Enqueued { .. }
        ));
        let d1 = retire.drain_quantum(&mut tight, 50).unwrap();
        assert_eq!(d1.freed_objects, 50);
        assert!(tight.remaining_budget().unwrap() > 0);
        let d2 = retire.drain_all(&mut tight).unwrap();
        assert_eq!(d1.freed_objects + d2.freed_objects, 1_501);
        assert_eq!(tight.live_objects(), 0);
        assert_eq!(tight.stats().live_bytes, 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "test exercises unsafe SharedHeapView and atomic RC APIs"
)]
fn atomic_rc_intrusive_teardown_across_workers_and_mixed_parents() {
    // SAFETY: Objects are promoted to atomic RC before worker threads share `SharedHeapView`.
    unsafe {
        let mut heap = RtHeap::new();

        // Build a 10,000-node heterogeneous promoted graph dropped concurrently across workers.
        let mut shared_root = heap.alloc_bigint(1, &[42]).unwrap();
        for i in 0..2_500i64 {
            let a = heap.alloc_atom_payload(4, shared_root).unwrap();
            heap.dec_rc(shared_root).unwrap();
            let rec = heap.alloc_record(&[(1, a)]).unwrap();
            heap.dec_rc(a).unwrap();
            let arr = heap.alloc_array(&[rec]).unwrap();
            heap.dec_rc(rec).unwrap();
            let tup = heap.alloc_tuple(&[arr, Word::int(i)]).unwrap();
            heap.dec_rc(arr).unwrap();
            shared_root = tup;
        }
        heap.promote_rc_atomic(shared_root).unwrap();
        // Give 4 workers each an owned ref; release main thread's initial ref so last worker frees!
        for _ in 0..4 {
            heap.inc_rc_atomic(shared_root).unwrap();
        }
        heap.dec_rc_atomic(shared_root).unwrap();

        let view = heap.shared_view();
        thread::scope(|s| {
            for _ in 0..4 {
                s.spawn(move || {
                    for _ in 0..64 {
                        view.inc_rc_atomic(shared_root).unwrap();
                        view.dec_rc_atomic(shared_root).unwrap();
                    }
                    // Final worker observing count 1 -> 0 runs zero-alloc intrusive teardown!
                    view.dec_rc_atomic(shared_root).unwrap();
                });
            }
        });
        assert_eq!(heap.live_objects(), 0);
        assert_eq!(heap.stats().live_bytes, 0);

        // Mixed graph: non-atomic parent holding promoted atomic child, dropped via `dec_rc`.
        let atomic_leaf = heap.alloc_rope_str("promoted-heap-leaf-payload").unwrap();
        let atomic_child = heap.alloc_tuple(&[atomic_leaf, Word::int(1)]).unwrap();
        heap.dec_rc(atomic_leaf).unwrap();
        heap.promote_rc_atomic(atomic_child).unwrap();
        let local_parent = heap.alloc_tuple(&[atomic_child, Word::int(2)]).unwrap();
        heap.dec_rc(atomic_child).unwrap();
        assert!(!heap.is_atomic_rc(local_parent).unwrap());
        assert!(heap.is_atomic_rc(atomic_child).unwrap());
        let tel = heap.dec_rc_with_telemetry(local_parent).unwrap();
        assert_eq!(tel.freed_objects, 3);
        assert_eq!(tel.acyclic_bypassed, 1);

        // Scalar atomic telemetry + invalid pointer error paths.
        assert_eq!(
            heap.dec_rc_atomic_with_telemetry(Word::unit())
                .unwrap()
                .freed_objects,
            0
        );
        let bad = Word::from_raw_parts(tag::HEAP_PTR, 0);
        assert!(matches!(
            heap.dec_rc_with_telemetry(bad),
            Err(RtError::NotHeapPtr { .. })
        ));
        assert!(matches!(
            heap.dec_rc_atomic_with_telemetry(bad),
            Err(RtError::NotHeapPtr { .. })
        ));

        // Direct atomic telemetry on a promoted cyclic root.
        let p = heap.alloc_atom_payload(8, Word::int(55)).unwrap();
        heap.promote_rc_atomic(p).unwrap();
        let p_tel = heap.dec_rc_atomic_with_telemetry(p).unwrap();
        assert_eq!(p_tel.freed_objects, 1);
        assert_eq!(p_tel.max_outer_depth, 1);

        assert_eq!(heap.live_objects(), 0);
        assert_eq!(heap.stats().live_bytes, 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "test exercises unsafe raw-Word RetireQueue APIs"
)]
fn retire_queue_quantum_backpressure_heartbeat_and_owned_api() {
    // SAFETY: All Words belong to `heap` and every handle is released once.
    unsafe {
        let mut heap = RtHeap::new();
        let mut rq = RetireQueue::new();
        assert!(rq.is_empty());
        assert_eq!(rq.pending_queued(), 0);

        // Scalar, still-shared, and acyclic leaf retire outcomes.
        assert_eq!(
            rq.retire_word(&mut heap, Word::int(7)).unwrap(),
            RetireEnqueueOutcome::StillLive
        );
        let shared = heap.alloc_tuple(&[Word::int(1)]).unwrap();
        heap.inc_rc(shared).unwrap();
        assert_eq!(
            rq.retire_word(&mut heap, shared).unwrap(),
            RetireEnqueueOutcome::StillLive
        );
        assert_eq!(heap.refcount(shared).unwrap(), 1);
        heap.dec_rc(shared).unwrap();

        let leaf = heap.alloc_bigint(1, &[12345]).unwrap();
        assert!(matches!(
            rq.retire_word(&mut heap, leaf).unwrap(),
            RetireEnqueueOutcome::FreedAcyclicLeaf { bytes } if bytes > 0
        ));
        assert!(rq.is_empty());

        // drop_with_quantum on non-enqueued leaf and with quantum_nodes == 0.
        let leaf2 = heap.alloc_rope_str("short").unwrap();
        let q_leaf = rq.drop_with_quantum(&mut heap, leaf2, 4).unwrap();
        assert!(q_leaf.completed);
        assert_eq!(q_leaf.drained.freed_objects, 0);

        // Build a 120-node mixed Inline + Indexed + leaf chain.
        let mut cur = heap.alloc_rope_str("tail-heap-leaf-payload").unwrap();
        for i in 0..40i64 {
            let a = heap.alloc_atom_payload(1, cur).unwrap();
            heap.dec_rc(cur).unwrap();
            let rec = heap.alloc_record(&[(1, a)]).unwrap();
            heap.dec_rc(a).unwrap();
            let tup = heap.alloc_tuple(&[rec, Word::int(i)]).unwrap();
            heap.dec_rc(rec).unwrap();
            cur = tup;
        }
        let initial_bytes = heap.stats().live_bytes;
        assert_eq!(heap.live_objects(), 121);

        // drop_with_quantum(10) frees 10 nodes eagerly and defers the remaining 111.
        let q = rq.drop_with_quantum(&mut heap, cur, 10).unwrap();
        assert!(!q.completed);
        assert_eq!(q.drained.freed_objects, 10);
        assert_eq!(rq.pending_queued(), 1);
        assert_eq!(heap.live_objects(), 111);

        // Heartbeat step without pulse and under budget is a no-op.
        let unbounded_limits = LimitTracker::new(MainLimits::unbounded());
        let idle = rq
            .drain_heartbeat_step(&mut heap, Some(&unbounded_limits), false, 8)
            .unwrap();
        assert_eq!(idle.freed_objects, 0);
        assert_eq!(
            rq.drain_for_limit_tracker(&mut heap, &unbounded_limits)
                .unwrap()
                .freed_objects,
            0
        );

        // Heartbeat pulse fires -> drains exactly 8 nodes.
        let pulse = rq
            .drain_heartbeat_step(&mut heap, Some(&unbounded_limits), true, 8)
            .unwrap();
        assert_eq!(pulse.freed_objects, 8);
        assert_eq!(heap.live_objects(), 103);

        // LimitTracker backpressure drains until `live_bytes <= half_budget`.
        let half_budget = (initial_bytes / 2) as usize;
        let tight_limits = LimitTracker::new(MainLimits::unbounded().with_heap_bytes(half_budget));
        let bp = rq
            .drain_heartbeat_step(&mut heap, Some(&tight_limits), false, 1)
            .unwrap();
        assert!(bp.freed_objects > 0);
        assert!(heap.stats().live_bytes <= half_budget as u64);

        // Direct `drain_for_limit_tracker` with tighter budget.
        let quarter_budget = (initial_bytes / 4) as usize;
        let tight2 = LimitTracker::new(MainLimits::unbounded().with_heap_bytes(quarter_budget));
        let bp2 = rq.drain_for_limit_tracker(&mut heap, &tight2).unwrap();
        assert!(bp2.freed_objects > 0);
        assert!(heap.stats().live_bytes <= quarter_budget as u64);

        // Drain remaining with `drain_until_under_budget(0)` (empty queue break path too).
        let rest = rq.drain_until_under_budget(&mut heap, 0).unwrap();
        assert!(rest.acyclic_bypassed >= 1);
        assert_eq!(rest.remaining_queued, 0);
        assert!(rq.is_empty());
        assert_eq!(rq.drain_quantum(&mut heap, 5).unwrap().freed_objects, 0);
        assert_eq!(heap.live_objects(), 0);
        assert_eq!(heap.stats().live_bytes, 0);

        // Retire a container holding a still-shared child (`rc == 2 -> 1`) + scalar + leaf,
        // and verify `drain_until_under_budget(0)` cleanly breaks when the queue empties
        // while a live non-retired anchor object remains on the heap.
        let kept_child = heap.alloc_tuple(&[Word::int(77)]).unwrap();
        let leaf_child = heap.alloc_bigint(1, &[55]).unwrap();
        let holder = heap
            .alloc_tuple(&[kept_child, leaf_child, Word::int(3)])
            .unwrap();
        heap.dec_rc(leaf_child).unwrap();
        assert!(matches!(
            rq.retire_word(&mut heap, holder).unwrap(),
            RetireEnqueueOutcome::Enqueued { .. }
        ));
        let drained_kept = rq.drain_until_under_budget(&mut heap, 0).unwrap();
        assert_eq!(drained_kept.freed_objects, 2);
        assert_eq!(drained_kept.acyclic_bypassed, 1);
        assert_eq!(drained_kept.remaining_queued, 0);
        assert_eq!(heap.refcount(kept_child).unwrap(), 1);
        heap.dec_rc(kept_child).unwrap();
        assert_eq!(heap.live_objects(), 0);

        // Safe `OwnedWord` retire + cross-heap negative control preserving OwnedWord.
        let mut other_heap = RtHeap::new();
        let owned_a = heap.alloc_tuple_owned(&[&OwnedWord::int(1)]).unwrap();
        let owned_b = other_heap.alloc_tuple_owned(&[&OwnedWord::int(2)]).unwrap();
        let err = rq.retire_owned(&mut heap, owned_b).unwrap_err();
        let (recovered_b, rt_err) = err.into_parts();
        assert!(matches!(rt_err, RtError::RefCount { .. }));
        other_heap.release(recovered_b).unwrap();
        assert_eq!(other_heap.live_objects(), 0);

        assert!(matches!(
            rq.retire_owned(&mut heap, owned_a).unwrap(),
            RetireEnqueueOutcome::Enqueued { .. }
        ));
        let drained = rq.drain_all(&mut heap).unwrap();
        assert_eq!(drained.freed_objects, 1);
        assert!(rq.total_enqueued() > 100);
        assert!(rq.total_drained_objects() > 100);
        assert!(rq.total_drained_bytes() > 0);

        // Invalid raw pointer and empty-heap (`heap_id == 0`) fail closed cleanly.
        let bad = Word::from_raw_parts(tag::HEAP_PTR, 0);
        let mut empty_heap = RtHeap::new();
        let dummy = heap.alloc_tuple(&[Word::int(1)]).unwrap();
        assert!(matches!(
            rq.retire_word(&mut empty_heap, dummy),
            Err(RtError::RefCount { .. })
        ));
        heap.dec_rc(dummy).unwrap();
        assert!(matches!(
            rq.retire_word(&mut heap, bad),
            Err(RtError::NotHeapPtr { .. })
        ));
        assert!(matches!(
            rq.drop_with_quantum(&mut heap, bad, 4),
            Err(RtError::NotHeapPtr { .. })
        ));
        assert_eq!(heap.live_objects(), 0);
        assert_eq!(heap.stats().live_bytes, 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "negative control tests double-free zero-RC detection"
)]
fn double_free_zero_rc_detected_across_eager_and_retire_paths() {
    // SAFETY: Corrupted zero-RC headers are restored to refcount 1 and freed before exit.
    unsafe {
        let mut heap = RtHeap::new();
        let mut rq = RetireQueue::new();

        // 1. Direct zero-RC root rejected by dec_rc, dec_rc_atomic, and retire_word.
        let z = heap.alloc_bigint(1, &[11]).unwrap();
        let z_ptr = std::ptr::with_exposed_provenance_mut::<RcHeader>(z.payload_bits() as usize);
        (*z_ptr)
            .refcount
            .store(0, std::sync::atomic::Ordering::Relaxed);
        assert!(matches!(heap.dec_rc(z), Err(RtError::RefCount { .. })));
        assert!(matches!(
            heap.dec_rc_atomic(z),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            rq.retire_word(&mut heap, z),
            Err(RtError::RefCount { .. })
        ));
        (*z_ptr)
            .refcount
            .store(1, std::sync::atomic::Ordering::Relaxed);
        heap.dec_rc(z).unwrap();

        // 2. Corrupted zero-RC child inside Inline container (`AtomPayload`) via drop_with_quantum.
        let c1 = heap.alloc_bigint(1, &[21]).unwrap();
        let a1 = heap.alloc_atom_payload(1, c1).unwrap();
        heap.dec_rc(c1).unwrap();
        let c1_ptr = std::ptr::with_exposed_provenance_mut::<RcHeader>(c1.payload_bits() as usize);
        (*c1_ptr)
            .refcount
            .store(0, std::sync::atomic::Ordering::Relaxed);
        assert!(matches!(
            rq.drop_with_quantum(&mut heap, a1, 4),
            Err(RtError::RefCount { .. })
        ));
        (*c1_ptr)
            .refcount
            .store(1, std::sync::atomic::Ordering::Relaxed);
        heap.dec_rc(c1).unwrap();

        // 3. Corrupted zero-RC child inside Indexed container (`Tuple`) via drain_until_under_budget
        //    and drain_all.
        let c2 = heap.alloc_bigint(1, &[22]).unwrap();
        let t2 = heap.alloc_tuple(&[c2]).unwrap();
        heap.dec_rc(c2).unwrap();
        let c2_ptr = std::ptr::with_exposed_provenance_mut::<RcHeader>(c2.payload_bits() as usize);
        (*c2_ptr)
            .refcount
            .store(0, std::sync::atomic::Ordering::Relaxed);
        rq.retire_word(&mut heap, t2).unwrap();
        assert!(matches!(
            rq.drain_until_under_budget(&mut heap, 0),
            Err(RtError::RefCount { .. })
        ));
        let t2_ptr = std::ptr::with_exposed_provenance_mut::<RcHeader>(t2.payload_bits() as usize);
        (*t2_ptr)
            .refcount
            .store(1, std::sync::atomic::Ordering::Relaxed);
        (*c2_ptr)
            .refcount
            .store(1, std::sync::atomic::Ordering::Relaxed);
        heap.dec_rc(t2).unwrap();

        let c3 = heap.alloc_bigint(1, &[23]).unwrap();
        let t3 = heap.alloc_tuple(&[c3]).unwrap();
        heap.dec_rc(c3).unwrap();
        let c3_ptr = std::ptr::with_exposed_provenance_mut::<RcHeader>(c3.payload_bits() as usize);
        (*c3_ptr)
            .refcount
            .store(0, std::sync::atomic::Ordering::Relaxed);
        rq.retire_word(&mut heap, t3).unwrap();
        assert!(matches!(
            rq.drain_all(&mut heap),
            Err(RtError::RefCount { .. })
        ));
        let t3_ptr = std::ptr::with_exposed_provenance_mut::<RcHeader>(t3.payload_bits() as usize);
        (*t3_ptr)
            .refcount
            .store(1, std::sync::atomic::Ordering::Relaxed);
        (*c3_ptr)
            .refcount
            .store(1, std::sync::atomic::Ordering::Relaxed);
        heap.dec_rc(t3).unwrap();

        assert_eq!(heap.live_objects(), 0);
        assert_eq!(heap.stats().live_bytes, 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe exit_reclaim_raw API")]
fn exit_reclaim_policies_verify_leaks_and_skip_pure_heap_under_nofree() {
    assert_eq!(
        ExitReclaimPolicy::default(),
        ExitReclaimPolicy::FullTeardownVerify
    );

    // SAFETY: All raw Words belong to their respective local `RtHeap` instances.
    unsafe {
        // 1. FullTeardownVerify: clean exit with pure roots + pending RetireQueue + DAG resources.
        let mut heap = RtHeap::new();
        let mut rq = RetireQueue::new();
        let mut reg: ResourceFinalizerRegistry<Vec<&'static str>> =
            ResourceFinalizerRegistry::new();
        let mut log = Vec::new();
        let conn = reg.register("conn", &[], |l| l.push("conn")).unwrap();
        let _port = reg.register("port", &[conn], |l| l.push("port")).unwrap();

        let root1 = heap.alloc_tuple(&[Word::int(1), Word::int(2)]).unwrap();
        let root2 = heap.alloc_tuple(&[Word::int(3), Word::int(4)]).unwrap();
        rq.retire_word(&mut heap, root2).unwrap();

        let rep = exit_reclaim_raw(
            &mut heap,
            &mut rq,
            &mut reg,
            &mut log,
            &[root1],
            ExitReclaimPolicy::FullTeardownVerify,
        )
        .unwrap();
        assert_eq!(rep.policy, ExitReclaimPolicy::FullTeardownVerify);
        assert_eq!(rep.finalizers_run, 2);
        assert_eq!(rep.freed_objects, 2);
        assert!(rep.freed_bytes > 0);
        assert_eq!(rep.skipped_pure_objects, 0);
        assert_eq!(log, vec!["port", "conn"]);
        assert_eq!(heap.live_objects(), 0);
        assert_eq!(heap.stats().live_bytes, 0);

        // 2. Negative control: FullTeardownVerify fails closed with HeapLeak when 1 object leaks.
        let leaked = heap.alloc_tuple(&[Word::int(99)]).unwrap();
        let mut empty_reg: ResourceFinalizerRegistry<()> = ResourceFinalizerRegistry::new();
        let leak_err = exit_reclaim_raw(
            &mut heap,
            &mut rq,
            &mut empty_reg,
            &mut (),
            &[],
            ExitReclaimPolicy::FullTeardownVerify,
        )
        .unwrap_err();
        assert!(matches!(
            leak_err,
            ExitReclaimError::HeapLeak {
                live_objects: 1,
                live_bytes
            } if live_bytes > 0
        ));
        // Clean up leaked object after asserting failure so test process leaks 0 bytes.
        heap.dec_rc(leaked).unwrap();
        assert_eq!(heap.live_objects(), 0);

        // Negative control: invalid raw Word and foreign RetireQueue fail closed in exit_reclaim_raw.
        let bad_raw = Word::from_raw_parts(tag::HEAP_PTR, 0);
        assert!(matches!(
            exit_reclaim_raw(
                &mut heap,
                &mut rq,
                &mut empty_reg,
                &mut (),
                &[bad_raw],
                ExitReclaimPolicy::FullTeardownVerify,
            ),
            Err(ExitReclaimError::Runtime(RtError::NotHeapPtr { .. }))
        ));
        let mut foreign_heap = RtHeap::new();
        let f_tup = foreign_heap.alloc_tuple(&[Word::int(1)]).unwrap();
        rq.retire_word(&mut foreign_heap, f_tup).unwrap();
        assert!(matches!(
            exit_reclaim_raw(
                &mut heap,
                &mut rq,
                &mut empty_reg,
                &mut (),
                &[],
                ExitReclaimPolicy::FullTeardownVerify,
            ),
            Err(ExitReclaimError::Runtime(RtError::RefCount { .. }))
        ));
        rq.drain_all(&mut foreign_heap).unwrap();
        assert_eq!(foreign_heap.live_objects(), 0);

        // 3. ExitNoFreePure: runs explicit finalizers in DAG order, skips walking pure heap!
        let mut roots = Vec::new();
        for i in 0..64i64 {
            roots.push(heap.alloc_tuple(&[Word::int(i)]).unwrap());
        }
        let mut reg2: ResourceFinalizerRegistry<Vec<&'static str>> =
            ResourceFinalizerRegistry::new();
        let mut log2 = Vec::new();
        let f1 = reg2.register("file", &[], |l| l.push("file")).unwrap();
        let _f2 = reg2
            .register("writer", &[f1], |l| l.push("writer"))
            .unwrap();

        let nf_rep = exit_reclaim_raw(
            &mut heap,
            &mut rq,
            &mut reg2,
            &mut log2,
            &roots,
            ExitReclaimPolicy::ExitNoFreePure,
        )
        .unwrap();
        assert_eq!(nf_rep.policy, ExitReclaimPolicy::ExitNoFreePure);
        assert_eq!(nf_rep.finalizers_run, 2);
        assert_eq!(nf_rep.freed_objects, 0);
        assert_eq!(nf_rep.freed_bytes, 0);
        assert_eq!(nf_rep.skipped_pure_objects, 64);
        assert!(nf_rep.skipped_pure_bytes > 0);
        assert_eq!(log2, vec!["writer", "file"]);
        assert_eq!(heap.live_objects(), 64);
        // Reclaim skipped objects cleanly at end of test.
        for r in roots {
            heap.dec_rc(r).unwrap();
        }
        assert_eq!(heap.live_objects(), 0);
    }

    // 4. Safe `exit_reclaim_owned` covering FullTeardownVerify, HeapLeak, wrong-heap, & ExitNoFreePure.
    let mut heap = RtHeap::new();
    let mut rq = RetireQueue::new();
    let mut reg: ResourceFinalizerRegistry<Vec<&'static str>> = ResourceFinalizerRegistry::new();
    let mut log = Vec::new();
    let _tok = reg.register("token", &[], |l| l.push("token")).unwrap();
    let mut owned_roots = vec![
        heap.alloc_tuple_owned(&[&OwnedWord::int(10)]).unwrap(),
        heap.alloc_tuple_owned(&[&OwnedWord::int(20)]).unwrap(),
    ];
    let rep = exit_reclaim_owned(
        &mut heap,
        &mut rq,
        &mut reg,
        &mut log,
        &mut owned_roots,
        ExitReclaimPolicy::FullTeardownVerify,
    )
    .unwrap();
    assert_eq!(rep.finalizers_run, 1);
    assert_eq!(rep.freed_objects, 2);
    assert!(owned_roots.is_empty());
    assert_eq!(heap.live_objects(), 0);

    // Owned ExitNoFreePure skips walking pure roots, leaving them for cleanup outside real exit.
    let mut owned_nf = vec![heap.alloc_tuple_owned(&[&OwnedWord::int(30)]).unwrap()];
    let mut reg_nf: ResourceFinalizerRegistry<()> = ResourceFinalizerRegistry::new();
    let nf = exit_reclaim_owned(
        &mut heap,
        &mut rq,
        &mut reg_nf,
        &mut (),
        &mut owned_nf,
        ExitReclaimPolicy::ExitNoFreePure,
    )
    .unwrap();
    assert_eq!(nf.skipped_pure_objects, 1);
    assert_eq!(heap.live_objects(), 1);
    for w in owned_nf {
        heap.release(w).unwrap();
    }
    assert_eq!(heap.live_objects(), 0);

    // Owned wrong-heap validation rejects mismatched handles before releasing.
    let mut other = RtHeap::new();
    let foreign = other.alloc_tuple_owned(&[&OwnedWord::int(1)]).unwrap();
    let mut bad_roots = vec![foreign];
    let bad_err = exit_reclaim_owned(
        &mut heap,
        &mut rq,
        &mut reg_nf,
        &mut (),
        &mut bad_roots,
        ExitReclaimPolicy::FullTeardownVerify,
    )
    .unwrap_err();
    assert!(matches!(
        bad_err,
        ExitReclaimError::Runtime(RtError::RefCount { .. })
    ));
    for w in bad_roots {
        other.release(w).unwrap();
    }
    assert_eq!(other.live_objects(), 0);
}
