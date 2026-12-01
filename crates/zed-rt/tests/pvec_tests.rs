//! Comprehensive tests for persistent radix-32 vectors (`ObjTag::PVecRoot` / `PVecNode`),
//! Perceus refcount-1 in-place reuse, persistence across shared snapshots, 10k-deep
//! iterative drop, and OOM cleanup.

use zed_rt::{ObjTag, RtError, RtHeap, Word};

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn pvec_push_get_pop_across_three_radix_levels() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let mut v = heap.alloc_pvec_empty().unwrap();
        assert_eq!(heap.pvec_len(v).unwrap(), 0);
        assert!(matches!(
            heap.pvec_get(v, 0),
            Err(RtError::OutOfBounds { index: 0, len: 0 })
        ));
        assert!(matches!(
            heap.pvec_pop(v),
            Err(RtError::OutOfBounds { index: 0, len: 0 })
        ));

        // Push past 32 (shift 0), past 64 (shift 5), and past 1056 (shift 10 -> 3 levels).
        let n = 2_100u64;
        for i in 0..n {
            let s = heap.alloc_rope_str(&format!("v{i}")).unwrap();
            v = heap.pvec_push(v, s).unwrap();
            heap.dec_rc(s).unwrap();
        }
        assert_eq!(heap.pvec_len(v).unwrap(), n);
        for i in 0..n {
            let w = heap.pvec_get(v, i).unwrap();
            assert_eq!(heap.rope_to_string(w).unwrap(), format!("v{i}"));
        }

        // Materialize via iterator and verify exact order.
        let vec_items = heap.pvec_to_vec(v).unwrap();
        assert_eq!(vec_items.len(), n as usize);
        assert_eq!(heap.rope_to_string(vec_items[0]).unwrap(), "v0");
        assert_eq!(
            heap.rope_to_string(vec_items[(n - 1) as usize]).unwrap(),
            format!("v{}", n - 1)
        );

        // Pop every single element back down to 0, verifying tail underflow and root collapse.
        for i in (0..n).rev() {
            let (next, popped) = heap.pvec_pop(v).unwrap();
            assert_eq!(heap.rope_to_string(popped).unwrap(), format!("v{i}"));
            heap.dec_rc(popped).unwrap();
            v = next;
            assert_eq!(heap.pvec_len(v).unwrap(), i);
        }
        heap.dec_rc(v).unwrap();
        assert_eq!(heap.live_objects(), 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn pvec_perceus_unique_set_push_pop_zero_allocs() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let items: Vec<Word> = (0..1_200).map(Word::int).collect();
        let mut v = heap.alloc_pvec(&items).unwrap();

        // Updating both trie and tail slots when uniquely owned allocates ZERO bytes.
        let allocs_before = heap.stats().total_allocs;
        let reuses_before = heap.stats().total_reuses;
        for i in 0..1_200u64 {
            v = heap.pvec_set(v, i, Word::int((i as i64) * 10)).unwrap();
        }
        assert_eq!(heap.stats().total_allocs, allocs_before);
        assert_eq!(heap.stats().total_reuses, reuses_before + 1_200);
        for i in 0..1_200u64 {
            assert_eq!(heap.pvec_get(v, i).unwrap(), Word::int((i as i64) * 10));
        }

        // Pop and push within the same unique tail buffer allocates ZERO bytes.
        let allocs_mid = heap.stats().total_allocs;
        let (v_pop, popped) = heap.pvec_pop(v).unwrap();
        assert_eq!(popped, Word::int(11_990));
        let v_push = heap.pvec_push(v_pop, Word::int(42)).unwrap();
        assert_eq!(heap.stats().total_allocs, allocs_mid);
        assert_eq!(heap.pvec_get(v_push, 1_199).unwrap(), Word::int(42));

        heap.dec_rc(v_push).unwrap();
        assert_eq!(heap.live_objects(), 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn pvec_shared_persistence_and_partial_path_reuse() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let items: Vec<Word> = (0..1_100).map(Word::int).collect();
        let v0 = heap.alloc_pvec(&items).unwrap();

        // Share v0, then mutate tail and trie slots on v1.
        heap.inc_rc(v0).unwrap();
        let v1 = heap.pvec_set(v0, 0, Word::int(-1)).unwrap();
        let v2 = heap.pvec_set(v1, 1_099, Word::int(-2)).unwrap();
        // Mutating v2 again hits mixed path (unique root, shared child leaf at index 500).
        let v3 = heap.pvec_set(v2, 500, Word::int(-3)).unwrap();
        // Push and pop on shared snapshots.
        heap.inc_rc(v0).unwrap();
        let v_push = heap.pvec_push(v0, Word::int(9_999)).unwrap();
        heap.inc_rc(v0).unwrap();
        let (v_pop, popped) = heap.pvec_pop(v0).unwrap();
        assert_eq!(popped, Word::int(1_099));

        // Shared singleton push/pop & shared tail overflow push/pop.
        let empty = heap.alloc_pvec_empty().unwrap();
        heap.inc_rc(empty).unwrap();
        let one = heap.pvec_push(empty, Word::int(7)).unwrap();
        heap.inc_rc(one).unwrap();
        let (empty2, p7) = heap.pvec_pop(one).unwrap();
        assert_eq!(p7, Word::int(7));
        assert_eq!(heap.pvec_len(empty2).unwrap(), 0);

        // Push past 32 on shared 32-element vector, then pop back across boundary on shared 33-element vector.
        let items32: Vec<Word> = (0..32).map(Word::int).collect();
        let v32 = heap.alloc_pvec(&items32).unwrap();
        heap.inc_rc(v32).unwrap();
        let v33 = heap.pvec_push(v32, Word::int(32)).unwrap();
        heap.inc_rc(v33).unwrap();
        let (v32_back, p32) = heap.pvec_pop(v33).unwrap();
        assert_eq!(p32, Word::int(32));
        assert_eq!(heap.pvec_len(v32_back).unwrap(), 32);

        // Shared push/pop/set across 2-level (65->64) and 3-level (1057->1056) boundaries,
        // plus unique root with shared internal trie child (partial path copy).
        let items1057: Vec<Word> = (0..1_057).map(Word::int).collect();
        let v1057 = heap.alloc_pvec(&items1057).unwrap();
        // Share v1057, pop across 3-level root collapse (1057 -> 1056 -> 1055) while shared!
        heap.inc_rc(v1057).unwrap();
        let (v1056, p1056) = heap.pvec_pop(v1057).unwrap();
        assert_eq!(p1056, Word::int(1_056));
        assert_eq!(heap.pvec_len(v1056).unwrap(), 1_056);
        // Now v1056 has a unique root (`rc == 1`) with shared internal children (`rc == 2`)!
        // Pushing into v1056 triggers tail overflow with unique root + shared child (`clone_node_with_slot` / `unique_prefix`),
        // and setting index 0 triggers unique root replacing shared root child!
        let v1056_set = heap.pvec_set(v1056, 0, Word::int(-77)).unwrap();
        assert_eq!(heap.pvec_get(v1056_set, 0).unwrap(), Word::int(-77));
        let v1057_b = heap.pvec_push(v1056_set, Word::int(777)).unwrap();
        assert_eq!(heap.pvec_get(v1057_b, 1_056).unwrap(), Word::int(777));
        // Pop on unique root with shared internal node at 1057 -> 1056, and 65 -> 64 shared!
        let (v1056_c, p777) = heap.pvec_pop(v1057_b).unwrap();
        assert_eq!(p777, Word::int(777));
        // Push into unique root with shared tail (via pushing to a unique root whose tail came from shared trie).
        let (v1055_c, _) = heap.pvec_pop(v1056_c).unwrap();
        let v1056_d = heap.pvec_push(v1055_c, Word::int(888)).unwrap();
        assert_eq!(heap.pvec_get(v1056_d, 1_055).unwrap(), Word::int(888));

        // Shared 1089-element vector popped across non-zero slot in 3-level trie!
        let items1089: Vec<Word> = (0..1_089).map(Word::int).collect();
        let v1089 = heap.alloc_pvec(&items1089).unwrap();
        heap.inc_rc(v1089).unwrap();
        let (v1088, p1088) = heap.pvec_pop(v1089).unwrap();
        assert_eq!(p1088, Word::int(1_088));
        assert_eq!(heap.pvec_len(v1088).unwrap(), 1_088);
        // Unique root with shared trie child pushed past 1088 -> 1089 -> 1121 (reuses unique root, copies shared child).
        let mut v_grow = v1088;
        for k in 0..34i64 {
            v_grow = heap.pvec_push(v_grow, Word::int(k)).unwrap();
        }
        assert_eq!(heap.pvec_len(v_grow).unwrap(), 1_122);
        // Also pop v_grow back down across shared internal boundary.
        for _ in 0..35 {
            let (next, _) = heap.pvec_pop(v_grow).unwrap();
            v_grow = next;
        }
        assert_eq!(heap.pvec_len(v_grow).unwrap(), 1_087);

        // Empty pvec_for_each and out-of-bounds pvec_set.
        let mut seen = 0usize;
        heap.pvec_for_each(empty, |_| seen += 1).unwrap();
        assert_eq!(seen, 0);
        assert!(matches!(
            heap.pvec_set(empty, 0, Word::int(1)),
            Err(RtError::OutOfBounds { index: 0, len: 0 })
        ));

        // Original v0 must be 100% unmodified.
        assert_eq!(heap.pvec_get(v0, 0).unwrap(), Word::int(0));
        assert_eq!(heap.pvec_get(v0, 500).unwrap(), Word::int(500));
        assert_eq!(heap.pvec_get(v0, 1_099).unwrap(), Word::int(1_099));
        assert_eq!(heap.pvec_len(v0).unwrap(), 1_100);
        // v3 reflects all updates.
        assert_eq!(heap.pvec_get(v3, 0).unwrap(), Word::int(-1));
        assert_eq!(heap.pvec_get(v3, 500).unwrap(), Word::int(-3));
        assert_eq!(heap.pvec_get(v3, 1_099).unwrap(), Word::int(-2));
        assert_eq!(heap.pvec_get(v_push, 1_100).unwrap(), Word::int(9_999));
        assert_eq!(heap.pvec_len(v_pop).unwrap(), 1_099);

        for w in [
            v0, v3, v_push, v_pop, empty, one, empty2, v32, v33, v32_back, v1057, v1056_d, v1089,
            v_grow,
        ] {
            heap.dec_rc(w).unwrap();
        }
        assert_eq!(heap.live_objects(), 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn pvec_self_insertion_and_slice_and_10k_deep_iterative_drop() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();

        // Self-insertion into unique vector must NOT form an RC cycle.
        let v = heap.alloc_pvec(&[Word::int(1), Word::int(2)]).unwrap();
        let v_self = heap.pvec_set(v, 0, v).unwrap();
        let inner = heap.pvec_get(v_self, 0).unwrap();
        assert_eq!(heap.pvec_get(inner, 0).unwrap(), Word::int(1));
        let v_self2 = heap.pvec_push(v_self, v_self).unwrap();
        assert_eq!(heap.pvec_len(v_self2).unwrap(), 3);
        heap.dec_rc(v_self2).unwrap();
        assert_eq!(heap.live_objects(), 0);

        // Slice tests.
        let items: Vec<Word> = (0..100).map(Word::int).collect();
        let base = heap.alloc_pvec(&items).unwrap();
        let sl = heap.pvec_slice(base, 25, 75).unwrap();
        assert_eq!(heap.pvec_len(sl).unwrap(), 50);
        assert_eq!(heap.pvec_get(sl, 0).unwrap(), Word::int(25));
        assert_eq!(heap.pvec_get(sl, 49).unwrap(), Word::int(74));
        assert!(matches!(
            heap.pvec_slice(base, 80, 70),
            Err(RtError::OutOfBounds { .. })
        ));
        assert!(matches!(
            heap.pvec_slice(base, 0, 101),
            Err(RtError::OutOfBounds { .. })
        ));
        heap.dec_rc(sl).unwrap();
        heap.dec_rc(base).unwrap();
        assert_eq!(heap.live_objects(), 0);

        // 10,000-deep nested PVec chain must drop iteratively with O(1) native stack.
        let mut nested = heap.alloc_pvec_empty().unwrap();
        for _ in 0..10_000 {
            let next = heap.alloc_pvec(&[nested]).unwrap();
            heap.dec_rc(nested).unwrap();
            nested = next;
        }
        heap.dec_rc(nested).unwrap();
        assert_eq!(heap.live_objects(), 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn pvec_errors_and_oom_cleanup_zero_leaks() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let tup = heap.alloc_tuple(&[Word::int(1)]).unwrap();
        assert!(matches!(
            heap.pvec_len(tup),
            Err(RtError::TagMismatch {
                expected: ObjTag::PVecRoot,
                actual: ObjTag::Tuple
            })
        ));
        assert!(matches!(
            heap.pvec_set(tup, 0, Word::int(2)),
            Err(RtError::TagMismatch { .. })
        ));
        assert!(matches!(
            heap.pvec_push(Word::int(1), Word::int(2)),
            Err(RtError::NotHeapPtr { .. })
        ));
        heap.dec_rc(tup).unwrap();
        assert_eq!(heap.live_objects(), 0);

        // Fine-grained OOM sweep across exact allocation boundaries (step 48 B) covering
        // alloc_pvec, shared/unique push, trie growth, shared/unique set, and shared/unique pop.
        let (mut bulk_oom, mut bulk_ok) = (0usize, 0usize);
        let (mut push_oom, mut push_ok) = (0usize, 0usize);
        let (mut set_oom, mut set_ok) = (0usize, 0usize);
        let (mut pop_oom, mut pop_ok) = (0usize, 0usize);
        let (mut slice_oom, mut slice_ok) = (0usize, 0usize);
        for limit in (0..=8_000u64).step_by(48) {
            let mut h = RtHeap::with_memory_limit(limit);
            let bulk_items: Vec<Word> = (0..40).map(Word::int).collect();
            match h.alloc_pvec(&bulk_items) {
                Ok(b) => {
                    bulk_ok += 1;
                    h.dec_rc(b).unwrap();
                }
                Err(err) => {
                    assert!(matches!(err, RtError::OutOfMemory { .. }));
                    bulk_oom += 1;
                }
            }
            let Ok(mut v) = h.alloc_pvec_empty() else {
                assert_eq!(h.live_objects(), 0);
                continue;
            };
            let mut snapshots = Vec::new();
            for i in 0..70i64 {
                if i == 0 || i == 1 || i == 32 || i == 64 {
                    h.inc_rc(v).unwrap();
                    snapshots.push(v);
                }
                let Ok(s) = h.alloc_rope_str("oom-elem") else {
                    break;
                };
                match h.pvec_push(v, s) {
                    Ok(next) => {
                        push_ok += 1;
                        h.dec_rc(s).unwrap();
                        v = next;
                    }
                    Err(err) => {
                        assert!(matches!(err, RtError::OutOfMemory { .. }));
                        push_oom += 1;
                        h.dec_rc(s).unwrap();
                        break;
                    }
                }
            }
            if h.pvec_len(v).unwrap() > 35 {
                h.inc_rc(v).unwrap();
                snapshots.push(v);
                match h.pvec_set(v, 5, Word::int(77)) {
                    Ok(v2) => {
                        set_ok += 1;
                        v = v2;
                    }
                    Err(err) => {
                        assert!(matches!(err, RtError::OutOfMemory { .. }));
                        set_oom += 1;
                    }
                }
                match h.pvec_set(v, h.pvec_len(v).unwrap() - 1, Word::int(88)) {
                    Ok(v3) => {
                        set_ok += 1;
                        v = v3;
                    }
                    Err(err) => {
                        assert!(matches!(err, RtError::OutOfMemory { .. }));
                        set_oom += 1;
                    }
                }
                match h.pvec_pop(v) {
                    Ok((v4, popped)) => {
                        pop_ok += 1;
                        h.dec_rc(popped).unwrap();
                        v = v4;
                    }
                    Err(err) => {
                        assert!(matches!(err, RtError::OutOfMemory { .. }));
                        pop_oom += 1;
                    }
                }
                match h.pvec_slice(v, 0, 20) {
                    Ok(sl) => {
                        slice_ok += 1;
                        h.dec_rc(sl).unwrap();
                    }
                    Err(err) => {
                        assert!(matches!(err, RtError::OutOfMemory { .. }));
                        slice_oom += 1;
                    }
                }
            }
            h.dec_rc(v).unwrap();
            for snap in snapshots {
                h.dec_rc(snap).unwrap();
            }
            assert_eq!(
                h.live_objects(),
                0,
                "leaked objects under OOM limit {limit}"
            );
        }
        assert!(bulk_oom > 0 && bulk_ok > 0);
        assert!(push_oom > 0 && push_ok > 0);
        assert!(set_oom > 0 && set_ok > 0);
        assert!(pop_oom > 0 && pop_ok > 0);
        assert!(slice_oom > 0 && slice_ok > 0);
    }
}
