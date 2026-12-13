//! Unit, Perceus reuse, 50k iterative drop, stack guard, and error-path tests for `zed-rt`.

use std::cmp::Ordering;

use zed_rt::{
    CANON_NAN_BITS, DEFAULT_STACK_LIMIT, ObjTag, RtContext, RtError, RtHeap, Scheduler,
    SerialScheduler, StackGuard, Word, builtin_atom, object_layout, tag,
};

#[test]
fn word_scalars_predicates_and_arithmetic() {
    let u = Word::unit();
    assert!(u.is_unit() && u.is_scalar() && !u.is_heap_ptr());
    assert_eq!(u.as_int(), None);
    assert_eq!(u.as_bool(), None);
    assert_eq!(u.as_f64(), None);
    assert_eq!(u.as_atom(), None);

    let b = Word::bool(true);
    assert!(b.is_bool() && b.as_bool() == Some(true));
    assert_eq!(Word::bool(false).as_bool(), Some(false));

    let i = Word::int(-42);
    assert!(i.is_int() && i.as_int() == Some(-42));
    assert_eq!(Word::int(10).add_i64(Word::int(5)), Word::int(15));
    assert_eq!(Word::int(10).sub_i64(Word::int(17)), Word::int(-7));
    assert_eq!(Word::int(6).mul_i64(Word::int(7)), Word::int(42));
    assert_eq!(Word::int(21).div_i64(Word::int(3)), Word::int(7));
    assert_eq!(Word::int(9).neg_i64(), Word::int(-9));
    assert_eq!(Word::int(3).cmp_i64(Word::int(9)), Some(Ordering::Less));
    assert_eq!(Word::int(3).cmp_i64(u), None);

    // Overflow, div-by-zero, and type mismatches return clean failure atoms.
    assert_eq!(
        Word::int(i64::MAX).add_i64(Word::int(1)),
        Word::atom(builtin_atom::INT_OVERFLOW)
    );
    assert_eq!(
        Word::int(i64::MIN).sub_i64(Word::int(1)),
        Word::atom(builtin_atom::INT_OVERFLOW)
    );
    assert_eq!(
        Word::int(i64::MAX).mul_i64(Word::int(2)),
        Word::atom(builtin_atom::INT_OVERFLOW)
    );
    assert_eq!(
        Word::int(5).div_i64(Word::int(0)),
        Word::atom(builtin_atom::DIV_BY_ZERO)
    );
    assert_eq!(
        Word::int(i64::MIN).div_i64(Word::int(-1)),
        Word::atom(builtin_atom::INT_OVERFLOW)
    );
    assert_eq!(
        Word::int(i64::MIN).neg_i64(),
        Word::atom(builtin_atom::INT_OVERFLOW)
    );
    assert_eq!(
        Word::int(1).add_i64(u),
        Word::atom(builtin_atom::TYPE_MISMATCH)
    );
    assert_eq!(
        Word::int(1).sub_i64(u),
        Word::atom(builtin_atom::TYPE_MISMATCH)
    );
    assert_eq!(
        Word::int(1).mul_i64(u),
        Word::atom(builtin_atom::TYPE_MISMATCH)
    );
    assert_eq!(
        Word::int(1).div_i64(u),
        Word::atom(builtin_atom::TYPE_MISMATCH)
    );
    assert_eq!(u.neg_i64(), Word::atom(builtin_atom::TYPE_MISMATCH));

    // Canonical NaN and float ops.
    let f = Word::f64(2.5);
    assert!(f.is_f64() && f.as_f64() == Some(2.5));
    assert_eq!(Word::f64(f64::NAN).payload_bits(), CANON_NAN_BITS);
    assert_eq!(Word::f64(-f64::NAN).payload_bits(), CANON_NAN_BITS);
    assert_eq!(Word::f64(1.5).add_f64(Word::f64(2.5)), Word::f64(4.0));
    assert_eq!(Word::f64(5.0).sub_f64(Word::f64(2.0)), Word::f64(3.0));
    assert_eq!(Word::f64(3.0).mul_f64(Word::f64(4.0)), Word::f64(12.0));
    assert_eq!(Word::f64(9.0).div_f64(Word::f64(2.0)), Word::f64(4.5));
    assert_eq!(
        Word::f64(-0.0).total_cmp_f64(Word::f64(0.0)),
        Some(Ordering::Less)
    );
    assert_eq!(Word::f64(1.0).total_cmp_f64(u), None);
    assert_eq!(
        Word::f64(1.0).add_f64(u),
        Word::atom(builtin_atom::TYPE_MISMATCH)
    );
    assert_eq!(
        Word::f64(1.0).sub_f64(u),
        Word::atom(builtin_atom::TYPE_MISMATCH)
    );
    assert_eq!(
        Word::f64(1.0).mul_f64(u),
        Word::atom(builtin_atom::TYPE_MISMATCH)
    );
    assert_eq!(
        Word::f64(1.0).div_f64(u),
        Word::atom(builtin_atom::TYPE_MISMATCH)
    );

    let a = Word::atom(builtin_atom::NOT_FOUND);
    assert!(a.is_atom() && a.as_atom() == Some(builtin_atom::NOT_FOUND));
    assert_eq!(tag::ERR, tag::ATOM);
    assert_eq!(SerialScheduler.join(|| 11, || 22), (11, 22));
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn perceus_in_place_reuse_for_tuples_arrays_and_atom_payloads() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let mut tup = heap
            .alloc_tuple(&[Word::int(0), Word::int(1), Word::int(2)])
            .unwrap();
        let orig_word = tup;
        assert!(heap.is_unique(tup) && tup.is_heap_ptr());
        assert_eq!(heap.refcount(tup).unwrap(), 1);
        assert_eq!(heap.refcount(Word::int(5)).unwrap(), 0);
        assert!(!heap.is_unique(Word::int(5)));

        // 1,000 unique updates reuse the exact same allocation with zero extra allocs.
        let allocs_before = heap.stats().total_allocs;
        for step in 1..=1_000i64 {
            tup = heap
                .tuple_set_or_reuse(tup, (step as usize) % 3, Word::int(step))
                .unwrap();
            assert_eq!(tup, orig_word);
        }
        assert_eq!(heap.stats().total_allocs, allocs_before);
        assert_eq!(heap.stats().total_reuses, 1_000);
        assert_eq!(heap.live_objects(), 1);

        // Self-aliasing unique update with a heap child keeps refcount valid.
        let child = heap.alloc_rope_str("keep").unwrap();
        tup = heap.tuple_set_or_reuse(tup, 0, child).unwrap();
        heap.dec_rc(child).unwrap();
        let same = heap.tuple_get(tup, 0).unwrap();
        tup = heap.tuple_set_or_reuse(tup, 0, same).unwrap();
        assert_eq!(
            heap.rope_to_string(heap.tuple_get(tup, 0).unwrap())
                .unwrap(),
            "keep"
        );

        // Shared tuple update allocates a fresh copy and preserves the original.
        heap.inc_rc(tup).unwrap();
        assert!(!heap.is_unique(tup));
        let copy = heap.tuple_set_or_reuse(tup, 1, Word::int(999)).unwrap();
        assert_ne!(copy, tup);
        assert_eq!(heap.tuple_get(copy, 1).unwrap(), Word::int(999));
        assert_ne!(heap.tuple_get(tup, 1).unwrap(), Word::int(999));
        assert!(matches!(
            heap.array_set_or_reuse(tup, 0, Word::int(0)),
            Err(RtError::TagMismatch {
                expected: ObjTag::Array,
                actual: ObjTag::Tuple
            })
        ));
        heap.dec_rc(copy).unwrap();
        heap.dec_rc(tup).unwrap();
        assert_eq!(heap.live_objects(), 0);

        // Array reuse, sharing, slicing with heap children, and bounds checks.
        let elem_s = heap.alloc_rope_str("item").unwrap();
        let mut arr = heap
            .alloc_array(&[Word::int(10), elem_s, Word::int(30), Word::int(40)])
            .unwrap();
        heap.dec_rc(elem_s).unwrap();
        let arr_orig = arr;
        arr = heap.array_set_or_reuse(arr, 2, Word::int(300)).unwrap();
        assert_eq!(arr, arr_orig);
        heap.inc_rc(arr).unwrap();
        let arr_copy = heap.array_set_or_reuse(arr, 0, Word::int(11)).unwrap();
        assert_ne!(arr_copy, arr);
        assert_eq!(heap.array_get(arr_copy, 0).unwrap(), Word::int(11));
        assert_eq!(heap.array_get(arr, 0).unwrap(), Word::int(10));
        let sliced = heap.array_slice(arr, 1, 3).unwrap();
        assert_eq!(heap.array_items(sliced).unwrap().len(), 2);
        assert_eq!(
            heap.rope_to_string(heap.array_get(sliced, 0).unwrap())
                .unwrap(),
            "item"
        );
        assert!(matches!(
            heap.array_slice(arr, 3, 2),
            Err(RtError::OutOfBounds { .. })
        ));
        heap.dec_rc(sliced).unwrap();
        heap.dec_rc(arr_copy).unwrap();
        heap.dec_rc(arr).unwrap();
        assert_eq!(heap.live_objects(), 0);

        // Cross-type Perceus reuse: 1-element Tuple -> AtomPayload, heap child release,
        // self-referencing payload (no cycle), scalar old fallback, and shared copy.
        let one_tup = heap.alloc_tuple(&[Word::int(7)]).unwrap();
        let inner = heap.alloc_rope_str("payload").unwrap();
        let reused_atom = heap.atom_payload_or_reuse(one_tup, 42, inner).unwrap();
        heap.dec_rc(inner).unwrap();
        assert_eq!(reused_atom, one_tup);
        let reused_again = heap
            .atom_payload_or_reuse(reused_atom, 43, Word::int(88))
            .unwrap();
        assert_eq!(reused_again, reused_atom);
        assert_eq!(heap.live_objects(), 1);
        let wrapped_self = heap
            .atom_payload_or_reuse(reused_again, 44, reused_again)
            .unwrap();
        assert_ne!(wrapped_self, reused_again);
        heap.dec_rc(wrapped_self).unwrap();
        assert_eq!(heap.live_objects(), 0);

        let from_scalar = heap
            .atom_payload_or_reuse(Word::unit(), 50, Word::int(5))
            .unwrap();
        assert_eq!(
            heap.atom_payload_parts(from_scalar).unwrap(),
            (50, Word::int(5))
        );
        heap.dec_rc(from_scalar).unwrap();
        assert_eq!(heap.live_objects(), 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn deep_50k_nested_tuple_drops_iteratively_without_stack_overflow() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let mut cur = Word::int(0);
        for i in 1..=50_000i64 {
            let next = heap.alloc_tuple(&[cur, Word::int(i)]).unwrap();
            heap.dec_rc(cur).unwrap();
            cur = next;
        }
        assert_eq!(heap.live_objects(), 50_000);
        heap.dec_rc(cur).unwrap();
        assert_eq!(heap.live_objects(), 0);
        assert_eq!(heap.stats().total_frees, 50_000);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn closures_bigints_memory_limits_and_leak_free_error_paths() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::default();
        let s = heap.alloc_rope_str("captured").unwrap();
        let cl = heap
            .alloc_closure(0xdead_beef, 2, &[s, Word::int(5)])
            .unwrap();
        heap.dec_rc(s).unwrap();
        let (fn_ptr, arity, caps) = heap.closure_info(cl).unwrap();
        assert_eq!((fn_ptr, arity, caps.len()), (0xdead_beef, 2, 2));
        assert_eq!(heap.rope_to_string(caps[0]).unwrap(), "captured");
        assert_eq!(caps[1], Word::int(5));

        // Tag mismatches and malformed null HEAP_PTR words fail without leaking.
        let bad_ptr = Word::from_raw_parts(tag::HEAP_PTR, 0);
        assert!(!bad_ptr.is_heap_ptr());
        assert!(matches!(
            heap.alloc_tuple(&[bad_ptr]),
            Err(RtError::NotHeapPtr { tag: tag::HEAP_PTR })
        ));
        assert!(matches!(
            heap.alloc_atom_payload(1, bad_ptr),
            Err(RtError::NotHeapPtr { tag: tag::HEAP_PTR })
        ));
        assert!(matches!(
            heap.alloc_closure(1, 1, &[bad_ptr]),
            Err(RtError::NotHeapPtr { tag: tag::HEAP_PTR })
        ));
        let kept = heap.alloc_rope_str("kept-heap-rope-payload").unwrap();
        assert!(matches!(
            heap.atom_payload_or_reuse(bad_ptr, 1, kept),
            Err(RtError::NotHeapPtr { tag: tag::HEAP_PTR })
        ));
        assert_eq!(heap.refcount(kept).unwrap(), 1);
        heap.dec_rc(kept).unwrap();
        assert!(matches!(
            heap.inc_rc(bad_ptr),
            Err(RtError::NotHeapPtr { tag: tag::HEAP_PTR })
        ));
        assert!(matches!(
            heap.dec_rc(bad_ptr),
            Err(RtError::NotHeapPtr { tag: tag::HEAP_PTR })
        ));
        assert!(matches!(
            heap.refcount(bad_ptr),
            Err(RtError::NotHeapPtr { tag: tag::HEAP_PTR })
        ));
        assert!(matches!(
            heap.array_slice(cl, 0, 0),
            Err(RtError::TagMismatch {
                expected: ObjTag::Array,
                actual: ObjTag::Closure
            })
        ));
        assert!(matches!(
            heap.tuple_items(cl),
            Err(RtError::TagMismatch {
                expected: ObjTag::Tuple,
                actual: ObjTag::Closure
            })
        ));
        assert!(matches!(
            heap.array_items(cl),
            Err(RtError::TagMismatch {
                expected: ObjTag::Array,
                actual: ObjTag::Closure
            })
        ));
        assert!(matches!(
            heap.atom_payload_parts(cl),
            Err(RtError::TagMismatch {
                expected: ObjTag::AtomPayload,
                actual: ObjTag::Closure
            })
        ));
        assert!(matches!(
            heap.bigint_parts(cl),
            Err(RtError::TagMismatch {
                expected: ObjTag::BigInt,
                actual: ObjTag::Closure
            })
        ));
        assert!(matches!(
            heap.closure_info(Word::int(0)),
            Err(RtError::NotHeapPtr { tag: tag::INT })
        ));
        heap.dec_rc(cl).unwrap();

        // BigInt sign & trailing-zero canonicalization.
        let zero = heap.alloc_bigint(1, &[0, 0]).unwrap();
        assert_eq!(heap.bigint_parts(zero).unwrap(), (0, &[][..]));
        let pos = heap.alloc_bigint(1, &[42, 7, 0]).unwrap();
        assert_eq!(heap.bigint_parts(pos).unwrap(), (1, &[42, 7][..]));
        let neg = heap.alloc_bigint(-1, &[99]).unwrap();
        assert_eq!(heap.bigint_parts(neg).unwrap(), (-1, &[99][..]));
        assert!(matches!(
            heap.closure_info(neg),
            Err(RtError::TagMismatch {
                expected: ObjTag::Closure,
                actual: ObjTag::BigInt
            })
        ));
        heap.dec_rc(zero).unwrap();
        heap.dec_rc(pos).unwrap();
        heap.dec_rc(neg).unwrap();
        assert_eq!(heap.live_objects(), 0);

        // Memory limit enforcement: shared tuple update & atom reuse roll back cleanly on OOM.
        let mut bounded = RtHeap::with_memory_limit(80);
        assert_eq!(bounded.memory_limit(), Some(80));
        let small = bounded.alloc_tuple(&[Word::int(1)]).unwrap();
        let tag_str = bounded.alloc_rope_str("hi-heap-rope-tag").unwrap();
        assert!(matches!(
            bounded.alloc_tuple(&[Word::int(1), Word::int(2), Word::int(3)]),
            Err(RtError::OutOfMemory { .. })
        ));
        assert!(matches!(
            bounded.alloc_array(&[Word::int(1), Word::int(2), Word::int(3)]),
            Err(RtError::OutOfMemory { .. })
        ));
        assert!(matches!(
            bounded.alloc_atom_payload(9, Word::int(1)),
            Err(RtError::OutOfMemory { .. })
        ));
        assert!(matches!(
            bounded.alloc_closure(0x10, 1, &[Word::int(1), Word::int(2)]),
            Err(RtError::OutOfMemory { .. })
        ));
        assert!(matches!(
            bounded.alloc_bigint(1, &[1, 2, 3, 4]),
            Err(RtError::OutOfMemory { .. })
        ));
        let mut slice_oom = RtHeap::with_memory_limit(80);
        let src_arr = slice_oom
            .alloc_array(&[Word::int(1), Word::int(2)])
            .unwrap();
        assert!(matches!(
            slice_oom.array_slice(src_arr, 0, 2),
            Err(RtError::OutOfMemory { .. })
        ));
        slice_oom.dec_rc(src_arr).unwrap();
        assert_eq!(slice_oom.live_objects(), 0);
        bounded.inc_rc(small).unwrap();
        assert!(matches!(
            bounded.tuple_set_or_reuse(small, 0, tag_str),
            Err(RtError::OutOfMemory { .. })
        ));
        assert_eq!(bounded.refcount(tag_str).unwrap(), 1);
        assert!(matches!(
            bounded.tuple_set_or_reuse(small, 0, bad_ptr),
            Err(RtError::NotHeapPtr { .. })
        ));
        assert!(matches!(
            bounded.atom_payload_or_reuse(small, 7, small),
            Err(RtError::OutOfMemory { .. })
        ));
        bounded.dec_rc(tag_str).unwrap();
        bounded.dec_rc(small).unwrap();
        bounded.dec_rc(small).unwrap();
        assert_eq!(bounded.live_objects(), 0);

        assert!(object_layout(ObjTag::Tuple, 2).is_ok());
        assert!(object_layout(ObjTag::Closure, 3).is_ok());
        assert!(object_layout(ObjTag::RopeConcat, 0).is_ok());
    }
}

#[test]
fn stack_guard_and_context_limits() {
    let mut guard = StackGuard::default();
    assert_eq!(guard.limit(), DEFAULT_STACK_LIMIT);
    guard.set_limit(3);
    assert_eq!(guard.limit(), 3);
    guard.enter().unwrap();
    guard.enter().unwrap();
    guard.enter().unwrap();
    assert_eq!(guard.depth(), 3);
    assert_eq!(guard.peak(), 3);
    assert_eq!(guard.enter(), Err(Word::atom(builtin_atom::STACK_OVERFLOW)));
    assert_eq!(
        guard.with_frame(|_| 1),
        Err(Word::atom(builtin_atom::STACK_OVERFLOW))
    );
    guard.leave();
    let val = guard.with_frame(|g| g.depth()).unwrap();
    assert_eq!(val, 3);
    assert_eq!(guard.depth(), 2);
    guard.leave();
    guard.leave();
    guard.leave();
    assert_eq!(guard.depth(), 0);

    let default_ctx = RtContext::default();
    assert_eq!(default_ctx.stack.limit(), DEFAULT_STACK_LIMIT);
    let new_ctx = RtContext::new(8);
    assert_eq!(new_ctx.stack.limit(), 8);
    let ctx = RtContext::with_limits(16, 4096);
    assert_eq!(ctx.stack.limit(), 16);
    assert_eq!(ctx.heap.memory_limit(), Some(4096));
}
