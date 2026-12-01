//! Unit and C-ABI tests for `ObjTag::Record` sorted-field immutable heap records,
//! binary-search field lookup, width-preserving `with` updates, Perceus in-place
//! reuse, iterative drop, and OOM / error rollback in `zed-rt`.

use std::ptr;

use zed_rt::abi::{
    zed_rt_ctx_free, zed_rt_ctx_new, zed_rt_dec_rc, zed_rt_live_objects, zed_rt_record_get,
    zed_rt_record_new, zed_rt_record_with, zed_rt_total_reuses,
};
use zed_rt::{ObjTag, RecordField, RtError, RtHeap, Word, builtin_atom, tag};

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn alloc_record_sorted_unsorted_dedup_and_empty() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();

        let empty = heap.alloc_record(&[]).expect("empty record");
        assert!(heap.record_fields(empty).expect("fields").is_empty());
        assert!(matches!(
            heap.record_get(empty, 1),
            Err(RtError::OutOfBounds { index: 1, len: 0 })
        ));

        let s1 = heap.alloc_rope_str("alpha").expect("str");
        let s2 = heap.alloc_rope_str("beta").expect("str");
        let sorted = heap
            .alloc_record(&[(10, Word::int(1)), (20, s1), (30, s2)])
            .expect("sorted");
        let fields = heap.record_fields(sorted).expect("sorted fields");
        assert_eq!(fields.len(), 3);
        assert_eq!(fields[0], RecordField::new(10, Word::int(1)));
        assert_eq!(fields[1], RecordField::new(20, s1));
        assert_eq!(fields[2], RecordField::new(30, s2));
        assert_eq!(heap.record_get(sorted, 20).expect("get 20"), s1);

        // Unsorted with duplicate key 20: last entry wins (99 replaces s1).
        let dedup = heap
            .alloc_record(&[(30, s2), (20, s1), (10, Word::int(7)), (20, Word::int(99))])
            .expect("dedup");
        assert_eq!(heap.record_fields(dedup).expect("dedup fields").len(), 3);
        assert_eq!(heap.record_get(dedup, 10).expect("10"), Word::int(7));
        assert_eq!(heap.record_get(dedup, 20).expect("20"), Word::int(99));
        assert_eq!(heap.record_get(dedup, 30).expect("30"), s2);

        heap.dec_rc(empty).expect("dec");
        heap.dec_rc(sorted).expect("dec");
        heap.dec_rc(dedup).expect("dec");
        heap.dec_rc(s1).expect("dec");
        heap.dec_rc(s2).expect("dec");
        assert_eq!(heap.stats().live_objects, 0);
        assert_eq!(heap.stats().live_bytes, 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn record_type_and_error_guards() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let tup = heap.alloc_tuple(&[Word::int(1)]).expect("tuple");
        assert!(matches!(
            heap.record_fields(Word::int(5)),
            Err(RtError::NotHeapPtr { .. })
        ));
        assert!(matches!(
            heap.record_fields(tup),
            Err(RtError::TagMismatch {
                expected: ObjTag::Record,
                actual: ObjTag::Tuple,
            })
        ));
        assert!(matches!(
            heap.record_with_or_reuse(Word::int(5), 1, Word::int(2)),
            Err(RtError::NotHeapPtr { .. })
        ));
        assert!(matches!(
            heap.record_with_or_reuse(tup, 1, Word::int(2)),
            Err(RtError::TagMismatch {
                expected: ObjTag::Record,
                actual: ObjTag::Tuple,
            })
        ));

        let bogus_heap = Word::from_raw_parts(tag::HEAP_PTR, 0);
        assert!(matches!(
            heap.alloc_record(&[(1, bogus_heap)]),
            Err(RtError::NotHeapPtr { .. })
        ));
        let rec = heap.alloc_record(&[(1, Word::int(1))]).expect("rec");
        assert!(matches!(
            heap.record_with_or_reuse(rec, 1, bogus_heap),
            Err(RtError::NotHeapPtr { .. })
        ));

        heap.dec_rc(tup).expect("dec");
        heap.dec_rc(rec).expect("dec");
        assert_eq!(heap.stats().live_objects, 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn record_alloc_or_reuse_unique_fallback_and_oom() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let s1 = heap.alloc_rope_str("old").expect("s1");
        let s2 = heap.alloc_rope_str("new").expect("s2");

        let r1 = heap
            .alloc_record(&[(1, s1), (2, Word::int(10))])
            .expect("r1");
        let before_reuses = heap.stats().total_reuses;
        let r2 = heap
            .record_alloc_or_reuse(r1, &[(2, Word::int(20)), (1, s2)])
            .expect("reused");
        assert_eq!(heap.stats().total_reuses, before_reuses + 1);
        assert_eq!(heap.record_get(r2, 1).expect("1"), s2);
        assert_eq!(heap.record_get(r2, 2).expect("2"), Word::int(20));

        // Different field count falls back to fresh allocation.
        let r3 = heap
            .record_alloc_or_reuse(r2, &[(1, Word::int(1)), (2, Word::int(2)), (3, s1)])
            .expect("resized");
        assert_eq!(heap.record_fields(r3).expect("len").len(), 3);

        heap.dec_rc(r3).expect("dec r3");
        heap.dec_rc(s1).expect("dec s1");
        heap.dec_rc(s2).expect("dec s2");
        assert_eq!(heap.stats().live_objects, 0);

        // OOM during record_alloc_or_reuse rolls back field retains without leaking.
        let mut tight = RtHeap::with_memory_limit(192);
        let st = tight.alloc_rope_str("tiny").expect("tiny");
        let small = tight.alloc_record(&[(1, st)]).expect("small");
        let err = tight.record_alloc_or_reuse(
            small,
            &[
                (1, st),
                (2, st),
                (3, st),
                (4, st),
                (5, st),
                (6, st),
                (7, st),
                (8, st),
            ],
        );
        assert!(matches!(err, Err(RtError::OutOfMemory { .. })));

        // OOM during shared record_with replace and width-extension insert leaves `small` intact.
        tight.inc_rc(small).expect("share");
        let cap_now = tight.stats().live_bytes;
        let mut tight2 = RtHeap::with_memory_limit(cap_now);
        let st2 = tight2.alloc_rope_str("tiny").expect("tiny2");
        let r_tight = tight2.alloc_record(&[(1, st2)]).expect("r_tight");
        tight2.inc_rc(r_tight).expect("share2");
        assert!(matches!(
            tight2.record_with_or_reuse(r_tight, 1, Word::int(2)),
            Err(RtError::OutOfMemory { .. })
        ));
        assert!(matches!(
            tight2.record_with_or_reuse(r_tight, 2, Word::int(3)),
            Err(RtError::OutOfMemory { .. })
        ));
        tight2.dec_rc(r_tight).expect("dec share2");
        tight2.dec_rc(r_tight).expect("dec r_tight");
        tight2.dec_rc(st2).expect("dec st2");
        assert_eq!(tight2.stats().live_objects, 0);

        tight.dec_rc(small).expect("dec share");
        tight.dec_rc(small).expect("dec small");
        tight.dec_rc(st).expect("dec st");
        assert_eq!(tight.stats().live_objects, 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn record_with_reuse_cow_and_width_extension() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let s_old = heap.alloc_rope_str("old").expect("s_old");
        let s_new = heap.alloc_rope_str("new").expect("s_new");
        let s_extra = heap.alloc_rope_str("extra").expect("s_extra");

        // 1. Unique in-place Perceus reuse when key exists.
        let r0 = heap
            .alloc_record(&[(10, Word::int(1)), (20, s_old), (30, Word::int(3))])
            .expect("r0");
        let reuses_before = heap.stats().total_reuses;
        let r1 = heap
            .record_with_or_reuse(r0, 20, s_new)
            .expect("in-place reuse");
        assert_eq!(r1, r0);
        assert_eq!(heap.stats().total_reuses, reuses_before + 1);
        assert_eq!(heap.record_get(r1, 20).expect("20"), s_new);

        // 2. Shared copy-on-write replace when refcount > 1.
        heap.inc_rc(r1).expect("share");
        let r2 = heap
            .record_with_or_reuse(r1, 10, Word::int(11))
            .expect("cow replace");
        assert_ne!(r2, r1);
        assert_eq!(heap.record_get(r1, 10).expect("orig 10"), Word::int(1));
        assert_eq!(heap.record_get(r2, 10).expect("new 10"), Word::int(11));
        assert_eq!(heap.record_get(r2, 20).expect("kept 20"), s_new);

        // 3. Width-extension insert at start (5), middle (25), and end (40).
        let r3 = heap
            .record_with_or_reuse(r2, 5, s_extra)
            .expect("insert start");
        let r4 = heap
            .record_with_or_reuse(r3, 25, Word::int(25))
            .expect("insert middle");
        let r5 = heap
            .record_with_or_reuse(r4, 40, Word::int(40))
            .expect("insert end");
        let keys: Vec<u32> = heap
            .record_fields(r5)
            .expect("r5 fields")
            .iter()
            .map(|f| f.key)
            .collect();
        assert_eq!(keys, vec![5, 10, 20, 25, 30, 40]);
        assert_eq!(heap.record_get(r5, 5).expect("5"), s_extra);
        assert_eq!(heap.record_get(r5, 25).expect("25"), Word::int(25));
        assert_eq!(heap.record_get(r5, 40).expect("40"), Word::int(40));

        heap.dec_rc(r1).expect("dec r1");
        heap.dec_rc(r5).expect("dec r5");
        heap.dec_rc(s_old).expect("dec s_old");
        heap.dec_rc(s_new).expect("dec s_new");
        heap.dec_rc(s_extra).expect("dec s_extra");
        assert_eq!(heap.stats().live_objects, 0);
        assert_eq!(heap.stats().live_bytes, 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn record_with_self_referential_update_uses_cow_without_cycle() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let keep = heap.alloc_rope_str("keep").expect("keep");
        let r = heap
            .alloc_record(&[(10, Word::int(1)), (20, keep)])
            .expect("unique rec");
        let reuses_before = heap.stats().total_reuses;

        // `record_with_or_reuse(r, 10, r)` on a unique record MUST copy-on-write
        // instead of creating an uncollectable RC self-cycle or mutating `r`.
        let out = heap.record_with_or_reuse(r, 10, r).expect("cow self-ref");
        assert_ne!(out, r, "self-referential update must not reuse in place");
        assert_eq!(heap.stats().total_reuses, reuses_before);
        let inner = heap.record_get(out, 10).expect("outer[10]");
        assert_eq!(inner, r);
        assert_eq!(
            heap.record_get(inner, 10).expect("inner[10] preserved"),
            Word::int(1)
        );
        assert_eq!(heap.record_get(out, 20).expect("outer[20]"), keep);

        heap.dec_rc(out).expect("dec out frees outer and inner");
        heap.dec_rc(keep).expect("dec keep");
        assert_eq!(heap.stats().live_objects, 0);
        assert_eq!(heap.stats().live_bytes, 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn record_deep_nested_iterative_drop_no_stack_overflow() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let mut cur = Word::int(0);
        for i in 0..10_000_i64 {
            let next = heap
                .alloc_record(&[(1, Word::int(i)), (2, cur)])
                .expect("nested rec");
            heap.dec_rc(cur).expect("release prev");
            cur = next;
        }
        assert_eq!(heap.stats().live_objects, 10_000);
        heap.dec_rc(cur).expect("iterative drop");
        assert_eq!(heap.stats().live_objects, 0);
        assert_eq!(heap.stats().live_bytes, 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercising exported extern \"C\" zed_rt_record_* C-ABI contracts"
)]
fn c_abi_record_round_trip_and_null_guards() {
    let tm = Word::atom(builtin_atom::TYPE_MISMATCH);
    let oob = Word::atom(builtin_atom::OUT_OF_BOUNDS);
    // SAFETY: Testing null-context guards and valid C-ABI lifecycle on a fresh RtContext.
    unsafe {
        assert_eq!(zed_rt_record_new(ptr::null_mut(), ptr::null(), 0), tm);
        assert_eq!(zed_rt_record_get(ptr::null(), Word::unit(), 0), tm);
        assert_eq!(
            zed_rt_record_with(ptr::null_mut(), Word::unit(), 0, Word::unit()),
            tm
        );

        let ctx = zed_rt_ctx_new(64);
        assert!(!ctx.is_null());

        // Non-zero len with null pointer yields TYPE_MISMATCH.
        assert_eq!(zed_rt_record_new(ctx, ptr::null(), 2), tm);

        let fields = [
            RecordField::new(20, Word::int(200)),
            RecordField::new(10, Word::int(100)),
        ];
        let rec = zed_rt_record_new(ctx, fields.as_ptr(), fields.len());
        assert_eq!(zed_rt_record_get(ctx, rec, 10), Word::int(100));
        assert_eq!(zed_rt_record_get(ctx, rec, 20), Word::int(200));
        assert_eq!(zed_rt_record_get(ctx, rec, 99), oob);

        let before = zed_rt_total_reuses(ctx);
        let updated = zed_rt_record_with(ctx, rec, 20, Word::int(222));
        assert_eq!(zed_rt_total_reuses(ctx), before + 1);
        assert_eq!(zed_rt_record_get(ctx, updated, 20), Word::int(222));

        let extended = zed_rt_record_with(ctx, updated, 30, Word::int(333));
        assert_eq!(zed_rt_record_get(ctx, extended, 10), Word::int(100));
        assert_eq!(zed_rt_record_get(ctx, extended, 30), Word::int(333));

        // Bad word triggers error atom.
        assert_eq!(zed_rt_record_with(ctx, Word::int(1), 1, Word::int(2)), tm);

        zed_rt_dec_rc(ctx, extended);
        assert_eq!(zed_rt_live_objects(ctx), 0);
        zed_rt_ctx_free(ctx);
    }
}
