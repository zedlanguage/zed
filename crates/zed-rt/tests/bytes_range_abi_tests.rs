//! Comprehensive tests for zero-copy refcounted `Bytes`, exact `Range` iterators,
//! and all C-ABI (`extern "C" fn zed_rt_*`) collection entrypoints.

use std::cmp::Ordering;

use zed_rt::abi::{
    zed_rt_bytes_cmp, zed_rt_bytes_concat, zed_rt_bytes_get, zed_rt_bytes_len, zed_rt_bytes_new,
    zed_rt_bytes_slice, zed_rt_ctx_free, zed_rt_ctx_new, zed_rt_dec_rc, zed_rt_live_objects,
    zed_rt_pmap_contains, zed_rt_pmap_diff, zed_rt_pmap_empty, zed_rt_pmap_get, zed_rt_pmap_insert,
    zed_rt_pmap_intersect, zed_rt_pmap_len, zed_rt_pmap_remove, zed_rt_pmap_union,
    zed_rt_pset_contains, zed_rt_pset_diff, zed_rt_pset_empty, zed_rt_pset_insert,
    zed_rt_pset_intersect, zed_rt_pset_len, zed_rt_pset_remove, zed_rt_pset_union,
    zed_rt_pvec_empty, zed_rt_pvec_get, zed_rt_pvec_len, zed_rt_pvec_new, zed_rt_pvec_pop,
    zed_rt_pvec_push, zed_rt_pvec_set, zed_rt_pvec_slice, zed_rt_range_contains, zed_rt_range_get,
    zed_rt_range_len, zed_rt_range_new, zed_rt_range_open, zed_rt_range_slice, zed_rt_tuple_get,
    zed_rt_word_cmp,
};
use zed_rt::{ObjTag, RtError, RtHeap, Word, builtin_atom};

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn bytes_zero_copy_slice_reuse_concat_and_oom() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let empty = heap.alloc_bytes(&[]).unwrap();
        assert_eq!(heap.bytes_len(empty).unwrap(), 0);
        assert_eq!(heap.bytes_as_slice(empty).unwrap(), b"");
        assert!(matches!(
            heap.bytes_get(empty, 0),
            Err(RtError::OutOfBounds { index: 0, len: 0 })
        ));

        let full = heap
            .alloc_bytes(b"hello, zed zero-copy long byte buffer!")
            .unwrap();
        assert_eq!(heap.bytes_len(full).unwrap(), 38);
        assert_eq!(heap.bytes_get(full, 7).unwrap(), b'z');

        // Zero-copy sub-slice (> 14 bytes) shares the EXACT same backing BytesBuf with refcount == 2!
        let sub = heap.bytes_slice(full, 7, 37).unwrap();
        assert_eq!(
            heap.bytes_as_slice(sub).unwrap(),
            b"zed zero-copy long byte buffer"
        );
        let buf_full = heap.bytes_backing_word(full).unwrap();
        let buf_sub = heap.bytes_backing_word(sub).unwrap();
        assert_eq!(buf_full, buf_sub);
        assert_eq!(heap.refcount(buf_full).unwrap(), 2);

        // Chained sub-slice (> 14 bytes) with Perceus reuse allocates ZERO bytes!
        let allocs_before = heap.stats().total_allocs;
        let sub2 = heap.bytes_slice_or_reuse(sub, 4, 29).unwrap();
        assert_eq!(heap.stats().total_allocs, allocs_before);
        assert_eq!(
            heap.bytes_as_slice(sub2).unwrap(),
            b"zero-copy long byte buffe"
        );

        // Unique empty sub-slice demotes to inline SmallBytes and releases backing buffer ref cleanly.
        let sub_empty = heap.bytes_slice_or_reuse(sub2, 2, 2).unwrap();
        assert_eq!(heap.bytes_len(sub_empty).unwrap(), 0);
        assert_eq!(heap.refcount(buf_full).unwrap(), 1);

        // Shared `bytes_slice_or_reuse` keeps original intact.
        heap.inc_rc(full).unwrap();
        let shared_slice = heap.bytes_slice_or_reuse(full, 0, 5).unwrap();
        assert_eq!(heap.bytes_as_slice(shared_slice).unwrap(), b"hello");
        assert_eq!(
            heap.bytes_as_slice(full).unwrap(),
            b"hello, zed zero-copy long byte buffer!"
        );

        // Concat (empty fast-paths + non-empty) and compare.
        let c_left = heap.bytes_concat(empty, shared_slice).unwrap();
        let c_right = heap.bytes_concat(shared_slice, empty).unwrap();
        let tail = heap.alloc_bytes(b" world").unwrap();
        let joined = heap.bytes_concat(shared_slice, tail).unwrap();
        assert_eq!(heap.bytes_as_slice(joined).unwrap(), b"hello world");
        assert!(heap.bytes_eq(c_left, shared_slice).unwrap());
        assert!(heap.bytes_eq(c_right, shared_slice).unwrap());
        assert_eq!(
            heap.bytes_cmp(shared_slice, joined).unwrap(),
            Ordering::Less
        );

        // Out-of-bounds and tag-mismatch checks.
        assert!(matches!(
            heap.bytes_slice(full, 10, 5),
            Err(RtError::OutOfBounds { .. })
        ));
        assert!(matches!(
            heap.bytes_slice_or_reuse(full, 0, 100),
            Err(RtError::OutOfBounds { .. })
        ));
        let r = heap.alloc_range(0, 5, 1, false).unwrap();
        assert!(matches!(
            heap.bytes_len(r),
            Err(RtError::TagMismatch {
                expected: ObjTag::BytesSlice,
                actual: ObjTag::Range
            })
        ));

        for w in [
            empty,
            full,
            sub_empty,
            shared_slice,
            c_left,
            c_right,
            tail,
            joined,
            r,
        ] {
            heap.dec_rc(w).unwrap();
        }
        assert_eq!(heap.live_objects(), 0);

        // OOM check on Bytes allocation & concat (must observe BOTH OOM and Ok).
        let (mut a_oom, mut a_ok, mut b_oom, mut b_ok) = (0usize, 0usize, 0usize, 0usize);
        for limit in [0u64, 32, 64, 96, 128, 160, 256, 384] {
            let mut h = RtHeap::with_memory_limit(limit);
            match h.alloc_bytes(b"0123456789abcdef") {
                Ok(a) => {
                    a_ok += 1;
                    match h.bytes_concat(a, a) {
                        Ok(b) => {
                            b_ok += 1;
                            h.dec_rc(b).unwrap();
                        }
                        Err(err) => {
                            assert!(matches!(err, RtError::OutOfMemory { .. }));
                            b_oom += 1;
                        }
                    }
                    h.dec_rc(a).unwrap();
                }
                Err(err) => {
                    assert!(matches!(err, RtError::OutOfMemory { .. }));
                    a_oom += 1;
                }
            }
            assert_eq!(h.live_objects(), 0);
        }
        assert!(a_oom > 0 && a_ok > 0 && b_oom > 0 && b_ok > 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn range_exact_len_get_contains_slice_and_extreme_bounds() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();

        // Zero step rejected.
        assert!(matches!(
            heap.alloc_range(0, 10, 0, false),
            Err(RtError::InvalidRange { .. })
        ));
        assert!(matches!(
            heap.alloc_range_open(0, 0),
            Err(RtError::InvalidRange { .. })
        ));

        // Exclusive & inclusive with positive and negative steps.
        let r_exc = heap.alloc_range(0, 10, 3, false).unwrap();
        assert_eq!(heap.range_len(r_exc).unwrap(), Some(4));
        assert_eq!(
            heap.range_iter(r_exc).unwrap().collect::<Vec<_>>(),
            vec![0, 3, 6, 9]
        );
        assert!(heap.range_contains(r_exc, 6).unwrap());
        assert!(!heap.range_contains(r_exc, 5).unwrap());
        assert!(!heap.range_contains(r_exc, 12).unwrap());

        let r_inc = heap.alloc_range(0, 9, 3, true).unwrap();
        assert_eq!(heap.range_len(r_inc).unwrap(), Some(4));
        assert_eq!(heap.range_get(r_inc, 3).unwrap(), 9);
        assert!(matches!(
            heap.range_get(r_inc, 4),
            Err(RtError::OutOfBounds { index: 4, len: 4 })
        ));

        let r_neg = heap.alloc_range(10, 0, -3, false).unwrap();
        assert_eq!(heap.range_len(r_neg).unwrap(), Some(4));
        assert_eq!(
            heap.range_iter(r_neg).unwrap().collect::<Vec<_>>(),
            vec![10, 7, 4, 1]
        );
        assert!(heap.range_contains(r_neg, 4).unwrap());
        assert!(!heap.range_contains(r_neg, 0).unwrap());

        let r_neg_inc = heap.alloc_range(10, 1, -3, true).unwrap();
        assert_eq!(heap.range_len(r_neg_inc).unwrap(), Some(4));
        assert!(heap.range_contains(r_neg_inc, 1).unwrap());

        let r_empty_pos = heap.alloc_range(10, 5, 1, false).unwrap();
        let r_empty_neg = heap.alloc_range(5, 10, -1, true).unwrap();
        assert_eq!(heap.range_len(r_empty_pos).unwrap(), Some(0));
        assert_eq!(heap.range_len(r_empty_neg).unwrap(), Some(0));

        // Extreme i64::MIN..=i64::MAX must have exact length 2^64 with ZERO overflow!
        let r_all = heap.alloc_range(i64::MIN, i64::MAX, 1, true).unwrap();
        assert_eq!(heap.range_len(r_all).unwrap(), Some(1u128 << 64));
        assert_eq!(heap.range_get(r_all, 0).unwrap(), i64::MIN);
        assert_eq!(heap.range_get(r_all, u64::MAX).unwrap(), i64::MAX);
        let it_all = heap.range_iter(r_all).unwrap();
        assert_eq!(it_all.remaining(), Some(1u128 << 64));

        // Open-ended range (positive & negative step), slicing prefix/suffix/empty.
        let r_open = heap.alloc_range_open(100, 5).unwrap();
        assert!(heap.range_is_open(r_open).unwrap());
        assert_eq!(heap.range_len(r_open).unwrap(), None);
        assert_eq!(heap.range_get(r_open, 10).unwrap(), 150);
        assert!(heap.range_contains(r_open, 125).unwrap());
        assert!(!heap.range_contains(r_open, 95).unwrap());
        assert_eq!(
            heap.range_iter(r_open).unwrap().take(4).collect::<Vec<_>>(),
            vec![100, 105, 110, 115]
        );
        assert_eq!(heap.range_iter(r_open).unwrap().remaining(), None);

        let open_prefix = heap.range_slice(r_open, 2, Some(6)).unwrap();
        assert_eq!(
            heap.range_iter(open_prefix).unwrap().collect::<Vec<_>>(),
            vec![110, 115, 120, 125]
        );
        let open_suffix = heap.range_slice(r_open, 3, None).unwrap();
        assert!(heap.range_is_open(open_suffix).unwrap());
        assert_eq!(heap.range_get(open_suffix, 0).unwrap(), 115);

        let fin_slice = heap.range_slice(r_neg, 1, Some(3)).unwrap();
        assert_eq!(
            heap.range_iter(fin_slice).unwrap().collect::<Vec<_>>(),
            vec![7, 4]
        );
        let fin_empty = heap.range_slice(r_neg, 2, Some(2)).unwrap();
        assert_eq!(heap.range_len(fin_empty).unwrap(), Some(0));
        let open_empty = heap.range_slice(r_open, 5, Some(5)).unwrap();
        assert_eq!(heap.range_len(open_empty).unwrap(), Some(0));

        assert!(matches!(
            heap.range_slice(r_neg, 3, Some(1)),
            Err(RtError::OutOfBounds { .. })
        ));
        assert!(matches!(
            heap.range_slice(r_open, 5, Some(3)),
            Err(RtError::OutOfBounds { .. })
        ));

        for w in [
            r_exc,
            r_inc,
            r_neg,
            r_neg_inc,
            r_empty_pos,
            r_empty_neg,
            r_all,
            r_open,
            open_prefix,
            open_suffix,
            fin_slice,
            fin_empty,
            open_empty,
        ] {
            heap.dec_rc(w).unwrap();
        }
        assert_eq!(heap.live_objects(), 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercising exported extern C runtime ABI entrypoints"
)]
fn c_abi_collections_and_null_error_paths() {
    let ctx = zed_rt_ctx_new(64);
    let null_mut = std::ptr::null_mut();
    let null_ref = std::ptr::null();

    // SAFETY: `ctx` is live and exclusively owned by this test until `zed_rt_ctx_free`.
    unsafe {
        // Null-context defensive checks across entrypoints.
        assert_eq!(
            zed_rt_pvec_empty(null_mut),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(zed_rt_pvec_len(null_ref, Word::unit()), -1);
        assert_eq!(
            zed_rt_pmap_empty(null_mut),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(zed_rt_pmap_len(null_ref, Word::unit()), -1);
        assert_eq!(
            zed_rt_pset_empty(null_mut),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(zed_rt_pset_len(null_ref, Word::unit()), -1);
        assert_eq!(zed_rt_bytes_len(null_ref, Word::unit()), -1);
        assert_eq!(zed_rt_range_len(null_ref, Word::unit()), -1);
        assert_eq!(
            zed_rt_word_cmp(null_ref, Word::int(1), Word::int(2)),
            i32::MIN
        );

        // PVec ABI lifecycle.
        let mut pv = zed_rt_pvec_empty(ctx);
        pv = zed_rt_pvec_push(ctx, pv, Word::int(10));
        pv = zed_rt_pvec_push(ctx, pv, Word::int(20));
        pv = zed_rt_pvec_set(ctx, pv, 1, Word::int(25));
        assert_eq!(zed_rt_pvec_len(ctx, pv), 2);
        assert_eq!(zed_rt_pvec_get(ctx, pv, 1), Word::int(25));
        assert_eq!(
            zed_rt_pvec_get(ctx, pv, 9),
            Word::atom(builtin_atom::OUT_OF_BOUNDS)
        );
        let sl = zed_rt_pvec_slice(ctx, pv, 0, 2);
        let pop_tup = zed_rt_pvec_pop(ctx, pv);
        let pv_after = zed_rt_tuple_get(ctx, pop_tup, 0);
        assert_eq!(zed_rt_tuple_get(ctx, pop_tup, 1), Word::int(25));
        assert_eq!(zed_rt_pvec_len(ctx, pv_after), 1);
        let raw_items = [Word::int(1), Word::int(2)];
        let pv_bulk = zed_rt_pvec_new(ctx, raw_items.as_ptr(), raw_items.len());
        assert_eq!(zed_rt_pvec_len(ctx, pv_bulk), 2);
        zed_rt_dec_rc(ctx, sl);
        zed_rt_dec_rc(ctx, pop_tup);
        zed_rt_dec_rc(ctx, pv_bulk);

        // PMap ABI lifecycle.
        let mut m1 = zed_rt_pmap_empty(ctx);
        m1 = zed_rt_pmap_insert(ctx, m1, Word::int(1), Word::int(100));
        m1 = zed_rt_pmap_insert(ctx, m1, Word::int(2), Word::int(200));
        assert_eq!(zed_rt_pmap_len(ctx, m1), 2);
        assert_eq!(zed_rt_pmap_contains(ctx, m1, Word::int(2)), 1);
        assert_eq!(zed_rt_pmap_get(ctx, m1, Word::int(2)), Word::int(200));
        assert_eq!(
            zed_rt_pmap_get(ctx, m1, Word::int(9)),
            Word::atom(builtin_atom::NOT_FOUND)
        );
        let mut m2 = zed_rt_pmap_empty(ctx);
        m2 = zed_rt_pmap_insert(ctx, m2, Word::int(2), Word::int(222));
        m2 = zed_rt_pmap_insert(ctx, m2, Word::int(3), Word::int(333));
        let mu = zed_rt_pmap_union(ctx, m1, m2);
        let mi = zed_rt_pmap_intersect(ctx, m1, m2);
        let md = zed_rt_pmap_diff(ctx, m1, m2);
        assert_eq!(zed_rt_pmap_len(ctx, mu), 3);
        assert_eq!(zed_rt_pmap_len(ctx, mi), 1);
        assert_eq!(zed_rt_pmap_len(ctx, md), 1);
        let m1_rem = zed_rt_pmap_remove(ctx, m1, Word::int(1));
        assert_eq!(zed_rt_pmap_len(ctx, m1_rem), 1);
        for w in [m1_rem, m2, mu, mi, md] {
            zed_rt_dec_rc(ctx, w);
        }

        // PSet ABI lifecycle.
        let mut s1 = zed_rt_pset_empty(ctx);
        s1 = zed_rt_pset_insert(ctx, s1, Word::int(5));
        s1 = zed_rt_pset_insert(ctx, s1, Word::int(10));
        let mut s2 = zed_rt_pset_empty(ctx);
        s2 = zed_rt_pset_insert(ctx, s2, Word::int(10));
        s2 = zed_rt_pset_insert(ctx, s2, Word::int(15));
        let su = zed_rt_pset_union(ctx, s1, s2);
        let si = zed_rt_pset_intersect(ctx, s1, s2);
        let sd = zed_rt_pset_diff(ctx, s1, s2);
        assert_eq!(zed_rt_pset_len(ctx, su), 3);
        assert_eq!(zed_rt_pset_contains(ctx, si, Word::int(10)), 1);
        assert_eq!(zed_rt_pset_len(ctx, sd), 1);
        let s1_rem = zed_rt_pset_remove(ctx, s1, Word::int(5));
        assert_eq!(zed_rt_pset_len(ctx, s1_rem), 1);
        for w in [s1_rem, s2, su, si, sd] {
            zed_rt_dec_rc(ctx, w);
        }

        // Bytes ABI lifecycle.
        let raw = b"abcdef";
        let ba = zed_rt_bytes_new(ctx, raw.as_ptr(), raw.len());
        let bs = zed_rt_bytes_slice(ctx, ba, 2, 5);
        assert_eq!(zed_rt_bytes_len(ctx, bs), 3);
        assert_eq!(zed_rt_bytes_get(ctx, bs, 0), i32::from(b'c'));
        assert_eq!(zed_rt_bytes_get(ctx, bs, 9), -1);
        let bc = zed_rt_bytes_concat(ctx, bs, bs);
        assert_eq!(zed_rt_bytes_len(ctx, bc), 6);
        assert_eq!(zed_rt_bytes_cmp(ctx, bs, bc), -1);
        assert_eq!(zed_rt_word_cmp(ctx, bs, bc), -1);
        for w in [ba, bs, bc] {
            zed_rt_dec_rc(ctx, w);
        }

        // Range ABI lifecycle.
        let rf = zed_rt_range_new(ctx, 0, 10, 2, 0);
        assert_eq!(zed_rt_range_len(ctx, rf), 5);
        assert_eq!(zed_rt_range_get(ctx, rf, 3), Word::int(6));
        assert_eq!(zed_rt_range_contains(ctx, rf, 4), 1);
        assert_eq!(zed_rt_range_contains(ctx, rf, 5), 0);
        let rbad = zed_rt_range_new(ctx, 0, 10, 0, 0);
        assert_eq!(rbad, Word::atom(builtin_atom::INVALID_LIMIT));
        let ro = zed_rt_range_open(ctx, 10, 3);
        assert_eq!(zed_rt_range_len(ctx, ro), -1);
        let rs = zed_rt_range_slice(ctx, ro, 1, 4, 1);
        assert_eq!(zed_rt_range_len(ctx, rs), 3);
        assert_eq!(zed_rt_range_get(ctx, rs, 0), Word::int(13));
        for w in [rf, ro, rs] {
            zed_rt_dec_rc(ctx, w);
        }

        assert_eq!(zed_rt_live_objects(ctx), 0);
        zed_rt_ctx_free(ctx);
    }
}
