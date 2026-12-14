//! Canonical equivalence, shared-DAG linear-time, and fail-closed tests for
//! zero-BLAKE3 `FlatMap` structural hashing (`crates/zed-rt/src/map_fast_hash.rs`).

use zed_rt::heap::{ObjTag, RtError, RtHeap};
use zed_rt::word::Word;

#[test]
#[expect(
    unsafe_code,
    reason = "exercising raw RtHeap FlatMap hashing across all canonical ObjTag families"
)]
fn flat_map_hashes_all_canonical_key_equivalence_classes_and_rejects_closures() {
    let mut heap = RtHeap::new();
    // SAFETY: All Word values below are allocated on `heap` and kept live until test end.
    unsafe {
        let mut m = heap.alloc_flat_map_empty().expect("empty flat map");

        // 1. Int / BigInt equivalence
        let bi_42 = heap.alloc_bigint(1, &[42]).expect("bigint");
        m = heap
            .pmap_insert(m, Word::int(42), Word::int(100))
            .expect("ins int");
        assert_eq!(
            heap.pmap_get(m, bi_42).expect("get bi"),
            Some(Word::int(100))
        );

        // 2. SmallString / Rope equivalence
        let small_s = heap.alloc_rope_str("hello").expect("small str");
        let long_a = heap
            .alloc_rope_str("hello_world_0123456789_A")
            .expect("long a");
        let long_b = heap
            .alloc_rope_str("hello_world_0123456789_")
            .expect("long b");
        let tail = heap.alloc_rope_str("A").expect("tail");
        let concat = heap.rope_concat(long_b, tail).expect("concat");
        m = heap
            .pmap_insert(m, small_s, Word::int(7))
            .expect("ins small_s");
        m = heap
            .pmap_insert(m, long_a, Word::int(8))
            .expect("ins long_a");
        assert_eq!(
            heap.pmap_get(m, concat).expect("get concat"),
            Some(Word::int(8))
        );

        // 3. SmallBytes / Heap Bytes equivalence
        let bs_small = heap.alloc_bytes(b"abc").expect("small bytes");
        let bs_long1 = heap.alloc_bytes(b"0123456789012345678901234").expect("b1");
        let bs_long2 = heap.alloc_bytes(b"0123456789012345678901234").expect("b2");
        m = heap
            .pmap_insert(m, bs_small, Word::int(6))
            .expect("ins bs_small");
        m = heap
            .pmap_insert(m, bs_long1, Word::int(9))
            .expect("ins bs_long1");
        assert_eq!(
            heap.pmap_get(m, bs_long2).expect("get bs_long2"),
            Some(Word::int(9))
        );

        // 4. Sequence equivalence: Array == FlatI64 == PVecRoot == PamSeq, and FlatF64 == Array(f64)
        let arr_i = heap
            .alloc_array(&[Word::int(1), Word::int(2), Word::int(3)])
            .expect("arr_i");
        let flat_i = heap.alloc_flat_i64(&[1, 2, 3], 3).expect("flat_i");
        let pvec_i = heap
            .alloc_pvec(&[Word::int(1), Word::int(2), Word::int(3)])
            .expect("pvec_i");
        let pam_i = heap
            .alloc_pam_seq(&[Word::int(1), Word::int(2), Word::int(3)])
            .expect("pam_i");
        let arr_f = heap
            .alloc_array(&[Word::f64(1.5), Word::f64(-2.25)])
            .expect("arr_f");
        let flat_f = heap.alloc_flat_f64(&[1.5, -2.25], 2).expect("flat_f");

        let mut ms = heap.alloc_flat_map_empty().expect("ms");
        ms = heap
            .pmap_insert(ms, arr_i, Word::int(11))
            .expect("ins arr_i");
        assert_eq!(
            heap.pmap_get(ms, flat_i).expect("flat_i"),
            Some(Word::int(11))
        );
        assert_eq!(
            heap.pmap_get(ms, pvec_i).expect("pvec_i"),
            Some(Word::int(11))
        );
        assert_eq!(
            heap.pmap_get(ms, pam_i).expect("pam_i"),
            Some(Word::int(11))
        );
        ms = heap
            .pmap_insert(ms, arr_f, Word::int(12))
            .expect("ins arr_f");
        assert_eq!(
            heap.pmap_get(ms, flat_f).expect("flat_f"),
            Some(Word::int(12))
        );

        // 5. Tuple, Record, AtomPayload, Range, IntervalSet, PMap == FlatMap, PSet
        let tup = heap
            .alloc_tuple(&[Word::int(5), Word::bool(true)])
            .expect("tup");
        let tup2 = heap
            .alloc_tuple(&[Word::int(5), Word::bool(true)])
            .expect("tup2");
        let rec = heap
            .alloc_record(&[(1, Word::int(10)), (2, Word::int(20))])
            .expect("rec");
        let rec2 = heap
            .alloc_record(&[(1, Word::int(10)), (2, Word::int(20))])
            .expect("rec2");
        let ap = heap.alloc_atom_payload(7, Word::int(99)).expect("ap");
        let ap2 = heap.alloc_atom_payload(7, Word::int(99)).expect("ap2");
        let rng = heap.alloc_range(0, 10, 2, false).expect("rng");
        let rng2 = heap.alloc_range(0, 8, 2, true).expect("rng2");
        let rng_empty = heap.alloc_range(10, 0, 1, false).expect("rng_empty");
        let iset = heap.alloc_interval_set(&[(1, 3), (10, 12)]).expect("iset");
        let iset2 = heap.alloc_interval_set(&[(10, 12), (1, 3)]).expect("iset2");
        let pset = heap
            .alloc_pset(&[Word::int(3), Word::int(1)])
            .expect("pset");
        let pset2 = heap
            .alloc_pset(&[Word::int(1), Word::int(3)])
            .expect("pset2");
        let pmap_k = heap
            .alloc_pmap(&[(Word::int(1), Word::int(10)), (Word::int(2), Word::int(20))])
            .expect("pmap_k");
        let fmap_k = heap
            .alloc_flat_map(&[(Word::int(2), Word::int(20)), (Word::int(1), Word::int(10))])
            .expect("fmap_k");

        let mut mc = heap.alloc_flat_map_empty().expect("mc");
        mc = heap.pmap_insert(mc, tup, Word::int(1)).expect("tup");
        mc = heap.pmap_insert(mc, rec, Word::int(2)).expect("rec");
        mc = heap.pmap_insert(mc, ap, Word::int(3)).expect("ap");
        mc = heap.pmap_insert(mc, rng, Word::int(4)).expect("rng");
        mc = heap
            .pmap_insert(mc, rng_empty, Word::int(5))
            .expect("rng_empty");
        mc = heap.pmap_insert(mc, iset, Word::int(6)).expect("iset");
        mc = heap.pmap_insert(mc, pset, Word::int(7)).expect("pset");
        mc = heap.pmap_insert(mc, pmap_k, Word::int(8)).expect("pmap_k");

        assert_eq!(heap.pmap_get(mc, tup2).expect("tup2"), Some(Word::int(1)));
        assert_eq!(heap.pmap_get(mc, rec2).expect("rec2"), Some(Word::int(2)));
        assert_eq!(heap.pmap_get(mc, ap2).expect("ap2"), Some(Word::int(3)));
        assert_eq!(heap.pmap_get(mc, rng2).expect("rng2"), Some(Word::int(4)));
        assert_eq!(heap.pmap_get(mc, iset2).expect("iset2"), Some(Word::int(6)));
        assert_eq!(heap.pmap_get(mc, pset2).expect("pset2"), Some(Word::int(7)));
        assert_eq!(
            heap.pmap_get(mc, fmap_k).expect("fmap_k"),
            Some(Word::int(8))
        );

        // 6. Shared diamond DAG (depth 40 -> 2^40 paths) hashes linearly via memoization
        let mut dag = heap
            .alloc_tuple(&[Word::int(1), Word::int(2)])
            .expect("dag0");
        for _ in 0..40 {
            dag = heap.alloc_tuple(&[dag, dag]).expect("dag step");
        }
        let mut md = heap.alloc_flat_map_empty().expect("md");
        md = heap.pmap_insert(md, dag, Word::int(77)).expect("ins dag");
        assert_eq!(
            heap.pmap_get(md, dag).expect("get dag"),
            Some(Word::int(77))
        );

        // 7. Closure key is rejected fail-closed (both direct and nested)
        let clo = heap.alloc_closure(0x1000, 1, &[]).expect("clo");
        assert_eq!(
            heap.pmap_insert(md, clo, Word::int(1)).unwrap_err(),
            RtError::TagMismatch {
                expected: ObjTag::Tuple,
                actual: ObjTag::Closure,
            }
        );
        let nested_clo = heap.alloc_tuple(&[Word::int(1), clo]).expect("nested clo");
        assert_eq!(
            heap.pmap_insert(md, nested_clo, Word::int(1)).unwrap_err(),
            RtError::TagMismatch {
                expected: ObjTag::Tuple,
                actual: ObjTag::Closure,
            }
        );

        // 8. Nested compound DAG hashing covers shallow fallbacks, all compound tags, and shared leaves.
        let leaf = heap
            .alloc_rope_str("shared_leaf_rope_string_over_24_bytes")
            .expect("leaf");
        let inner = heap.alloc_tuple(&[leaf, leaf]).expect("inner");
        let rec_nested = heap
            .alloc_record(&[(1, inner), (2, Word::int(9))])
            .expect("rec_nested");
        let rec_nested2 = heap
            .alloc_record(&[(1, inner), (2, Word::int(9))])
            .expect("rec_nested2");
        let ap_nested = heap.alloc_atom_payload(5, inner).expect("ap_nested");
        let ap_nested2 = heap.alloc_atom_payload(5, inner).expect("ap_nested2");
        let arr_nested = heap
            .alloc_array(&[inner, Word::int(3)])
            .expect("arr_nested");
        let pvec_nested = heap
            .alloc_pvec(&[inner, Word::int(3)])
            .expect("pvec_nested");
        let pam_nested = heap
            .alloc_pam_seq(&[inner, Word::int(3)])
            .expect("pam_nested");
        let deep_tuple = heap
            .alloc_tuple(&[rec_nested, ap_nested, arr_nested, pmap_k, pset])
            .expect("deep_tuple");
        let deep_tuple2 = heap
            .alloc_tuple(&[rec_nested2, ap_nested2, pvec_nested, fmap_k, pset2])
            .expect("deep_tuple2");
        let deep_tuple3 = heap
            .alloc_tuple(&[rec_nested2, ap_nested2, pam_nested, fmap_k, pset2])
            .expect("deep_tuple3");
        let mut mn = heap.alloc_flat_map_empty().expect("mn");
        mn = heap
            .pmap_insert(mn, rec_nested, Word::int(10))
            .expect("ins rec_nested");
        mn = heap
            .pmap_insert(mn, ap_nested, Word::int(11))
            .expect("ins ap_nested");
        mn = heap
            .pmap_insert(mn, deep_tuple, Word::int(12))
            .expect("ins deep_tuple");
        assert_eq!(
            heap.pmap_get(mn, rec_nested2).expect("get rec_nested2"),
            Some(Word::int(10))
        );
        assert_eq!(
            heap.pmap_get(mn, ap_nested2).expect("get ap_nested2"),
            Some(Word::int(11))
        );
        assert_eq!(
            heap.pmap_get(mn, deep_tuple2).expect("get deep_tuple2"),
            Some(Word::int(12))
        );
        assert_eq!(
            heap.pmap_get(mn, deep_tuple3).expect("get deep_tuple3"),
            Some(Word::int(12))
        );
        // Shared leaf (`rc > 1`) inside nested DAG + shallow error propagation paths.
        heap.inc_rc(leaf).expect("inc leaf");
        let shared_leaf_dag = heap
            .alloc_tuple(&[inner, leaf, leaf])
            .expect("shared_leaf_dag");
        mn = heap
            .pmap_insert(mn, shared_leaf_dag, Word::int(13))
            .expect("ins shared_leaf_dag");
        assert_eq!(
            heap.pmap_get(mn, shared_leaf_dag)
                .expect("get shared_leaf_dag"),
            Some(Word::int(13))
        );
        let bad_arr = heap.alloc_array(&[clo]).expect("bad_arr");
        let bad_rec = heap.alloc_record(&[(1, clo)]).expect("bad_rec");
        let bad_ap = heap.alloc_atom_payload(9, clo).expect("bad_ap");
        assert!(heap.pmap_insert(mn, bad_arr, Word::int(1)).is_err());
        assert!(heap.pmap_insert(mn, bad_rec, Word::int(1)).is_err());
        assert!(heap.pmap_insert(mn, bad_ap, Word::int(1)).is_err());
        // Shared compound diamond DAG (`rc > 1`) + direct closure TagMismatch arm.
        heap.inc_rc(inner).expect("inc inner");
        let shared_cmp_dag = heap.alloc_tuple(&[inner, inner]).expect("shared_cmp_dag");
        mn = heap
            .pmap_insert(mn, shared_cmp_dag, Word::int(14))
            .expect("ins shared_cmp_dag");
        assert_eq!(
            heap.pmap_get(mn, shared_cmp_dag)
                .expect("get shared_cmp_dag"),
            Some(Word::int(14))
        );
        assert!(heap.pmap_insert(mn, clo, Word::int(1)).is_err());
    }
}
