//! Unit tests verifying minimal two's-complement BigInt byte encoding in [`super`].

use crate::heap::RtHeap;
use crate::word::Word;

use super::*;

#[test]
fn bigint_signed_bytes_le_matches_minimal_twos_complement_across_boundaries() {
    assert_eq!(bigint_signed_bytes_le(0, &[]), vec![0]);
    assert_eq!(bigint_signed_bytes_le(1, &[0x7f]), vec![0x7f]);
    assert_eq!(bigint_signed_bytes_le(1, &[0x80]), vec![0x80, 0x00]);
    assert_eq!(bigint_signed_bytes_le(-1, &[1]), vec![0xff]);
    assert_eq!(bigint_signed_bytes_le(-1, &[0x7f]), vec![0x81]);
    assert_eq!(bigint_signed_bytes_le(-1, &[0x80]), vec![0x80]);
    assert_eq!(bigint_signed_bytes_le(-1, &[0x81]), vec![0x7f, 0xff]);
    assert_eq!(bigint_signed_bytes_le(-1, &[0x0100]), vec![0x00, 0xff]);
    assert_eq!(bigint_signed_bytes_le(-1, &[0x8000]), vec![0x00, 0x80]);
    assert_eq!(
        bigint_signed_bytes_le(-1, &[0x8001]),
        vec![0xff, 0x7f, 0xff]
    );
    assert_eq!(
        bigint_signed_bytes_le(-1, &[0, 1]),
        vec![0, 0, 0, 0, 0, 0, 0, 0, 0xff]
    );

    // Non-heap words fail closed in heap-only entry points.
    let heap = RtHeap::new();
    let mut work = Vec::new();
    let mut results = Vec::new();
    assert!(enter_hash_heap_word(&heap, Word::int(0), &mut work, &mut results).is_err());
    assert!(collect_nested_pmap_paths(&heap, Word::int(0)).is_err());
}

#[test]
fn compute_keypath_shard_covers_scalars_and_zero_shard_count() {
    let heap = RtHeap::new();
    assert_eq!(
        compute_keypath_shard(&heap, Word::int(1), 1, 0).ok(),
        Some(0)
    );
    let scalars = [
        Word::unit(),
        Word::bool(true),
        Word::bool(false),
        Word::int(-99),
        Word::int(0),
        Word::f64(0.0),
        Word::f64(-0.0),
        Word::f64(f64::NAN),
        Word::atom(12),
    ];
    for w in scalars {
        assert!(compute_keypath_shard(&heap, w, 1, 16).is_ok());
    }
    assert!(compute_keypath_shard(&heap, Word::f64(0.0), 1, 64).is_ok());
    assert!(compute_keypath_shard(&heap, Word::int(7), 0, 16).is_ok());
    assert!(collect_keypath_entries(&heap, Word::int(7)).is_err());
    let mut heap = RtHeap::new();
    let s_sm = heap.alloc_rope_str("abc").ok().unwrap_or(Word::unit());
    let b_sm = heap.alloc_bytes(b"xy").ok().unwrap_or(Word::unit());
    let bi_p = heap
        .alloc_bigint(1, &[123_456])
        .ok()
        .unwrap_or(Word::unit());
    let bi_n = heap
        .alloc_bigint(-1, &[123_456])
        .ok()
        .unwrap_or(Word::unit());
    assert!(compute_keypath_shard(&heap, s_sm, 1, 32).is_ok());
    assert!(compute_keypath_shard(&heap, b_sm, 1, 32).is_ok());
    assert!(compute_keypath_shard(&heap, bi_p, 1, 32).is_ok());
    assert!(compute_keypath_shard(&heap, bi_n, 1, 32).is_ok());
    assert!(compute_keypath_shard(&heap, s_sm, 4, 32).is_ok());
    assert!(compute_keypath_shard(&heap, b_sm, 4, 32).is_ok());
    let fi = heap
        .alloc_flat_i64(&[10, 20, 30], 4)
        .ok()
        .unwrap_or(Word::unit());
    let ff = heap
        .alloc_flat_f64(&[1.5, 2.5], 4)
        .ok()
        .unwrap_or(Word::unit());
    let ls = heap
        .alloc_rope_str("long-heap-rope-string-over-14-bytes")
        .ok()
        .unwrap_or(Word::unit());
    let lb = heap
        .alloc_bytes(b"long-heap-bytes-over-14-bytes")
        .ok()
        .unwrap_or(Word::unit());
    assert!(compute_keypath_shard(&heap, fi, 2, 32).is_ok());
    assert!(compute_keypath_shard(&heap, ff, 2, 32).is_ok());
    assert!(compute_keypath_shard(&heap, ls, 1, 32).is_ok());
    assert!(compute_keypath_shard(&heap, lb, 1, 32).is_ok());
    assert!(compute_keypath_shard(&heap, fi, 0, 32).is_ok());
    assert!(compute_keypath_shard(&heap, ff, 0, 32).is_ok());
    assert_eq!(
        collect_keypath_entries(&heap, fi).ok().map(|v| v.len()),
        Some(3)
    );
    assert_eq!(
        collect_keypath_entries(&heap, ff).ok().map(|v| v.len()),
        Some(2)
    );
    let _ = collect_keypath_entries(&heap, ls);
    let _ = collect_keypath_entries(&heap, lb);
    for w in [
        fi,
        ff,
        ls,
        lb,
        bi_p,
        bi_n,
        s_sm,
        b_sm,
        Word::int(0),
        Word::bool(true),
    ] {
        assert_eq!(compute_keypath_shard(&heap, w, 1, 1).ok(), Some(0));
    }
}

#[test]
fn empty_half_open_i64_min_range_hashes_as_empty_not_singleton() {
    let mut heap = RtHeap::new();
    let r_min_empty = heap
        .alloc_range(i64::MIN, i64::MIN, 1, false)
        .expect("min..<min");
    let r_zero_empty = heap.alloc_range(0, 0, 1, false).expect("0..<0");
    let r_min_incl = heap
        .alloc_range(i64::MIN, i64::MIN, 1, true)
        .expect("min..=min");
    let h_min_empty = hash_word_kernel_compat(&heap, r_min_empty).expect("hash");
    let h_zero_empty = hash_word_kernel_compat(&heap, r_zero_empty).expect("hash");
    let h_min_incl = hash_word_kernel_compat(&heap, r_min_incl).expect("hash");
    assert_eq!(h_min_empty, h_zero_empty);
    assert_ne!(h_min_empty, h_min_incl);
    heap.release_live(r_min_empty);
    heap.release_live(r_zero_empty);
    heap.release_live(r_min_incl);
    assert_eq!(heap.live_objects(), 0);
}

#[test]
fn collect_nested_pmap_paths_handles_deep_nesting_linearly() {
    let mut heap = RtHeap::new();
    let mut cur = heap.alloc_pmap_empty().expect("empty");
    cur = heap
        .pmap_insert_inner(cur, Word::int(99), Word::int(1))
        .expect("leaf");
    for d in (0..64i64).rev() {
        let outer = heap.alloc_pmap_empty().expect("outer");
        let next = heap
            .pmap_insert_inner(outer, Word::int(d), cur)
            .expect("nest");
        heap.release_live(cur);
        cur = next;
    }
    let paths = collect_keypath_entries(&heap, cur).expect("paths");
    assert_eq!(paths.len(), 1);
    assert!(paths[0].starts_with("[0, 1, 2, "));
    assert!(paths[0].ends_with(", 63, 99]"));
    heap.release_live(cur);
    assert_eq!(heap.live_objects(), 0);
}

#[test]
fn collect_nested_pmap_paths_handles_empty_inner_map() {
    let mut heap = RtHeap::new();
    let empty_inner = heap.alloc_pmap_empty().expect("inner");
    let outer = heap.alloc_pmap_empty().expect("outer");
    let map = heap
        .pmap_insert_inner(outer, Word::int(5), empty_inner)
        .expect("insert");
    heap.release_live(empty_inner);
    let paths = collect_keypath_entries(&heap, map).expect("paths");
    assert_eq!(paths, vec!["[5]".to_string()]);
    heap.release_live(map);
    assert_eq!(heap.live_objects(), 0);
}

#[test]
fn keypath_shard_and_entries_cover_open_range_and_all_sequence_tags() {
    let mut heap = RtHeap::new();
    let open = heap.alloc_range_open(5, 1).expect("open");
    assert!(hash_word_kernel_compat(&heap, open).is_ok());
    assert!(collect_keypath_entries(&heap, open).is_err());

    let finite = heap.alloc_range(1, 3, 1, false).expect("finite");
    assert_eq!(
        collect_keypath_entries(&heap, finite).expect("finite entries"),
        vec!["[1]".to_string(), "[2]".to_string()]
    );

    let tup = heap
        .alloc_tuple_inner(&[Word::int(1), Word::int(2)])
        .expect("tup");
    let arr = heap
        .alloc_array_inner(&[Word::int(3), Word::int(4)])
        .expect("arr");
    let pvec = heap.build_pvec_from_slice(&[Word::int(5)]).expect("pvec");
    let pset = heap.alloc_pset_empty().expect("pset");
    let pset = heap
        .pset_insert_inner(pset, Word::int(6))
        .expect("pset ins");
    assert!(compute_keypath_shard(&heap, tup, 2, 8).is_ok());
    assert!(compute_keypath_shard(&heap, arr, 2, 8).is_ok());
    assert!(compute_keypath_shard(&heap, pvec, 1, 8).is_ok());
    assert_eq!(collect_keypath_entries(&heap, arr).expect("arr").len(), 2);
    assert_eq!(collect_keypath_entries(&heap, pvec).expect("pvec").len(), 1);
    assert_eq!(collect_keypath_entries(&heap, pset).expect("pset").len(), 1);

    for w in [open, finite, tup, arr, pvec, pset] {
        heap.release_live(w);
    }
    assert_eq!(heap.live_objects(), 0);
}
