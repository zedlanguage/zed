use super::*;

#[test]
fn shallow_fast_hash_matches_general_dag_hash_bit_for_bit() {
    let mut heap = RtHeap::new();
    let sm_s = Word::small_str("alpha").unwrap();
    let sm_b = Word::small_bytes(b"xyz").unwrap();
    let rope = heap
        .alloc_rope_str("0123456789abcdef_long_rope_key")
        .unwrap();
    let bytes = heap.alloc_bytes(b"0123456789abcdef_long_bytes").unwrap();
    let big = heap.alloc_bigint(-1, &[42, 7]).unwrap();
    let rng = heap.alloc_range(0, 12, 3, false).unwrap();
    let iset = heap.alloc_interval_set(&[(1, 4), (9, 12)]).unwrap();
    let fi = heap.alloc_flat_i64(&[10, -20, 30], 3).unwrap();
    let ff = heap.alloc_flat_f64(&[1.25, -0.5, f64::NAN], 3).unwrap();

    let tup_empty = heap.alloc_tuple_inner(&[]).unwrap();
    let tup_pair = heap
        .alloc_tuple_inner(&[Word::int(7), Word::int(-9)])
        .unwrap();
    let tup_leaves = heap
        .alloc_tuple_inner(&[sm_s, sm_b, rope, bytes, big, rng, iset, fi, ff])
        .unwrap();
    let arr_scalars = heap
        .alloc_array_inner(&[Word::int(10), Word::int(-20), Word::int(30)])
        .unwrap();
    let arr_floats = heap
        .alloc_array_inner(&[Word::f64(1.25), Word::f64(-0.5), Word::f64(f64::NAN)])
        .unwrap();
    let rec_flat = heap
        .alloc_record_inner(&[(1, Word::int(11)), (4, sm_s), (9, rope)])
        .unwrap();
    let ap_flat = heap.alloc_atom_payload_inner(17, tup_pair).unwrap();
    let ap_leaf = heap.alloc_atom_payload_inner(17, sm_s).unwrap();
    let rec_nested = heap
        .alloc_record_inner(&[(2, tup_pair), (5, Word::bool(true))])
        .unwrap();
    let arr_nested = heap.alloc_array_inner(&[tup_pair, rec_flat]).unwrap();

    // Shared diamond DAG (`rc > 1`) plus unique outer wrapper (`rc == 1`).
    let mut dag = heap
        .alloc_tuple_inner(&[Word::int(1), Word::int(2)])
        .unwrap();
    for _ in 0..12 {
        let next = heap.alloc_tuple_inner(&[dag, dag]).unwrap();
        heap.dec_rc_inner(dag).unwrap();
        dag = next;
    }

    assert_eq!(
        heap.fast_word_hash(fi).unwrap(),
        heap.fast_word_hash(arr_scalars).unwrap()
    );
    assert_eq!(
        heap.fast_word_hash(ff).unwrap(),
        heap.fast_word_hash(arr_floats).unwrap()
    );

    let compound_samples = [
        tup_empty,
        tup_pair,
        tup_leaves,
        arr_scalars,
        arr_floats,
        rec_flat,
        ap_leaf,
        ap_flat,
        rec_nested,
        arr_nested,
        dag,
    ];
    for sample in compound_samples {
        let fast = heap.fast_word_hash(sample).unwrap();
        let general = heap.hash_compound_dag_fast(sample).unwrap();
        assert_eq!(fast, general);
    }

    // Nested Closure inside shallow and deep tuples rejects identically on both paths.
    let clo = heap.alloc_closure_inner(0x2000, 1, &[]).unwrap();
    let bad_shallow = heap.alloc_tuple_inner(&[Word::int(1), clo]).unwrap();
    let bad_deep = heap.alloc_tuple_inner(&[tup_pair, clo]).unwrap();
    assert_eq!(
        heap.fast_word_hash(bad_shallow),
        heap.hash_compound_dag_fast(bad_shallow)
    );
    assert_eq!(
        heap.fast_word_hash(bad_deep),
        heap.hash_compound_dag_fast(bad_deep)
    );

    for w in [
        bad_deep,
        bad_shallow,
        clo,
        dag,
        arr_nested,
        rec_nested,
        ap_leaf,
        ap_flat,
        rec_flat,
        arr_floats,
        arr_scalars,
        tup_leaves,
        tup_pair,
        tup_empty,
        ff,
        fi,
        iset,
        rng,
        big,
        bytes,
        rope,
    ] {
        heap.dec_rc_inner(w).unwrap();
    }
    assert_eq!(heap.live_objects(), 0);
}

#[test]
fn probe_index_propagates_comparison_error_without_leaking_or_duplicating() {
    let mut heap = RtHeap::new();
    let fm = heap.alloc_flat_map_with_cap(8).unwrap();
    let probe_key = heap.alloc_tuple_inner(&[Word::int(77)]).unwrap();
    let hash = heap.fast_word_hash(probe_key).unwrap();
    let bad_slot_key = heap.alloc_closure_inner(0x4000, 1, &[]).unwrap();

    let (ptr, _, cap) = heap.flat_map_header(fm).unwrap();
    let idx = (hash as usize) & ((cap as usize) - 1);
    heap.retain_live(bad_slot_key);
    heap.flat_map_slots_mut_raw(ptr, cap as usize)[idx] = FlatMapSlot {
        hash,
        key: bad_slot_key,
        val: Word::int(10),
    };
    heap.set_header_len(ptr, 1);

    // 1. Lookup propagates `TagMismatch` instead of returning `Ok(None)`.
    assert!(matches!(
        heap.flat_map_get_inner(fm, probe_key),
        Err(RtError::TagMismatch {
            actual: ObjTag::Closure,
            ..
        })
    ));

    // 2. Remove propagates `TagMismatch` instead of returning `Ok((fm, None))`.
    assert!(matches!(
        heap.flat_map_remove_inner(fm, probe_key),
        Err(RtError::TagMismatch {
            actual: ObjTag::Closure,
            ..
        })
    ));

    // 3. `pmap_inc_or_insert` propagates `TagMismatch` instead of inserting a duplicate key.
    assert!(matches!(
        heap.pmap_inc_or_insert(fm, probe_key, 1),
        Err(RtError::TagMismatch {
            actual: ObjTag::Closure,
            ..
        })
    ));

    // 4. `flat_map_insert_inner` releases the speculative key/val retains on probe error.
    let heap_val = heap.alloc_tuple_inner(&[Word::int(99)]).unwrap();
    let key_rc_before = heap.refcount_inner(probe_key).unwrap();
    let val_rc_before = heap.refcount_inner(heap_val).unwrap();
    assert!(matches!(
        heap.flat_map_insert_inner(fm, probe_key, heap_val),
        Err(RtError::TagMismatch {
            actual: ObjTag::Closure,
            ..
        })
    ));
    assert_eq!(heap.refcount_inner(probe_key).unwrap(), key_rc_before);
    assert_eq!(heap.refcount_inner(heap_val).unwrap(), val_rc_before);
    assert_eq!(heap.flat_map_len_inner(fm).unwrap(), 1);

    // Clean teardown.
    for w in [heap_val, bad_slot_key, probe_key, fm] {
        heap.dec_rc_inner(w).unwrap();
    }
    assert_eq!(heap.live_objects(), 0);
}

#[test]
fn flat_map_kth_selection_matches_sorted_order_and_propagates_errors() {
    let mut heap = RtHeap::new();
    let mut fm = heap.alloc_flat_map_empty().unwrap();
    assert!(matches!(
        heap.flat_map_kth_inner(fm, 0),
        Err(RtError::OutOfBounds { index: 0, len: 0 })
    ));

    // Non-scalar keys exercise `cmp_words_inner` inside `select_kth_kv_checked`.
    let names = ["delta", "alpha", "charlie", "echo", "bravo", "foxtrot"];
    for (i, s) in names.iter().enumerate() {
        let k = heap
            .alloc_rope_str(&format!("{s}_long_heap_rope_key"))
            .unwrap();
        fm = heap
            .flat_map_insert_inner(fm, k, Word::int(i as i64))
            .unwrap();
        heap.dec_rc_inner(k).unwrap();
    }
    let sorted = heap.flat_map_entries_sorted_inner(fm).unwrap();
    for (rank, &expected) in sorted.iter().enumerate() {
        assert_eq!(heap.flat_map_kth_inner(fm, rank as u64).unwrap(), expected);
    }
    assert!(matches!(
        heap.flat_map_kth_inner(fm, names.len() as u64),
        Err(RtError::OutOfBounds { index: 6, len: 6 })
    ));
    assert!(heap.flat_map_kth_inner(fm, u64::MAX).is_err());

    // Direct `select_kth_kv_checked` out-of-bounds and unorderable-key error propagation.
    let mut empty_slice: [(Word, Word); 0] = [];
    assert!(select_kth_kv_checked(&heap, &mut empty_slice, 0).is_err());
    let clo = heap.alloc_closure_inner(0x5000, 1, &[]).unwrap();
    let mut bad_entries = [
        (Word::int(1), Word::int(10)),
        (clo, Word::int(20)),
        (Word::int(3), Word::int(30)),
    ];
    assert!(select_kth_kv_checked(&heap, &mut bad_entries, 1).is_err());

    heap.dec_rc_inner(clo).unwrap();
    heap.dec_rc_inner(fm).unwrap();
    assert_eq!(heap.live_objects(), 0);
}
