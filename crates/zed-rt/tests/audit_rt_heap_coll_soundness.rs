//! Pre-v0.0.1 soundness, Perceus RC, UTF-8, NaN, OOM, and coverage audit tests for `zed-rt` Slice A.

use std::cmp::Ordering;
use std::error::Error;

use zed_rt::memo::{FactHasher, MemoError};
use zed_rt::patch::{
    EditRank, HeapEditOp, HeapKeyedEdit, HeapUpdateOutcome, PatchAtoms, PatchError,
    patch_pmap_owned,
};
use zed_rt::{CanonF64, OwnedWord, RtError, RtHeap, Word, ZBatch, ZEntry, ZFloatTree};

type TestRes = Result<(), Box<dyn Error>>;

/// Covers `heap_coll.rs` `FlatMap` atomic RC promotion and teardown.
#[test]
#[expect(unsafe_code, reason = "raw RtHeap audit")]
fn audit_flat_map_atomic_promotion_and_teardown() -> TestRes {
    let mut heap = RtHeap::new();
    let mut fm = heap.alloc_flat_map_empty()?;
    let mut keys = Vec::new();
    let mut vals = Vec::new();
    for i in 0..12_u32 {
        let k = heap.alloc_rope_str(&format!("flat-map-heap-key-{i:04}-payload"))?;
        let v = heap.alloc_rope_str(&format!("flat-map-heap-val-{i:04}-payload"))?;
        keys.push(k);
        vals.push(v);
        // SAFETY: `fm`, `k`, `v` are live words allocated on `heap`.
        unsafe {
            fm = heap.pmap_insert(fm, k, v)?;
        }
    }
    // SAFETY: releasing our local key/val handles leaves only FlatMap slots owning them.
    unsafe {
        for w in keys.into_iter().chain(vals) {
            heap.dec_rc(w)?;
        }
        heap.promote_rc_atomic(fm)?;
        assert!(heap.is_atomic_rc(fm)?);
        heap.inc_rc_atomic(fm)?;
        heap.dec_rc_atomic(fm)?;
        heap.dec_rc_atomic(fm)?;
    }
    assert_eq!((heap.live_objects(), heap.stats().live_bytes), (0, 0));
    Ok(())
}

/// Covers `memo/word_hash.rs` across all value variants, DAG caching, and error paths.
#[test]
#[expect(unsafe_code, reason = "raw RtHeap audit")]
fn audit_memo_word_hash_all_variants_and_extensional_parity() -> TestRes {
    let mut heap = RtHeap::new();
    let raw_bytes: Vec<u8> = (0..48_u8).collect();
    let bytes_owned = heap.alloc_bytes_owned(&raw_bytes)?;
    let d_bytes = FactHasher::hash_word(&heap, bytes_owned.as_ref(&heap)?)?;
    let sub_buf = heap.alloc_bytes_owned(&raw_bytes[8..36])?;
    let d_sub_buf = FactHasher::hash_word(&heap, sub_buf.as_ref(&heap)?)?;
    // SAFETY: `bytes_owned` is a live `BytesBuf` owned by `heap`; wrap returned slice in `OwnedWord`.
    let sliced_owned = unsafe {
        let raw = heap.bytes_slice(bytes_owned.as_raw_word(), 8, 36)?;
        OwnedWord::from_raw_word(&heap, raw)?
    };
    let d_sliced = FactHasher::hash_word(&heap, sliced_owned.as_ref(&heap)?)?;
    assert_eq!(d_sliced, d_sub_buf);
    assert_ne!(d_bytes, d_sub_buf);
    for w in [sliced_owned, sub_buf, bytes_owned] {
        heap.release(w)?;
    }
    let iv1 = heap.alloc_interval_set_owned(&[(1, 5), (10, 20), (15, 25)])?;
    let iv2 = heap.alloc_interval_set_owned(&[(1, 5), (10, 25)])?;
    assert_eq!(
        FactHasher::hash_word(&heap, iv1.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, iv2.as_ref(&heap)?)?
    );
    heap.release(iv1)?;
    heap.release(iv2)?;
    let (ints, flts) = ([1_i64, -2, 3, 42], [1.5_f64, -0.0, 0.0, f64::NAN]);
    let int_owned: Vec<OwnedWord> = ints.into_iter().map(OwnedWord::int).collect();
    let flt_owned: Vec<OwnedWord> = flts.into_iter().map(OwnedWord::f64).collect();
    let (int_refs, flt_refs): (Vec<_>, Vec<_>) =
        (int_owned.iter().collect(), flt_owned.iter().collect());
    // SAFETY: fresh owned `FlatI64`/`FlatF64` words on `heap`.
    let (flat_i, flat_f) = unsafe {
        let ri = heap.alloc_flat_i64(&ints, 4)?;
        let rf = heap.alloc_flat_f64(&flts, 4)?;
        (
            OwnedWord::from_raw_word(&heap, ri)?,
            OwnedWord::from_raw_word(&heap, rf)?,
        )
    };
    let pvec_i = heap.alloc_pvec_owned(&int_refs)?;
    let pvec_f = heap.alloc_pvec_owned(&flt_refs)?;
    let hw = |w: &OwnedWord| -> Result<_, Box<dyn Error>> {
        Ok(FactHasher::hash_word(&heap, w.as_ref(&heap)?)?)
    };
    assert_eq!(hw(&flat_i)?, hw(&pvec_i)?);
    assert_eq!(hw(&flat_f)?, hw(&pvec_f)?);
    let dag = heap.alloc_tuple_owned(&[&pvec_i, &pvec_i])?;
    let _ = FactHasher::hash_word(&heap, dag.as_ref(&heap)?)?;
    heap.release(dag)?;
    for w in [flat_i, flat_f, pvec_i, pvec_f] {
        heap.release(w)?;
    }
    let clo = heap.alloc_closure_owned(0x1000, 1, &[])?;
    assert!(matches!(
        FactHasher::hash_word(&heap, clo.as_ref(&heap)?),
        Err(MemoError::ClosureNotHashable)
    ));
    heap.release(clo)?;
    // SAFETY: non-empty `PMap` stores its root `PMapNode` `Word` at offset +24 past `RcHeader`.
    unsafe {
        let e = heap.alloc_pmap_empty()?;
        let m = heap.pmap_insert(e, Word::int(1), Word::int(2))?;
        let node = *((m.payload() as usize + 24) as *const Word);
        heap.inc_rc(node)?;
        let node_owned = OwnedWord::from_raw_word(&heap, node)?;
        let r = FactHasher::hash_word(&heap, node_owned.as_ref(&heap)?);
        assert!(matches!(
            r,
            Err(MemoError::Heap(RtError::TagMismatch { .. }))
        ));
        heap.release(node_owned)?;
        heap.dec_rc(m)?;
        let bad_raw = heap.alloc_tuple(&[Word::from_raw_parts(99, 0)])?;
        let bad_t = OwnedWord::from_raw_word(&heap, bad_raw)?;
        let r2 = FactHasher::hash_word(&heap, bad_t.as_ref(&heap)?);
        assert!(matches!(
            r2,
            Err(MemoError::Heap(RtError::NotHeapPtr { tag: 99 }))
        ));
        heap.release(bad_t)?;
    }
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

/// Covers every `Err` branch in `owned_inspect.rs` for wrong-tag and foreign-heap `WordRef`s.
#[test]
fn audit_owned_inspect_wrong_tag_and_cross_heap_guards() -> TestRes {
    let (mut ha, mut hb) = (RtHeap::new(), RtHeap::new());
    let rope_a = ha.alloc_rope_str_owned("long-rope-string-on-heap-a-for-inspect")?;
    let seven = OwnedWord::int(7);
    let tup_a = ha.alloc_tuple_owned(&[&seven])?;
    let rope_b = hb.alloc_rope_str_owned("long-rope-string-on-heap-b-for-inspect")?;
    let (ra, ta, rb) = (rope_a.as_ref(&ha)?, tup_a.as_ref(&ha)?, rope_b.as_ref(&hb)?);
    for r in [ra, rb] {
        assert!(
            ha.inspect_tuple_items(r).is_err()
                && ha.inspect_array_items(r).is_err()
                && ha.inspect_flat_items(r).is_err()
                && ha.inspect_flat_i64_slice(r).is_err()
                && ha.inspect_flat_f64_slice(r).is_err()
                && ha.inspect_pvec_items(r).is_err()
                && ha.inspect_pam_seq_items(r).is_err()
                && ha.inspect_bytes(r).is_err()
                && ha.inspect_record_fields(r).is_err()
                && ha.inspect_pmap_entries(r).is_err()
                && ha.inspect_pset_items(r).is_err()
                && ha.inspect_atom_payload(r).is_err()
                && ha.inspect_closure_parts(r).is_err()
                && ha.inspect_bigint(r).is_err()
                && ha.inspect_range(r).is_err()
                && ha.inspect_interval_set(r).is_err()
        );
    }
    assert!(ha.inspect_rope_to_string(ta).is_err() && ha.inspect_header(rb).is_err());
    assert!(ha.inspect_rope_to_string(rb).is_err() && ha.inspect_cmp_words(ra, rb).is_err());
    assert!(ha.inspect_words_eq(rb, ra).is_err());
    ha.release(rope_a)?;
    ha.release(tup_a)?;
    hb.release(rope_b)?;
    assert_eq!(ha.live_objects() + hb.live_objects(), 0);
    Ok(())
}

/// Covers `patch/heap_fold.rs` via one `HeapUpdateFn` covering 100% of `fold_heap_edits`.
#[test]
fn audit_patch_heap_fold_paths() -> TestRes {
    use std::cell::RefCell;
    use zed_rt::patch::HeapUpdateFn;
    #[derive(Clone, Copy)]
    struct AllPaths<'a>(&'a RefCell<RtHeap>, u8);
    impl HeapUpdateFn for AllPaths<'_> {
        fn apply_heap_update(&self, _: &mut RtHeap, old: &OwnedWord) -> Result<OwnedWord, RtError> {
            match self.1 {
                0 => Ok(OwnedWord::int(old.as_int().unwrap_or(0) + 1)),
                1 => Ok(OwnedWord::atom(PatchAtoms::canonical().exists)),
                2 | 3 => self
                    .0
                    .borrow_mut()
                    .alloc_rope_str_owned("foreign-heap-word-patch"),
                _ => Err(RtError::OutOfMemory { bytes: 64 }),
            }
        }
        fn on_rejected_output(&self, rej: OwnedWord) -> Option<OwnedWord> {
            if self.1 == 3 {
                let _ = self.0.borrow_mut().release(rej);
                None
            } else {
                Some(rej)
            }
        }
    }
    let mut heap = RtHeap::new();
    let (other, atoms) = (RefCell::new(RtHeap::new()), PatchAtoms::canonical());
    let [k1, k2, k3, k4] = [1, 2, 3, 4].map(OwnedWord::int);
    let [v1, v2] = [10, 20].map(OwnedWord::int);
    let fw = OwnedWord::atom(atoms.missing);
    let base = heap.alloc_pmap_owned(&[(&k1, &v1), (&k2, &fw)])?;
    let mk = |m: u8| AllPaths(&other, m);
    let ed = |key, r, op| HeapKeyedEdit {
        key,
        rank: EditRank(r),
        op,
    };
    let edits = [
        ed(&k1, 0, HeapEditOp::Update(mk(0))),
        ed(&k1, 1, HeapEditOp::Insert(&v2)),
        ed(&k1, 2, HeapEditOp::Insert(&v2)),
        ed(&k1, 3, HeapEditOp::Delete),
        ed(&k1, 4, HeapEditOp::Update(mk(0))),
        ed(&k1, 5, HeapEditOp::Set(&v1)),
        ed(&k1, 6, HeapEditOp::Update(mk(1))),
        ed(&k2, 0, HeapEditOp::Delete),
        ed(&k3, 0, HeapEditOp::Insert(&v1)),
        ed(&k3, 1, HeapEditOp::Delete),
        ed(&k3, 2, HeapEditOp::Delete),
        ed(&k4, 0, HeapEditOp::Update(mk(0))),
    ];
    let out = patch_pmap_owned(&mut heap, &base, &edits, atoms)?;
    assert_eq!(heap.inspect_pmap_entries(out.as_ref(&heap)?)?.len(), 4);
    heap.release(out)?;
    if let Err(PatchError::ForeignOutput { rejected, .. }) = patch_pmap_owned(
        &mut heap,
        &base,
        &[ed(&k1, 0, HeapEditOp::Update(mk(2)))],
        atoms,
    ) {
        other.borrow_mut().release(rejected)?;
    } else {
        return Err("expected ForeignOutput".into());
    }
    for mode in [3_u8, 4] {
        let e = [ed(&k1, 0, HeapEditOp::Update(mk(mode)))];
        assert!(matches!(
            patch_pmap_owned(&mut heap, &base, &e, atoms),
            Err(PatchError::Rt(_))
        ));
    }
    let dv = HeapUpdateOutcome::Value(OwnedWord::int(5));
    let df = HeapUpdateOutcome::FailureAtom(atoms.missing);
    assert!(format!("{dv:?} {df:?}").contains("FailureAtom"));
    heap.release(base)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

/// Covers `pmap_balance.rs` shared right-sibling removal and OOM rollback.
#[test]
#[expect(unsafe_code, reason = "raw RtHeap audit")]
fn audit_pmap_balance_shared_pop_min_and_oom_rollback() -> TestRes {
    let mut heap = RtHeap::new();
    let mut m = heap.alloc_pmap_empty()?;
    // SAFETY: all keys/vals are immediate integers on `heap`.
    unsafe {
        for k in [50_i64, 25, 75, 10, 35, 60, 90, 55, 65, 80, 95] {
            m = heap.pmap_insert(m, Word::int(k), Word::int(k * 10))?;
        }
        heap.inc_rc(m)?;
        let snap = m;
        m = heap.pmap_insert(m, Word::int(5), Word::int(50))?;
        let (m2, removed) = heap.pmap_remove(m, Word::int(50))?;
        assert_eq!(removed, Some(Word::int(500)));
        assert_eq!(heap.pmap_get(snap, Word::int(50))?, Some(Word::int(500)));
        assert_eq!(heap.pmap_get(m2, Word::int(50))?, None);
        heap.dec_rc(m2)?;
        heap.dec_rc(snap)?;
    }
    assert_eq!(heap.live_objects(), 0);
    let patterns: &[&[i64]] = &[
        &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
        &[12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1],
        &[10, 2, 8, 4, 6, 12, 1, 11, 3, 9, 5, 7],
    ];
    let mut saw_oom = false;
    for limit in (64_u64..=2_048).step_by(48) {
        for pat in patterns {
            let mut h = RtHeap::with_memory_limit(limit);
            let Ok(mut root) = h.alloc_pmap_empty() else {
                saw_oom = true;
                continue;
            };
            let mut snaps = Vec::new();
            // SAFETY: `root` and `snaps` belong to `h`.
            unsafe {
                for &k in *pat {
                    if h.inc_rc(root).is_ok() {
                        snaps.push(root);
                    }
                    match h.pmap_insert(root, Word::int(k), Word::int(k)) {
                        Ok(next) => root = next,
                        Err(RtError::OutOfMemory { .. }) => {
                            saw_oom = true;
                            break;
                        }
                        Err(e) => return Err(e.into()),
                    }
                }
                if let Some(&s) = snaps.last() {
                    for res in [h.pmap_union(root, s), h.pmap_diff(root, s)] {
                        match res {
                            Ok(w) => h.dec_rc(w)?,
                            Err(RtError::OutOfMemory { .. }) => saw_oom = true,
                            Err(e) => return Err(e.into()),
                        }
                    }
                }
                for &k in *pat {
                    match h.pmap_remove(root, Word::int(k)) {
                        Ok((next, val)) => {
                            root = next;
                            if let Some(v) = val {
                                h.dec_rc(v)?;
                            }
                        }
                        Err(RtError::OutOfMemory { .. }) => {
                            saw_oom = true;
                            break;
                        }
                        Err(e) => return Err(e.into()),
                    }
                }
                h.dec_rc(root)?;
                for s in snaps {
                    h.dec_rc(s)?;
                }
            }
            assert_eq!(h.live_objects(), 0, "leak at budget limit={limit}");
        }
    }
    assert!(saw_oom, "budget sweep must trigger OutOfMemory paths");
    Ok(())
}

/// Verifies iterative O(1)-stack drop on a 20,000-deep tuple chain.
#[test]
#[expect(unsafe_code, reason = "raw RtHeap audit")]
fn audit_deep_20k_iterative_drop_zero_stack_overflow() -> TestRes {
    let mut heap = RtHeap::new();
    let mut cur = Word::int(0);
    // SAFETY: every intermediate tuple is uniquely owned and consumed by its parent.
    unsafe {
        for i in 1..=20_000_i64 {
            let next = heap.alloc_tuple(&[cur, Word::int(i)])?;
            heap.dec_rc(cur)?;
            cur = next;
        }
        assert_eq!(heap.live_objects(), 20_000);
        heap.dec_rc(cur)?;
    }
    assert_eq!((heap.live_objects(), heap.stats().live_bytes), (0, 0));
    Ok(())
}

/// Verifies Perceus `rc == 1` in-place reuse vs `rc >= 2` CoW isolation on `FlatVec`.
#[test]
#[expect(unsafe_code, reason = "raw RtHeap audit")]
fn audit_perceus_reuse_vs_cow_isolation() -> TestRes {
    let mut heap = RtHeap::new();
    // SAFETY: all words are immediate ints owned by `heap`.
    unsafe {
        let mut flat = heap.alloc_flat_i64(&[1, 2, 3, 4], 8)?;
        let reuses_before = heap.stats().total_reuses;
        let allocs_before = heap.stats().total_allocs;
        flat = heap.flat_push(flat, Word::int(5))?;
        flat = heap.flat_set(flat, 0, Word::int(99))?;
        assert!(heap.stats().total_reuses >= reuses_before + 2);
        assert_eq!(heap.stats().total_allocs, allocs_before);
        heap.inc_rc(flat)?;
        let shared = flat;
        let updated = heap.flat_set(flat, 0, Word::int(777))?;
        assert_eq!(heap.flat_get(shared, 0)?, Word::int(99));
        assert_eq!(heap.flat_get(updated, 0)?, Word::int(777));
        heap.dec_rc(shared)?;
        heap.dec_rc(updated)?;
    }
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

/// Verifies UTF-8 char-boundary safety in `Rope` and `SmallString`.
#[test]
#[expect(unsafe_code, reason = "raw RtHeap audit")]
fn audit_rope_and_small_str_utf8_boundaries() -> TestRes {
    let mut heap = RtHeap::new();
    let small = heap.alloc_rope_str("a🚀b")?;
    assert!(small.is_small_str());
    // SAFETY: `small` is an inline SmallString word.
    unsafe {
        assert_eq!(heap.rope_byte_len(small)?, 6);
        assert_eq!(heap.rope_char_len(small)?, 3);
        assert_eq!(heap.rope_char_at(small, 1)?, '🚀');
        for bad in [2_u64, 3, 4] {
            assert!(matches!(
                heap.rope_split_byte(small, bad),
                Err(RtError::InvalidUtf8 { .. })
            ));
        }
        let (l, r) = heap.rope_split_byte(small, 5)?;
        assert_eq!(heap.rope_to_string(l)?, "a🚀");
        assert_eq!(heap.rope_to_string(r)?, "b");
    }
    let unit = "日本語🚀";
    let big_str = unit.repeat(120);
    let rope = heap.alloc_rope_str(&big_str)?;
    // SAFETY: `rope` is a live Rope allocated on `heap`.
    unsafe {
        assert_eq!(heap.rope_byte_len(rope)?, big_str.len() as u64);
        assert_eq!(heap.rope_char_len(rope)?, 480);
        for bad in [1_u64, 1025] {
            assert!(matches!(
                heap.rope_split_byte(rope, bad),
                Err(RtError::InvalidUtf8 { .. })
            ));
        }
        let (rl, rr) = heap.rope_split_byte(rope, 1040)?;
        assert_eq!(heap.rope_to_string(rl)?, &big_str[..1040]);
        assert_eq!(heap.rope_to_string(rr)?, &big_str[1040..]);
        heap.dec_rc(rl)?;
        heap.dec_rc(rr)?;
        heap.dec_rc(rope)?;
    }
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

/// Verifies canonical NaN and `-0.0 < +0.0` total-order stability.
#[test]
#[expect(unsafe_code, reason = "raw RtHeap audit")]
fn audit_nan_and_signed_zero_total_order_stability() -> TestRes {
    let nan1 = f64::from_bits(0x7ff8_0000_0000_0001);
    let nan2 = f64::from_bits(0xfff8_0000_0000_0042);
    let (neg_zero, pos_zero) = (-0.0_f64, 0.0_f64);
    assert_eq!(CanonF64::new(nan1), CanonF64::new(nan2));
    assert_eq!(
        CanonF64::new(neg_zero).cmp(&CanonF64::new(pos_zero)),
        Ordering::Less
    );
    let batch = ZBatch::from_unsorted(vec![
        ZEntry::new(CanonF64::new(nan1), 1_i64, 2),
        ZEntry::new(CanonF64::new(nan2), 1_i64, 3),
        ZEntry::new(CanonF64::new(pos_zero), 1_i64, 1),
        ZEntry::new(CanonF64::new(neg_zero), 1_i64, 1),
    ])?;
    assert_eq!(batch.len(), 3);
    assert_eq!(batch.entries()[0].key, CanonF64::new(neg_zero));
    assert_eq!(batch.entries()[1].key, CanonF64::new(pos_zero));
    assert_eq!(batch.entries()[2].weight, 5);
    let mut ft: ZFloatTree<i64> = ZFloatTree::new();
    let (c10, c15) = (CanonF64::new(10.0), CanonF64::new(15.0));
    let d1 = ZBatch::from_unsorted(vec![
        ZEntry::new(1_i64, c10, 1),
        ZEntry::new(2, CanonF64::new(nan1), 1),
    ])?;
    let d2 = ZBatch::from_unsorted(vec![
        ZEntry::new(1_i64, c10, -1),
        ZEntry::new(1, c15, 1),
        ZEntry::new(2, CanonF64::new(nan2), -1),
    ])?;
    ft.apply_delta(&d1)?;
    ft.apply_delta(&d2)?;
    assert_eq!(ft.get(&1), Some(CanonF64::new(15.0)));
    assert_eq!(ft.get(&2), None);
    let mut heap = RtHeap::new();
    let mut m = heap.alloc_pmap_empty()?;
    // SAFETY: scalar f64/int keys and values on `heap`.
    unsafe {
        m = heap.pmap_insert(m, Word::f64(nan1), Word::int(1))?;
        m = heap.pmap_insert(m, Word::f64(nan2), Word::int(2))?;
        m = heap.pmap_insert(m, Word::f64(pos_zero), Word::int(3))?;
        m = heap.pmap_insert(m, Word::f64(neg_zero), Word::int(4))?;
        assert_eq!(heap.pmap_len(m)?, 3);
        assert_eq!(heap.pmap_get(m, Word::f64(f64::NAN))?, Some(Word::int(2)));
        assert_eq!(heap.pmap_get(m, Word::f64(neg_zero))?, Some(Word::int(4)));
        assert_eq!(heap.pmap_get(m, Word::f64(pos_zero))?, Some(Word::int(3)));
        heap.dec_rc(m)?;
    }
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}
