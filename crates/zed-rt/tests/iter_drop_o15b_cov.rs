//! Integration coverage tests for Wave O15-B shallow 2-tuple fast drop and recycling.

use std::sync::atomic::{AtomicU64, Ordering};

use zed_rt::{
    CYCLIC_TAG_COUNT, IntrusiveDropQueue, ObjTag, OwnedWord, RC_ATOMIC_BIT, RcHeader, RtError,
    RtHeap, Word, layout_on_cycle, tag,
};

#[test]
fn shallow_tuple2_fast_drop_covers_scalar_shared_same_and_unique_children()
-> Result<(), Box<dyn std::error::Error>> {
    let mut h = RtHeap::new();
    let t_sc = h.alloc_tuple_owned(&[&OwnedWord::int(1), &OwnedWord::int(2)])?;
    h.release(t_sc)?;
    let a = h.alloc_tuple_owned(&[&OwnedWord::int(3)])?;
    let b = h.alloc_tuple_owned(&[&OwnedWord::int(4)])?;
    let t_sh = h.alloc_tuple_owned(&[&a, &b])?;
    h.release(t_sh)?;
    let t_same = h.alloc_tuple_owned(&[&a, &a])?;
    h.release(t_same)?;
    h.release(b)?;
    let t_u = h.alloc_tuple_owned(&[&a, &OwnedWord::int(9)])?;
    h.release(a)?;
    h.release(t_u)?;
    assert_eq!(h.live_objects(), 0);
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises shallow 2-tuple fast drop fallbacks across shared, same, and atomic children"
)]
fn shallow_tuple2_fast_drop_covers_all_fallback_and_atomic_branches() -> Result<(), RtError> {
    let mut heap = RtHeap::new();
    // SAFETY: All Words belong to `heap` and every reference count operation is balanced.
    unsafe {
        let arr = heap.alloc_array(&[Word::int(1), Word::int(2)])?;
        let t1 = heap.alloc_tuple(&[Word::int(1)])?;
        let t3 = heap.alloc_tuple(&[Word::int(1), Word::int(2), Word::int(3)])?;
        heap.dec_rc(arr)?;
        heap.dec_rc(t1)?;
        heap.dec_rc(t3)?;

        let t_shared = heap.alloc_tuple(&[Word::int(10), Word::int(20)])?;
        heap.inc_rc(t_shared)?;
        heap.dec_rc(t_shared)?;
        heap.dec_rc(t_shared)?;

        let a = heap.alloc_tuple(&[Word::int(3)])?;
        let b = heap.alloc_tuple(&[Word::int(4)])?;
        let t_l = heap.alloc_tuple(&[a, Word::int(0)])?;
        let t_r = heap.alloc_tuple(&[Word::int(0), b])?;
        heap.dec_rc(t_l)?;
        heap.dec_rc(t_r)?;
        let u1 = heap.alloc_tuple(&[Word::int(5)])?;
        let t_u1 = heap.alloc_tuple(&[Word::int(0), u1])?;
        heap.dec_rc(u1)?;
        heap.dec_rc(t_u1)?;

        let dup_c = heap.alloc_tuple(&[Word::int(6)])?;
        let t_same2 = heap.alloc_tuple(&[dup_c, dup_c])?;
        heap.dec_rc(dup_c)?;
        heap.dec_rc(t_same2)?;

        let at0 = heap.alloc_tuple(&[Word::int(7)])?;
        let at1 = heap.alloc_tuple(&[Word::int(8)])?;
        heap.promote_rc_atomic(at0)?;
        heap.promote_rc_atomic(at1)?;
        let t_at0 = heap.alloc_tuple(&[at0, Word::int(0)])?;
        let t_at1 = heap.alloc_tuple(&[Word::int(0), at1])?;
        heap.dec_rc(t_at0)?;
        heap.dec_rc(t_at1)?;
        heap.dec_rc(at0)?;
        heap.dec_rc(at1)?;
        heap.dec_rc(a)?;
        heap.dec_rc(b)?;
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises reuse child release, dead-link error drain, atomic telemetry, and slab recycle"
)]
fn shallow_tuple2_reuse_dead_links_and_slab_recycle_edges() -> Result<(), RtError> {
    let mut heap = RtHeap::new();
    // SAFETY: All Words belong to `heap` and every reference count operation is balanced.
    unsafe {
        // Cover `release_reused_child` shared-child skip (`rc > 1`) & cyclic child (`BytesSlice`).
        let shared_c = heap.alloc_tuple(&[Word::int(42)])?;
        let t_re1 = heap.alloc_tuple(&[shared_c])?;
        let ap1 = heap.atom_payload_or_reuse(t_re1, 7, Word::int(1))?;
        heap.dec_rc(ap1)?;
        heap.dec_rc(shared_c)?;

        let leaf_bytes = heap.alloc_bytes(&[9u8; 32])?;
        let t_re2 = heap.alloc_tuple(&[leaf_bytes])?;
        heap.dec_rc(leaf_bytes)?;
        let ap2 = heap.atom_payload_or_reuse(t_re2, 8, Word::int(2))?;
        heap.dec_rc(ap2)?;

        // Cover `drain_local_dead_links` when an error occurs after a same-kind dead child is queued.
        let bad_hdr = Box::new(RcHeader {
            refcount: AtomicU64::new(1),
            tag: ObjTag::Tuple,
            aux: 0,
            flags: 0,
            len: 0,
            cap: 0,
            reserved: 0,
        });
        let bad_w = Word::from_raw_parts(tag::HEAP_PTR, (&*bad_hdr as *const RcHeader) as u64);
        let live_child = heap.alloc_tuple(&[Word::int(11)])?;
        let outer = heap.alloc_tuple(&[live_child, bad_w])?;
        heap.dec_rc(live_child)?;
        bad_hdr.refcount.store(0, Ordering::Relaxed);
        assert!(matches!(heap.dec_rc(outer), Err(RtError::RefCount { .. })));

        // Also cover atomic drop telemetry on a scalar and an atomic 2-tuple, plus non-shallow 2-tuple drop.
        let scalar_tel = heap.dec_rc_atomic_with_telemetry(Word::int(7))?;
        assert_eq!(scalar_tel.freed_objects, 0);
        let at_t2 = heap.alloc_tuple(&[Word::int(1), Word::int(2)])?;
        heap.promote_rc_atomic(at_t2)?;
        let at_tel = heap.dec_rc_atomic_with_telemetry(at_t2)?;
        assert_eq!(at_tel.freed_objects, 1);
        let nested_u = heap.alloc_tuple(&[Word::int(5), Word::int(6)])?;
        let wrap_u = heap.alloc_tuple(&[nested_u, Word::int(0)])?;
        heap.dec_rc(nested_u)?;
        let mut tel = heap.dec_rc_with_telemetry(wrap_u)?;
        assert!(tel.freed_objects >= 2);
        let _ = &mut tel;

        // Regression: slab-backed 2-tuples from Wave O3-A must recycle to pair_slab, never tuple2_free.
        let slab_p = heap.alloc_tuple_pair_owned(Word::int(1), Word::int(2))?;
        let slab_tel = heap.dec_rc_with_telemetry(slab_p)?;
        assert_eq!(slab_tel.freed_objects, 1);

        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "covers slab deep drop, reuse acyclic/scalar/error paths, and AtomPayload dead-link drain"
)]
fn iter_drop_covers_slab_deep_reuse_leaves_errors_and_retire_atomic_skip() -> Result<(), RtError> {
    let mut heap = RtHeap::new();
    // SAFETY: All Words belong to `heap` (or immortal stack headers restored before cleanup).
    unsafe {
        let unique_leaf = heap.alloc_bigint(1, &[42])?;
        let slab_deep = heap.alloc_tuple_pair_owned(unique_leaf, Word::int(2))?;
        let deep_tel = heap.dec_rc_with_telemetry(slab_deep)?;
        assert_eq!(deep_tel.freed_objects, 2);

        let leaf_bi = heap.alloc_bigint(1, &[99])?;
        let t_bi = heap.alloc_tuple(&[leaf_bi])?;
        heap.dec_rc(leaf_bi)?;
        let ap_bi = heap.atom_payload_or_reuse(t_bi, 8, Word::int(2))?;
        let ap_sc = heap.atom_payload_or_reuse(ap_bi, 9, Word::int(3))?;
        heap.dec_rc(ap_sc)?;

        let bad_hdr = Box::new(RcHeader {
            refcount: AtomicU64::new(u64::MAX),
            tag: ObjTag::Tuple,
            aux: 0,
            flags: 0,
            len: 0,
            cap: 0,
            reserved: 0,
        });
        let bad_w = Word::from_raw_parts(tag::HEAP_PTR, (&*bad_hdr as *const RcHeader) as u64);
        let ap_bad = heap.alloc_atom_payload(3, bad_w)?;
        let tup_bad = heap.alloc_tuple(&[bad_w])?;
        bad_hdr.refcount.store(0, Ordering::Relaxed);
        assert!(matches!(
            heap.atom_payload_or_reuse(ap_bad, 4, Word::int(0)),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap.atom_payload_or_reuse(tup_bad, 4, Word::int(0)),
            Err(RtError::RefCount { .. })
        ));
        bad_hdr.refcount.store(u64::MAX, Ordering::Relaxed);
        heap.dec_rc(ap_bad)?;
        heap.dec_rc(tup_bad)?;

        let ap_q = heap.alloc_atom_payload(5, Word::int(1))?;
        let mid = heap.alloc_tuple(&[ap_q, bad_w])?;
        heap.dec_rc(ap_q)?;
        let root_ap = heap.alloc_atom_payload(6, mid)?;
        heap.dec_rc(mid)?;
        bad_hdr.refcount.store(0, Ordering::Relaxed);
        assert!(matches!(
            heap.dec_rc(root_ap),
            Err(RtError::RefCount { .. })
        ));

        heap.set_retire_quantum(4);
        let at_q = heap.alloc_bigint(1, &[7])?;
        heap.promote_rc_atomic(at_q)?;
        heap.dec_rc(at_q)?;
        heap.set_retire_quantum(0);

        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "covers AtomicDropBackend acyclic root, same-kind queue pop, shared child, and error drain"
)]
fn atomic_drop_backend_covers_acyclic_root_same_kind_queue_shared_and_err_drain()
-> Result<(), RtError> {
    let mut heap = RtHeap::new();
    // SAFETY: All Words belong to `heap` (or immortal stack header) and RCs are balanced.
    unsafe {
        let at_bi = heap.alloc_bigint(1, &[77])?;
        heap.promote_rc_atomic(at_bi)?;
        let bi_tel = heap.dec_rc_atomic_with_telemetry(at_bi)?;
        assert_eq!(bi_tel.freed_objects, 1);
        assert_eq!(bi_tel.acyclic_bypassed, 1);

        let shared = heap.alloc_bigint(1, &[5])?;
        let inner = heap.alloc_tuple(&[shared, Word::int(1)])?;
        let outer = heap.alloc_tuple(&[inner, Word::int(2)])?;
        heap.dec_rc(inner)?;
        heap.promote_rc_atomic(outer)?;
        let chain_tel = heap.dec_rc_atomic_with_telemetry(outer)?;
        assert_eq!(chain_tel.freed_objects, 2);
        assert_eq!(chain_tel.queued_nodes, 1);
        let sh_tel = heap.dec_rc_atomic_with_telemetry(shared)?;
        assert_eq!(sh_tel.freed_objects, 1);

        let bad_hdr = Box::new(RcHeader {
            refcount: AtomicU64::new(u64::MAX),
            tag: ObjTag::Tuple,
            aux: 0,
            flags: 0,
            len: 0,
            cap: 0,
            reserved: 0,
        });
        let bad_w = Word::from_raw_parts(tag::HEAP_PTR, (&*bad_hdr as *const RcHeader) as u64);
        let ap_q = heap.alloc_atom_payload(11, Word::int(9))?;
        let mid = heap.alloc_tuple(&[ap_q, bad_w])?;
        heap.dec_rc(ap_q)?;
        let root_ap = heap.alloc_atom_payload(12, mid)?;
        heap.dec_rc(mid)?;
        heap.promote_rc_atomic(root_ap)?;
        bad_hdr.refcount.store(0, Ordering::Relaxed);
        assert!(matches!(
            heap.dec_rc_atomic_with_telemetry(root_ap),
            Err(RtError::RefCount { .. })
        ));

        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

fn assert_all_layout_tags_and_empty_queue() {
    let q_new = IntrusiveDropQueue::new();
    let q_def = IntrusiveDropQueue::default();
    assert!(q_new.is_empty() && q_def.is_empty());
    assert_eq!(q_new.len() + q_def.len(), 0);

    for t in [
        ObjTag::BigInt,
        ObjTag::RopeLeaf,
        ObjTag::BytesBuf,
        ObjTag::Range,
        ObjTag::IntervalSet,
        ObjTag::FlatI64,
        ObjTag::FlatF64,
    ] {
        assert!(!layout_on_cycle(t));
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
        assert!(layout_on_cycle(t));
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "covers IntrusiveDropQueue::is_empty, layout_on_cycle, and all container ChildSource arms"
)]
fn intrusive_queue_layout_tags_and_all_container_child_sources() -> Result<(), RtError> {
    assert_all_layout_tags_and_empty_queue();
    let mut heap = RtHeap::new();
    // SAFETY: All Words belong to `heap` and every reference count is balanced.
    unsafe {
        let bi = heap.alloc_bigint(1, &[42])?;
        let rl = heap.alloc_rope_str("leaf")?;
        let bs = heap.alloc_bytes(b"slice-bytes")?;
        let rng = heap.alloc_range(0, 10, 1, false)?;
        let ivs = heap.alloc_interval_set(&[(1, 4)])?;
        let fi = heap.alloc_flat_i64(&[10, 20], 2)?;
        let ff = heap.alloc_flat_f64(&[1.5, 2.5], 2)?;
        let (s1, s2) = ("L".repeat(300), "R".repeat(300));
        let (r1, r2) = (heap.alloc_rope_str(&s1)?, heap.alloc_rope_str(&s2)?);
        let rc = heap.rope_concat(r1, r2)?;
        heap.dec_rc(r1)?;
        heap.dec_rc(r2)?;

        let pv_items: Vec<Word> = (0..40i64).map(Word::int).collect();
        let pv = heap.alloc_pvec(&pv_items)?;
        let pm_kv: Vec<(Word, Word)> = (0..8i64).map(|k| (Word::int(k), Word::int(k))).collect();
        let pm = heap.alloc_pmap(&pm_kv)?;
        let ps = heap.alloc_pset(&pv_items[..8])?;
        let pseq = heap.alloc_pam_seq(&pv_items[..8])?;
        let fm_v = heap.alloc_bigint(1, &[9])?;
        let fm = heap.alloc_flat_map(&[(Word::int(1), fm_v)])?;
        heap.dec_rc(fm_v)?;

        let cl = heap.alloc_closure(0x1234, 1, &[pv, pm, ps, pseq, fm])?;
        let rec = heap.alloc_record(&[(1, rc), (2, cl), (3, bs)])?;
        let arr = heap.alloc_array(&[bi, rng, ivs, fi, ff, rec])?;
        let ap = heap.alloc_atom_payload(9, arr)?;
        let root = heap.alloc_tuple(&[ap, rl, Word::int(0)])?;
        for w in [
            bi, rl, bs, rng, ivs, fi, ff, rc, pv, pm, ps, pseq, fm, cl, rec, arr, ap,
        ] {
            heap.dec_rc(w)?;
        }
        let tel = heap.dec_rc_with_telemetry(root)?;
        assert!(tel.freed_objects >= 20 && tel.acyclic_bypassed >= 8);

        let leaf16 = heap.alloc_rope_str("0123456789abcdef")?;
        let reused = heap.atom_payload_or_reuse(leaf16, 77, Word::int(9))?;
        heap.dec_rc(reused)?;
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "covers 5-deep heterogeneous outer frame enqueue, Record reuse, and retire_quantum drop"
)]
fn heterogeneous_outer_chain_reuse_record_and_retire_quantum_edges() -> Result<(), RtError> {
    let mut heap = RtHeap::new();
    // SAFETY: All Words belong to `heap` and every reference count is balanced.
    unsafe {
        let inner_t3 = heap.alloc_tuple(&[Word::int(1), Word::int(2), Word::int(3)])?;
        let ap = heap.alloc_atom_payload(4, inner_t3)?;
        heap.dec_rc(inner_t3)?;
        let cl = heap.alloc_closure(0x2000, 1, &[ap])?;
        heap.dec_rc(ap)?;
        let rec = heap.alloc_record(&[(1, cl)])?;
        heap.dec_rc(cl)?;
        let arr = heap.alloc_array(&[rec])?;
        heap.dec_rc(rec)?;
        let root_t3 = heap.alloc_tuple(&[arr, Word::int(4), Word::int(5)])?;
        heap.dec_rc(arr)?;
        let tel = heap.dec_rc_with_telemetry(root_t3)?;
        assert_eq!(tel.freed_objects, 6);
        assert_eq!(tel.max_outer_depth, 5);
        assert_eq!(tel.queued_nodes, 1);

        let cyc_c = heap.alloc_array(&[Word::int(7)])?;
        let acyc_c = heap.alloc_bigint(1, &[8])?;
        let old_rec = heap.alloc_record(&[(1, cyc_c), (2, acyc_c)])?;
        heap.dec_rc(cyc_c)?;
        heap.dec_rc(acyc_c)?;
        let new_rec =
            heap.record_alloc_or_reuse(old_rec, &[(1, Word::int(9)), (2, Word::int(10))])?;
        heap.dec_rc(new_rec)?;

        let sh_arr = heap.alloc_array(&[Word::int(1)])?;
        heap.inc_rc(sh_arr)?;
        assert_eq!(heap.dec_rc_with_telemetry(sh_arr)?.freed_objects, 0);
        heap.promote_rc_atomic(sh_arr)?;
        heap.inc_rc_atomic(sh_arr)?;
        assert_eq!(heap.dec_rc_atomic_with_telemetry(sh_arr)?.freed_objects, 0);
        assert_eq!(heap.dec_rc_atomic_with_telemetry(sh_arr)?.freed_objects, 1);

        heap.set_retire_quantum(1);
        let ret_arr = heap.alloc_array(&[Word::int(3)])?;
        heap.dec_rc(ret_arr)?;
        let _ = heap.retire_drain_all()?;
        heap.set_retire_quantum(0);
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "covers immortal sentinels, validated_free_layout atomic rollback, and indexed error drain"
)]
fn corrupt_header_layout_rollback_immortal_and_indexed_err_drain() -> Result<(), RtError> {
    let mut heap = RtHeap::new();
    // SAFETY: Stack-boxed synthetic RcHeaders are never deallocated (immortal or failing validation).
    unsafe {
        let imm_hdr = Box::new(RcHeader {
            refcount: AtomicU64::new(u64::MAX),
            tag: ObjTag::BigInt,
            aux: 0,
            flags: 0,
            len: 0,
            cap: 0,
            reserved: 0,
        });
        let imm_w = Word::from_raw_parts(tag::HEAP_PTR, (&*imm_hdr as *const RcHeader) as u64);
        assert_eq!(heap.dec_rc_with_telemetry(imm_w)?.freed_objects, 0);
        assert_eq!(heap.dec_rc_atomic_with_telemetry(imm_w)?.freed_objects, 0);

        let bad_cap = Box::new(RcHeader {
            refcount: AtomicU64::new(RC_ATOMIC_BIT | 1),
            tag: ObjTag::Tuple,
            aux: 0,
            flags: 0,
            len: 5,
            cap: 2,
            reserved: 0,
        });
        let bad_cap_w = Word::from_raw_parts(tag::HEAP_PTR, (&*bad_cap as *const RcHeader) as u64);
        assert!(matches!(
            heap.dec_rc_atomic_with_telemetry(bad_cap_w),
            Err(RtError::OutOfMemory { bytes: 5 })
        ));
        assert_eq!(bad_cap.refcount.load(Ordering::Relaxed), RC_ATOMIC_BIT | 1);
        bad_cap.refcount.store(1, Ordering::Relaxed);
        assert!(matches!(
            heap.dec_rc_with_telemetry(bad_cap_w),
            Err(RtError::OutOfMemory { bytes: 5 })
        ));

        let arr_child = heap.alloc_array(&[Word::int(1)])?;
        let outer_arr = heap.alloc_array(&[arr_child, imm_w])?;
        heap.dec_rc(arr_child)?;
        imm_hdr.refcount.store(0, Ordering::Relaxed);
        assert!(matches!(
            heap.dec_rc(outer_arr),
            Err(RtError::RefCount { .. })
        ));
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}
