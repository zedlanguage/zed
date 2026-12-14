//! Integration coverage tests for Wave O15-B shallow 2-tuple fast drop and recycling.

use std::sync::atomic::{AtomicU64, Ordering};

use zed_rt::{ObjTag, OwnedWord, RcHeader, RtError, RtHeap, Word, tag};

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
