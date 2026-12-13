//! Soundness and full-API tests for `Word` field sealing, `Word::from_raw_parts`
//! canonicalization, and safe unforgeable `OwnedWord` / `WordRef<'a>` handles.

use std::cmp::Ordering;
use std::error::Error;

use zed_rt::{ObjTag, OwnedWord, RtError, RtHeap, Word, WordRef, tag};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
#[expect(
    unsafe_code,
    reason = "testing Word::from_raw_parts canonicalization and from_raw_word safety guards"
)]
fn word_getters_canonicalization_and_owned_scalar_guards() -> TestRes {
    // 1. Safe getters on all scalar tags and canonicalization in `Word::from_raw_parts`.
    let u = Word::unit();
    assert_eq!((u.tag(), u.payload(), u.payload_bits()), (tag::UNIT, 0, 0));
    let b = Word::bool(true);
    assert_eq!((b.tag(), b.payload(), b.payload_bits()), (tag::BOOL, 1, 1));
    let i = Word::int(-77);
    assert_eq!(i.tag(), tag::INT);
    assert_eq!(i.payload_bits(), (-77_i64) as u64);
    let f = Word::f64(-0.0);
    assert_eq!(f.tag(), tag::F64);
    assert_eq!(f.payload_bits(), (-0.0_f64).to_bits());
    let a = Word::atom(123);
    assert_eq!(
        (a.tag(), a.payload(), a.payload_bits()),
        (tag::ATOM, 123, 123)
    );

    // SAFETY: Immediate scalar tags and null-payload heap tag never dereference memory.
    unsafe {
        assert_eq!(Word::from_raw_parts(tag::UNIT, 0xDEAD), Word::unit());
        assert_eq!(Word::from_raw_parts(tag::BOOL, 99), Word::bool(true));
        assert_eq!(Word::from_raw_parts(tag::BOOL, 0), Word::bool(false));
        assert_eq!(
            Word::from_raw_parts(tag::F64, 0x7ff0_0000_0000_0001),
            Word::f64(f64::NAN)
        );
        assert_eq!(
            Word::from_raw_parts(tag::ATOM, (0xABCD_u64 << 32) | 42),
            Word::atom(42)
        );
        let null_ptr = Word::from_raw_parts(tag::HEAP_PTR, 0);
        assert_eq!(
            (null_ptr.tag(), null_ptr.payload_bits()),
            (tag::HEAP_PTR, 0)
        );
    }

    // 2. OwnedWord and WordRef scalar constructors, predicates, extractors, and raw rejections.
    let heap = RtHeap::new();
    let ou = OwnedWord::unit();
    assert!(ou.is_unit() && ou.is_scalar() && !ou.is_heap_ptr());
    assert_eq!((ou.tag(), ou.payload_bits()), (tag::UNIT, 0));
    let ob = OwnedWord::bool(true);
    assert!(ob.is_bool() && ob.as_bool() == Some(true));
    let oi = OwnedWord::int(99);
    assert!(oi.is_int() && oi.as_int() == Some(99));
    let of = OwnedWord::f64(2.5);
    assert!(of.is_f64() && of.as_f64() == Some(2.5));
    let oa = OwnedWord::atom(7);
    assert!(oa.is_atom() && oa.as_atom() == Some(7));
    assert_eq!(oa.as_raw_word(), Word::atom(7));
    assert_eq!(oa.into_raw_word(), Word::atom(7));

    let from_sc = OwnedWord::from_scalar(Word::int(-5))?;
    assert_eq!(from_sc.as_int(), Some(-5));
    let wr_sc = WordRef::from_scalar(&heap, Word::int(11))?;
    assert!(wr_sc.is_int() && !wr_sc.is_heap_ptr());
    assert_eq!(wr_sc.as_int(), Some(11));
    assert_eq!(wr_sc.as_word(), Word::int(11));
    assert_eq!(wr_sc.tag(), tag::INT);
    assert_eq!(wr_sc.payload_bits(), 11);

    let wr_u = ou.as_ref(&heap)?;
    assert!(wr_u.is_unit() && !wr_u.is_bool() && !wr_u.is_f64() && !wr_u.is_atom());
    let wr_b = ob.as_ref(&heap)?;
    assert!(wr_b.is_bool() && wr_b.as_bool() == Some(true));
    let wr_f = of.as_ref(&heap)?;
    assert!(wr_f.is_f64() && wr_f.as_f64() == Some(2.5));
    let wr_a = WordRef::atom(&heap, 55);
    assert!(wr_a.is_atom() && wr_a.as_atom() == Some(55));

    // Heap pointer words cannot be wrapped via `from_scalar`, and empty heap rejects `from_raw_word`.
    let mut h_src = RtHeap::new();
    let live = h_src.alloc_rope_str_owned("secret-heap-string-payload")?;
    let raw_live = live.as_raw_word();
    assert!(matches!(
        OwnedWord::from_scalar(raw_live),
        Err(RtError::RefCount { .. })
    ));
    assert!(matches!(
        WordRef::from_scalar(&h_src, raw_live),
        Err(RtError::RefCount { .. })
    ));
    // SAFETY: `raw_live` is a live pointer in `h_src`; `heap` is empty so `from_raw_word` fails
    // before touching memory; `Word::int(3)` is a scalar; `raw_dup` is retained in `h_src`.
    unsafe {
        assert!(matches!(
            OwnedWord::from_raw_word(&heap, raw_live),
            Err(RtError::RefCount { .. })
        ));
        let sc_ok = OwnedWord::from_raw_word(&heap, Word::int(3))?;
        assert_eq!(sc_ok.as_int(), Some(3));
        h_src.inc_rc(raw_live)?;
        let wrapped = OwnedWord::from_raw_word(&h_src, raw_live)?;
        assert!(h_src.owns_word(&wrapped));
        h_src.release(wrapped)?;
    }
    h_src.release(live)?;
    assert_eq!(h_src.live_objects(), 0);
    Ok(())
}

#[test]
fn owned_word_and_word_ref_full_container_lifecycle_and_cross_heap_isolation() -> TestRes {
    let mut heap_a = RtHeap::new();
    let mut heap_b = RtHeap::new();

    let s = heap_a.alloc_rope_str_owned("hello-heap-rope-payload")?;
    let by = heap_a.alloc_bytes_owned(b"0123456789abcdef")?;
    let bi = heap_a.alloc_bigint_owned(1, &[0, 1])?;
    let rg = heap_a.alloc_range_owned(0, 10, 1, false)?;
    let rgo = heap_a.alloc_range_open_owned(5, 2)?;
    let i1 = OwnedWord::int(1);
    let i2 = OwnedWord::int(2);

    let tup = heap_a.alloc_tuple_owned(&[&s, &i1])?;
    let arr = heap_a.alloc_array_owned(&[&i1, &i2])?;
    let pv = heap_a.alloc_pvec_owned(&[&s, &by])?;
    let ps = heap_a.alloc_pset_owned(&[&i2, &i1])?;
    let pm = heap_a.alloc_pmap_owned(&[(&i1, &s), (&i2, &by)])?;
    let rec = heap_a.alloc_record_owned(&[(10, &s), (20, &i2)])?;
    let ap = heap_a.alloc_atom_payload_owned(77, &s)?;
    let cl = heap_a.alloc_closure_owned(0x1000, 1, &[&s])?;

    // Retain creates an independent owned handle; releasing one keeps the other live.
    let s_dup = heap_a.retain_owned(&s)?;
    heap_a.release(s_dup)?;
    assert!(heap_a.owns_word(&s));
    assert!(heap_a.owns_word(&i1));
    assert!(heap_b.owns_word(&i1));
    assert!(!heap_b.owns_word(&s));

    // Safe inspection of every container type with lifetime-bound `WordRef<'a>`.
    {
        let sr = s.as_ref(&heap_a)?;
        assert!(heap_a.owns_word_ref(sr));
        assert!(!heap_b.owns_word_ref(sr));
        assert_eq!(heap_a.inspect_obj_tag(sr)?, ObjTag::RopeLeaf);
        assert_eq!(
            heap_a.inspect_rope_to_string(sr)?,
            "hello-heap-rope-payload"
        );
        assert_eq!(
            heap_a.inspect_bytes(by.as_ref(&heap_a)?)?,
            b"0123456789abcdef"
        );
        assert_eq!(
            heap_a.inspect_bigint(bi.as_ref(&heap_a)?)?,
            (1, &[0, 1][..])
        );
        assert_eq!(heap_a.inspect_range(rg.as_ref(&heap_a)?)?.end, 10);
        assert_eq!(heap_a.inspect_range(rgo.as_ref(&heap_a)?)?.step, 2);

        let t_items = heap_a.inspect_tuple_items(tup.as_ref(&heap_a)?)?;
        assert_eq!(t_items.len(), 2);
        assert_eq!(
            heap_a.inspect_rope_to_string(t_items[0])?,
            "hello-heap-rope-payload"
        );
        assert_eq!(t_items[1].as_int(), Some(1));

        let a_items = heap_a.inspect_array_items(arr.as_ref(&heap_a)?)?;
        assert_eq!(a_items.len(), 2);

        let pv_items = heap_a.inspect_pvec_items(pv.as_ref(&heap_a)?)?;
        assert_eq!(pv_items.len(), 2);
        assert_eq!(heap_a.inspect_bytes(pv_items[1])?, b"0123456789abcdef");

        let ps_items = heap_a.inspect_pset_items(ps.as_ref(&heap_a)?)?;
        assert_eq!(ps_items[0].as_int(), Some(1));
        assert_eq!(ps_items[1].as_int(), Some(2));

        let pm_entries = heap_a.inspect_pmap_entries(pm.as_ref(&heap_a)?)?;
        assert_eq!(pm_entries.len(), 2);
        assert_eq!(
            heap_a.inspect_rope_to_string(pm_entries[0].1)?,
            "hello-heap-rope-payload"
        );

        let rec_fields = heap_a.inspect_record_fields(rec.as_ref(&heap_a)?)?;
        assert_eq!(rec_fields[0].0, 10);
        assert_eq!(
            heap_a.inspect_rope_to_string(rec_fields[0].1)?,
            "hello-heap-rope-payload"
        );

        let (aid, apay) = heap_a.inspect_atom_payload(ap.as_ref(&heap_a)?)?;
        assert_eq!(aid, 77);
        assert_eq!(
            heap_a.inspect_rope_to_string(apay)?,
            "hello-heap-rope-payload"
        );

        assert_eq!(
            heap_a.inspect_obj_tag(cl.as_ref(&heap_a)?)?,
            ObjTag::Closure
        );
        assert_eq!(
            heap_a.inspect_cmp_words(i1.as_ref(&heap_a)?, i2.as_ref(&heap_a)?)?,
            Ordering::Less
        );
        assert!(heap_a.inspect_words_eq(sr, t_items[0])?);
    }

    // Cross-heap isolation: give `heap_b` its own non-zero `heap_id`, then prove EVERY
    // safe method on `heap_b` rejects `heap_a`'s `OwnedWord` / `WordRef` with `RefCount`
    // without ever dereferencing `heap_a`'s memory!
    let b_str = heap_b.alloc_rope_str_owned("other-heap-rope-payload")?;
    assert!(!heap_b.owns_word(&s));
    assert!(matches!(s.as_ref(&heap_b), Err(RtError::RefCount { .. })));
    assert!(matches!(
        heap_b.retain_owned(&s),
        Err(RtError::RefCount { .. })
    ));
    assert!(matches!(
        heap_b.alloc_tuple_owned(&[&s]),
        Err(RtError::RefCount { .. })
    ));
    assert!(matches!(
        heap_b.alloc_array_owned(&[&s]),
        Err(RtError::RefCount { .. })
    ));
    assert!(matches!(
        heap_b.alloc_pvec_owned(&[&s]),
        Err(RtError::RefCount { .. })
    ));
    assert!(matches!(
        heap_b.alloc_pset_owned(&[&s]),
        Err(RtError::RefCount { .. })
    ));
    assert!(matches!(
        heap_b.alloc_pmap_owned(&[(&s, &b_str)]),
        Err(RtError::RefCount { .. })
    ));
    assert!(matches!(
        heap_b.alloc_pmap_owned(&[(&b_str, &s)]),
        Err(RtError::RefCount { .. })
    ));
    assert!(matches!(
        heap_b.alloc_record_owned(&[(1, &s)]),
        Err(RtError::RefCount { .. })
    ));
    assert!(matches!(
        heap_b.alloc_atom_payload_owned(1, &s),
        Err(RtError::RefCount { .. })
    ));
    assert!(matches!(
        heap_b.alloc_closure_owned(1, 1, &[&s]),
        Err(RtError::RefCount { .. })
    ));

    {
        let sr_a = s.as_ref(&heap_a)?;
        let sr_b = b_str.as_ref(&heap_b)?;
        assert!(matches!(
            heap_b.inspect_header(sr_a),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap_b.inspect_obj_tag(sr_a),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap_b.inspect_rope_to_string(sr_a),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap_b.inspect_tuple_items(sr_a),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap_b.inspect_array_items(sr_a),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap_b.inspect_pvec_items(sr_a),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap_b.inspect_bytes(sr_a),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap_b.inspect_record_fields(sr_a),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap_b.inspect_pmap_entries(sr_a),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap_b.inspect_pset_items(sr_a),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap_b.inspect_atom_payload(sr_a),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap_b.inspect_bigint(sr_a),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap_b.inspect_range(sr_a),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap_b.inspect_cmp_words(sr_a, sr_b),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap_b.inspect_cmp_words(sr_b, sr_a),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap_b.inspect_words_eq(sr_a, sr_b),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap_b.inspect_words_eq(sr_b, sr_a),
            Err(RtError::RefCount { .. })
        ));
    }

    // Cross-heap `release` fails closed without corrupting `heap_a`'s refcount
    // and returns ownership of the rejected handle for safe recovery!
    let s_extra = heap_a.retain_owned(&s)?;
    let Err(rel_err) = heap_b.release(s_extra) else {
        return Err("expected cross-heap release to fail".into());
    };
    assert!(matches!(rel_err.error, RtError::RefCount { .. }));
    assert!(!rel_err.to_string().is_empty());
    assert!(std::error::Error::source(&rel_err).is_some());
    let (recovered, inner_err) = rel_err.into_parts();
    assert!(matches!(inner_err, RtError::RefCount { .. }));
    heap_a.release(recovered)?;

    // Top-level refcount failure fails non-destructively and returns `OwnedWord` for recovery.
    let probe = heap_a.alloc_rope_str_owned("non-destructive-release")?;
    let live_before = heap_a.live_objects();
    let probe_ptr = probe.as_raw_word().payload_bits() as *mut zed_rt::RcHeader;
    #[expect(
        unsafe_code,
        reason = "test simulates corrupted zero refcount to verify non-destructive release error"
    )]
    // SAFETY: `probe` is a live heap object exclusively owned by `heap_a`.
    unsafe {
        (*probe_ptr)
            .refcount
            .store(0, std::sync::atomic::Ordering::Relaxed);
    }
    let Err(corrupt_err) = heap_a.release(probe) else {
        return Err("expected zero-refcount release to fail".into());
    };
    assert!(matches!(corrupt_err.error, RtError::RefCount { .. }));
    assert_eq!(heap_a.live_objects(), live_before);
    let (recovered_probe, _) = corrupt_err.into_parts();
    #[expect(
        unsafe_code,
        reason = "restoring test-corrupted refcount before clean owned release"
    )]
    // SAFETY: `recovered_probe` is the unmodified live heap object returned by `ReleaseError`.
    unsafe {
        (*probe_ptr)
            .refcount
            .store(1, std::sync::atomic::Ordering::Relaxed);
    }
    heap_a.release(recovered_probe)?;
    assert_eq!(heap_a.live_objects(), live_before - 1);

    // Corrupted-capacity layout failure on a non-atomic object fails non-destructively
    // with `refcount == 1` intact, `live_objects()` unchanged, and recoverable `OwnedWord`.
    let bad_cap = heap_a.alloc_tuple_owned(&[&i1])?;
    let live_before_cap = heap_a.live_objects();
    let bad_cap_ptr = bad_cap.as_raw_word().payload_bits() as *mut zed_rt::RcHeader;
    #[expect(
        unsafe_code,
        reason = "test corrupts header cap < len to verify non-destructive layout error on release"
    )]
    // SAFETY: `bad_cap` is a live 1-element tuple exclusively owned by `heap_a`.
    unsafe {
        (*bad_cap_ptr).cap = 0;
    }
    let Err(cap_err) = heap_a.release(bad_cap) else {
        return Err("expected corrupted-cap release to fail".into());
    };
    assert!(matches!(cap_err.error, RtError::OutOfMemory { bytes: 1 }));
    assert_eq!(heap_a.live_objects(), live_before_cap);
    #[expect(
        unsafe_code,
        reason = "verifying refcount stayed 1 and restoring valid cap before clean release"
    )]
    // SAFETY: `bad_cap_ptr` remained live after non-destructive `release` failure.
    unsafe {
        assert_eq!(
            (*bad_cap_ptr)
                .refcount
                .load(std::sync::atomic::Ordering::Relaxed),
            1
        );
        (*bad_cap_ptr).cap = 1;
    }
    let (recovered_cap, _) = cap_err.into_parts();
    heap_a.release(recovered_cap)?;
    assert_eq!(heap_a.live_objects(), live_before_cap - 1);

    // Same corrupted-capacity check on an atomically promoted object: `refcount` stays
    // `RC_ATOMIC_BIT | 1` (never decremented to zero) and `live_objects()` is unchanged.
    let bad_atomic = heap_a.alloc_tuple_owned(&[&i1])?;
    let live_before_atomic = heap_a.live_objects();
    let bad_atomic_ptr = bad_atomic.as_raw_word().payload_bits() as *mut zed_rt::RcHeader;
    #[expect(
        unsafe_code,
        reason = "test promotes tuple to atomic RC and corrupts cap < len to verify atomic rollback"
    )]
    // SAFETY: `bad_atomic` is a live, exclusively held tuple allocated on `heap_a`.
    unsafe {
        heap_a.promote_rc_atomic(bad_atomic.as_raw_word())?;
        (*bad_atomic_ptr).cap = 0;
    }
    let Err(atomic_cap_err) = heap_a.release(bad_atomic) else {
        return Err("expected corrupted-cap atomic release to fail".into());
    };
    assert!(matches!(
        atomic_cap_err.error,
        RtError::OutOfMemory { bytes: 1 }
    ));
    assert_eq!(heap_a.live_objects(), live_before_atomic);
    #[expect(
        unsafe_code,
        reason = "verifying atomic refcount rolled back to RC_ATOMIC_BIT | 1 and restoring cap"
    )]
    // SAFETY: `bad_atomic_ptr` remained live with exclusive ownership in this test.
    unsafe {
        assert_eq!(
            (*bad_atomic_ptr)
                .refcount
                .load(std::sync::atomic::Ordering::Relaxed),
            zed_rt::RC_ATOMIC_BIT | 1
        );
        (*bad_atomic_ptr).cap = 1;
    }
    let (recovered_atomic, _) = atomic_cap_err.into_parts();
    heap_a.release(recovered_atomic)?;
    assert_eq!(heap_a.live_objects(), live_before_atomic - 1);

    for w in [
        cl, ap, rec, pm, ps, pv, arr, tup, rgo, rg, bi, by, s, i1, i2,
    ] {
        heap_a.release(w)?;
    }
    heap_b.release(b_str)?;
    assert_eq!(heap_a.live_objects(), 0);
    assert_eq!(heap_b.live_objects(), 0);

    // Retaining a scalar handle exercises the immediate path of `wrap_allocated`.
    let sc = OwnedWord::int(7);
    let sc_dup = heap_a.retain_owned(&sc)?;
    assert_eq!(sc_dup.as_int(), Some(7));
    heap_a.release(sc_dup)?;
    heap_a.release(sc)?;

    // Null HEAP_PTR and invalid tag words are rejected by `from_scalar` / `from_raw_word`.
    #[expect(
        unsafe_code,
        reason = "test checks null HEAP_PTR and invalid tag rejection"
    )]
    // SAFETY: Constructed sentinel Words are never dereferenced; `from_scalar` and `from_raw_word` reject them.
    unsafe {
        let null_ptr = Word::from_raw_parts(tag::HEAP_PTR, 0);
        let bad_tag = Word::from_raw_parts(99, 0);
        assert!(matches!(
            OwnedWord::from_scalar(null_ptr),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            OwnedWord::from_scalar(bad_tag),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            WordRef::from_scalar(&heap_a, null_ptr),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            WordRef::from_scalar(&heap_a, bad_tag),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            OwnedWord::from_raw_word(&heap_a, null_ptr),
            Err(RtError::NotHeapPtr { tag: tag::HEAP_PTR })
        ));
        assert!(matches!(
            OwnedWord::from_raw_word(&heap_a, bad_tag),
            Err(RtError::RefCount { .. })
        ));
        // Exercise `objects.rs` invalid-word / tag-mismatch / OOB guard branches directly.
        assert!(heap_a.alloc_tuple(&[null_ptr]).is_err());
        assert!(heap_a.alloc_atom_payload(1, null_ptr).is_err());
        assert!(heap_a.alloc_closure(1, 0, &[null_ptr]).is_err());
        assert!(heap_a.array_slice(Word::int(0), 0, 0).is_err());
        assert!(heap_a.atom_payload_parts(Word::int(0)).is_err());
        assert!(heap_a.closure_info(Word::int(0)).is_err());
        assert!(heap_a.bigint_parts(Word::int(0)).is_err());
    }

    // OOM error propagation across every `alloc_*_owned` safe constructor.
    let mut oom = RtHeap::with_memory_limit(0);
    let i0 = OwnedWord::int(0);
    assert!(matches!(
        oom.alloc_rope_str_owned("long-heap-rope-oom-probe"),
        Err(RtError::OutOfMemory { .. })
    ));
    assert!(matches!(
        oom.alloc_bytes_owned(b"0123456789abcdef"),
        Err(RtError::OutOfMemory { .. })
    ));
    assert!(matches!(
        oom.alloc_bigint_owned(1, &[1]),
        Err(RtError::OutOfMemory { .. })
    ));
    assert!(matches!(
        oom.alloc_range_owned(0, 1, 1, false),
        Err(RtError::OutOfMemory { .. })
    ));
    assert!(matches!(
        oom.alloc_range_open_owned(0, 1),
        Err(RtError::OutOfMemory { .. })
    ));
    assert!(matches!(
        oom.alloc_tuple_owned(&[&i0]),
        Err(RtError::OutOfMemory { .. })
    ));
    assert!(matches!(
        oom.alloc_array_owned(&[&i0]),
        Err(RtError::OutOfMemory { .. })
    ));
    assert!(matches!(
        oom.alloc_pvec_owned(&[&i0]),
        Err(RtError::OutOfMemory { .. })
    ));
    assert!(matches!(
        oom.alloc_pset_owned(&[&i0]),
        Err(RtError::OutOfMemory { .. })
    ));
    assert!(matches!(
        oom.alloc_pmap_owned(&[(&i0, &i0)]),
        Err(RtError::OutOfMemory { .. })
    ));
    assert!(matches!(
        oom.alloc_record_owned(&[(1, &i0)]),
        Err(RtError::OutOfMemory { .. })
    ));
    assert!(matches!(
        oom.alloc_atom_payload_owned(1, &i0),
        Err(RtError::OutOfMemory { .. })
    ));
    assert!(matches!(
        oom.alloc_closure_owned(1, 1, &[&i0]),
        Err(RtError::OutOfMemory { .. })
    ));
    oom.release(i0)?;
    assert_eq!(oom.live_objects(), 0);
    Ok(())
}
