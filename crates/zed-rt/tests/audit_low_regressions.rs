//! Regression tests for `RT-08` (`abi_gen_wave` 1D stencil i128 widening) and `RtHeap` edge paths.

use std::sync::atomic::Ordering;
use zed_rt::abi_gen_wave::zed_rt_wavefront_stencil_1d_run;
use zed_rt::heap::RC_FRAME_IMMORTAL;
use zed_rt::{FrameRetention, FrameRing, RC_COUNT_MASK, RcHeader, RtError, RtHeap, Word, tag};

#[test]
fn stencil_1d_large_weights_use_exact_i128_without_wrapping() {
    let weights = [1_000_000_000i64, 1_000_000_000i64, 1_000_000_000i64];
    let mut buf = [5_000_000_000i64, 5_000_000_000i64, 5_000_000_000i64];
    #[expect(unsafe_code, reason = "C-ABI stencil test with valid stack slices")]
    // SAFETY: `weights` has 3 valid i64s and `buf` has `buf.len()` valid mutable i64s.
    let rc = unsafe {
        zed_rt_wavefront_stencil_1d_run(
            buf.len(),
            1,
            weights.as_ptr(),
            3_000_000_000,
            1,
            1,
            buf.as_mut_ptr(),
            1,
        )
    };
    assert_eq!(rc, 0);
    assert_eq!(buf, [5_000_000_000, 5_000_000_000, 5_000_000_000]);
}

#[test]
fn heap_refcount_null_zero_immortal_atomic_and_budget_edges() -> Result<(), RtError> {
    let mut heap = RtHeap::default();
    assert_eq!(heap.memory_limit(), None);
    assert_eq!(heap.remaining_budget(), None);
    assert_eq!(heap.check_budget(1024), Ok(()));
    assert_eq!(heap.total_alloc_bytes(), 0);

    #[expect(
        unsafe_code,
        reason = "testing RtHeap tuple2 freelist recycle, non-peak allocs, and uniqueness checks"
    )]
    // SAFETY: All heap words passed to `heap` methods are live allocations owned by `heap`.
    unsafe {
        let t2a = heap.alloc_tuple(&[Word::int(1), Word::int(2)])?;
        let t2a = heap.tuple_set_or_reuse(t2a, 0, Word::int(9))?;
        heap.dec_rc(t2a)?;
        // Second 2-element tuple pops the recycled block from `tuple2_free`.
        let t2b = heap.alloc_tuple(&[Word::int(3), Word::int(4)])?;
        let t1_hi = heap.alloc_tuple(&[Word::int(5)])?;
        heap.dec_rc(t1_hi)?;
        heap.dec_rc(t2b)?;
        // Sub-peak allocation hits `new_live <= peak_live_bytes` branch.
        let t1_lo = heap.alloc_tuple(&[Word::int(6)])?;
        heap.dec_rc(t1_lo)?;
    }

    // Sub-peak `reserve_host_bytes` and `release_host_bytes` via `FrameRing`.
    let mut ring = FrameRing::new(FrameRetention::FullHistory, 1)
        .map_err(|_| RtError::OutOfMemory { bytes: 0 })?;
    ring.push_sentinel_scalars(&mut heap, &[Word::int(1)])
        .map_err(|_| RtError::OutOfMemory { bytes: 0 })?;
    ring.clear(&mut heap)
        .map_err(|_| RtError::OutOfMemory { bytes: 0 })?;

    let mut capped = RtHeap::with_memory_limit(128);
    assert_eq!(capped.memory_limit(), Some(128));
    assert_eq!(capped.remaining_budget(), Some(128));
    assert_eq!(capped.check_budget(64), Ok(()));
    assert_eq!(
        capped.check_budget(256),
        Err(RtError::OutOfMemory { bytes: 256 })
    );
    ring.push_sentinel_scalars(&mut capped, &[Word::int(2)])
        .map_err(|_| RtError::OutOfMemory { bytes: 0 })?;
    assert_eq!(capped.remaining_budget(), Some(112));
    ring.clear(&mut capped)
        .map_err(|_| RtError::OutOfMemory { bytes: 0 })?;

    #[expect(
        unsafe_code,
        reason = "testing null HEAP_PTR fail-closed guards and zero/immortal/overflow/atomic RC transitions"
    )]
    // SAFETY: `null_hp` has zero payload so `ptr_of` rejects it before any dereference; `w` is a
    // live allocation owned by `heap` whose `AtomicU64` refcount is restored to 1 before promotion/drop.
    unsafe {
        let null_hp = Word::from_raw_parts(tag::HEAP_PTR, 0);
        assert!(matches!(
            heap.header(Word::int(1)),
            Err(RtError::NotHeapPtr { .. })
        ));
        assert!(matches!(
            heap.header(null_hp),
            Err(RtError::NotHeapPtr { .. })
        ));
        assert!(!heap.is_unique(Word::int(1)));
        assert!(!heap.is_unique(null_hp));
        assert_eq!(heap.refcount(Word::int(1)), Ok(0));
        assert!(matches!(
            heap.refcount(null_hp),
            Err(RtError::NotHeapPtr { .. })
        ));
        assert_eq!(heap.inc_rc(Word::int(1)), Ok(()));
        assert!(matches!(
            heap.inc_rc(null_hp),
            Err(RtError::NotHeapPtr { .. })
        ));
        assert_eq!(heap.dec_rc(Word::int(1)), Ok(()));
        assert!(matches!(
            heap.atom_payload_or_reuse(null_hp, 1, Word::int(0)),
            Err(RtError::NotHeapPtr { .. })
        ));

        let w = heap.alloc_tuple(&[Word::int(7)])?;
        assert!(heap.is_unique(w));
        let hdr_ptr = std::ptr::with_exposed_provenance::<RcHeader>(w.payload_bits() as usize);

        (*hdr_ptr).refcount.store(0, Ordering::Relaxed);
        assert!(!heap.is_unique(w));
        assert!(matches!(heap.header(w), Err(RtError::RefCount { .. })));
        assert!(matches!(heap.refcount(w), Err(RtError::RefCount { .. })));
        assert!(matches!(heap.inc_rc(w), Err(RtError::RefCount { .. })));
        assert!(matches!(
            heap.atom_payload_or_reuse(w, 1, Word::int(0)),
            Err(RtError::RefCount { .. })
        ));

        (*hdr_ptr)
            .refcount
            .store(RC_FRAME_IMMORTAL, Ordering::Relaxed);
        assert_eq!(heap.refcount(w), Ok(RC_FRAME_IMMORTAL));
        assert_eq!(heap.inc_rc(w), Ok(()));

        (*hdr_ptr).refcount.store(RC_COUNT_MASK, Ordering::Relaxed);
        assert!(matches!(heap.inc_rc(w), Err(RtError::RefCount { .. })));

        (*hdr_ptr).refcount.store(1, Ordering::Relaxed);
        heap.promote_rc_atomic(w)?;
        heap.inc_rc(w)?;
        assert_eq!(heap.refcount(w), Ok(2));
        heap.dec_rc_atomic(w)?;
        heap.dec_rc_atomic(w)?;
    }

    assert_eq!(heap.live_objects(), 0);
    assert_eq!(heap.stats().live_objects, 0);
    Ok(())
}

#[test]
fn heap_perceus_reuse_fallbacks_oom_and_drop_freelist() -> Result<(), RtError> {
    let mut heap = RtHeap::new();
    #[expect(
        unsafe_code,
        reason = "testing Perceus in-place reuse and non-unique/flags/slab/layout/scalar fallback paths"
    )]
    // SAFETY: Every heap word is allocated from `heap` and balanced to zero live references.
    unsafe {
        let child = heap.alloc_tuple(&[Word::int(99)])?;
        let t1 = heap.alloc_tuple_moving(&[child])?;
        let reused = heap.atom_payload_or_reuse(t1, 7, Word::int(42))?;
        assert_eq!(heap.stats().total_reuses, 1);

        // Shared (`refcount == 2`) fallback.
        heap.inc_rc(reused)?;
        let fb_shared = heap.atom_payload_or_reuse(reused, 8, Word::int(43))?;
        heap.dec_rc(reused)?;
        heap.dec_rc(fb_shared)?;

        // Non-zero non-slab flags (`Closure` arity = 1) fallback.
        let clos = heap.alloc_closure(0x1000, 1, &[])?;
        let fb_flags = heap.atom_payload_or_reuse(clos, 9, Word::int(44))?;
        heap.dec_rc(fb_flags)?;

        // Slab-flagged tuple2 (`slab_ok == false` for `AtomPayload`) fallback.
        let pair = heap.alloc_tuple_pair_owned(Word::int(1), Word::int(2))?;
        let fb_slab = heap.atom_payload_or_reuse(pair, 10, Word::int(45))?;
        heap.dec_rc(fb_slab)?;

        // Layout-mismatch (`Tuple(2)` vs `AtomPayload`) fallback pushes `t2` onto `tuple2_free`
        // so `Drop for RtHeap` drains a non-empty `tuple2_free` queue at end of scope.
        let t2 = heap.alloc_tuple(&[Word::int(1), Word::int(2)])?;
        let fb_layout = heap.atom_payload_or_reuse(t2, 11, Word::int(46))?;
        heap.dec_rc(fb_layout)?;

        // Scalar `old` fallback.
        let fb_scalar = heap.atom_payload_or_reuse(Word::int(5), 12, Word::int(47))?;
        heap.dec_rc(fb_scalar)?;
    }
    assert_eq!(heap.live_objects(), 0);

    // OOM in `alloc_raw` directly and on `try_reuse_or_alloc` fresh-allocation fallback.
    let mut tight = RtHeap::with_memory_limit(40);
    #[expect(
        unsafe_code,
        reason = "testing OutOfMemory rollback on tight RtHeap during alloc_raw and try_reuse_or_alloc"
    )]
    // SAFETY: `t` is a live allocation owned by `tight` and balanced to zero live objects.
    unsafe {
        let t = tight.alloc_tuple(&[Word::int(1)])?;
        assert_eq!(
            tight.alloc_tuple(&[Word::int(2)]),
            Err(RtError::OutOfMemory { bytes: 40 })
        );
        tight.inc_rc(t)?;
        assert_eq!(
            tight.atom_payload_or_reuse(t, 13, Word::int(48)),
            Err(RtError::OutOfMemory { bytes: 40 })
        );
        tight.dec_rc(t)?;
        tight.dec_rc(t)?;
    }
    assert_eq!(tight.live_objects(), 0);
    Ok(())
}
