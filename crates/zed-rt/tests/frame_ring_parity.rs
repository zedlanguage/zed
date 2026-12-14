//! Parity, reference-counting conservation, OOM-rollback, and negative-control
//! integration tests for [`zed_rt::FrameRing`] and [`zed_rt::FrameBank`]
//! (`R4-01b/frame-ring`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::word::{Word, builtin_atom};
use zed_rt::{FrameBank, FrameRetention, FrameRing, FrameRingError, OwnedWord, RtError, RtHeap};

type TestResult = Result<(), Box<dyn Error>>;

fn release_all(heap: &mut RtHeap, items: Vec<OwnedWord>) -> TestResult {
    for item in items {
        heap.release(item)?;
    }
    Ok(())
}

fn read_snapshot_ints(heap: &RtHeap, snap: &OwnedWord) -> Result<Vec<Vec<i64>>, Box<dyn Error>> {
    let arr_ref = snap.as_ref(heap)?;
    let frames = heap.inspect_array_items(arr_ref)?;
    let mut out = Vec::with_capacity(frames.len());
    for fref in frames {
        let slots = heap.inspect_tuple_items(fref)?;
        let mut row = Vec::with_capacity(slots.len());
        for sref in slots {
            row.push(sref.as_int().ok_or("expected Int slot in snapshot")?);
        }
        out.push(row);
    }
    Ok(out)
}

#[test]
fn retention_modes_scalar_and_indexing_parity() -> TestResult {
    let mut heap = RtHeap::new();

    // 1. InPlaceZero: retains 0 historical frames, tracks latest live frame & total_committed.
    let mut z = FrameRing::new(FrameRetention::InPlaceZero, 2)?;
    assert_eq!(z.retention(), FrameRetention::InPlaceZero);
    assert_eq!(z.slot_count(), 2);
    assert_eq!(z.window_cap(), Some(0));
    assert_eq!(z.retained_len(), 0);
    assert_eq!(z.total_committed(), 0);
    assert_eq!(z.window_start_gen(), 0);
    assert_eq!(z.dropped_count(), 0);
    assert!(matches!(
        z.latest_frame(),
        Err(FrameRingError::OutOfBounds { .. })
    ));

    for step in 0..6i64 {
        z.push_scalars(&mut heap, &[Word::int(step * 10), Word::int(step + 1)])?;
        assert_eq!(z.retained_len(), 0);
        assert_eq!(z.total_committed(), u64::try_from(step + 1)?);
        assert_eq!(z.latest_slot(0)?, Word::int(step * 10));
        assert_eq!(z.latest_slot(1)?, Word::int(step + 1));
        assert_eq!(
            z.get_relative_or_oob(1, 0),
            Word::atom(builtin_atom::OUT_OF_BOUNDS)
        );
        assert_eq!(
            z.get_abs_or_oob(u64::try_from(step)?, 0),
            Word::atom(builtin_atom::OUT_OF_BOUNDS)
        );
    }
    let z_snap = z.snapshot_array(&mut heap)?;
    assert!(read_snapshot_ints(&heap, &z_snap)?.is_empty());
    heap.release(z_snap)?;
    z.release_into(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);

    // 2. FixedRing(3) and BoundedHistory(3) share identical circular eviction semantics.
    for retention in [
        FrameRetention::FixedRing(3),
        FrameRetention::BoundedHistory(3),
    ] {
        let mut ring = FrameRing::new(retention, 2)?;
        assert_eq!(ring.window_cap(), Some(3));
        for g in 0..7i64 {
            ring.push_scalars(&mut heap, &[Word::int(g), Word::int(g * 100)])?;
        }
        assert_eq!(ring.total_committed(), 7);
        assert_eq!(ring.retained_len(), 3);
        assert_eq!(ring.window_start_gen(), 4);
        assert_eq!(ring.dropped_count(), 4);

        // Relative lookback frames[-1..=-3].
        assert_eq!(ring.get_relative_slot(1, 0)?, Word::int(6));
        assert_eq!(ring.get_relative_slot(2, 0)?, Word::int(5));
        assert_eq!(ring.get_relative_slot(3, 1)?, Word::int(400));
        assert_eq!(ring.get_relative_or_oob(1, 1), Word::int(600));
        assert_eq!(
            ring.get_relative_or_oob(0, 0),
            Word::atom(builtin_atom::OUT_OF_BOUNDS)
        );
        assert_eq!(
            ring.get_relative_or_oob(4, 0),
            Word::atom(builtin_atom::OUT_OF_BOUNDS)
        );
        assert!(matches!(
            ring.get_relative_slot(1, 2),
            Err(FrameRingError::OutOfBounds { .. })
        ));

        // Absolute generation frames[4..7]; evicted 0..4 and future 7 -> #outOfBounds.
        assert_eq!(ring.get_abs_slot(4, 0)?, Word::int(4));
        assert_eq!(ring.get_abs_slot(5, 1)?, Word::int(500));
        assert_eq!(ring.get_abs_slot(6, 0)?, Word::int(6));
        assert_eq!(ring.get_abs_or_oob(6, 1), Word::int(600));
        assert_eq!(
            ring.get_abs_or_oob(3, 0),
            Word::atom(builtin_atom::OUT_OF_BOUNDS)
        );
        assert_eq!(
            ring.get_abs_or_oob(7, 0),
            Word::atom(builtin_atom::OUT_OF_BOUNDS)
        );
        assert!(matches!(
            ring.get_abs_slot(6, 9),
            Err(FrameRingError::OutOfBounds { .. })
        ));

        let snap = ring.snapshot_array(&mut heap)?;
        assert_eq!(
            read_snapshot_ints(&heap, &snap)?,
            vec![vec![4, 400], vec![5, 500], vec![6, 600]]
        );
        heap.release(snap)?;

        let tail2 = ring.slice_last_k(&mut heap, 2)?;
        assert_eq!(
            read_snapshot_ints(&heap, &tail2)?,
            vec![vec![5, 500], vec![6, 600]]
        );
        heap.release(tail2)?;

        let empty0 = ring.slice_last_k(&mut heap, 0)?;
        assert!(read_snapshot_ints(&heap, &empty0)?.is_empty());
        heap.release(empty0)?;

        ring.release_into(&mut heap)?;
    }

    // 3. FullHistory retains every committed frame in chronological order.
    let mut full = FrameRing::new(FrameRetention::FullHistory, 1)?;
    assert_eq!(full.window_cap(), None);
    for g in 0..10i64 {
        full.push_scalars(&mut heap, &[Word::int(g * 7)])?;
    }
    assert_eq!(full.retained_len(), 10);
    assert_eq!(full.window_start_gen(), 0);
    for g in 0..10u64 {
        let g_i = i64::try_from(g)?;
        assert_eq!(full.get_abs_slot(g, 0)?, Word::int(g_i * 7));
        assert_eq!(full.get_relative_slot(10 - g, 0)?, Word::int(g_i * 7));
    }
    assert!(matches!(
        full.get_relative_slot(11, 0),
        Err(FrameRingError::OutOfBounds { .. })
    ));
    let snap = full.snapshot_array(&mut heap)?;
    let expected: Vec<Vec<i64>> = (0..10).map(|g| vec![g * 7]).collect();
    assert_eq!(read_snapshot_ints(&heap, &snap)?, expected);
    heap.release(snap)?;
    full.release_into(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn heap_objects_rc_conservation_carry_forward_and_large_slots() -> TestResult {
    // Test strict zero-leak RC conservation across all 4 retention modes with explicit releases.
    let mut h = RtHeap::new();
    for mode in [
        FrameRetention::InPlaceZero,
        FrameRetention::FixedRing(3),
        FrameRetention::BoundedHistory(2),
        FrameRetention::FullHistory,
    ] {
        let mut r = FrameRing::new(mode, 2)?;
        for step in 0..6 {
            let a = h.alloc_rope_str_owned(&format!("s-{step}"))?;
            let b = h.alloc_tuple_owned(&[&a, &OwnedWord::int(step)])?;
            let frame = vec![a, b];
            r.push_frame(&mut h, &frame)?;
            release_all(&mut h, frame)?;
        }
        // Carry forward latest slot 0 (`x' = x`) into next frame and verify string survives!
        let carried = r.latest_owned(&mut h, 0)?;
        let fresh = h.alloc_rope_str_owned("fresh")?;
        let next_frame = vec![carried, fresh];
        r.push_frame(&mut h, &next_frame)?;
        release_all(&mut h, next_frame)?;

        let lat_str = r.latest_owned(&mut h, 0)?;
        assert_eq!(h.inspect_rope_to_string(lat_str.as_ref(&h)?)?, "s-5");
        h.release(lat_str)?;

        if mode != FrameRetention::InPlaceZero {
            let rel_ref = r.get_relative_ref(&h, 1, 1)?;
            assert_eq!(h.inspect_rope_to_string(rel_ref)?, "fresh");
            let abs_ref = r.get_abs_ref(&h, r.total_committed() - 1, 0)?;
            assert_eq!(h.inspect_rope_to_string(abs_ref)?, "s-5");
            let rel_own = r.get_relative_owned(&mut h, 1, 1)?;
            assert_eq!(h.inspect_rope_to_string(rel_own.as_ref(&h)?)?, "fresh");
            h.release(rel_own)?;
            let abs_own = r.get_abs_owned(&mut h, r.total_committed() - 1, 0)?;
            assert_eq!(h.inspect_rope_to_string(abs_own.as_ref(&h)?)?, "s-5");
            h.release(abs_own)?;

            let snap = r.snapshot_array(&mut h)?;
            let items = h.inspect_array_items(snap.as_ref(&h)?)?;
            assert_eq!(items.len(), r.retained_len());
            h.release(snap)?;
        }
        r.release_into(&mut h)?;
        assert_eq!(h.live_objects(), 0, "leaked objects in mode {mode:?}");
    }

    // Large slot count (> 8) exercises Vec path in push_frame, plus 0-slot edge case.
    let mut wide = FrameRing::new(FrameRetention::FixedRing(2), 10)?;
    let mut wide_frame = Vec::with_capacity(10);
    for i in 0..10 {
        if i % 2 == 0 {
            wide_frame.push(h.alloc_rope_str_owned(&format!("wide-{i}"))?);
        } else {
            wide_frame.push(OwnedWord::int(i));
        }
    }
    wide.push_frame(&mut h, &wide_frame)?;
    release_all(&mut h, wide_frame)?;
    assert_eq!(wide.get_relative_slot(1, 9)?, Word::int(9));
    wide.release_into(&mut h)?;
    assert_eq!(h.live_objects(), 0);

    // 0-slot ring and scalar `push_refs`.
    let mut zero_slot = FrameRing::new(FrameRetention::FullHistory, 0)?;
    zero_slot.push_scalars(&mut h, &[])?;
    assert_eq!(zero_slot.retained_len(), 1);
    assert!(zero_slot.get_relative_frame(1)?.is_empty());
    zero_slot.release_into(&mut h)?;

    let mut ref_ring = FrameRing::new(FrameRetention::FixedRing(2), 2)?;
    let r_str = h.alloc_rope_str_owned("by-ref")?;
    let r_int = OwnedWord::int(77);
    ref_ring.push_owned_refs(&mut h, &[&r_str, &r_int])?;
    assert_eq!(ref_ring.latest_slot(1)?, Word::int(77));
    assert_eq!(
        h.inspect_rope_to_string(ref_ring.get_relative_ref(&h, 1, 0)?)?,
        "by-ref"
    );
    h.release(r_str)?;
    ref_ring.release_into(&mut h)?;
    assert_eq!(h.live_objects(), 0);
    Ok(())
}

#[test]
fn negative_sentinels_and_frame_bank_independent_windows() -> TestResult {
    let mut heap = RtHeap::new();
    let mut ring = FrameRing::new(FrameRetention::FixedRing(2), 1)?;

    // Preload sentinels in chronological order: frames[-2] = "s-2", frames[-1] = "s-1".
    let s_m2 = vec![heap.alloc_rope_str_owned("sentinel_heap_rope_m2")?];
    let s_m1 = vec![heap.alloc_rope_str_owned("sentinel_heap_rope_m1")?];
    ring.push_sentinel(&mut heap, &s_m2)?;
    ring.push_sentinel(&mut heap, &s_m1)?;
    release_all(&mut heap, s_m2)?;
    release_all(&mut heap, s_m1)?;
    assert_eq!(ring.sentinel_count(), 2);

    // At t = 0: lookback 1 -> "s-1", lookback 2 -> "s-2", lookback 0/3 -> OutOfBounds.
    assert!(matches!(
        ring.get_lookback_with_sentinels(0),
        Err(FrameRingError::OutOfBounds { .. })
    ));
    assert!(matches!(
        ring.get_lookback_with_sentinels(3),
        Err(FrameRingError::OutOfBounds { .. })
    ));
    assert!(matches!(
        ring.get_lookback_with_sentinels(u64::MAX),
        Err(FrameRingError::OutOfBounds { .. })
    ));
    let w1 = ring.get_lookback_with_sentinels(1)?[0];
    let w2 = ring.get_lookback_with_sentinels(2)?[0];
    assert!(w1.is_heap_ptr() && w2.is_heap_ptr());

    // Push step 0 ("t0"): lookback 1 -> "t0", lookback 2 -> "s-1", lookback 3 -> "s-2".
    let t0 = vec![heap.alloc_rope_str_owned("t0")?];
    ring.push_frame(&mut heap, &t0)?;
    release_all(&mut heap, t0)?;
    assert_eq!(
        heap.inspect_rope_to_string(ring.get_relative_ref(&heap, 1, 0)?)?,
        "t0"
    );
    assert_eq!(
        ring.get_lookback_with_sentinels(1)?[0],
        ring.latest_slot(0)?
    );
    assert_eq!(ring.get_lookback_with_sentinels(2)?[0], w1);
    assert_eq!(ring.get_lookback_with_sentinels(3)?[0], w2);
    ring.release_into(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);

    // Scalar sentinel ring.
    let mut sr = FrameRing::new(FrameRetention::FixedRing(2), 1)?;
    sr.push_sentinel_scalars(&mut heap, &[Word::int(-20)])?;
    sr.push_sentinel_scalars(&mut heap, &[Word::int(-10)])?;
    assert_eq!(sr.get_lookback_with_sentinels(1)?[0], Word::int(-10));
    assert_eq!(sr.get_lookback_with_sentinels(2)?[0], Word::int(-20));
    sr.push_scalars(&mut heap, &[Word::int(100)])?;
    assert_eq!(sr.get_lookback_with_sentinels(1)?[0], Word::int(100));
    assert_eq!(sr.get_lookback_with_sentinels(2)?[0], Word::int(-10));
    sr.release_into(&mut heap)?;

    // Multi-variable FrameBank with 4 independent retention modes.
    let mut bank = FrameBank::new(&[
        FrameRetention::InPlaceZero,
        FrameRetention::FixedRing(2),
        FrameRetention::BoundedHistory(3),
        FrameRetention::FullHistory,
    ])?;
    assert_eq!(bank.var_count(), 4);
    assert!(matches!(
        bank.var_ring(4),
        Err(FrameRingError::OutOfBounds { .. })
    ));

    for step in 0..5i64 {
        let row = vec![
            heap.alloc_rope_str_owned(&format!("v0-{step}"))?,
            OwnedWord::int(step * 10),
            OwnedWord::int(step * 100),
            heap.alloc_rope_str_owned(&format!("v3-{step}"))?,
        ];
        bank.push_step(&mut heap, &row)?;
        release_all(&mut heap, row)?;
    }
    assert_eq!(bank.var_ring(0)?.retained_len(), 0);
    assert_eq!(bank.var_ring(1)?.retained_len(), 2);
    assert_eq!(bank.var_ring(2)?.retained_len(), 3);
    assert_eq!(bank.var_ring(3)?.retained_len(), 5);
    assert!(matches!(
        bank.get_var_relative(0, 1),
        Err(FrameRingError::OutOfBounds { .. })
    ));
    assert_eq!(bank.get_var_relative(1, 2)?, Word::int(30));
    assert_eq!(bank.get_var_abs(2, 2)?, Word::int(200));
    assert_eq!(bank.get_var_latest(1)?, Word::int(40));

    let s1 = bank.slice_var_last_k(&mut heap, 1, 5)?;
    let s1_items: Vec<i64> = heap
        .inspect_array_items(s1.as_ref(&heap)?)?
        .into_iter()
        .filter_map(|w| w.as_int())
        .collect();
    assert_eq!(s1_items, vec![30, 40]);
    heap.release(s1)?;

    let s0 = bank.slice_var_last_k(&mut heap, 0, 5)?;
    assert!(heap.inspect_array_items(s0.as_ref(&heap)?)?.is_empty());
    heap.release(s0)?;

    bank.release_into(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);

    // Scalar FrameBank push_step_scalars.
    let mut sbank = FrameBank::new(&[FrameRetention::InPlaceZero, FrameRetention::FixedRing(2)])?;
    for step in 0..4i64 {
        sbank.push_step_scalars(&mut heap, &[Word::int(step), Word::int(step + 10)])?;
    }
    assert_eq!(sbank.get_var_latest(0)?, Word::int(3));
    assert_eq!(sbank.get_var_relative(1, 2)?, Word::int(12));
    sbank.release_into(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn oom_budget_sweep_and_negative_controls() -> TestResult {
    // 1. OOM sweep on snapshot_array & slice_last_k: zero leaked objects at EVERY budget!
    for limit in (0..=1_200u64).step_by(32) {
        let mut heap = RtHeap::with_memory_limit(limit);
        let mut ring = FrameRing::new(FrameRetention::FixedRing(4), 2)?;
        let mut pushed = 0usize;
        for step in 0..4 {
            let Ok(a) = heap.alloc_rope_str_owned(&format!("oom-{step}")) else {
                break;
            };
            let frame = vec![a, OwnedWord::int(step)];
            let res = ring.push_frame(&mut heap, &frame);
            release_all(&mut heap, frame)?;
            if res.is_ok() {
                pushed += 1;
            }
        }
        if pushed > 0 {
            if let Ok(snap) = ring.snapshot_array(&mut heap) {
                heap.release(snap)?;
            }
            if let Ok(part) = ring.slice_last_k(&mut heap, 2) {
                heap.release(part)?;
            }
        }
        ring.release_into(&mut heap)?;
        assert_eq!(
            heap.live_objects(),
            0,
            "OOM sweep leaked objects at limit={limit}"
        );
    }

    // 2. OOM budget guard on FullHistory push_scalars, push_sentinel_scalars, and FrameBank.
    let mut tiny = RtHeap::with_memory_limit(16);
    let mut fh = FrameRing::new(FrameRetention::FullHistory, 2)?;
    assert!(matches!(
        fh.push_scalars(&mut tiny, &[Word::int(1), Word::int(2)]),
        Err(FrameRingError::Rt(RtError::OutOfMemory { .. }))
    ));
    assert_eq!(fh.retained_len(), 0);
    assert!(matches!(
        fh.push_sentinel_scalars(&mut tiny, &[Word::int(1), Word::int(2)]),
        Err(FrameRingError::Rt(RtError::OutOfMemory { .. }))
    ));
    assert_eq!(fh.sentinel_count(), 0);
    fh.release_into(&mut tiny)?;

    let mut fh_bank = FrameBank::new(&[FrameRetention::FullHistory, FrameRetention::FullHistory])?;
    assert!(matches!(
        fh_bank.push_step_scalars(&mut tiny, &[Word::int(1), Word::int(2)]),
        Err(FrameRingError::Rt(RtError::OutOfMemory { .. }))
    ));
    assert_eq!(fh_bank.var_ring(0)?.retained_len(), 0);
    assert_eq!(fh_bank.var_ring(1)?.retained_len(), 0);
    fh_bank.release_into(&mut tiny)?;

    // 3. Invalid capacities & overflow.
    assert!(matches!(
        FrameRing::new(FrameRetention::FixedRing(0), 1),
        Err(FrameRingError::InvalidCapacity {
            mode: "FixedRing",
            cap: 0
        })
    ));
    assert!(matches!(
        FrameRing::new(FrameRetention::BoundedHistory(0), 1),
        Err(FrameRingError::InvalidCapacity {
            mode: "BoundedHistory",
            cap: 0
        })
    ));
    assert!(matches!(
        FrameRing::new(FrameRetention::FixedRing(u32::MAX), usize::MAX / 2),
        Err(FrameRingError::CapacityOverflow)
    ));

    // 4. SlotCountMismatch, HeapWordRequiresOwned, and CrossHeapMismatch.
    let mut h1 = RtHeap::new();
    let mut h2 = RtHeap::new();
    let mut ring = FrameRing::new(FrameRetention::FixedRing(2), 2)?;
    assert!(matches!(
        ring.push_scalars(&mut h1, &[Word::int(1)]),
        Err(FrameRingError::SlotCountMismatch {
            expected: 2,
            actual: 1
        })
    ));

    let s1 = h1.alloc_rope_str_owned("h1-heap-string-payload")?;
    let raw_ptr = s1.as_raw_word();
    assert!(matches!(
        ring.push_scalars(&mut h1, &[raw_ptr, Word::int(0)]),
        Err(FrameRingError::HeapWordRequiresOwned)
    ));
    assert!(matches!(
        ring.push_sentinel_scalars(&mut h1, &[raw_ptr, Word::int(0)]),
        Err(FrameRingError::HeapWordRequiresOwned)
    ));

    let f1 = vec![s1, OwnedWord::int(1)];
    ring.push_frame(&mut h1, &f1)?;
    release_all(&mut h1, f1)?;

    // Cross-heap rejection on push, lookup, snapshot, clear, plus scalar & OOB edge coverage.
    let s2 = h2.alloc_rope_str_owned("h2-heap-string-payload")?;
    let f2 = vec![s2, OwnedWord::int(2)];
    assert!(matches!(
        ring.push_frame(&mut h2, &f2),
        Err(FrameRingError::CrossHeapMismatch)
    ));
    assert!(matches!(
        ring.push_frame(&mut h1, &f2),
        Err(FrameRingError::Rt(RtError::RefCount { .. }))
    ));
    assert!(matches!(
        ring.push_frame(&mut h1, &f2[..1]),
        Err(FrameRingError::SlotCountMismatch { .. })
    ));
    assert!(matches!(
        ring.push_scalars(&mut h2, &[Word::int(1), Word::int(2)]),
        Err(FrameRingError::CrossHeapMismatch)
    ));
    assert!(matches!(
        ring.push_sentinel(&mut h1, &f2[..1]),
        Err(FrameRingError::SlotCountMismatch { .. })
    ));
    assert!(matches!(
        ring.push_sentinel(&mut h1, &f2),
        Err(FrameRingError::Rt(RtError::RefCount { .. }))
    ));
    assert!(matches!(
        ring.push_sentinel_scalars(&mut h1, &[Word::int(1)]),
        Err(FrameRingError::SlotCountMismatch { .. })
    ));
    assert!(matches!(
        ring.push_sentinel_scalars(&mut h2, &[Word::int(1), Word::int(2)]),
        Err(FrameRingError::CrossHeapMismatch)
    ));
    assert!(matches!(
        ring.push_owned_refs(&mut h1, &[]),
        Err(FrameRingError::SlotCountMismatch { .. })
    ));
    assert!(matches!(
        ring.push_owned_refs(&mut h1, &[&f2[0], &f2[1]]),
        Err(FrameRingError::Rt(RtError::RefCount { .. }))
    ));
    assert!(matches!(
        ring.push_owned_refs(&mut h2, &[&f2[0], &f2[1]]),
        Err(FrameRingError::CrossHeapMismatch)
    ));

    // Scalar get_relative_{ref,owned}, get_abs_{ref,owned}, latest_owned + OOB & cross-heap errors.
    assert_eq!(ring.get_relative_ref(&h1, 1, 1)?.as_int(), Some(1));
    assert_eq!(ring.get_abs_ref(&h1, 0, 1)?.as_int(), Some(1));
    let rel_sc = ring.get_relative_owned(&mut h1, 1, 1)?;
    assert_eq!(rel_sc.as_int(), Some(1));
    h1.release(rel_sc)?;
    let abs_sc = ring.get_abs_owned(&mut h1, 0, 1)?;
    assert_eq!(abs_sc.as_int(), Some(1));
    h1.release(abs_sc)?;
    let lat_sc = ring.latest_owned(&mut h1, 1)?;
    assert_eq!(lat_sc.as_int(), Some(1));
    h1.release(lat_sc)?;

    assert!(matches!(
        ring.get_relative_ref(&h2, 1, 0),
        Err(FrameRingError::CrossHeapMismatch)
    ));
    assert!(matches!(
        ring.get_relative_ref(&h1, 9, 0),
        Err(FrameRingError::OutOfBounds { .. })
    ));
    assert!(matches!(
        ring.get_relative_owned(&mut h2, 1, 0),
        Err(FrameRingError::CrossHeapMismatch)
    ));
    assert!(matches!(
        ring.get_relative_owned(&mut h1, 9, 0),
        Err(FrameRingError::OutOfBounds { .. })
    ));
    assert!(matches!(
        ring.get_abs_ref(&h2, 0, 0),
        Err(FrameRingError::CrossHeapMismatch)
    ));
    assert!(matches!(
        ring.get_abs_ref(&h1, 99, 0),
        Err(FrameRingError::OutOfBounds { .. })
    ));
    assert!(matches!(
        ring.get_abs_owned(&mut h2, 0, 0),
        Err(FrameRingError::CrossHeapMismatch)
    ));
    assert!(matches!(
        ring.get_abs_owned(&mut h1, 99, 0),
        Err(FrameRingError::OutOfBounds { .. })
    ));
    assert!(matches!(
        ring.latest_owned(&mut h2, 0),
        Err(FrameRingError::CrossHeapMismatch)
    ));
    assert!(matches!(
        ring.latest_owned(&mut h1, 9),
        Err(FrameRingError::OutOfBounds { .. })
    ));
    assert!(matches!(
        ring.snapshot_array(&mut h2),
        Err(FrameRingError::CrossHeapMismatch)
    ));
    assert!(matches!(
        ring.clear(&mut h2),
        Err(FrameRingError::CrossHeapMismatch)
    ));

    // Wide (> 8 slots) cross-heap error path.
    let mut wide_err = FrameRing::new(FrameRetention::FixedRing(2), 10)?;
    let mut bad_wide: Vec<OwnedWord> = (0..9).map(OwnedWord::int).collect();
    bad_wide.push(h2.alloc_rope_str_owned("wrong-heap-rope-payload")?);
    assert!(matches!(
        wide_err.push_frame(&mut h1, &bad_wide),
        Err(FrameRingError::Rt(RtError::RefCount { .. }))
    ));
    release_all(&mut h2, bad_wide)?;
    wide_err.release_into(&mut h1)?;

    // Empty ring latest_slot OOB and empty slice_last_k OOM error path.
    let empty_ring = FrameRing::new(FrameRetention::FixedRing(2), 1)?;
    assert!(matches!(
        empty_ring.latest_slot(0),
        Err(FrameRingError::OutOfBounds { .. })
    ));
    let mut zero_budget = RtHeap::with_memory_limit(0);
    assert!(matches!(
        empty_ring.slice_last_k(&mut zero_budget, 0),
        Err(FrameRingError::Rt(RtError::OutOfMemory { .. }))
    ));
    empty_ring.release_into(&mut h1)?;

    release_all(&mut h2, f2)?;
    ring.release_into(&mut h1)?;

    // FrameBank negative controls: invalid capacity, slot mismatch, HeapWordRequiresOwned,
    // cross-heap, out-of-range var_idx, and OOM budget failure.
    assert!(matches!(
        FrameBank::new(&[FrameRetention::FixedRing(0)]),
        Err(FrameRingError::InvalidCapacity { .. })
    ));
    let mut bank = FrameBank::new(&[FrameRetention::FixedRing(2), FrameRetention::FullHistory])?;
    assert!(matches!(
        bank.get_var_relative(9, 1),
        Err(FrameRingError::OutOfBounds { .. })
    ));
    assert!(matches!(
        bank.get_var_abs(9, 0),
        Err(FrameRingError::OutOfBounds { .. })
    ));
    assert!(matches!(
        bank.get_var_latest(9),
        Err(FrameRingError::OutOfBounds { .. })
    ));
    assert!(matches!(
        bank.slice_var_last_k(&mut h1, 9, 1),
        Err(FrameRingError::OutOfBounds { .. })
    ));
    assert!(matches!(
        bank.push_step_scalars(&mut h1, &[Word::int(1)]),
        Err(FrameRingError::SlotCountMismatch {
            expected: 2,
            actual: 1
        })
    ));
    let b1 = h1.alloc_rope_str_owned("bank-h1-heap-payload")?;
    let b_raw = b1.as_raw_word();
    assert!(matches!(
        bank.push_step_scalars(&mut h1, &[b_raw, Word::int(0)]),
        Err(FrameRingError::HeapWordRequiresOwned)
    ));
    let brow = vec![b1, OwnedWord::int(7)];
    assert!(matches!(
        bank.push_step(&mut h1, &brow[..1]),
        Err(FrameRingError::SlotCountMismatch {
            expected: 2,
            actual: 1
        })
    ));
    bank.push_step(&mut h1, &brow)?;
    release_all(&mut h1, brow)?;
    let b2 = h2.alloc_rope_str_owned("bank-h2-heap-payload")?;
    let brow2 = vec![b2, OwnedWord::int(9)];
    assert!(matches!(
        bank.push_step(&mut h2, &brow2),
        Err(FrameRingError::CrossHeapMismatch)
    ));
    assert!(matches!(
        bank.push_step(&mut h1, &brow2),
        Err(FrameRingError::Rt(RtError::RefCount { .. }))
    ));
    assert!(matches!(
        bank.push_step_scalars(&mut h2, &[Word::int(1), Word::int(2)]),
        Err(FrameRingError::CrossHeapMismatch)
    ));
    assert!(matches!(
        bank.slice_var_last_k(&mut h2, 0, 1),
        Err(FrameRingError::CrossHeapMismatch)
    ));
    assert!(matches!(
        bank.clear(&mut h2),
        Err(FrameRingError::CrossHeapMismatch)
    ));
    release_all(&mut h2, brow2)?;
    bank.release_into(&mut h1)?;

    let mut bank_oom = FrameBank::new(&[FrameRetention::FullHistory])?;
    let mut oom_h = RtHeap::with_memory_limit(0);
    assert!(matches!(
        bank_oom.push_step(&mut oom_h, &[OwnedWord::int(1)]),
        Err(FrameRingError::Rt(RtError::OutOfMemory { .. }))
    ));
    assert!(matches!(
        bank_oom.slice_var_last_k(&mut oom_h, 0, 0),
        Err(FrameRingError::Rt(RtError::OutOfMemory { .. }))
    ));
    let mut ok_h = RtHeap::with_memory_limit(24);
    bank_oom.push_step(&mut ok_h, &[OwnedWord::int(5)])?;
    assert!(matches!(
        bank_oom.slice_var_last_k(&mut ok_h, 0, 1),
        Err(FrameRingError::Rt(RtError::OutOfMemory { .. }))
    ));
    bank_oom.release_into(&mut ok_h)?;
    assert_eq!(ok_h.live_objects(), 0);

    assert_eq!(h1.live_objects(), 0);
    assert_eq!(h2.live_objects(), 0);
    Ok(())
}
