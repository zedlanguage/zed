//! Dedicated non-vacuous regression tests for Ring-`R4` `zed-rt` wavefront,
//! frame-ring, retire-queue, and immortal-RC invariants (overflow safety, tiled
//! hyperplane parity, recoverable wrong-heap release, unified host-byte budgets,
//! wide-indexed chunked retirement, corrupt-header teardown, and `RC_FRAME_IMMORTAL`).

use std::cell::RefCell;
use std::error::Error;

use zed_rt::frame_ring::{FrameBankReleaseError, FrameRingReleaseError};
use zed_rt::heap::RC_FRAME_IMMORTAL;
use zed_rt::patch::SeqReleaseError;
use zed_rt::word::Word;
use zed_rt::{
    CellOutcome, DpDep2D, EditRank, FrameBank, FrameRetention, FrameRing, FrameRingError,
    HeapEditOp, HeapKeyedEdit, HeapOriginSeq, HeapUpdateFn, HeartbeatConfig, HeartbeatScheduler,
    OwnedWord, PatchAtoms, PatchError, RC_ATOMIC_BIT, RcHeader, RetireEnqueueOutcome, RetireQueue,
    RtError, RtHeap, SkewSchedule2D, WavefrontError, patch_pmap_owned, plan_wavefront_skew_2d,
    rc_count_of, rc_is_atomic, wavefront_grid_step,
};

type TestResult = Result<(), Box<dyn Error>>;

#[test]
fn wavefront_tiling_general_ab_and_overflow_bounds() -> TestResult {
    // 1. Overflow boundary checks for `SkewSchedule2D::{wave_of, total_waves, checked_total_waves}`.
    let max_sched = SkewSchedule2D {
        a: i64::MAX,
        b: i64::MAX,
        min_wave_step: 1,
        tile_rows: 1,
        tile_cols: 1,
    };
    assert_eq!(max_sched.wave_of(usize::MAX, usize::MAX), i64::MAX);
    assert_eq!(max_sched.wave_of(0, 0), 0);
    assert_eq!(max_sched.total_waves(usize::MAX, usize::MAX), usize::MAX);
    assert!(matches!(
        max_sched.checked_total_waves(usize::MAX, usize::MAX),
        Err(WavefrontError::InvalidGridDims { .. })
    ));

    let neg_sched = SkewSchedule2D {
        a: i64::MIN,
        b: i64::MIN,
        min_wave_step: 1,
        tile_rows: 1,
        tile_cols: 1,
    };
    assert_eq!(neg_sched.wave_of(usize::MAX, usize::MAX), i64::MIN);

    let unit_sched = SkewSchedule2D {
        a: 1,
        b: 1,
        min_wave_step: 1,
        tile_rows: 1,
        tile_cols: 1,
    };
    let max_i64 = i64::MAX as usize;
    let half = max_i64 / 2;
    assert_eq!(
        unit_sched.checked_total_waves(half + 1, max_i64 - half),
        Ok(max_i64)
    );
    assert!(matches!(
        unit_sched.checked_total_waves(half + 1, max_i64 - half + 1),
        Err(WavefrontError::InvalidGridDims { .. })
    ));
    // Exercise individual `checked_mul` overflow branches for p1 and p2 as well as `p1 + p2`.
    let big_a = SkewSchedule2D {
        a: i64::MAX,
        b: 1,
        min_wave_step: 1,
        tile_rows: 1,
        tile_cols: 1,
    };
    assert!(matches!(
        big_a.checked_total_waves(4, 1),
        Err(WavefrontError::InvalidGridDims { .. })
    ));
    let big_b = SkewSchedule2D {
        a: 1,
        b: i64::MAX,
        min_wave_step: 1,
        tile_rows: 1,
        tile_cols: 1,
    };
    assert!(matches!(
        big_b.checked_total_waves(1, 4),
        Err(WavefrontError::InvalidGridDims { .. })
    ));

    // 2. General (a, b) schedules (coprime, gcd > 1, thin skewed grid) x tile sizes x workers.
    let thin_sched = plan_wavefront_skew_2d(&[DpDep2D { di: 1, dj: -24 }], 4, 2)?;
    assert_eq!(thin_sched.a, 25);
    assert_eq!(thin_sched.b, 1);

    let cases = [
        (24usize, 2usize, thin_sched),
        (
            18,
            15,
            SkewSchedule2D {
                a: 6,
                b: 9,
                min_wave_step: 1,
                tile_rows: 2,
                tile_cols: 3,
            },
        ),
        (
            16,
            16,
            SkewSchedule2D {
                a: 3,
                b: 5,
                min_wave_step: 1,
                tile_rows: 4,
                tile_cols: 4,
            },
        ),
        (
            20,
            2,
            SkewSchedule2D {
                a: 3,
                b: 50,
                min_wave_step: 1,
                tile_rows: 4,
                tile_cols: 1,
            },
        ),
        (
            2,
            20,
            SkewSchedule2D {
                a: 50,
                b: 3,
                min_wave_step: 1,
                tile_rows: 1,
                tile_cols: 4,
            },
        ),
        (
            2,
            5,
            SkewSchedule2D {
                a: 1,
                b: 10,
                min_wave_step: 1,
                tile_rows: 1,
                tile_cols: 2,
            },
        ),
    ];

    for (rows, cols, sched) in cases {
        let mut expected = vec![0i64; rows * cols];
        for r in 0..rows {
            for c in 0..cols {
                expected[r * cols + c] = (r as i64) * 1000 + (c as i64) + 1;
            }
        }
        let mut seq_grid = vec![0i64; rows * cols];
        wavefront_grid_step(None, rows, cols, sched, &mut seq_grid, &|r, c, _| {
            CellOutcome::Ok((r as i64) * 1000 + (c as i64) + 1)
        })?;
        assert_eq!(seq_grid, expected);

        for workers in [1usize, 2, 4] {
            let hb = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 4))?;
            let mut par_grid = vec![0i64; rows * cols];
            wavefront_grid_step(Some(&hb), rows, cols, sched, &mut par_grid, &|r, c, _| {
                CellOutcome::Ok((r as i64) * 1000 + (c as i64) + 1)
            })?;
            hb.shutdown();
            assert_eq!(par_grid, expected);
        }
    }

    // Verify lexicographic failure-atom precedence under tiled parallel execution!
    let tiled = SkewSchedule2D {
        a: 1,
        b: 1,
        min_wave_step: 1,
        tile_rows: 3,
        tile_cols: 3,
    };
    let hb = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 4))?;
    let mut fail_grid = vec![0i64; 16 * 16];
    let err = wavefront_grid_step(Some(&hb), 16, 16, tiled, &mut fail_grid, &|r, c, _| {
        if r + c == 12 && (r == 4 || r == 9) {
            CellOutcome::FailAtom(500 + r as u32)
        } else {
            CellOutcome::Ok(1)
        }
    })
    .unwrap_err();
    hb.shutdown();
    assert_eq!(
        err,
        WavefrontError::FailureAtom {
            wave: 12,
            cell_idx: 4 * 16 + 8,
            atom_id: 504,
        }
    );

    // Wide 256 x 256 grid with heartbeat interval 8 ensures mid-stack promotion (`top > 0`).
    let hb_wide = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 8))?;
    let mut wide_grid = vec![0i64; 256 * 256];
    wavefront_grid_step(
        Some(&hb_wide),
        256,
        256,
        unit_sched,
        &mut wide_grid,
        &|r, c, _| CellOutcome::Ok((r + c) as i64),
    )?;
    hb_wide.shutdown();
    assert_eq!(wide_grid[255 * 256 + 255], 510);
    Ok(())
}

#[test]
fn recoverable_wrong_heap_release_and_rejected_updater_output() -> TestResult {
    let mut heap_a = RtHeap::new();
    let mut heap_b = RtHeap::new();
    let rope_a = heap_a.alloc_rope_str_owned("owner-a")?;
    let anchor_b = heap_b.alloc_rope_str_owned("owner-b")?;

    // 1. FrameRing::release_into recovers unmodified ring on CrossHeapMismatch!
    let mut ring = FrameRing::new(FrameRetention::FullHistory, 1)?;
    ring.push_owned_refs(&mut heap_a, &[&rope_a])?;
    let err: FrameRingReleaseError = ring.release_into(&mut heap_b).unwrap_err();
    assert!(!err.to_string().is_empty());
    assert!(err.source().is_some());
    let (recovered_ring, inner_err) = err.into_parts();
    assert!(matches!(inner_err, FrameRingError::CrossHeapMismatch));
    recovered_ring.release_into(&mut heap_a)?;

    // Also exercise `From<FrameRingReleaseError> for WavefrontError` on a temporary heap.
    let mut tmp_h = RtHeap::new();
    let mut tmp_ring = FrameRing::new(FrameRetention::FullHistory, 1)?;
    tmp_ring.push_scalars(&mut tmp_h, &[Word::int(7)])?;
    let wf_err: WavefrontError = tmp_ring.release_into(&mut heap_b).unwrap_err().into();
    assert!(matches!(
        wf_err,
        WavefrontError::FrameRing(FrameRingError::CrossHeapMismatch)
    ));

    // 2. FrameBank::release_into with 2 rings leaves ring 0 untouched on mismatch and recovers bank!
    let mut bank = FrameBank::new(&[FrameRetention::FullHistory, FrameRetention::FixedRing(2)])?;
    let step_vals = [heap_a.retain_owned(&rope_a)?, heap_a.retain_owned(&rope_a)?];
    bank.push_step(&mut heap_a, &step_vals)?;
    for v in step_vals {
        heap_a.release(v)?;
    }
    let bank_err: FrameBankReleaseError = bank.release_into(&mut heap_b).unwrap_err();
    assert!(!bank_err.to_string().is_empty());
    assert!(bank_err.source().is_some());
    let (recovered_bank, inner_bank_err) = bank_err.into_parts();
    assert!(matches!(inner_bank_err, FrameRingError::CrossHeapMismatch));
    recovered_bank.release_into(&mut heap_a)?;

    // 3. HeapOriginSeq::release recovers unmodified sequence on wrong-heap mismatch!
    let k = OwnedWord::int(1);
    let seq = HeapOriginSeq::from_entries(&mut heap_a, &[(&k, &rope_a)])?;
    let seq_err: SeqReleaseError = seq.release(&mut heap_b).unwrap_err();
    assert!(!seq_err.to_string().is_empty());
    assert!(seq_err.source().is_some());
    let (recovered_seq, _) = seq_err.into_parts();
    recovered_seq.release(&mut heap_a)?;

    // 4. HeapUpdateFn::on_rejected_output recovers foreign OwnedWord without leaking on either heap!
    struct ForeignEmitter<'a> {
        foreign: &'a RefCell<RtHeap>,
        rejected_count: &'a RefCell<usize>,
    }
    impl Copy for ForeignEmitter<'_> {}
    impl Clone for ForeignEmitter<'_> {
        fn clone(&self) -> Self {
            *self
        }
    }
    impl HeapUpdateFn for ForeignEmitter<'_> {
        fn apply_heap_update(
            &self,
            _heap: &mut RtHeap,
            _cur: &OwnedWord,
        ) -> Result<OwnedWord, RtError> {
            self.foreign
                .borrow_mut()
                .alloc_rope_str_owned("foreign_heap_update_val")
        }

        fn on_rejected_output(&self, rejected: OwnedWord) -> Option<OwnedWord> {
            *self.rejected_count.borrow_mut() += 1;
            let _ = self.foreign.borrow_mut().release(rejected);
            None
        }
    }

    let foreign_cell = RefCell::new(RtHeap::new());
    let rejected_count = RefCell::new(0usize);
    let emitter = ForeignEmitter {
        foreign: &foreign_cell,
        rejected_count: &rejected_count,
    };
    let map_a = heap_a.alloc_pmap_owned(&[(&k, &rope_a)])?;
    let res = patch_pmap_owned(
        &mut heap_a,
        &map_a,
        &[HeapKeyedEdit {
            key: &k,
            rank: EditRank(0),
            op: HeapEditOp::Update(emitter),
        }],
        PatchAtoms::canonical(),
    );
    assert!(matches!(res, Err(PatchError::Rt(RtError::RefCount { .. }))));
    assert_eq!(*rejected_count.borrow(), 1);
    assert_eq!(foreign_cell.borrow().live_objects(), 0);

    heap_a.release(map_a)?;
    heap_a.release(rope_a)?;
    heap_b.release(anchor_b)?;
    assert_eq!(heap_a.live_objects(), 0);
    assert_eq!(heap_a.stats().live_bytes, 0);
    assert_eq!(heap_b.live_objects(), 0);
    assert_eq!(heap_b.stats().live_bytes, 0);
    Ok(())
}

#[test]
fn frame_ring_host_byte_budget_and_layout_overflow() -> TestResult {
    // 1. Two simultaneous FullHistory rings share RtHeap's memory limit!
    let word_bytes = std::mem::size_of::<Word>() as u64;
    let mut heap = RtHeap::with_memory_limit(2 * word_bytes);
    let mut r1 = FrameRing::new(FrameRetention::FullHistory, 1)?;
    let mut r2 = FrameRing::new(FrameRetention::FullHistory, 1)?;
    r1.push_scalars(&mut heap, &[Word::int(1)])?;
    r2.push_scalars(&mut heap, &[Word::int(2)])?;
    assert_eq!(heap.stats().live_bytes, 2 * word_bytes);
    assert!(matches!(
        r2.push_scalars(&mut heap, &[Word::int(3)]),
        Err(FrameRingError::Rt(RtError::OutOfMemory { .. }))
    ));
    assert_eq!(r1.total_committed(), 1);
    assert_eq!(r2.total_committed(), 1);
    r1.clear(&mut heap)?;
    r2.clear(&mut heap)?;
    assert_eq!(heap.stats().live_bytes, 0);

    // 2. Sentinels + FullHistory frames + ordinary heap object share the same budget!
    let tup_bytes = {
        let mut p = RtHeap::new();
        let t = p.alloc_tuple_owned(&[&OwnedWord::int(7)])?;
        let b = p.stats().live_bytes;
        p.release(t)?;
        b
    };
    let mut heap2 = RtHeap::with_memory_limit(tup_bytes + 4 * word_bytes);
    let tup = heap2.alloc_tuple_owned(&[&OwnedWord::int(7)])?;
    let mut r3 = FrameRing::new(FrameRetention::FullHistory, 2)?;
    r3.push_sentinel_scalars(&mut heap2, &[Word::int(1), Word::int(2)])?;
    r3.push_scalars(&mut heap2, &[Word::int(3), Word::int(4)])?;
    assert!(matches!(
        r3.push_scalars(&mut heap2, &[Word::int(5), Word::int(6)]),
        Err(FrameRingError::Rt(RtError::OutOfMemory { .. }))
    ));
    r3.clear(&mut heap2)?;
    heap2.release(tup)?;
    assert_eq!(heap2.stats().live_bytes, 0);
    assert_eq!(heap2.live_objects(), 0);

    // 3. FrameBank multi-ring OOM rollback restores all rings' storage & reserved bytes!
    let mut heap3 = RtHeap::with_memory_limit(2 * word_bytes);
    let mut bank = FrameBank::new(&[
        FrameRetention::FullHistory,
        FrameRetention::FullHistory,
        FrameRetention::FullHistory,
    ])?;
    assert!(matches!(
        bank.push_step_scalars(&mut heap3, &[Word::int(1), Word::int(2), Word::int(3)]),
        Err(FrameRingError::Rt(RtError::OutOfMemory { .. }))
    ));
    assert_eq!(bank.var_ring(0)?.total_committed(), 0);
    assert_eq!(bank.var_ring(1)?.total_committed(), 0);
    assert_eq!(bank.var_ring(2)?.total_committed(), 0);
    assert_eq!(heap3.stats().live_bytes, 0);
    bank.clear(&mut heap3)?;

    // 4. Layout overflow returns CapacityOverflow (no abort/panic), and 12-slot wide frames work.
    assert!(matches!(
        FrameRing::new(FrameRetention::FixedRing(u32::MAX), usize::MAX / 8),
        Err(FrameRingError::CapacityOverflow)
    ));
    let mut heap4 = RtHeap::new();
    let mut wide = FrameRing::new(FrameRetention::FixedRing(4), 12)?;
    let vals: Vec<OwnedWord> = (0..12)
        .map(|i| heap4.alloc_rope_str_owned(&format!("s{i}")))
        .collect::<Result<_, _>>()?;
    let vrefs: Vec<&OwnedWord> = vals.iter().collect();
    wide.push_sentinel_scalars(&mut heap4, &[Word::int(9); 12])?;
    for _ in 0..8 {
        wide.push_owned_refs(&mut heap4, &vrefs)?;
    }
    assert_eq!(wide.total_committed(), 8);
    wide.release_into(&mut heap4)?;
    for v in vals {
        heap4.release(v)?;
    }
    assert_eq!(heap4.live_objects(), 0);
    assert_eq!(heap4.stats().live_bytes, 0);
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "tests wide-indexed RetireQueue chunking, corrupt-header drop, and RC_FRAME_IMMORTAL"
)]
fn wide_indexed_retire_corrupt_drop_and_immortal_rc() -> TestResult {
    // SAFETY: All raw Words belong to their respective local `RtHeap` instances.
    unsafe {
        let mut heap = RtHeap::new();
        let mut rq = RetireQueue::new();
        let mut children = Vec::with_capacity(1_024);
        for i in 0..1_024i64 {
            children.push(heap.alloc_bigint(1, &[i as u64 + 1])?);
        }
        let wide_tup = heap.alloc_tuple(&children)?;
        for &c in &children {
            heap.dec_rc(c)?;
        }
        assert!(matches!(
            rq.retire_word(&mut heap, wide_tup)?,
            RetireEnqueueOutcome::Enqueued { .. }
        ));
        let step1 = rq.drain_quantum(&mut heap, 1)?;
        assert_eq!(step1.acyclic_bypassed, 32);
        assert_eq!(step1.freed_objects, 32);
        assert_eq!(rq.pending_queued(), 1);
        assert!(!rq.is_empty());

        let mut other = RtHeap::new();
        assert!(matches!(
            rq.drain_quantum(&mut other, 1),
            Err(RtError::RefCount { .. })
        ));
        let rest = rq.drain_all(&mut heap)?;
        assert_eq!(step1.freed_objects + rest.freed_objects, 1_025);
        assert!(rq.is_empty());
        assert_eq!(heap.live_objects(), 0);

        let rec_fields: Vec<(u32, Word)> = (0..96u32)
            .map(|i| Ok((i, heap.alloc_bigint(1, &[u64::from(i) + 1])?)))
            .collect::<Result<_, RtError>>()?;
        let wide_rec = heap.alloc_record(&rec_fields)?;
        for &(_, w) in &rec_fields {
            heap.dec_rc(w)?;
        }
        rq.retire_word(&mut heap, wide_rec)?;
        assert_eq!(rq.drain_quantum(&mut heap, 1)?.acyclic_bypassed, 32);
        assert_eq!(rq.drain_all(&mut heap)?.freed_objects, 65);

        let caps: Vec<Word> = (0..96u64)
            .map(|i| heap.alloc_bigint(1, &[i + 1]))
            .collect::<Result<_, RtError>>()?;
        let wide_cl = heap.alloc_closure(0x999, 1, &caps)?;
        for &w in &caps {
            heap.dec_rc(w)?;
        }
        rq.retire_word(&mut heap, wide_cl)?;
        assert_eq!(rq.drain_quantum(&mut heap, 1)?.acyclic_bypassed, 32);
        assert_eq!(rq.drain_all(&mut heap)?.freed_objects, 65);
        assert_eq!(heap.live_objects(), 0);

        // Corrupt child inside Indexed container frees parent and local dead links.
        let mut h_bad = RtHeap::new();
        let good_child = h_bad.alloc_tuple(&[Word::int(1)])?;
        let bad_leaf = h_bad.alloc_bigint(1, &[99])?;
        let parent = h_bad.alloc_tuple(&[good_child, bad_leaf])?;
        h_bad.dec_rc(good_child)?;
        h_bad.dec_rc(bad_leaf)?;
        let bad_ptr =
            std::ptr::with_exposed_provenance_mut::<RcHeader>(bad_leaf.payload_bits() as usize);
        (*bad_ptr)
            .refcount
            .store(0, std::sync::atomic::Ordering::Relaxed);
        assert!(matches!(
            h_bad.dec_rc_with_telemetry(parent),
            Err(RtError::RefCount { .. })
        ));
        assert_eq!(h_bad.live_objects(), 1);
        (*bad_ptr)
            .refcount
            .store(1, std::sync::atomic::Ordering::Relaxed);
        h_bad.dec_rc(bad_leaf)?;
        assert_eq!(h_bad.live_objects(), 0);

        // RC_FRAME_IMMORTAL == u64::MAX is distinct from RC_ATOMIC_BIT.
        assert_eq!(RC_FRAME_IMMORTAL, u64::MAX);
        assert_ne!(RC_FRAME_IMMORTAL, RC_ATOMIC_BIT);
        assert!(!rc_is_atomic(RC_FRAME_IMMORTAL));
        assert_eq!(rc_count_of(RC_FRAME_IMMORTAL), u64::MAX);

        let mut h_imm = RtHeap::new();
        let imm = h_imm.alloc_tuple(&[Word::int(42)])?;
        let imm_ptr =
            std::ptr::with_exposed_provenance_mut::<RcHeader>(imm.payload_bits() as usize);
        (*imm_ptr)
            .refcount
            .store(RC_FRAME_IMMORTAL, std::sync::atomic::Ordering::Relaxed);
        assert!(!h_imm.is_atomic_rc(imm)?);
        assert_eq!(h_imm.refcount(imm)?, RC_FRAME_IMMORTAL);
        h_imm.inc_rc(imm)?;
        h_imm.dec_rc(imm)?;
        h_imm.inc_rc_atomic(imm)?;
        h_imm.dec_rc_atomic(imm)?;
        h_imm.promote_rc_atomic(imm)?;
        assert!(!h_imm.is_atomic_rc(imm)?);
        assert_eq!(h_imm.refcount(imm)?, RC_FRAME_IMMORTAL);
        (*imm_ptr)
            .refcount
            .store(1, std::sync::atomic::Ordering::Relaxed);
        h_imm.dec_rc(imm)?;
        assert_eq!(h_imm.live_objects(), 0);
    }
    Ok(())
}
