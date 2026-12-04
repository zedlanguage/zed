//! Regression tests for `R4-R2-T1` runtime fixes:
//! - Plain closure `#update` callbacks returning foreign-heap [`OwnedWord`]s surface
//!   [`PatchError::ForeignOutput`] so callers release the rejected word on its true owning
//!   heap with `live_objects() == 0` across `PMap`, `PVec`, and `HeapOriginSeq`.
//! - Dropping an undrained [`RetireQueue`] never panics in debug or release builds, while
//!   [`RetireQueue::into_empty`] explicitly reports pending count.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;

use zed_rt::{
    EditRank, HeapEditOp, HeapIndexEdit, HeapKeyedEdit, HeapOriginSeq, HeapSeqSpliceEdit,
    HeapSpliceKey, OwnedWord, PamError, PatchAtoms, PatchError, RetireEnqueueOutcome, RetireQueue,
    RtError, RtHeap, patch_pmap_owned, patch_pvec_owned, splice_pvec_owned,
};

type TestResult = Result<(), Box<dyn Error>>;

#[test]
fn plain_closure_foreign_heap_output_recovered_zero_leaks() -> TestResult {
    let atoms = PatchAtoms::canonical();
    let mut local = RtHeap::new();
    let foreign = RefCell::new(RtHeap::new());

    let k = OwnedWord::int(7);
    let v = local.alloc_rope_str_owned("local-v")?;

    // Plain closure updater (NOT a custom `HeapUpdateFn` struct!) emitting a foreign-heap rope.
    let foreign_closure = |_heap: &mut RtHeap, _old: &OwnedWord| -> Result<OwnedWord, RtError> {
        foreign
            .borrow_mut()
            .alloc_rope_str_owned("foreign-leak-proof")
    };

    // 1. PMap patch with plain closure updater.
    let map = local.alloc_pmap_owned(&[(&k, &v)])?;
    let err = patch_pmap_owned(
        &mut local,
        &map,
        &[HeapKeyedEdit {
            key: &k,
            rank: EditRank(0),
            op: HeapEditOp::Update(&foreign_closure),
        }],
        atoms,
    )
    .unwrap_err();
    assert!(err.source().is_some());
    assert!(!err.to_string().is_empty());
    let (rt_err, rejected) = err.into_foreign_output()?;
    assert!(matches!(rt_err, RtError::RefCount { .. }));
    foreign.borrow_mut().release(rejected)?;
    assert_eq!(foreign.borrow().live_objects(), 0);
    local.release(map)?;

    // 2. PVec patch and splice with plain closure updater.
    let pv = local.alloc_pvec_owned(&[&v])?;
    let err_pv = patch_pvec_owned(
        &mut local,
        &pv,
        &[HeapIndexEdit {
            index: 0,
            rank: EditRank(0),
            op: HeapEditOp::Update(&foreign_closure),
        }],
        atoms,
    )
    .unwrap_err();
    let (_, rej_pv) = err_pv.into_foreign_output()?;
    foreign.borrow_mut().release(rej_pv)?;

    let err_sp = splice_pvec_owned(
        &mut local,
        &pv,
        &[HeapIndexEdit {
            index: 0,
            rank: EditRank(0),
            op: HeapEditOp::Update(&foreign_closure),
        }],
        atoms,
    )
    .unwrap_err();
    let (_, rej_sp) = err_sp.into_foreign_output()?;
    foreign.borrow_mut().release(rej_sp)?;
    local.release(pv)?;

    // 3. HeapOriginSeq patch and splice with plain closure updater.
    let seq = HeapOriginSeq::from_entries(&mut local, &[(&k, &v)])?;
    let err_sq = seq
        .patch(
            &mut local,
            &[HeapKeyedEdit {
                key: &k,
                rank: EditRank(0),
                op: HeapEditOp::Update(&foreign_closure),
            }],
            atoms,
        )
        .unwrap_err();
    let (_, rej_sq) = err_sq.into_foreign_output()?;
    foreign.borrow_mut().release(rej_sq)?;

    let err_sq_sp = seq
        .splice(
            &mut local,
            &[HeapSeqSpliceEdit {
                target: HeapSpliceKey::Origin(&k),
                rank: EditRank(0),
                op: HeapEditOp::Update(&foreign_closure),
                insert_origin_key: None,
            }],
            atoms,
        )
        .unwrap_err();
    let (_, rej_sq_sp) = err_sq_sp.into_foreign_output()?;
    foreign.borrow_mut().release(rej_sq_sp)?;
    seq.release(&mut local)?;

    // 4. PatchError Clone, PartialEq, and into_foreign_output non-foreign fallback coverage.
    let all_errs = [
        PatchError::RankLevelInsertDelete,
        PatchError::SeqPatchInsertRejected,
        PatchError::DuplicateEditRank,
        PatchError::DuplicateOriginKey,
        PatchError::MissingInsertOriginKey,
        PatchError::Pam(PamError::RefCountOverflow),
        PatchError::Rt(RtError::NotHeapPtr { tag: 0 }),
    ];
    for e in &all_errs {
        assert_eq!(&e.clone(), e);
    }
    assert_ne!(
        PatchError::DuplicateEditRank,
        PatchError::DuplicateOriginKey
    );
    assert!(matches!(
        PatchError::DuplicateEditRank.into_foreign_output(),
        Err(PatchError::DuplicateEditRank)
    ));
    let fo1 = PatchError::ForeignOutput {
        error: RtError::NotHeapPtr { tag: 0 },
        rejected: OwnedWord::int(9),
    };
    let fo2 = PatchError::ForeignOutput {
        error: RtError::NotHeapPtr { tag: 0 },
        rejected: OwnedWord::int(9),
    };
    assert_eq!(fo1, fo2);
    assert_eq!(fo1.clone(), PatchError::Rt(RtError::NotHeapPtr { tag: 0 }));

    local.release(v)?;
    assert_eq!(local.live_objects(), 0);
    assert_eq!(local.stats().live_bytes, 0);
    assert_eq!(foreign.borrow().live_objects(), 0);
    assert_eq!(foreign.borrow().stats().live_bytes, 0);
    Ok(())
}

#[test]
fn retire_queue_drop_never_panics_when_undrained_and_into_empty_checks() -> TestResult {
    // 1. Dropping an undrained RetireQueue in debug mode must NOT panic (unwind-safe).
    {
        let mut heap = RtHeap::new();
        let tup = heap.alloc_tuple_owned(&[&OwnedWord::int(1), &OwnedWord::int(2)])?;
        let mut rq = RetireQueue::new();
        let outcome = rq.retire_owned(&mut heap, tup)?;
        assert!(matches!(outcome, RetireEnqueueOutcome::Enqueued { .. }));
        assert_eq!(rq.pending_queued(), 1);
        // Intentionally let `rq` leave scope while non-empty; must never panic!
    }

    // 2. `into_empty()` reports `Err(pending)` when undrained without panicking.
    {
        let mut heap = RtHeap::new();
        let tup = heap.alloc_tuple_owned(&[&OwnedWord::int(3), &OwnedWord::int(4)])?;
        let mut rq = RetireQueue::new();
        let _ = rq.retire_owned(&mut heap, tup)?;
        assert_eq!(rq.into_empty(), Err(1));
    }

    // 3. `into_empty()` returns `Ok(())` when drained cleanly with zero live objects.
    let mut heap = RtHeap::new();
    let tup = heap.alloc_tuple_owned(&[&OwnedWord::int(5), &OwnedWord::int(6)])?;
    let mut rq = RetireQueue::new();
    let _ = rq.retire_owned(&mut heap, tup)?;
    let drained = rq.drain_all(&mut heap)?;
    assert_eq!(drained.freed_objects, 1);
    assert_eq!(rq.into_empty(), Ok(()));
    assert_eq!(heap.live_objects(), 0);
    assert_eq!(heap.stats().live_bytes, 0);
    Ok(())
}
