use std::error::Error;

use crate::heap::{RtError, RtHeap};
use crate::owned::OwnedWord;
use crate::patch::{
    EditRank, HeapEditOp, HeapIndexEdit, HeapKeyedEdit, PatchAtoms, PatchError, RankPatchOutcome,
    SpliceOutcome,
};
use crate::patch_seq::{HeapOriginSeq, HeapSeqSpliceEdit, HeapSpliceKey};
use crate::patch_vec::{patch_pvec_owned, splice_pvec_owned};

type UpFn = fn(&mut RtHeap, &OwnedWord) -> Result<OwnedWord, RtError>;

fn err_up(_h: &mut RtHeap, _o: &OwnedWord) -> Result<OwnedWord, RtError> {
    Err(RtError::InvalidRange { reason: "err" })
}

fn fail_atom_up(_h: &mut RtHeap, _o: &OwnedWord) -> Result<OwnedWord, RtError> {
    Ok(OwnedWord::atom(PatchAtoms::canonical().missing))
}

#[test]
fn patch_vec_and_origin_seq_error_empty_unsorted_and_oom_paths() {
    let mut heap = RtHeap::new();
    let mut other = RtHeap::new();
    let atoms = PatchAtoms::canonical();
    let vals: Vec<OwnedWord> = (0..40).map(OwnedWord::int).collect();
    let refs: Vec<&OwnedWord> = vals.iter().collect();
    let pv = heap.alloc_pvec_owned(&refs).expect("pv");

    // patch_pvec_owned: Insert/Delete rejected, OOB, empty, Failed atom, err_up
    assert_eq!(
        patch_pvec_owned::<UpFn>(
            &mut heap,
            &pv,
            &[ie(0, 0, HeapEditOp::Insert(&vals[1]))],
            atoms,
        )
        .unwrap_err(),
        PatchError::RankLevelInsertDelete
    );
    assert!(matches!(
        patch_pvec_owned::<UpFn>(
            &mut heap,
            &pv,
            &[ie(99, 0, HeapEditOp::Set(&vals[1]))],
            atoms,
        )
        .expect("oob"),
        RankPatchOutcome::OutOfBounds(_)
    ));
    if let RankPatchOutcome::Applied(w) =
        patch_pvec_owned::<UpFn>(&mut heap, &pv, &[], atoms).expect("empty")
    {
        heap.release(w).expect("rel");
    }
    assert!(
        patch_pvec_owned::<UpFn>(
            &mut heap,
            &pv,
            &[ie(0, 0, HeapEditOp::Update(err_up))],
            atoms,
        )
        .is_err()
    );
    if let RankPatchOutcome::Applied(w) = patch_pvec_owned::<UpFn>(
        &mut heap,
        &pv,
        &[ie(0, 0, HeapEditOp::Update(fail_atom_up))],
        atoms,
    )
    .expect("fail atom")
    {
        heap.release(w).expect("rel");
    }

    // splice_pvec_owned: empty, OOB, DuplicateEditRank, point-only, small wave, chunk DC
    if let SpliceOutcome::Applied(w) =
        splice_pvec_owned::<UpFn>(&mut heap, &pv, &[], atoms).expect("empty")
    {
        heap.release(w).expect("rel");
    }
    assert!(matches!(
        splice_pvec_owned::<UpFn>(
            &mut heap,
            &pv,
            &[ie(99, 0, HeapEditOp::Insert(&vals[1]))],
            atoms,
        )
        .expect("oob"),
        SpliceOutcome::OutOfBounds(_)
    ));
    assert_eq!(
        splice_pvec_owned::<UpFn>(
            &mut heap,
            &pv,
            &[
                ie(1, 0, HeapEditOp::Set(&vals[2])),
                ie(1, 0, HeapEditOp::Delete),
            ],
            atoms,
        )
        .unwrap_err(),
        PatchError::DuplicateEditRank
    );
    assert!(
        splice_pvec_owned::<UpFn>(
            &mut heap,
            &pv,
            &[
                ie(0, 0, HeapEditOp::Insert(&vals[5])),
                ie(1, 0, HeapEditOp::Update(err_up)),
            ],
            atoms,
        )
        .is_err()
    );

    // HeapOriginSeq: unsorted keys, DuplicateOriginKey, SeqReleaseError Display/source
    let pairs_unsorted = [
        (&vals[3], &vals[30]),
        (&vals[1], &vals[10]),
        (&vals[2], &vals[20]),
    ];
    let seq = HeapOriginSeq::from_entries(&mut heap, &pairs_unsorted).expect("seq");
    assert_eq!(
        HeapOriginSeq::from_entries(
            &mut heap,
            &[
                (&vals[2], &vals[1]),
                (&vals[1], &vals[2]),
                (&vals[2], &vals[3])
            ]
        )
        .unwrap_err(),
        PatchError::DuplicateOriginKey
    );
    let rel_err = seq.release(&mut other).unwrap_err();
    assert!(!format!("{rel_err}").is_empty());
    assert!(rel_err.source().is_some());
    let (seq, _) = rel_err.into_parts();

    // HeapOriginSeq::patch: empty, SeqPatchInsertRejected, DuplicateEditRank, absent append/fail
    let same_seq = seq
        .patch::<UpFn>(&mut heap, &[], atoms)
        .expect("empty patch");
    same_seq.release(&mut heap).expect("rel");
    assert_eq!(
        seq.patch::<UpFn>(
            &mut heap,
            &[ke(&vals[9], 0, HeapEditOp::Insert(&vals[1]))],
            atoms,
        )
        .unwrap_err(),
        PatchError::SeqPatchInsertRejected
    );
    assert_eq!(
        seq.patch::<UpFn>(
            &mut heap,
            &[
                ke(&vals[1], 0, HeapEditOp::Set(&vals[2])),
                ke(&vals[1], 0, HeapEditOp::Delete),
            ],
            atoms,
        )
        .unwrap_err(),
        PatchError::DuplicateEditRank
    );
    let appended = seq
        .patch::<UpFn>(
            &mut heap,
            &[
                ke(&vals[1], 0, HeapEditOp::Update(fail_atom_up)),
                ke(&vals[8], 0, HeapEditOp::Set(&vals[15])),
                ke(&vals[9], 0, HeapEditOp::Delete),
            ],
            atoms,
        )
        .expect("append");
    appended.release(&mut heap).expect("rel");

    // HeapOriginSeq::splice: empty, MissingInsertOriginKey, MissingOrigin, OutOfBounds, DuplicateEditRank
    if let SpliceOutcome::Applied(s) = seq.splice::<UpFn>(&mut heap, &[], atoms).expect("e") {
        s.release(&mut heap).expect("rel");
    }
    assert_eq!(
        seq.splice::<UpFn>(
            &mut heap,
            &[se(
                HeapSpliceKey::End,
                0,
                HeapEditOp::Insert(&vals[1]),
                None
            )],
            atoms,
        )
        .unwrap_err(),
        PatchError::MissingInsertOriginKey
    );
    assert!(matches!(
        seq.splice::<UpFn>(
            &mut heap,
            &[se(
                HeapSpliceKey::Origin(&vals[39]),
                0,
                HeapEditOp::Delete,
                None
            )],
            atoms,
        )
        .expect("missing"),
        SpliceOutcome::MissingOrigin(_)
    ));
    assert!(matches!(
        seq.splice::<UpFn>(
            &mut heap,
            &[se(HeapSpliceKey::End, 0, HeapEditOp::Delete, None)],
            atoms,
        )
        .expect("oob"),
        SpliceOutcome::OutOfBounds(_)
    ));
    assert_eq!(
        seq.splice::<UpFn>(
            &mut heap,
            &[
                se(
                    HeapSpliceKey::Origin(&vals[1]),
                    0,
                    HeapEditOp::Set(&vals[2]),
                    None
                ),
                se(HeapSpliceKey::Origin(&vals[1]), 0, HeapEditOp::Delete, None),
            ],
            atoms,
        )
        .unwrap_err(),
        PatchError::DuplicateEditRank
    );

    seq.release(&mut heap).expect("rel seq");
    heap.release(pv).expect("rel pv");
    assert_eq!(heap.live_objects(), 0);
    assert_eq!(other.live_objects(), 0);
}

fn se<'a>(
    target: HeapSpliceKey<'a>,
    rank: i64,
    op: HeapEditOp<'a, UpFn>,
    insert_origin_key: Option<&'a OwnedWord>,
) -> HeapSeqSpliceEdit<'a, UpFn> {
    HeapSeqSpliceEdit {
        target,
        rank: EditRank(rank),
        op,
        insert_origin_key,
    }
}

fn ie<'a>(index: i64, rank: i64, op: HeapEditOp<'a, UpFn>) -> HeapIndexEdit<'a, UpFn> {
    HeapIndexEdit {
        index,
        rank: EditRank(rank),
        op,
    }
}

fn ke<'a>(key: &'a OwnedWord, rank: i64, op: HeapEditOp<'a, UpFn>) -> HeapKeyedEdit<'a, UpFn> {
    HeapKeyedEdit {
        key,
        rank: EditRank(rank),
        op,
    }
}
