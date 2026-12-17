use crate::heap::{RtError, RtHeap};
use crate::owned::OwnedWord;
use crate::patch::{
    EditRank, HeapEditOp, HeapIndexEdit, HeapKeyedEdit, PatchAtoms, PatchError, RankPatchOutcome,
    SpliceOutcome,
};
use crate::patch_seq::HeapOriginSeq;
use crate::patch_vec::{patch_pvec_owned, splice_pvec_owned};

type UpFn = fn(&mut RtHeap, &OwnedWord) -> Result<OwnedWord, RtError>;

fn err_up(_h: &mut RtHeap, _o: &OwnedWord) -> Result<OwnedWord, RtError> {
    Err(RtError::InvalidRange { reason: "err" })
}

fn fail_atom_up(_h: &mut RtHeap, _o: &OwnedWord) -> Result<OwnedWord, RtError> {
    Ok(OwnedWord::atom(PatchAtoms::canonical().missing))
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

#[test]
fn patch_vec_dc_and_seq_apply_plan_oom_paths() {
    let mut heap = RtHeap::new();
    let atoms = PatchAtoms::canonical();
    let vals: Vec<OwnedWord> = (0..160).map(OwnedWord::int).collect();
    let refs: Vec<&OwnedWord> = vals.iter().collect();

    // 1. Small-vec wave splice with non-empty `out` + err_up (hits patch_vec.rs:404-407)
    let small_pv = heap.alloc_pvec_owned(&refs[..16]).expect("small_pv");
    let e1 = [
        ie(0, 0, HeapEditOp::Insert(&vals[1])),
        ie(2, 0, HeapEditOp::Update(err_up)),
    ];
    assert!(splice_pvec_owned::<UpFn>(&mut heap, &small_pv, &e1, atoms).is_err());
    let e_ok = [
        ie(0, 0, HeapEditOp::Insert(&vals[1])),
        ie(2, 0, HeapEditOp::Set(&vals[9])),
    ];
    if let SpliceOutcome::Applied(w) =
        splice_pvec_owned::<UpFn>(&mut heap, &small_pv, &e_ok, atoms).expect("ok")
    {
        heap.release(w).expect("rel");
    }
    if let SpliceOutcome::Applied(w) = splice_pvec_owned::<UpFn>(
        &mut heap,
        &small_pv,
        &[ie(1, 0, HeapEditOp::Set(&vals[4]))],
        atoms,
    )
    .expect("pt")
    {
        heap.release(w).expect("rel");
    }
    assert!(matches!(
        patch_pvec_owned::<UpFn>(
            &mut heap,
            &small_pv,
            &[ie(-1, 0, HeapEditOp::Set(&vals[1]))],
            atoms
        )
        .expect("neg"),
        RankPatchOutcome::OutOfBounds(_)
    ));
    heap.release(small_pv).expect("rel small_pv");

    // 2. Large chunk-tree DC splice (`len >= 128`): Failed atom, Insert+err_up, tail OOM, join OOM
    let big_pv = heap.alloc_pvec_owned(&refs).expect("big_pv");
    let e2 = [
        ie(10, 0, HeapEditOp::Update(fail_atom_up)),
        ie(160, 0, HeapEditOp::Insert(&vals[5])),
    ];
    if let SpliceOutcome::Applied(w) =
        splice_pvec_owned::<UpFn>(&mut heap, &big_pv, &e2, atoms).expect("dc")
    {
        heap.release(w).expect("rel dc");
    }
    let e3 = [
        ie(20, 0, HeapEditOp::Insert(&vals[3])),
        ie(20, 1, HeapEditOp::Update(err_up)),
    ];
    assert!(splice_pvec_owned::<UpFn>(&mut heap, &big_pv, &e3, atoms).is_err());
    let big_base = heap.stats().live_bytes;
    heap.release(big_pv).expect("rel big_pv");
    let dc_edits = [
        ie(10, 0, HeapEditOp::Insert(&vals[1])),
        ie(80, 0, HeapEditOp::Delete),
        ie(160, 0, HeapEditOp::Insert(&vals[2])),
    ];
    for cap in (0..=4096).step_by(32) {
        let mut h = RtHeap::with_memory_limit(big_base + cap);
        if let Ok(pv) = h.alloc_pvec_owned(&refs) {
            if let Ok(SpliceOutcome::Applied(w)) =
                splice_pvec_owned::<UpFn>(&mut h, &pv, &dc_edits, atoms)
            {
                h.release(w).expect("rel");
            }
            h.release(pv).expect("rel pv");
        }
        assert_eq!(h.live_objects(), 0);
    }

    // 3. Patching an EMPTY HeapOriginSeq with 4 absent keys (hits patch_seq_plan.rs:198 & 221-222)
    let empty_seq = HeapOriginSeq::empty(&mut heap).expect("empty_seq");
    let four_appends = [
        ke(&vals[1], 0, HeapEditOp::Set(&vals[11])),
        ke(&vals[2], 0, HeapEditOp::Set(&vals[12])),
        ke(&vals[3], 0, HeapEditOp::Set(&vals[13])),
        ke(&vals[4], 0, HeapEditOp::Set(&vals[14])),
    ];
    let filled = empty_seq
        .patch::<UpFn>(&mut heap, &four_appends, atoms)
        .expect("fill empty");
    filled.release(&mut heap).expect("rel filled");
    empty_seq.release(&mut heap).expect("rel empty_seq");
    for cap in (64..=1024).step_by(16) {
        let mut h = RtHeap::with_memory_limit(cap);
        if let Ok(es) = HeapOriginSeq::empty(&mut h) {
            if let Ok(s) = es.patch::<UpFn>(&mut h, &four_appends, atoms) {
                s.release(&mut h).expect("rel");
            }
            es.release(&mut h).expect("rel es");
        }
        assert_eq!(h.live_objects(), 0);
    }

    // 4. HeapOriginSeq replace + delete + insert OOM sweep (hits patch_seq_apply.rs:69,82,174,259,376)
    let seed: Vec<(&OwnedWord, &OwnedWord)> = (0..12).map(|i| (&vals[i], &vals[i + 20])).collect();
    let s0 = HeapOriginSeq::from_entries(&mut heap, &seed).expect("s0");
    let seq_base = heap.stats().live_bytes;
    s0.release(&mut heap).expect("rel s0");
    let mixed = [
        ke(&vals[2], 0, HeapEditOp::Set(&vals[50])),
        ke(&vals[5], 0, HeapEditOp::Delete),
        ke(&vals[9], 0, HeapEditOp::Set(&vals[51])),
        ke(&vals[99], 0, HeapEditOp::Set(&vals[52])),
    ];
    for cap in (0..=1536).step_by(16) {
        let mut h = RtHeap::with_memory_limit(seq_base + cap);
        if let Ok(seq) = HeapOriginSeq::from_entries(&mut h, &seed) {
            if let Ok(s) = seq.patch::<UpFn>(&mut h, &mixed, atoms) {
                s.release(&mut h).expect("rel");
            }
            seq.release(&mut h).expect("rel seq");
        }
        assert_eq!(h.live_objects(), 0);
    }
    // 5. Direct whitebox OOM for update_origin_index_incremental & apply_rank_actions_to_pam_seq
    let k0 = OwnedWord::int(0);
    let k1 = OwnedWord::int(1);
    let k2 = OwnedWord::int(2);
    let v0 = OwnedWord::int(100);
    let mut h_idx = RtHeap::new();
    let pm0 = h_idx
        .alloc_pmap_owned(&[(&k0, &v0), (&k1, &v0), (&k2, &v0)])
        .expect("pm0");
    let pm_bytes = h_idx.stats().live_bytes;
    h_idx.release(pm0).expect("rel pm0");
    for cap in (0..=256).step_by(16) {
        let mut h = RtHeap::with_memory_limit(pm_bytes + cap);
        if let Ok(pm) = h.alloc_pmap_owned(&[(&k0, &v0), (&k1, &v0), (&k2, &v0)]) {
            let act = [super::RankAction {
                rank: 0,
                inserts: Vec::new(),
                replacement: super::RankReplace::Delete(k0.as_raw_word()),
            }];
            if let Ok(next) = super::update_origin_index_incremental(&mut h, pm.as_raw_word(), &act)
            {
                h.release_live(next);
            }
            h.release(pm).expect("rel pm");
        }
        assert_eq!(h.live_objects(), 0);
    }
    // Also hit `patch_pvec_owned` OOM on `pvec_set_inner` (patch_vec.rs:84-85, 107-109)
    let small_refs = &refs[..32];
    let mut h_pv = RtHeap::new();
    let pv_s = h_pv.alloc_pvec_owned(small_refs).expect("pv_s");
    let pv_bytes = h_pv.stats().live_bytes;
    h_pv.release(pv_s).expect("rel pv_s");
    let pt_edits = [
        ie(1, 0, HeapEditOp::Set(&vals[9])),
        ie(20, 0, HeapEditOp::Set(&vals[8])),
    ];
    for cap in (0..=512).step_by(16) {
        let mut h = RtHeap::with_memory_limit(pv_bytes + cap);
        if let Ok(pv) = h.alloc_pvec_owned(small_refs) {
            if let Ok(RankPatchOutcome::Applied(w)) =
                patch_pvec_owned::<UpFn>(&mut h, &pv, &pt_edits, atoms)
            {
                h.release(w).expect("rel w");
            }
            h.release(pv).expect("rel pv");
        }
        assert_eq!(h.live_objects(), 0);
    }
    // 6. Targeted snipes for patch_vec.rs (? errors + tail-insert DC OOM)
    // and patch_seq_apply.rs (82-83, 174, 259-263).
    let bad_vec = OwnedWord::int(0);
    assert!(patch_pvec_owned::<UpFn>(&mut heap, &bad_vec, &[], atoms).is_err());
    assert!(splice_pvec_owned::<UpFn>(&mut heap, &bad_vec, &[], atoms).is_err());
    let mut h_for = RtHeap::new();
    let fstr = h_for
        .alloc_rope_str_owned("foreign_long_payload_for_patch_vec_check")
        .expect("f");
    let big_pv2 = heap.alloc_pvec_owned(&refs).expect("big_pv2");
    assert!(
        patch_pvec_owned::<UpFn>(
            &mut heap,
            &big_pv2,
            &[ie(0, 0, HeapEditOp::Set(&fstr))],
            atoms
        )
        .is_err()
    );
    assert!(
        splice_pvec_owned::<UpFn>(
            &mut heap,
            &big_pv2,
            &[ie(0, 0, HeapEditOp::Insert(&fstr))],
            atoms
        )
        .is_err()
    );
    h_for.release(fstr).expect("rel fstr");
    heap.release(big_pv2).expect("rel big_pv2");
    let tail_only = [ie(160, 0, HeapEditOp::Insert(&vals[2]))];
    for cap in (0..=2048).step_by(32) {
        let mut h = RtHeap::with_memory_limit(big_base + cap);
        if let Ok(pv) = h.alloc_pvec_owned(&refs) {
            if let Ok(SpliceOutcome::Applied(w)) =
                splice_pvec_owned::<UpFn>(&mut h, &pv, &tail_only, atoms)
            {
                h.release(w).expect("rel");
            }
            h.release(pv).expect("rel pv");
        }
        assert_eq!(h.live_objects(), 0);
    }
    let bad_act = [super::RankAction {
        rank: 0,
        inserts: vec![(k0.as_raw_word(), v0.as_raw_word(), v0.as_raw_word())],
        replacement: super::RankReplace::Keep,
    }];
    assert!(
        super::update_origin_index_incremental(&mut heap, crate::word::Word::int(42), &bad_act)
            .is_err()
    );
    let dup_act = [super::RankAction {
        rank: 0,
        inserts: vec![
            (k0.as_raw_word(), v0.as_raw_word(), v0.as_raw_word()),
            (k0.as_raw_word(), v0.as_raw_word(), v0.as_raw_word()),
        ],
        replacement: super::RankReplace::Keep,
    }];
    assert_eq!(
        super::update_origin_index_incremental(&mut heap, crate::word::Word::int(42), &dup_act)
            .unwrap_err(),
        PatchError::DuplicateOriginKey
    );
    let raw10: Vec<crate::word::Word> = (0..10).map(crate::word::Word::int).collect();
    let mut h_seq = RtHeap::new();
    let ps0 = h_seq.alloc_pam_seq_inner(&raw10).expect("ps0");
    let ps_bytes = h_seq.stats().live_bytes;
    h_seq.release_live(ps0);
    for cap in (0..=256).step_by(16) {
        let mut h = RtHeap::with_memory_limit(ps_bytes + cap);
        if let Ok(ps) = h.alloc_pam_seq_inner(&raw10) {
            let acts = vec![super::RankAction {
                rank: 5,
                inserts: Vec::new(),
                replacement: super::RankReplace::Replace(crate::word::Word::int(77)),
            }];
            if let Ok(next) = super::apply_rank_actions_to_pam_seq(&mut h, ps, acts) {
                h.release_live(next);
            }
            h.release_live(ps);
        }
        assert_eq!(h.live_objects(), 0);
    }
    assert_eq!(heap.live_objects(), 0);
}
