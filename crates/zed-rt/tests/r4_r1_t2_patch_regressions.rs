//! Dedicated non-vacuous regression tests for Ring-`R4` `zed-rt` patch/splice
//! semantics (user data atoms vs sticky failures, `O(log n)` chunk-tree `PVec` splice,
//! fractional `HeapOriginSeq` bisection, and persistent `FunctionPatchOverlay` chains).

use std::cmp::Ordering;
use std::error::Error;

use zed_rt::patch::HeapUpdateOutcome;
use zed_rt::{
    EditOp, EditRank, FunctionOverrideSlot, FunctionPatchOverlay, HeapEditOp, HeapIndexEdit,
    HeapKeyedEdit, HeapOriginSeq, HeapSeqSpliceEdit, HeapSpliceKey, HeapUpdateFn, KeyedEdit,
    OwnedWord, PatchAtoms, PatchError, PatchValue, RankPatchOutcome, RtError, RtHeap,
    SpliceOutcome, UpdateFn, Word, patch_pmap_owned, patch_pvec_owned, splice_pvec_owned,
};

type TestResult = Result<(), Box<dyn Error>>;

const ATOM_OK: u32 = 9_001;
const ATOM_RED: u32 = 9_002;
const ATOM_GREEN: u32 = 9_003;
const ATOM_CUSTOM_FAIL: u32 = 9_777;

#[derive(Clone, Copy)]
enum AtomUpdater {
    RedToGreen,
    EmitCustomFail,
}

impl HeapUpdateFn for AtomUpdater {
    fn apply_heap_update(&self, _heap: &mut RtHeap, cur: &OwnedWord) -> Result<OwnedWord, RtError> {
        match self {
            Self::RedToGreen => {
                if cur.as_atom() == Some(ATOM_RED) {
                    Ok(OwnedWord::atom(ATOM_GREEN))
                } else {
                    Ok(OwnedWord::int(cur.as_int().unwrap_or(0) + 1))
                }
            }
            Self::EmitCustomFail => Ok(OwnedWord::atom(ATOM_CUSTOM_FAIL)),
        }
    }

    fn apply_heap_update_outcome(
        &self,
        heap: &mut RtHeap,
        cur: &OwnedWord,
        _atoms: PatchAtoms,
    ) -> Result<HeapUpdateOutcome, RtError> {
        match self {
            Self::RedToGreen => Ok(HeapUpdateOutcome::Value(self.apply_heap_update(heap, cur)?)),
            Self::EmitCustomFail => Ok(HeapUpdateOutcome::FailureAtom(ATOM_CUSTOM_FAIL)),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct AddInt(i64);

impl UpdateFn<i64> for AddInt {
    fn apply_update(&self, cur: &i64) -> PatchValue<i64> {
        PatchValue::Ok(*cur + self.0)
    }
}

#[derive(Clone, Copy)]
struct HeapAddOne;

impl HeapUpdateFn for HeapAddOne {
    fn apply_heap_update(&self, _heap: &mut RtHeap, cur: &OwnedWord) -> Result<OwnedWord, RtError> {
        Ok(OwnedWord::int(cur.as_int().unwrap_or(0) + 1))
    }
}

fn pmap_find_atom(heap: &RtHeap, map: &OwnedWord, key: i64) -> Result<Option<u32>, RtError> {
    for (k, v) in heap.inspect_pmap_entries(map.as_ref(heap)?)? {
        if k.as_int() == Some(key) {
            return Ok(v.as_atom());
        }
    }
    Ok(None)
}

fn pmap_find_int(heap: &RtHeap, map: &OwnedWord, key: i64) -> Result<Option<i64>, RtError> {
    for (k, v) in heap.inspect_pmap_entries(map.as_ref(heap)?)? {
        if k.as_int() == Some(key) {
            return Ok(v.as_int());
        }
    }
    Ok(None)
}

#[test]
fn user_data_atoms_across_pmap_pvec_and_seq() -> TestResult {
    let atoms = PatchAtoms::canonical();
    let mut heap = RtHeap::new();
    let v_ok = OwnedWord::atom(ATOM_OK);
    let v_red = OwnedWord::atom(ATOM_RED);
    let v_set = OwnedWord::int(42);
    let k1 = OwnedWord::int(1);
    let k2 = OwnedWord::int(2);
    let k3 = OwnedWord::int(3);
    let k4 = OwnedWord::int(4);
    let k5 = OwnedWord::int(5);

    let base_map = heap.alloc_pmap_owned(&[(&k1, &v_ok), (&k2, &v_red), (&k3, &v_ok)])?;
    let m1 = patch_pmap_owned(
        &mut heap,
        &base_map,
        &[
            HeapKeyedEdit {
                key: &k1,
                rank: EditRank(0),
                op: HeapEditOp::Delete,
            },
            HeapKeyedEdit {
                key: &k2,
                rank: EditRank(0),
                op: HeapEditOp::Update(AtomUpdater::RedToGreen),
            },
            HeapKeyedEdit {
                key: &k3,
                rank: EditRank(0),
                op: HeapEditOp::Insert(&v_set),
            },
            HeapKeyedEdit {
                key: &k4,
                rank: EditRank(0),
                op: HeapEditOp::Set(&v_ok),
            },
            HeapKeyedEdit {
                key: &k4,
                rank: EditRank(1),
                op: HeapEditOp::Delete,
            },
            HeapKeyedEdit {
                key: &k5,
                rank: EditRank(0),
                op: HeapEditOp::Insert(&v_ok),
            },
            HeapKeyedEdit {
                key: &k5,
                rank: EditRank(1),
                op: HeapEditOp::Delete,
            },
        ],
        atoms,
    )?;
    assert_eq!(pmap_find_atom(&heap, &m1, 1)?, None);
    assert_eq!(pmap_find_atom(&heap, &m1, 2)?, Some(ATOM_GREEN));
    assert_eq!(pmap_find_atom(&heap, &m1, 3)?, Some(atoms.exists));
    assert_eq!(pmap_find_atom(&heap, &m1, 4)?, None);
    assert_eq!(pmap_find_atom(&heap, &m1, 5)?, None);

    let m2 = patch_pmap_owned(
        &mut heap,
        &m1,
        &[
            HeapKeyedEdit {
                key: &k2,
                rank: EditRank(0),
                op: HeapEditOp::Update(AtomUpdater::EmitCustomFail),
            },
            HeapKeyedEdit {
                key: &k2,
                rank: EditRank(1),
                op: HeapEditOp::Delete,
            },
            HeapKeyedEdit {
                key: &k2,
                rank: EditRank(2),
                op: HeapEditOp::Update(AtomUpdater::RedToGreen),
            },
        ],
        atoms,
    )?;
    assert_eq!(pmap_find_atom(&heap, &m2, 2)?, Some(ATOM_CUSTOM_FAIL));
    let m3 = patch_pmap_owned(
        &mut heap,
        &m2,
        &[HeapKeyedEdit {
            key: &k2,
            rank: EditRank(0),
            op: HeapEditOp::Set::<AtomUpdater>(&v_set),
        }],
        atoms,
    )?;
    assert_eq!(pmap_find_int(&heap, &m3, 2)?, Some(42));
    for m in [m3, m2, m1, base_map] {
        heap.release(m)?;
    }

    let pv = heap.alloc_pvec_owned(&[&v_red, &v_ok, &v_ok])?;
    let RankPatchOutcome::Applied(pv_patched) = patch_pvec_owned(
        &mut heap,
        &pv,
        &[HeapIndexEdit {
            index: 0,
            rank: EditRank(0),
            op: HeapEditOp::Update(AtomUpdater::RedToGreen),
        }],
        atoms,
    )?
    else {
        return Err("expected RankPatchOutcome::Applied".into());
    };
    assert_eq!(
        heap.inspect_pvec_items(pv_patched.as_ref(&heap)?)?[0].as_atom(),
        Some(ATOM_GREEN)
    );
    let SpliceOutcome::Applied(pv_spliced) = splice_pvec_owned(
        &mut heap,
        &pv_patched,
        &[
            HeapIndexEdit {
                index: 1,
                rank: EditRank(0),
                op: HeapEditOp::Delete,
            },
            HeapIndexEdit {
                index: 2,
                rank: EditRank(0),
                op: HeapEditOp::Set::<AtomUpdater>(&v_ok),
            },
            HeapIndexEdit {
                index: 2,
                rank: EditRank(1),
                op: HeapEditOp::Delete,
            },
        ],
        atoms,
    )?
    else {
        return Err("expected SpliceOutcome::Applied".into());
    };
    {
        let items = heap.inspect_pvec_items(pv_spliced.as_ref(&heap)?)?;
        assert_eq!(items.len(), 1);
        assert_eq!(items[0].as_atom(), Some(ATOM_GREEN));
    }
    for v in [pv_spliced, pv_patched, pv] {
        heap.release(v)?;
    }

    let seq = HeapOriginSeq::from_entries(&mut heap, &[(&k1, &v_red), (&k2, &v_ok)])?;
    let seq2 = seq.patch(
        &mut heap,
        &[
            HeapKeyedEdit {
                key: &k1,
                rank: EditRank(0),
                op: HeapEditOp::Update(AtomUpdater::RedToGreen),
            },
            HeapKeyedEdit {
                key: &k2,
                rank: EditRank(0),
                op: HeapEditOp::Delete,
            },
        ],
        atoms,
    )?;
    assert_eq!(seq2.len(&heap)?, 1);
    assert_eq!(
        seq2.get_by_origin(&heap, &k1)?.and_then(|w| w.as_atom()),
        Some(ATOM_GREEN)
    );
    assert!(seq2.get_by_origin(&heap, &k2)?.is_none());
    seq2.release(&mut heap)?;
    seq.release(&mut heap)?;

    assert_eq!(heap.live_objects(), 0);
    assert_eq!(heap.stats().live_bytes, 0);
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises raw pvec_set/push/pop/slice and SharedHeapView::pvec_get on chunk-tree PVec"
)]
fn chunk_tree_pvec_full_operations_and_oom_rollback() -> TestResult {
    let atoms = PatchAtoms::canonical();
    let mut heap = RtHeap::new();
    let n = 256usize;
    let mut ropes = Vec::with_capacity(n);
    for i in 0..n {
        ropes.push(heap.alloc_rope_str_owned(&format!("elem-{i:04}"))?);
    }
    let refs: Vec<&OwnedWord> = ropes.iter().collect();
    let base = heap.alloc_pvec_owned(&refs)?;
    let ins_head = heap.alloc_rope_str_owned("head")?;
    let ins_mid = heap.alloc_rope_str_owned("mid")?;
    let ins_end = heap.alloc_rope_str_owned("tail")?;
    let upd_val = heap.alloc_rope_str_owned("updated")?;

    let SpliceOutcome::Applied(sp1) = splice_pvec_owned(
        &mut heap,
        &base,
        &[
            HeapIndexEdit {
                index: 0,
                rank: EditRank(0),
                op: HeapEditOp::Insert::<HeapAddOne>(&ins_head),
            },
            HeapIndexEdit {
                index: 32,
                rank: EditRank(0),
                op: HeapEditOp::Delete,
            },
            HeapIndexEdit {
                index: 129,
                rank: EditRank(0),
                op: HeapEditOp::Insert(&ins_mid),
            },
            HeapIndexEdit {
                index: 129,
                rank: EditRank(1),
                op: HeapEditOp::Set(&upd_val),
            },
            HeapIndexEdit {
                index: n as i64,
                rank: EditRank(0),
                op: HeapEditOp::Insert(&ins_end),
            },
        ],
        atoms,
    )?
    else {
        return Err("expected Applied".into());
    };

    let mut expected: Vec<String> = vec!["head".to_owned()];
    for i in 0..n {
        if i == 32 {
            continue;
        }
        if i == 129 {
            expected.push("mid".to_owned());
            expected.push("updated".to_owned());
        } else {
            expected.push(format!("elem-{i:04}"));
        }
    }
    expected.push("tail".to_owned());

    {
        let items = heap.inspect_pvec_items(sp1.as_ref(&heap)?)?;
        assert_eq!(items.len(), expected.len());
        for (idx, exp) in expected.iter().enumerate() {
            assert_eq!(heap.inspect_rope_to_string(items[idx])?, *exp);
        }
        assert_eq!(heap.inspect_pvec_items(base.as_ref(&heap)?)?.len(), n);
    }

    let ins_mid2 = heap.alloc_rope_str_owned("mid2")?;
    let SpliceOutcome::Applied(sp2) = splice_pvec_owned(
        &mut heap,
        &sp1,
        &[
            HeapIndexEdit {
                index: 64,
                rank: EditRank(0),
                op: HeapEditOp::Insert::<HeapAddOne>(&ins_mid2),
            },
            HeapIndexEdit {
                index: 200,
                rank: EditRank(0),
                op: HeapEditOp::Delete,
            },
        ],
        atoms,
    )?
    else {
        return Err("expected Applied".into());
    };
    assert_eq!(
        heap.inspect_pvec_items(sp2.as_ref(&heap)?)?.len(),
        expected.len()
    );

    let mut ref_words = Vec::with_capacity(expected.len());
    for s in &expected {
        ref_words.push(heap.alloc_rope_str_owned(s)?);
    }
    let ref_refs: Vec<&OwnedWord> = ref_words.iter().collect();
    let radix_ref = heap.alloc_pvec_owned(&ref_refs)?;
    assert_eq!(
        heap.inspect_cmp_words(sp1.as_ref(&heap)?, radix_ref.as_ref(&heap)?)?,
        Ordering::Equal
    );

    let set_val = heap.alloc_rope_str_owned("point-set")?;
    let push_val = heap.alloc_rope_str_owned("pushed")?;
    // SAFETY: All raw words are live in local `heap` and every reference is balanced.
    unsafe {
        let raw_sp1 = sp1.as_raw_word();
        heap.inc_rc(raw_sp1)?;
        let set_v = heap.pvec_set(raw_sp1, 100, set_val.as_raw_word())?;
        assert_eq!(
            heap.rope_to_string(heap.pvec_get(set_v, 100)?)?,
            "point-set"
        );
        let pushed = heap.pvec_push(set_v, push_val.as_raw_word())?;
        assert_eq!(heap.pvec_len(pushed)?, (expected.len() + 1) as u64);
        let (popped_vec, popped_w) = heap.pvec_pop(pushed)?;
        assert_eq!(heap.rope_to_string(popped_w)?, "pushed");
        assert_eq!(heap.pvec_len(popped_vec)?, expected.len() as u64);
        heap.dec_rc(popped_w)?;
        heap.dec_rc(popped_vec)?;

        let sliced = heap.pvec_slice(raw_sp1, 20, 90)?;
        assert_eq!(heap.pvec_len(sliced)?, 70);
        for off in 0..70usize {
            assert_eq!(
                heap.rope_to_string(heap.pvec_get(sliced, off as u64)?)?,
                expected[20 + off]
            );
        }
        heap.dec_rc(sliced)?;

        let single = heap.pvec_slice(raw_sp1, 5, 6)?;
        let (empty_after_pop, sole) = heap.pvec_pop(single)?;
        assert_eq!(heap.pvec_len(empty_after_pop)?, 0);
        assert_eq!(heap.rope_to_string(sole)?, expected[5]);
        heap.dec_rc(sole)?;
        heap.dec_rc(empty_after_pop)?;

        // Also test prefix slice (start == 0) and exact boundary split (pos == 32).
        let pref = heap.pvec_slice(raw_sp1, 0, 32)?;
        assert_eq!(heap.pvec_len(pref)?, 32);
        heap.dec_rc(pref)?;

        let probe_idxs = [0u64, 1, 31, 32, 128, 129, (expected.len() - 1) as u64];
        let mut expected_raw = Vec::with_capacity(probe_idxs.len());
        for idx in probe_idxs {
            expected_raw.push(heap.pvec_get(raw_sp1, idx)?);
        }
        heap.promote_rc_atomic(raw_sp1)?;
        let view = heap.shared_view();
        assert_eq!(view.pvec_len(raw_sp1)?, expected.len() as u64);
        for (idx, exp_w) in probe_idxs.into_iter().zip(expected_raw) {
            let vw = view.pvec_get(raw_sp1, idx)?;
            assert_eq!(vw, exp_w);
        }
    }

    for w in [
        push_val, set_val, radix_ref, sp2, sp1, ins_mid2, upd_val, ins_end, ins_mid, ins_head, base,
    ] {
        heap.release(w)?;
    }
    for w in ropes {
        heap.release(w)?;
    }
    for w in ref_words {
        heap.release(w)?;
    }
    assert_eq!(heap.live_objects(), 0);
    assert_eq!(heap.stats().live_bytes, 0);

    // Tight OOM sweep over chunk-tree splice verifying 0 leaked objects at every byte cap!
    let base_bytes = {
        let mut probe = RtHeap::new();
        let elems: Vec<OwnedWord> = (0..128i64).map(OwnedWord::int).collect();
        let erefs: Vec<&OwnedWord> = elems.iter().collect();
        let pv = probe.alloc_pvec_owned(&erefs)?;
        let bytes = probe.stats().live_bytes;
        probe.release(pv)?;
        bytes
    };
    let mut hit_oom = false;
    let mut hit_ok = false;
    for extra in (0..8_192u64).step_by(64) {
        let mut h = RtHeap::with_memory_limit(base_bytes + extra);
        let elems: Vec<OwnedWord> = (0..128i64).map(OwnedWord::int).collect();
        let erefs: Vec<&OwnedWord> = elems.iter().collect();
        let pv = h.alloc_pvec_owned(&erefs)?;
        let v_ins = OwnedWord::int(999);
        match splice_pvec_owned(
            &mut h,
            &pv,
            &[
                HeapIndexEdit {
                    index: 17,
                    rank: EditRank(0),
                    op: HeapEditOp::Insert::<HeapAddOne>(&v_ins),
                },
                HeapIndexEdit {
                    index: 95,
                    rank: EditRank(0),
                    op: HeapEditOp::Delete,
                },
            ],
            atoms,
        ) {
            Ok(SpliceOutcome::Applied(out)) => {
                hit_ok = true;
                h.release(out)?;
            }
            Ok(SpliceOutcome::OutOfBounds(_) | SpliceOutcome::MissingOrigin(_)) => {
                return Err("unexpected OOB/missing".into());
            }
            Err(PatchError::Rt(RtError::OutOfMemory { .. })) => hit_oom = true,
            Err(other) => return Err(other.into()),
        }
        h.release(pv)?;
        assert_eq!(h.live_objects(), 0);
        assert_eq!(h.stats().live_bytes, 0);
        if hit_ok {
            break;
        }
    }
    assert!(
        hit_oom && hit_ok,
        "expected OOM sweep to hit both OOM and Ok"
    );
    Ok(())
}

#[test]
fn heap_origin_seq_fractional_bisection_and_chained_splices() -> TestResult {
    let atoms = PatchAtoms::canonical();
    let mut heap = RtHeap::new();
    let k_left = OwnedWord::int(0);
    let k_right = OwnedWord::int(1);
    let v0 = OwnedWord::int(100);
    let v1 = OwnedWord::int(200);
    let mut seq = HeapOriginSeq::from_entries(&mut heap, &[(&k_left, &v0), (&k_right, &v1)])?;

    let mut expected_vals = vec![100i64];
    for step in 0..40i64 {
        let nk = OwnedWord::int(1_000 + step);
        let nv = OwnedWord::int(500 + step);
        let SpliceOutcome::Applied(next) = seq.splice(
            &mut heap,
            &[HeapSeqSpliceEdit {
                target: HeapSpliceKey::Origin(&k_right),
                rank: EditRank(0),
                op: HeapEditOp::Insert::<HeapAddOne>(&nv),
                insert_origin_key: Some(&nk),
            }],
            atoms,
        )?
        else {
            return Err("expected Applied".into());
        };
        expected_vals.push(500 + step);
        seq.release(&mut heap)?;
        seq = next;
        seq.verify_wb_invariants(&heap)?;
    }
    expected_vals.push(200);

    assert_eq!(seq.len(&heap)?, 42);
    for (rank, &exp) in expected_vals.iter().enumerate() {
        let (_, val_ref) = seq.get_by_rank(&heap, rank as u64)?;
        assert_eq!(val_ref.as_int(), Some(exp), "mismatch at rank {rank}");
    }
    for step in 0..40i64 {
        let nk = OwnedWord::int(1_000 + step);
        assert_eq!(seq.rank_of_origin(&heap, &nk)?, Some((step + 1) as u64));
        assert_eq!(
            seq.get_by_origin(&heap, &nk)?.and_then(|w| w.as_int()),
            Some(500 + step)
        );
    }
    assert_eq!(seq.rank_of_origin(&heap, &k_right)?, Some(41));

    // Also test inserting immediately BEFORE the first element (negative order key) and at End!
    let k_pre = OwnedWord::int(-10);
    let k_end = OwnedWord::int(9_999);
    let v_pre = OwnedWord::int(-1);
    let v_end = OwnedWord::int(999);
    let SpliceOutcome::Applied(seq2) = seq.splice(
        &mut heap,
        &[
            HeapSeqSpliceEdit {
                target: HeapSpliceKey::Origin(&k_left),
                rank: EditRank(0),
                op: HeapEditOp::Insert::<HeapAddOne>(&v_pre),
                insert_origin_key: Some(&k_pre),
            },
            HeapSeqSpliceEdit {
                target: HeapSpliceKey::End,
                rank: EditRank(0),
                op: HeapEditOp::Insert::<HeapAddOne>(&v_end),
                insert_origin_key: Some(&k_end),
            },
        ],
        atoms,
    )?
    else {
        return Err("expected Applied".into());
    };
    assert_eq!(seq2.rank_of_origin(&heap, &k_pre)?, Some(0));
    assert_eq!(seq2.rank_of_origin(&heap, &k_end)?, Some(43));
    assert_eq!(seq2.get_by_rank(&heap, 0)?.1.as_int(), Some(-1));
    assert_eq!(seq2.get_by_rank(&heap, 43)?.1.as_int(), Some(999));

    seq2.release(&mut heap)?;
    seq.release(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    assert_eq!(heap.stats().live_bytes, 0);
    Ok(())
}

#[test]
fn fn_overlay_persistent_chain_fork_and_parity() -> TestResult {
    let atoms = PatchAtoms::canonical();
    let mut cur: FunctionPatchOverlay<i64, i64, AddInt> = FunctionPatchOverlay::new(atoms);
    let mut mid_snap: Option<FunctionPatchOverlay<i64, i64, AddInt>> = None;

    for i in 0..600usize {
        let next = cur.patch(&[KeyedEdit {
            key: 7,
            rank: EditRank(0),
            op: EditOp::Update(AddInt(1)),
        }])?;
        if i == 299 {
            mid_snap = Some(next.patch(&[])?);
        }
        cur = next;
    }
    let mid = mid_snap.ok_or("missing mid_snap")?;
    let branch_b = mid.patch(&[KeyedEdit {
        key: 7,
        rank: EditRank(0),
        op: EditOp::Update(AddInt(10_000)),
    }])?;

    assert_eq!(
        mid.eval_at(&7, |_| Some(PatchValue::Ok(10))),
        Some(PatchValue::Ok(310))
    );
    assert_eq!(
        cur.eval_at(&7, |_| Some(PatchValue::Ok(10))),
        Some(PatchValue::Ok(610))
    );
    assert_eq!(
        branch_b.eval_at(&7, |_| Some(PatchValue::Ok(10))),
        Some(PatchValue::Ok(10_310))
    );
    // Cover DeferredEditChain::{eq, len, is_empty} and Tombstone transitions in merge_override_slot.
    if let Some(FunctionOverrideSlot::Deferred(chain)) = mid.slot(&7) {
        assert_eq!(chain.len(), 300);
        assert!(!chain.is_empty());
        assert_eq!(chain, chain);
    } else {
        return Err("expected Deferred slot".into());
    }
    let val_ov = cur.patch(&[KeyedEdit {
        key: 7,
        rank: EditRank(0),
        op: EditOp::Set(99),
    }])?;
    let tomb_ov = val_ov.patch(&[KeyedEdit {
        key: 7,
        rank: EditRank(0),
        op: EditOp::Delete,
    }])?;
    assert_eq!(tomb_ov.eval_at(&7, |_| Some(PatchValue::Ok(1))), None);
    let tomb_again = tomb_ov.patch(&[
        KeyedEdit {
            key: 7,
            rank: EditRank(0),
            op: EditOp::Set(12),
        },
        KeyedEdit {
            key: 7,
            rank: EditRank(1),
            op: EditOp::Delete,
        },
    ])?;
    assert_eq!(tomb_again.eval_at(&7, |_| Some(PatchValue::Ok(1))), None);
    assert_eq!(Word::int(1).as_int(), Some(1));
    Ok(())
}
