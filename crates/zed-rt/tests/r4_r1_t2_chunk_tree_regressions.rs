//! Dedicated deep `WB(3, 2)` chunk-tree rotation, bulk-insert, `HeapOriginSeq`
//! OOM-rollback, and default `HeapUpdateFn` coverage regression suite.

use std::cell::RefCell;
use std::error::Error;

use zed_rt::patch::HeapUpdateOutcome;
use zed_rt::{
    EditRank, HeapEditOp, HeapIndexEdit, HeapKeyedEdit, HeapOriginSeq, HeapSeqSpliceEdit,
    HeapSpliceKey, HeapUpdateFn, OwnedWord, PatchAtoms, PatchError, RankPatchOutcome, RtError,
    RtHeap, SpliceOutcome, Word, patch_pmap_owned, patch_pvec_owned, splice_pvec_owned,
};

type TestResult = Result<(), Box<dyn Error>>;

#[derive(Clone, Copy)]
enum FlexUpdater {
    AddOne,
    FailAtom(u32),
    Oom,
}

impl HeapUpdateFn for FlexUpdater {
    fn apply_heap_update(&self, _heap: &mut RtHeap, cur: &OwnedWord) -> Result<OwnedWord, RtError> {
        match *self {
            Self::AddOne => Ok(OwnedWord::int(cur.as_int().unwrap_or(0) + 1)),
            Self::FailAtom(id) => Ok(OwnedWord::atom(id)),
            Self::Oom => Err(RtError::OutOfMemory { bytes: 8 }),
        }
    }
}

#[derive(Clone, Copy)]
struct DefaultRejectEmitter<'a>(&'a RefCell<RtHeap>);
impl HeapUpdateFn for DefaultRejectEmitter<'_> {
    fn apply_heap_update(
        &self,
        _heap: &mut RtHeap,
        _cur: &OwnedWord,
    ) -> Result<OwnedWord, RtError> {
        self.0.borrow_mut().alloc_tuple_owned(&[&OwnedWord::int(1)])
    }
}

/// Builds a deep chunk-tree PVec with both left-leaning and right-leaning subtrees.
fn build_deep_chunk_tree(
    heap: &mut RtHeap,
    base_len: usize,
    steps: i64,
    front_heavy: bool,
    atoms: PatchAtoms,
) -> Result<OwnedWord, PatchError> {
    let elems: Vec<OwnedWord> = (0..base_len as i64).map(OwnedWord::int).collect();
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let mut cur = heap.alloc_pvec_owned(&refs)?;
    for step in 0..steps {
        let iv = OwnedWord::int(10_000 + step);
        let len = heap.inspect_pvec_items(cur.as_ref(heap)?)?.len() as i64;
        let pos = if front_heavy {
            match step % 4 {
                0 => 0,
                1 => 2,
                2 => 1,
                _ => 5,
            }
        } else {
            match step % 4 {
                0 => len,
                1 => len - 2,
                2 => len - 1,
                _ => len - 5,
            }
        };
        let SpliceOutcome::Applied(next) = splice_pvec_owned(
            heap,
            &cur,
            &[HeapIndexEdit {
                index: pos,
                rank: EditRank(0),
                op: HeapEditOp::Insert::<FlexUpdater>(&iv),
            }],
            atoms,
        )?
        else {
            return Err(PatchError::DuplicateEditRank);
        };
        let _ = heap.release(cur);
        cur = next;
    }
    Ok(cur)
}

fn shrink_headroom(heap: &mut RtHeap, target_rem: usize) -> Vec<Word> {
    let mut pads = Vec::new();
    while heap.remaining_budget().unwrap_or(0) > target_rem {
        let Ok(w) = heap.alloc_bigint(1, &[1]) else {
            break;
        };
        pads.push(w);
    }
    pads
}

#[test]
fn chunk_tree_rotations_bulk_inserts_and_default_trait_paths() -> TestResult {
    let atoms = PatchAtoms::canonical();
    let mut heap = RtHeap::new();

    // 1. Default `HeapUpdateFn::apply_heap_update_outcome` + default `on_rejected_output`.
    let k1 = OwnedWord::int(1);
    let v1 = OwnedWord::int(10);
    let pv_small = heap.alloc_pvec_owned(&[&v1])?;
    let RankPatchOutcome::Applied(pv_fail) = patch_pvec_owned(
        &mut heap,
        &pv_small,
        &[HeapIndexEdit {
            index: 0,
            rank: EditRank(0),
            op: HeapEditOp::Update(FlexUpdater::FailAtom(atoms.missing)),
        }],
        atoms,
    )?
    else {
        return Err("expected Applied".into());
    };
    assert_eq!(
        heap.inspect_pvec_items(pv_fail.as_ref(&heap)?)?[0].as_atom(),
        Some(atoms.missing)
    );

    let foreign_cell = RefCell::new(RtHeap::new());
    let map1 = heap.alloc_pmap_owned(&[(&k1, &v1)])?;
    let rej = patch_pmap_owned(
        &mut heap,
        &map1,
        &[HeapKeyedEdit {
            key: &k1,
            rank: EditRank(0),
            op: HeapEditOp::Update(DefaultRejectEmitter(&foreign_cell)),
        }],
        atoms,
    );
    let (err, rejected) = rej.unwrap_err().into_foreign_output()?;
    assert!(matches!(err, RtError::RefCount { .. }));
    foreign_cell.borrow_mut().release(rejected)?;
    assert_eq!(foreign_cell.borrow().live_objects(), 0);
    // Also exercise closure `impl<F> HeapUpdateFn for F`!
    let add5 = |_h: &mut RtHeap, cur: &OwnedWord| Ok(OwnedWord::int(cur.as_int().unwrap_or(0) + 5));
    let map2 = patch_pmap_owned(
        &mut heap,
        &map1,
        &[HeapKeyedEdit {
            key: &k1,
            rank: EditRank(0),
            op: HeapEditOp::Update(add5),
        }],
        atoms,
    )?;
    assert_eq!(
        heap.inspect_pmap_entries(map2.as_ref(&heap)?)?[0]
            .1
            .as_int(),
        Some(15)
    );
    heap.release(map2)?;
    heap.release(map1)?;

    // Also exercise failing updater + OOB + point-only splice inside FlexUpdater instantiation!
    let pv_err_dense = heap.alloc_pvec_owned(&[&v1, &k1])?;
    assert!(matches!(
        splice_pvec_owned(
            &mut heap,
            &pv_err_dense,
            &[HeapIndexEdit {
                index: -1,
                rank: EditRank(0),
                op: HeapEditOp::Insert::<FlexUpdater>(&k1),
            }],
            atoms,
        )?,
        SpliceOutcome::OutOfBounds(_)
    ));
    assert!(matches!(
        splice_pvec_owned(
            &mut heap,
            &pv_err_dense,
            &[HeapIndexEdit {
                index: 2,
                rank: EditRank(0),
                op: HeapEditOp::Delete::<FlexUpdater>,
            }],
            atoms,
        )?,
        SpliceOutcome::OutOfBounds(_)
    ));
    let SpliceOutcome::Applied(pv_point_only) = splice_pvec_owned(
        &mut heap,
        &pv_err_dense,
        &[
            HeapIndexEdit {
                index: 0,
                rank: EditRank(0),
                op: HeapEditOp::Update(FlexUpdater::AddOne),
            },
            HeapIndexEdit {
                index: 1,
                rank: EditRank(0),
                op: HeapEditOp::Set(&v1),
            },
        ],
        atoms,
    )?
    else {
        return Err("expected Applied on point-only splice".into());
    };
    heap.release(pv_point_only)?;
    assert!(matches!(
        patch_pvec_owned(
            &mut heap,
            &pv_err_dense,
            &[HeapIndexEdit {
                index: 0,
                rank: EditRank(0),
                op: HeapEditOp::Update(FlexUpdater::Oom),
            }],
            atoms,
        ),
        Err(PatchError::Rt(RtError::OutOfMemory { .. }))
    ));
    assert!(matches!(
        patch_pvec_owned(
            &mut heap,
            &pv_err_dense,
            &[HeapIndexEdit {
                index: 0,
                rank: EditRank(0),
                op: HeapEditOp::Delete::<FlexUpdater>,
            }],
            atoms,
        ),
        Err(PatchError::RankLevelInsertDelete)
    ));
    assert!(matches!(
        patch_pvec_owned(
            &mut heap,
            &pv_err_dense,
            &[HeapIndexEdit {
                index: 9,
                rank: EditRank(0),
                op: HeapEditOp::Set::<FlexUpdater>(&v1),
            }],
            atoms,
        )?,
        RankPatchOutcome::OutOfBounds(_)
    ));
    assert!(matches!(
        splice_pvec_owned(
            &mut heap,
            &pv_err_dense,
            &[
                HeapIndexEdit {
                    index: 0,
                    rank: EditRank(0),
                    op: HeapEditOp::Insert::<FlexUpdater>(&k1),
                },
                HeapIndexEdit {
                    index: 0,
                    rank: EditRank(1),
                    op: HeapEditOp::Update(FlexUpdater::Oom),
                },
            ],
            atoms,
        ),
        Err(PatchError::Rt(RtError::OutOfMemory { .. }))
    ));
    heap.release(pv_err_dense)?;

    let elems40: Vec<OwnedWord> = (0..40i64).map(OwnedWord::int).collect();
    let erefs40: Vec<&OwnedWord> = elems40.iter().collect();
    let pv_err_sparse = heap.alloc_pvec_owned(&erefs40)?;
    assert!(matches!(
        splice_pvec_owned(
            &mut heap,
            &pv_err_sparse,
            &[
                HeapIndexEdit {
                    index: 5,
                    rank: EditRank(0),
                    op: HeapEditOp::Insert::<FlexUpdater>(&k1),
                },
                HeapIndexEdit {
                    index: 5,
                    rank: EditRank(1),
                    op: HeapEditOp::Update(FlexUpdater::Oom),
                },
            ],
            atoms,
        ),
        Err(PatchError::Rt(RtError::OutOfMemory { .. }))
    ));
    heap.release(pv_err_sparse)?;

    // HeapOriginSeq::patch + splice exercising ALL branches inside one FlexUpdater instantiation!
    let (k2, k3, k4, k5, k6, tail_k, miss_k) = (
        OwnedWord::int(2),
        OwnedWord::int(3),
        OwnedWord::int(4),
        OwnedWord::int(5),
        OwnedWord::int(6),
        OwnedWord::int(7),
        OwnedWord::int(8888),
    );
    fn ke<'a>(
        key: &'a OwnedWord,
        rank: i64,
        op: HeapEditOp<'a, FlexUpdater>,
    ) -> HeapKeyedEdit<'a, FlexUpdater> {
        HeapKeyedEdit {
            key,
            rank: EditRank(rank),
            op,
        }
    }
    fn se<'a>(
        target: HeapSpliceKey<'a>,
        rank: i64,
        op: HeapEditOp<'a, FlexUpdater>,
        insert_origin_key: Option<&'a OwnedWord>,
    ) -> HeapSeqSpliceEdit<'a, FlexUpdater> {
        HeapSeqSpliceEdit {
            target,
            rank: EditRank(rank),
            op,
            insert_origin_key,
        }
    }
    let seq_f = HeapOriginSeq::from_entries(&mut heap, &[(&k1, &v1), (&k2, &v1), (&k3, &v1)])?;
    let seq_f2 = seq_f.patch(
        &mut heap,
        &[
            ke(
                &k1,
                0,
                HeapEditOp::Update(FlexUpdater::FailAtom(atoms.missing)),
            ),
            ke(&k2, 0, HeapEditOp::Update(FlexUpdater::AddOne)),
            ke(&k3, 0, HeapEditOp::Delete),
            ke(&k4, 0, HeapEditOp::Set(&v1)),
            ke(&k5, 0, HeapEditOp::Delete),
            ke(&k6, 0, HeapEditOp::Set(&v1)),
            ke(&k6, 1, HeapEditOp::Delete),
        ],
        atoms,
    )?;
    assert_eq!(
        seq_f2.get_by_origin(&heap, &k1)?.and_then(|w| w.as_atom()),
        Some(atoms.missing)
    );
    assert!(
        seq_f
            .patch(
                &mut heap,
                &[ke(&k1, 0, HeapEditOp::Update(FlexUpdater::Oom))],
                atoms
            )
            .is_err()
    );
    assert!(
        seq_f
            .patch(
                &mut heap,
                &[
                    ke(&k4, 0, HeapEditOp::Set(&v1)),
                    ke(&k4, 1, HeapEditOp::Update(FlexUpdater::Oom))
                ],
                atoms
            )
            .is_err()
    );
    assert!(matches!(
        seq_f.splice(
            &mut heap,
            &[se(
                HeapSpliceKey::Origin(&miss_k),
                0,
                HeapEditOp::Delete,
                None
            )],
            atoms
        )?,
        SpliceOutcome::MissingOrigin(_)
    ));
    assert!(matches!(
        seq_f.splice(
            &mut heap,
            &[se(HeapSpliceKey::End, 0, HeapEditOp::Delete, None)],
            atoms
        )?,
        SpliceOutcome::OutOfBounds(_)
    ));
    let SpliceOutcome::Applied(seq_sp) = seq_f.splice(
        &mut heap,
        &[
            se(
                HeapSpliceKey::Origin(&k1),
                0,
                HeapEditOp::Update(FlexUpdater::AddOne),
                None,
            ),
            se(
                HeapSpliceKey::End,
                0,
                HeapEditOp::Insert(&v1),
                Some(&tail_k),
            ),
        ],
        atoms,
    )?
    else {
        return Err("expected Applied on FlexUpdater seq splice".into());
    };
    assert_eq!(seq_sp.len(&heap)?, 4);
    assert!(
        seq_sp
            .splice(
                &mut heap,
                &[se(
                    HeapSpliceKey::Origin(&k1),
                    0,
                    HeapEditOp::Update(FlexUpdater::Oom),
                    None
                )],
                atoms
            )
            .is_err()
    );
    seq_sp.release(&mut heap)?;
    seq_f2.release(&mut heap)?;
    seq_f.release(&mut heap)?;

    // 2. Bulk >32 inserts in one sparse gap + `len <= 32` (`tail_off == 0`) PVec chunk-tree.
    let wide_items: Vec<OwnedWord> = (0..40i64).map(OwnedWord::int).collect();
    let wide_refs: Vec<&OwnedWord> = wide_items.iter().collect();
    let pv40 = heap.alloc_pvec_owned(&wide_refs)?;
    let SpliceOutcome::Applied(pv40_f) = splice_pvec_owned(
        &mut heap,
        &pv40,
        &[
            HeapIndexEdit {
                index: 1,
                rank: EditRank(0),
                op: HeapEditOp::Update(FlexUpdater::FailAtom(atoms.missing)),
            },
            HeapIndexEdit {
                index: 30,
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
        heap.inspect_pvec_items(pv40_f.as_ref(&heap)?)?[1].as_atom(),
        Some(atoms.missing)
    );

    let bulk_edits: Vec<_> = (0..40usize)
        .map(|j| HeapIndexEdit {
            index: 5,
            rank: EditRank(j as i64),
            op: HeapEditOp::Insert::<FlexUpdater>(&wide_items[j]),
        })
        .collect();
    let SpliceOutcome::Applied(pv_bulk) = splice_pvec_owned(&mut heap, &pv40, &bulk_edits, atoms)?
    else {
        return Err("expected Applied".into());
    };
    assert_eq!(heap.inspect_pvec_items(pv_bulk.as_ref(&heap)?)?.len(), 80);

    let pv20 = heap.alloc_pvec_owned(&wide_refs[..20])?;
    let SpliceOutcome::Applied(pv20_sp) = splice_pvec_owned(
        &mut heap,
        &pv20,
        &[HeapIndexEdit {
            index: 3,
            rank: EditRank(0),
            op: HeapEditOp::Insert::<FlexUpdater>(&v1),
        }],
        atoms,
    )?
    else {
        return Err("expected Applied".into());
    };
    assert_eq!(heap.inspect_pvec_items(pv20_sp.as_ref(&heap)?)?.len(), 21);

    // 3. Build deep front-heavy AND back-heavy chunk trees triggering all WB(3,2) rotations!
    let front_tree = build_deep_chunk_tree(&mut heap, 400, 36, true, atoms)?;
    let back_tree = build_deep_chunk_tree(&mut heap, 400, 36, false, atoms)?;
    assert_eq!(
        heap.inspect_pvec_items(front_tree.as_ref(&heap)?)?.len(),
        436
    );
    assert_eq!(
        heap.inspect_pvec_items(back_tree.as_ref(&heap)?)?.len(),
        436
    );

    // Trigger deep `join_left` (tiny left + huge right) & `join_right` (huge left + tiny right)
    // by splicing deletions near index 0 and near index len-1 on both deep trees!
    let SpliceOutcome::Applied(front_del) = splice_pvec_owned(
        &mut heap,
        &front_tree,
        &[
            HeapIndexEdit {
                index: 0,
                rank: EditRank(0),
                op: HeapEditOp::Delete::<FlexUpdater>,
            },
            HeapIndexEdit {
                index: 10,
                rank: EditRank(0),
                op: HeapEditOp::Delete,
            },
        ],
        atoms,
    )?
    else {
        return Err("expected Applied".into());
    };
    let SpliceOutcome::Applied(back_del) = splice_pvec_owned(
        &mut heap,
        &back_tree,
        &[
            HeapIndexEdit {
                index: 425,
                rank: EditRank(0),
                op: HeapEditOp::Delete::<FlexUpdater>,
            },
            HeapIndexEdit {
                index: 435,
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
        heap.inspect_pvec_items(front_del.as_ref(&heap)?)?.len(),
        434
    );
    assert_eq!(heap.inspect_pvec_items(back_del.as_ref(&heap)?)?.len(), 434);

    for w in [
        back_del, front_del, back_tree, front_tree, pv20_sp, pv20, pv_bulk, pv40_f, pv40, pv_fail,
        pv_small,
    ] {
        heap.release(w)?;
    }
    assert_eq!(heap.live_objects(), 0);
    assert_eq!(heap.stats().live_bytes, 0);
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "OOM rollback sweeps across deep chunk-tree splice/set/push/pop/slice and HeapOriginSeq"
)]
fn chunk_tree_and_seq_exhaustive_oom_rollback_sweeps() -> TestResult {
    let atoms = PatchAtoms::canonical();

    // 1. OOM sweep on deep front-heavy AND back-heavy chunk trees (covering join_left, join_right,
    //    single/double rotations, pop_min, split, Join-task OOM, wrap OOM, set, push, pop, slice!).
    for front_heavy in [true, false] {
        for extra in (0..5_120usize).step_by(64) {
            let mut h = RtHeap::with_memory_limit(128 * 1024);
            let ct = build_deep_chunk_tree(&mut h, 160, 24, front_heavy, atoms)?;
            let pads = shrink_headroom(&mut h, extra);
            let iv = OwnedWord::int(99);
            let pos = if front_heavy { 1 } else { 183 };
            let res = splice_pvec_owned(
                &mut h,
                &ct,
                &[
                    HeapIndexEdit {
                        index: pos,
                        rank: EditRank(0),
                        op: HeapEditOp::Insert::<FlexUpdater>(&iv),
                    },
                    HeapIndexEdit {
                        index: 90,
                        rank: EditRank(0),
                        op: HeapEditOp::Insert(&iv),
                    },
                    HeapIndexEdit {
                        index: 184,
                        rank: EditRank(0),
                        op: HeapEditOp::Insert(&iv),
                    },
                ],
                atoms,
            );
            let succeeded = if let Ok(SpliceOutcome::Applied(out)) = res {
                h.release(out)?;
                true
            } else {
                false
            };
            // Also exercise tight-budget `pvec_set`/`pvec_push`/`pvec_pop`/`pvec_slice` on `ct`.
            // SAFETY: `ct` and `pads` live on local `h`; every reference is balanced.
            unsafe {
                let raw = ct.as_raw_word();
                if let Ok(sl) = h.pvec_slice(raw, 10, 120) {
                    h.dec_rc(sl)?;
                }
                h.inc_rc(raw).ok();
                if h.refcount(raw).unwrap_or(0) > 1 {
                    match h.pvec_set(raw, 50, Word::int(7)) {
                        Ok(w) => h.dec_rc(w)?,
                        Err(_) => h.dec_rc(raw)?,
                    }
                }
                h.inc_rc(raw).ok();
                if h.refcount(raw).unwrap_or(0) > 1 {
                    match h.pvec_push(raw, Word::int(8)) {
                        Ok(w) => h.dec_rc(w)?,
                        Err(_) => h.dec_rc(raw)?,
                    }
                }
                h.inc_rc(raw).ok();
                if h.refcount(raw).unwrap_or(0) > 1 {
                    match h.pvec_pop(raw) {
                        Ok((v, e)) => {
                            h.dec_rc(e)?;
                            h.dec_rc(v)?;
                        }
                        Err(_) => h.dec_rc(raw)?,
                    }
                }
                for p in pads {
                    h.dec_rc(p)?;
                }
            }
            h.release(ct)?;
            assert_eq!(h.live_objects(), 0);
            assert_eq!(h.stats().live_bytes, 0);
            if succeeded {
                break;
            }
        }
    }

    // 2. OOM sweep on HeapOriginSeq splice (multi-insert, delete, failure-atom update).
    let seq_base_bytes = {
        let mut p = RtHeap::new();
        let ks: Vec<OwnedWord> = (0..32i64).map(OwnedWord::int).collect();
        let pairs: Vec<_> = ks.iter().zip(ks.iter()).collect();
        let s = HeapOriginSeq::from_entries(&mut p, &pairs)?;
        let b = p.stats().live_bytes;
        s.release(&mut p)?;
        b
    };
    for extra in (0..4_096u64).step_by(64) {
        let mut h = RtHeap::with_memory_limit(seq_base_bytes + extra);
        let ks: Vec<OwnedWord> = (0..32i64).map(OwnedWord::int).collect();
        let pairs: Vec<_> = ks.iter().zip(ks.iter()).collect();
        let s = HeapOriginSeq::from_entries(&mut h, &pairs)?;
        let nk = OwnedWord::int(777);
        let nv = OwnedWord::int(888);
        let edits = [
            HeapSeqSpliceEdit {
                target: HeapSpliceKey::Origin(&ks[5]),
                rank: EditRank(0),
                op: HeapEditOp::Update(FlexUpdater::FailAtom(atoms.missing)),
                insert_origin_key: None,
            },
            HeapSeqSpliceEdit {
                target: HeapSpliceKey::Origin(&ks[15]),
                rank: EditRank(0),
                op: HeapEditOp::Insert(&nv),
                insert_origin_key: Some(&nk),
            },
            HeapSeqSpliceEdit {
                target: HeapSpliceKey::Origin(&ks[25]),
                rank: EditRank(0),
                op: HeapEditOp::Delete,
                insert_origin_key: None,
            },
        ];
        match s.splice(&mut h, &edits, atoms) {
            Ok(SpliceOutcome::Applied(out)) => {
                out.release(&mut h)?;
                s.release(&mut h)?;
                assert_eq!(h.live_objects(), 0);
                break;
            }
            Err(PatchError::Rt(RtError::OutOfMemory { .. })) => {
                s.release(&mut h)?;
                assert_eq!(h.live_objects(), 0);
            }
            Err(other) => return Err(other.into()),
            Ok(SpliceOutcome::OutOfBounds(_) | SpliceOutcome::MissingOrigin(_)) => {
                return Err("unexpected OOB/missing in seq OOM sweep".into());
            }
        }
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "release raw headroom padding words in OOM sweeps for patch_vec and HeapOriginSeq"
)]
fn patch_vec_and_origin_seq_edge_and_oom_paths() -> TestResult {
    let atoms = PatchAtoms::canonical();

    // 1. Debug formatting for HeapUpdateOutcome variants.
    assert!(!format!("{:?}", HeapUpdateOutcome::Value(OwnedWord::int(7))).is_empty());
    assert!(!format!("{:?}", HeapUpdateOutcome::FailureAtom(atoms.missing)).is_empty());

    // 2. Empty edits on patch_pvec_owned & splice_pvec_owned + fn pointer updater + duplicate rank.
    fn fn_ptr_inc(_heap: &mut RtHeap, cur: &OwnedWord) -> Result<OwnedWord, RtError> {
        Ok(OwnedWord::int(cur.as_int().unwrap_or(0) + 1))
    }
    let fptr: fn(&mut RtHeap, &OwnedWord) -> Result<OwnedWord, RtError> = fn_ptr_inc;
    let mut heap_a = RtHeap::new();
    let mut heap_b = RtHeap::new();
    let a0 = OwnedWord::int(10);
    let pv = heap_a.alloc_pvec_owned(&[&a0])?;
    let RankPatchOutcome::Applied(pv_fn) = patch_pvec_owned(
        &mut heap_a,
        &pv,
        &[HeapIndexEdit {
            index: 0,
            rank: EditRank(0),
            op: HeapEditOp::Update(fptr),
        }],
        atoms,
    )?
    else {
        return Err("expected Applied on fn pointer patch_pvec_owned".into());
    };
    assert_eq!(
        heap_a.inspect_pvec_items(pv_fn.as_ref(&heap_a)?)?[0].as_int(),
        Some(11)
    );
    assert!(matches!(
        splice_pvec_owned(
            &mut heap_a,
            &pv,
            &[
                HeapIndexEdit {
                    index: 0,
                    rank: EditRank(1),
                    op: HeapEditOp::Insert::<FlexUpdater>(&a0),
                },
                HeapIndexEdit {
                    index: 0,
                    rank: EditRank(1),
                    op: HeapEditOp::Insert(&a0),
                },
            ],
            atoms,
        ),
        Err(PatchError::DuplicateEditRank)
    ));
    let empty_idx: &[HeapIndexEdit<'_, FlexUpdater>] = &[];
    let RankPatchOutcome::Applied(pv_same) = patch_pvec_owned(&mut heap_a, &pv, empty_idx, atoms)?
    else {
        return Err("expected Applied on empty patch_pvec_owned".into());
    };
    let SpliceOutcome::Applied(pv_sp_same) = splice_pvec_owned(&mut heap_a, &pv, empty_idx, atoms)?
    else {
        return Err("expected Applied on empty splice_pvec_owned".into());
    };
    assert!(patch_pvec_owned(&mut heap_b, &pv, empty_idx, atoms).is_err());
    assert!(splice_pvec_owned(&mut heap_b, &pv, empty_idx, atoms).is_err());
    heap_a.release(pv_fn)?;
    heap_a.release(pv_sp_same)?;
    heap_a.release(pv_same)?;
    heap_a.release(pv)?;

    // Empty HeapOriginSeq invariants + patching an empty seq with 3 new origin keys!
    let empty_seq = HeapOriginSeq::from_entries(&mut heap_a, &[])?;
    assert_eq!(empty_seq.verify_wb_invariants(&heap_a), Ok(()));
    let k1 = OwnedWord::int(1);
    let k2 = OwnedWord::int(2);
    let k3 = OwnedWord::int(3);
    let v1 = OwnedWord::int(100);
    let appended = empty_seq.patch(
        &mut heap_a,
        &[
            HeapKeyedEdit {
                key: &k1,
                rank: EditRank(0),
                op: HeapEditOp::Set::<FlexUpdater>(&v1),
            },
            HeapKeyedEdit {
                key: &k2,
                rank: EditRank(0),
                op: HeapEditOp::Set(&v1),
            },
            HeapKeyedEdit {
                key: &k3,
                rank: EditRank(0),
                op: HeapEditOp::Set(&v1),
            },
        ],
        atoms,
    )?;
    assert_eq!(appended.len(&heap_a)?, 3);
    assert_eq!(appended.verify_wb_invariants(&heap_a), Ok(()));

    // Foreign-heap rejections & validation errors across all HeapOriginSeq entry points.
    assert!(appended.len(&heap_b).is_err());
    assert!(appended.is_empty(&heap_b).is_err());
    assert!(appended.get_by_rank(&heap_b, 0).is_err());
    assert!(appended.get_by_origin(&heap_b, &k1).is_err());
    assert!(appended.to_vec(&heap_b).is_err());
    assert!(appended.verify_wb_invariants(&heap_b).is_err());
    let empty_keyed: &[HeapKeyedEdit<'_, FlexUpdater>] = &[];
    let empty_seq_edits: &[HeapSeqSpliceEdit<'_, FlexUpdater>] = &[];
    assert!(appended.patch(&mut heap_b, empty_keyed, atoms).is_err());
    assert!(
        appended
            .splice(&mut heap_b, empty_seq_edits, atoms)
            .is_err()
    );
    assert!(matches!(
        appended.patch(
            &mut heap_a,
            &[HeapKeyedEdit {
                key: &k1,
                rank: EditRank(0),
                op: HeapEditOp::Insert::<FlexUpdater>(&v1),
            }],
            atoms,
        ),
        Err(PatchError::SeqPatchInsertRejected)
    ));
    assert!(matches!(
        appended.patch(
            &mut heap_a,
            &[
                HeapKeyedEdit {
                    key: &k1,
                    rank: EditRank(1),
                    op: HeapEditOp::Set::<FlexUpdater>(&v1),
                },
                HeapKeyedEdit {
                    key: &k1,
                    rank: EditRank(1),
                    op: HeapEditOp::Set(&v1),
                },
            ],
            atoms,
        ),
        Err(PatchError::DuplicateEditRank)
    ));
    assert!(matches!(
        appended.splice(
            &mut heap_a,
            &[
                HeapSeqSpliceEdit {
                    target: HeapSpliceKey::Origin(&k1),
                    rank: EditRank(1),
                    op: HeapEditOp::Set::<FlexUpdater>(&v1),
                    insert_origin_key: None,
                },
                HeapSeqSpliceEdit {
                    target: HeapSpliceKey::Origin(&k1),
                    rank: EditRank(1),
                    op: HeapEditOp::Set(&v1),
                    insert_origin_key: None,
                },
            ],
            atoms,
        ),
        Err(PatchError::DuplicateEditRank)
    ));
    let bad_k = heap_b.alloc_rope_str_owned("foreign_heap_key_payload")?;
    assert!(appended.get_by_origin(&heap_a, &bad_k).is_err());
    assert!(HeapOriginSeq::from_entries(&mut heap_a, &[(&bad_k, &v1)]).is_err());
    heap_b.release(bad_k)?;
    appended.release(&mut heap_a)?;
    empty_seq.release(&mut heap_a)?;
    assert_eq!(heap_a.live_objects(), 0);
    assert_eq!(heap_b.live_objects(), 0);

    // 3. Fine 32-byte OOM sweep on 2-group sparse + dense splice_pvec_owned (covers fail_dc_splice vals!).
    for extra in (0..4_096usize).step_by(32) {
        let mut h = RtHeap::with_memory_limit(64 * 1024);
        let items: Vec<OwnedWord> = (0..128i64).map(OwnedWord::int).collect();
        let refs: Vec<&OwnedWord> = items.iter().collect();
        let pv128 = h.alloc_pvec_owned(&refs)?;
        let pads = shrink_headroom(&mut h, extra);
        let ins = OwnedWord::int(555);
        let res = splice_pvec_owned(
            &mut h,
            &pv128,
            &[
                HeapIndexEdit {
                    index: 10,
                    rank: EditRank(0),
                    op: HeapEditOp::Insert::<FlexUpdater>(&ins),
                },
                HeapIndexEdit {
                    index: 50,
                    rank: EditRank(0),
                    op: HeapEditOp::Update(FlexUpdater::AddOne),
                },
                HeapIndexEdit {
                    index: 100,
                    rank: EditRank(0),
                    op: HeapEditOp::Insert(&ins),
                },
            ],
            atoms,
        );
        if let Ok(SpliceOutcome::Applied(out)) = res {
            h.release(out)?;
        }
        // Dense splice OOM probe on small 4-element PVec.
        if let Ok(pv4) = h.alloc_pvec_owned(&refs[..4]) {
            if let Ok(SpliceOutcome::Applied(out)) = splice_pvec_owned(
                &mut h,
                &pv4,
                &[HeapIndexEdit {
                    index: 1,
                    rank: EditRank(0),
                    op: HeapEditOp::Insert::<FlexUpdater>(&ins),
                }],
                atoms,
            ) {
                h.release(out)?;
            }
            h.release(pv4)?;
        }
        // SAFETY: every padding word was allocated directly on local `h`.
        unsafe {
            for p in pads {
                h.dec_rc(p)?;
            }
        }
        h.release(pv128)?;
        assert_eq!(h.live_objects(), 0);
    }

    // 4. Fine 16-byte OOM sweep on HeapOriginSeq::from_entries + patch appending 3 new keys.
    for extra in (0..1_536usize).step_by(16) {
        let mut h = RtHeap::with_memory_limit(64 * 1024);
        let k0 = OwnedWord::int(0);
        let v0 = OwnedWord::int(0);
        let s = HeapOriginSeq::from_entries(&mut h, &[(&k0, &v0)])?;
        let pads = shrink_headroom(&mut h, extra);
        let res = s.patch(
            &mut h,
            &[
                HeapKeyedEdit {
                    key: &k1,
                    rank: EditRank(0),
                    op: HeapEditOp::Set::<FlexUpdater>(&v1),
                },
                HeapKeyedEdit {
                    key: &k2,
                    rank: EditRank(0),
                    op: HeapEditOp::Set(&v1),
                },
                HeapKeyedEdit {
                    key: &k3,
                    rank: EditRank(0),
                    op: HeapEditOp::Set(&v1),
                },
            ],
            atoms,
        );
        if let Ok(out) = res {
            out.release(&mut h)?;
        }
        // SAFETY: every padding word was allocated directly on local `h`.
        unsafe {
            for p in pads {
                h.dec_rc(p)?;
            }
        }
        s.release(&mut h)?;
        assert_eq!(h.live_objects(), 0);
    }
    Ok(())
}
