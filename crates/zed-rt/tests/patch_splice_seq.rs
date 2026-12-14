//! Functional, negative-control, `WB(3, 2)` balance, and OOM-rollback
//! (`live_objects() == 0`) tests for `zed-rt::patch` origin-keyed
//! `HeapOriginSeq` (`PamSeq`) `patch` & `splice` (`R4-01b`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::{
    EditRank, HeapEditOp, HeapKeyedEdit, HeapOriginSeq, HeapSeqSpliceEdit, HeapSpliceKey,
    HeapUpdateFn, OwnedWord, PatchAtoms, PatchError, RtError, RtHeap, SpliceOutcome,
};

type TestResult = Result<(), Box<dyn Error>>;

#[derive(Clone, Copy, Debug)]
enum HeapOp {
    SuffixRope(&'static str),
    EmitAtom(u32),
}

impl HeapUpdateFn for HeapOp {
    fn apply_heap_update(&self, heap: &mut RtHeap, old: &OwnedWord) -> Result<OwnedWord, RtError> {
        match *self {
            Self::SuffixRope(sfx) => {
                let text = {
                    let r = old.as_ref(heap)?;
                    heap.inspect_rope_to_string(r)?
                };
                heap.alloc_rope_str_owned(&format!("{text}{sfx}"))
            }
            Self::EmitAtom(id) => Ok(OwnedWord::atom(id)),
        }
    }
}

fn release_owned(heap: &mut RtHeap, w: OwnedWord) -> TestResult {
    heap.release(w).map_err(|e| format!("{e}"))?;
    Ok(())
}

#[test]
fn origin_seq_patch_splice_wb_invariants_and_oom() -> TestResult {
    let atoms = PatchAtoms::canonical();
    let mut heap = RtHeap::new();
    let empty_seq = HeapOriginSeq::empty(&mut heap)?;
    assert!(empty_seq.is_empty(&heap)?);
    assert_eq!(empty_seq.verify_wb_invariants(&heap), Ok(()));
    empty_seq.release(&mut heap)?;

    let k1 = heap.alloc_rope_str_owned("id_1")?;
    let k2 = heap.alloc_rope_str_owned("id_2")?;
    let k3 = heap.alloc_rope_str_owned("id_3")?;
    let k_new = heap.alloc_rope_str_owned("id_new")?;
    let k_tail = heap.alloc_rope_str_owned("id_tail")?;
    let k_abs = heap.alloc_rope_str_owned("id_absent")?;
    let v1 = heap.alloc_rope_str_owned("v1")?;
    let v2 = heap.alloc_rope_str_owned("v2")?;
    let v3 = heap.alloc_rope_str_owned("v3")?;
    let v_ins = heap.alloc_rope_str_owned("v_ins")?;
    let v_tail = heap.alloc_rope_str_owned("v_tail")?;

    assert_eq!(
        HeapOriginSeq::from_entries(&mut heap, &[(&k1, &v1), (&k1, &v2)]).err(),
        Some(PatchError::DuplicateOriginKey)
    );

    let seq = HeapOriginSeq::from_entries(&mut heap, &[(&k3, &v3), (&k1, &v1), (&k2, &v2)])?;
    assert_eq!(seq.verify_wb_invariants(&heap), Ok(()));
    assert_eq!(seq.rank_of_origin(&heap, &k3)?, Some(0));
    assert_eq!(seq.rank_of_origin(&heap, &k1)?, Some(1));
    assert_eq!(seq.rank_of_origin(&heap, &k_abs)?, None);
    assert!(seq.get_by_origin(&heap, &k_abs)?.is_none());
    {
        let got = seq.get_by_origin(&heap, &k1)?.ok_or("missing k1")?;
        assert_eq!(heap.inspect_rope_to_string(got)?, "v1");
    }

    assert_eq!(
        seq.patch(
            &mut heap,
            &[HeapKeyedEdit {
                key: &k1,
                rank: EditRank(0),
                op: HeapEditOp::Insert::<HeapOp>(&v_ins),
            }],
            atoms,
        )
        .err(),
        Some(PatchError::SeqPatchInsertRejected)
    );

    let p_same = seq.patch(&mut heap, &[] as &[HeapKeyedEdit<'_, HeapOp>], atoms)?;
    p_same.release(&mut heap)?;
    let p_upd = seq.patch(
        &mut heap,
        &[
            HeapKeyedEdit {
                key: &k1,
                rank: EditRank(0),
                op: HeapEditOp::Update(HeapOp::SuffixRope("_u")),
            },
            HeapKeyedEdit {
                key: &k2,
                rank: EditRank(0),
                op: HeapEditOp::Set(&v_ins),
            },
        ],
        atoms,
    )?;
    assert_eq!(p_upd.verify_wb_invariants(&heap), Ok(()));
    {
        let items = p_upd.to_vec(&heap)?;
        assert_eq!(items.len(), 3);
        assert_eq!(heap.inspect_rope_to_string(items[0].0)?, "id_3");
        assert_eq!(heap.inspect_rope_to_string(items[1].1)?, "v1_u");
        assert_eq!(heap.inspect_rope_to_string(items[2].1)?, "v_ins");
    }
    p_upd.release(&mut heap)?;

    let p_del = seq.patch(
        &mut heap,
        &[
            HeapKeyedEdit {
                key: &k1,
                rank: EditRank(0),
                op: HeapEditOp::Delete::<HeapOp>,
            },
            HeapKeyedEdit {
                key: &k_abs,
                rank: EditRank(0),
                op: HeapEditOp::Delete,
            },
        ],
        atoms,
    )?;
    assert_eq!(p_del.verify_wb_invariants(&heap), Ok(()));
    {
        let items = p_del.to_vec(&heap)?;
        assert_eq!(items.len(), 3);
        assert_eq!(heap.inspect_rope_to_string(items[0].0)?, "id_3");
        assert_eq!(heap.inspect_rope_to_string(items[1].0)?, "id_2");
        assert_eq!(heap.inspect_rope_to_string(items[2].0)?, "id_absent");
        assert_eq!(items[2].1.as_atom(), Some(atoms.missing));
    }
    p_del.release(&mut heap)?;

    let sp = match seq.splice(
        &mut heap,
        &[
            HeapSeqSpliceEdit {
                target: HeapSpliceKey::Origin(&k3),
                rank: EditRank(0),
                op: HeapEditOp::Delete,
                insert_origin_key: None,
            },
            HeapSeqSpliceEdit {
                target: HeapSpliceKey::Origin(&k1),
                rank: EditRank(0),
                op: HeapEditOp::Update(HeapOp::SuffixRope("!")),
                insert_origin_key: None,
            },
            HeapSeqSpliceEdit {
                target: HeapSpliceKey::Origin(&k1),
                rank: EditRank(1),
                op: HeapEditOp::Insert(&v_ins),
                insert_origin_key: Some(&k_new),
            },
            HeapSeqSpliceEdit {
                target: HeapSpliceKey::End,
                rank: EditRank(0),
                op: HeapEditOp::Insert(&v_tail),
                insert_origin_key: Some(&k_tail),
            },
        ],
        atoms,
    )? {
        SpliceOutcome::Applied(s) => s,
        other => return Err(format!("unexpected seq splice: {other:?}").into()),
    };
    assert_eq!(sp.verify_wb_invariants(&heap), Ok(()));
    {
        let items = sp.to_vec(&heap)?;
        let keys: Result<Vec<_>, _> = items
            .iter()
            .map(|&(k, _)| heap.inspect_rope_to_string(k))
            .collect();
        let vals: Result<Vec<_>, _> = items
            .iter()
            .map(|&(_, v)| heap.inspect_rope_to_string(v))
            .collect();
        assert_eq!(keys?, vec!["id_new", "id_1", "id_2", "id_tail"]);
        assert_eq!(vals?, vec!["v_ins", "v1!", "v2", "v_tail"]);
    }
    sp.release(&mut heap)?;

    assert!(matches!(
        seq.splice(
            &mut heap,
            &[HeapSeqSpliceEdit {
                target: HeapSpliceKey::Origin(&k_abs),
                rank: EditRank(0),
                op: HeapEditOp::Delete::<HeapOp>,
                insert_origin_key: None,
            }],
            atoms,
        )?,
        SpliceOutcome::MissingOrigin(_)
    ));
    assert!(matches!(
        seq.splice(
            &mut heap,
            &[HeapSeqSpliceEdit {
                target: HeapSpliceKey::End,
                rank: EditRank(0),
                op: HeapEditOp::Delete::<HeapOp>,
                insert_origin_key: None,
            }],
            atoms,
        )?,
        SpliceOutcome::OutOfBounds(_)
    ));
    assert_eq!(
        seq.splice(
            &mut heap,
            &[HeapSeqSpliceEdit {
                target: HeapSpliceKey::End,
                rank: EditRank(0),
                op: HeapEditOp::Insert::<HeapOp>(&v_tail),
                insert_origin_key: None,
            }],
            atoms,
        )
        .err(),
        Some(PatchError::MissingInsertOriginKey)
    );
    assert_eq!(
        seq.splice(
            &mut heap,
            &[HeapSeqSpliceEdit {
                target: HeapSpliceKey::End,
                rank: EditRank(0),
                op: HeapEditOp::Insert::<HeapOp>(&v_tail),
                insert_origin_key: Some(&k2),
            }],
            atoms,
        )
        .err(),
        Some(PatchError::DuplicateOriginKey)
    );
    seq.release(&mut heap)?;
    for w in [k1, k2, k3, k_new, k_tail, k_abs, v1, v2, v3, v_ins, v_tail] {
        release_owned(&mut heap, w)?;
    }
    assert_eq!(heap.live_objects(), 0);

    // OOM rollback sweep on HeapOriginSeq::splice -> live_objects() == 0!
    let base_bytes = {
        let mut h = RtHeap::new();
        let a = h.alloc_rope_str_owned("a")?;
        let b = h.alloc_rope_str_owned("b")?;
        let c = h.alloc_rope_str_owned("c")?;
        let va = h.alloc_rope_str_owned("va")?;
        let vb = h.alloc_rope_str_owned("vb")?;
        let vc = h.alloc_rope_str_owned("vc")?;
        let s = HeapOriginSeq::from_entries(&mut h, &[(&a, &va), (&b, &vb)])?;
        let bytes = h.stats().live_bytes;
        s.release(&mut h)?;
        for w in [a, b, c, va, vb, vc] {
            release_owned(&mut h, w)?;
        }
        bytes
    };
    let mut saw_oom = false;
    for extra in (0..6144u64).step_by(64) {
        let mut h = RtHeap::with_memory_limit(base_bytes + extra);
        let a = h.alloc_rope_str_owned("a")?;
        let b = h.alloc_rope_str_owned("b")?;
        let c = h.alloc_rope_str_owned("c")?;
        let va = h.alloc_rope_str_owned("va")?;
        let vb = h.alloc_rope_str_owned("vb")?;
        let vc = h.alloc_rope_str_owned("vc")?;
        let s = HeapOriginSeq::from_entries(&mut h, &[(&a, &va), (&b, &vb)])?;
        let res = s.splice(
            &mut h,
            &[
                HeapSeqSpliceEdit {
                    target: HeapSpliceKey::Origin(&a),
                    rank: EditRank(0),
                    op: HeapEditOp::Update(HeapOp::SuffixRope("!")),
                    insert_origin_key: None,
                },
                HeapSeqSpliceEdit {
                    target: HeapSpliceKey::End,
                    rank: EditRank(0),
                    op: HeapEditOp::Insert(&vc),
                    insert_origin_key: Some(&c),
                },
            ],
            atoms,
        );
        match res {
            Ok(SpliceOutcome::Applied(out)) => {
                assert_eq!(out.verify_wb_invariants(&h), Ok(()));
                out.release(&mut h)?;
                s.release(&mut h)?;
                for w in [a, b, c, va, vb, vc] {
                    release_owned(&mut h, w)?;
                }
                assert_eq!(h.live_objects(), 0);
                break;
            }
            Err(PatchError::Rt(RtError::OutOfMemory { .. })) => {
                saw_oom = true;
                s.release(&mut h)?;
                for w in [a, b, c, va, vb, vc] {
                    release_owned(&mut h, w)?;
                }
                assert_eq!(h.live_objects(), 0);
            }
            other => return Err(format!("unexpected: {other:?}").into()),
        }
    }
    assert!(saw_oom);

    // Additional Seq coverage: from_entries(&[]), empty splice, insert-only keeping existing entry,
    // inserting origin key < existing keys (merge left branch), double-delete Failed atom in splice,
    // multi-rank Seq patch (absent #set, existing #update + EmitAtom, duplicate rank), and patch OOM!
    let mut h2 = RtHeap::new();
    let e_empty = HeapOriginSeq::from_entries(&mut h2, &[])?;
    assert!(e_empty.is_empty(&h2)?);
    e_empty.release(&mut h2)?;

    let ka = h2.alloc_rope_str_owned("k_mid")?;
    let kb = h2.alloc_rope_str_owned("k_z")?;
    let k_lo = h2.alloc_rope_str_owned("a_first")?;
    let k_new = h2.alloc_rope_str_owned("m_new")?;
    let va = h2.alloc_rope_str_owned("va")?;
    let vb = h2.alloc_rope_str_owned("vb")?;
    assert_eq!(
        HeapOriginSeq::from_entries(&mut h2, &[(&kb, &vb), (&ka, &va), (&kb, &va)]).err(),
        Some(PatchError::DuplicateOriginKey)
    );
    let sq = HeapOriginSeq::from_entries(&mut h2, &[(&ka, &va), (&kb, &vb)])?;
    if let SpliceOutcome::Applied(same) =
        sq.splice(&mut h2, &[] as &[HeapSeqSpliceEdit<'_, HeapOp>], atoms)?
    {
        same.release(&mut h2)?;
    }
    let sp2 = match sq.splice(
        &mut h2,
        &[
            HeapSeqSpliceEdit {
                target: HeapSpliceKey::Origin(&ka),
                rank: EditRank(0),
                op: HeapEditOp::Insert::<HeapOp>(&vb),
                insert_origin_key: Some(&k_lo),
            },
            HeapSeqSpliceEdit {
                target: HeapSpliceKey::Origin(&kb),
                rank: EditRank(0),
                op: HeapEditOp::Delete,
                insert_origin_key: None,
            },
            HeapSeqSpliceEdit {
                target: HeapSpliceKey::Origin(&kb),
                rank: EditRank(1),
                op: HeapEditOp::Delete,
                insert_origin_key: None,
            },
        ],
        atoms,
    )? {
        SpliceOutcome::Applied(s) => s,
        other => return Err(format!("unexpected sp2: {other:?}").into()),
    };
    assert_eq!(sp2.verify_wb_invariants(&h2), Ok(()));
    {
        let items = sp2.to_vec(&h2)?;
        assert_eq!(items.len(), 3);
        assert_eq!(h2.inspect_rope_to_string(items[0].0)?, "a_first");
        assert_eq!(h2.inspect_rope_to_string(items[1].0)?, "k_mid");
        assert_eq!(items[2].1.as_atom(), Some(atoms.missing));
    }
    sp2.release(&mut h2)?;

    assert_eq!(
        sq.splice(
            &mut h2,
            &[
                HeapSeqSpliceEdit {
                    target: HeapSpliceKey::Origin(&ka),
                    rank: EditRank(0),
                    op: HeapEditOp::Set::<HeapOp>(&va),
                    insert_origin_key: None,
                },
                HeapSeqSpliceEdit {
                    target: HeapSpliceKey::Origin(&ka),
                    rank: EditRank(0),
                    op: HeapEditOp::Set(&vb),
                    insert_origin_key: None,
                },
            ],
            atoms,
        )
        .err(),
        Some(PatchError::DuplicateEditRank)
    );
    assert_eq!(
        sq.patch(
            &mut h2,
            &[
                HeapKeyedEdit {
                    key: &ka,
                    rank: EditRank(0),
                    op: HeapEditOp::Set::<HeapOp>(&va),
                },
                HeapKeyedEdit {
                    key: &ka,
                    rank: EditRank(0),
                    op: HeapEditOp::Set(&vb),
                },
            ],
            atoms,
        )
        .err(),
        Some(PatchError::DuplicateEditRank)
    );
    let sq_multi = sq.patch(
        &mut h2,
        &[
            HeapKeyedEdit {
                key: &ka,
                rank: EditRank(0),
                op: HeapEditOp::Update(HeapOp::SuffixRope("1")),
            },
            HeapKeyedEdit {
                key: &ka,
                rank: EditRank(1),
                op: HeapEditOp::Update(HeapOp::EmitAtom(707)),
            },
            HeapKeyedEdit {
                key: &k_new,
                rank: EditRank(0),
                op: HeapEditOp::Set(&vb),
            },
        ],
        atoms,
    )?;
    assert_eq!(sq_multi.verify_wb_invariants(&h2), Ok(()));
    {
        let items = sq_multi.to_vec(&h2)?;
        assert_eq!(items[0].1.as_atom(), Some(707));
        assert_eq!(h2.inspect_rope_to_string(items[2].0)?, "m_new");
    }
    sq_multi.release(&mut h2)?;

    // Debug formatting, absent [Set, Delete] fold, cross-heap & unorderable-key negative controls.
    assert!(!format!("{sq:?}").is_empty());
    let dbg_edit = HeapSeqSpliceEdit {
        target: HeapSpliceKey::End,
        rank: EditRank(0),
        op: HeapEditOp::Delete::<HeapOp>,
        insert_origin_key: None,
    };
    assert!(!format!("{dbg_edit:?}").is_empty());
    let sq_abs_del = sq.patch(
        &mut h2,
        &[
            HeapKeyedEdit {
                key: &k_new,
                rank: EditRank(0),
                op: HeapEditOp::Set::<HeapOp>(&va),
            },
            HeapKeyedEdit {
                key: &k_new,
                rank: EditRank(1),
                op: HeapEditOp::Delete,
            },
        ],
        atoms,
    )?;
    assert_eq!(sq_abs_del.len(&h2)?, 2);
    sq_abs_del.release(&mut h2)?;

    let mut other_h = RtHeap::new();
    let f_key = other_h.alloc_rope_str_owned("foreign_heap_key_payload")?;
    let bad_key = h2.alloc_closure_owned(1, 0, &[])?;
    assert!(sq.verify_wb_invariants(&other_h).is_err());
    assert!(sq.len(&other_h).is_err());
    assert!(sq.is_empty(&other_h).is_err());
    assert!(sq.rank_of_origin(&other_h, &ka).is_err());
    assert!(sq.rank_of_origin(&h2, &f_key).is_err());
    assert!(sq.rank_of_origin(&h2, &bad_key).is_err());
    assert!(sq.get_by_rank(&other_h, 0).is_err());
    assert!(sq.get_by_rank(&h2, 99).is_err());
    assert!(sq.get_by_origin(&other_h, &ka).is_err());
    assert!(sq.get_by_origin(&h2, &bad_key).is_err());
    assert!(sq.to_vec(&other_h).is_err());
    {
        let mut tmp_h = RtHeap::new();
        let tmp_seq = HeapOriginSeq::empty(&mut tmp_h)?;
        let err = tmp_seq.release(&mut other_h).unwrap_err();
        let (recovered, _rt_err) = err.into_parts();
        recovered.release(&mut tmp_h)?;
        assert_eq!(tmp_h.live_objects(), 0);
    }
    assert!(HeapOriginSeq::from_entries(&mut h2, &[(&f_key, &va)]).is_err());
    assert!(HeapOriginSeq::from_entries(&mut h2, &[(&ka, &f_key)]).is_err());
    assert!(HeapOriginSeq::from_entries(&mut h2, &[(&bad_key, &va)]).is_err());
    assert!(
        sq.patch(&mut other_h, &[] as &[HeapKeyedEdit<'_, HeapOp>], atoms)
            .is_err()
    );
    assert!(
        sq.patch(
            &mut h2,
            &[HeapKeyedEdit {
                key: &f_key,
                rank: EditRank(0),
                op: HeapEditOp::Delete::<HeapOp>
            }],
            atoms
        )
        .is_err()
    );
    assert!(
        sq.patch(
            &mut h2,
            &[HeapKeyedEdit {
                key: &bad_key,
                rank: EditRank(0),
                op: HeapEditOp::Delete::<HeapOp>
            }],
            atoms
        )
        .is_err()
    );
    assert!(
        sq.patch(
            &mut h2,
            &[HeapKeyedEdit {
                key: &ka,
                rank: EditRank(0),
                op: HeapEditOp::Set::<HeapOp>(&f_key)
            }],
            atoms
        )
        .is_err()
    );
    assert!(
        sq.splice(&mut other_h, &[] as &[HeapSeqSpliceEdit<'_, HeapOp>], atoms)
            .is_err()
    );
    assert!(
        sq.splice(
            &mut h2,
            &[HeapSeqSpliceEdit {
                target: HeapSpliceKey::Origin(&f_key),
                rank: EditRank(0),
                op: HeapEditOp::Delete::<HeapOp>,
                insert_origin_key: None
            }],
            atoms
        )
        .is_err()
    );
    assert!(
        sq.splice(
            &mut h2,
            &[HeapSeqSpliceEdit {
                target: HeapSpliceKey::Origin(&bad_key),
                rank: EditRank(0),
                op: HeapEditOp::Delete::<HeapOp>,
                insert_origin_key: None
            }],
            atoms
        )
        .is_err()
    );
    assert!(
        sq.splice(
            &mut h2,
            &[HeapSeqSpliceEdit {
                target: HeapSpliceKey::End,
                rank: EditRank(0),
                op: HeapEditOp::Insert::<HeapOp>(&f_key),
                insert_origin_key: Some(&k_new)
            }],
            atoms
        )
        .is_err()
    );
    assert!(
        sq.splice(
            &mut h2,
            &[HeapSeqSpliceEdit {
                target: HeapSpliceKey::End,
                rank: EditRank(0),
                op: HeapEditOp::Insert::<HeapOp>(&va),
                insert_origin_key: Some(&f_key)
            }],
            atoms
        )
        .is_err()
    );
    assert!(
        sq.splice(
            &mut h2,
            &[HeapSeqSpliceEdit {
                target: HeapSpliceKey::End,
                rank: EditRank(0),
                op: HeapEditOp::Insert::<HeapOp>(&va),
                insert_origin_key: Some(&bad_key)
            }],
            atoms
        )
        .is_err()
    );
    assert!(
        sq.splice(
            &mut h2,
            &[HeapSeqSpliceEdit {
                target: HeapSpliceKey::Origin(&ka),
                rank: EditRank(0),
                op: HeapEditOp::Set::<HeapOp>(&f_key),
                insert_origin_key: None
            }],
            atoms
        )
        .is_err()
    );
    release_owned(&mut h2, bad_key)?;
    release_owned(&mut other_h, f_key)?;

    for lim in (8..256u64).step_by(8) {
        let mut h = RtHeap::with_memory_limit(lim);
        if let Ok(s) = HeapOriginSeq::empty(&mut h) {
            s.release(&mut h)?;
        }
        assert_eq!(h.live_objects(), 0);
    }
    for lim in (64..4096u64).step_by(64) {
        let mut h = RtHeap::with_memory_limit(lim);
        let Ok(r1) = h.alloc_rope_str_owned("r1") else {
            assert_eq!(h.live_objects(), 0);
            continue;
        };
        let Ok(r2) = h.alloc_rope_str_owned("r2") else {
            release_owned(&mut h, r1)?;
            assert_eq!(h.live_objects(), 0);
            continue;
        };
        let Ok(r3) = h.alloc_rope_str_owned("r3") else {
            for w in [r1, r2] {
                release_owned(&mut h, w)?;
            }
            assert_eq!(h.live_objects(), 0);
            continue;
        };
        if let Ok(s) = HeapOriginSeq::from_entries(&mut h, &[(&r1, &r2), (&r2, &r1)]) {
            if let Ok(out) = s.patch(
                &mut h,
                &[
                    HeapKeyedEdit {
                        key: &r1,
                        rank: EditRank(0),
                        op: HeapEditOp::Update(HeapOp::SuffixRope("!!")),
                    },
                    HeapKeyedEdit {
                        key: &r3,
                        rank: EditRank(0),
                        op: HeapEditOp::Set(&r2),
                    },
                ],
                atoms,
            ) {
                out.release(&mut h)?;
            }
            s.release(&mut h)?;
        }
        for w in [r1, r2, r3] {
            release_owned(&mut h, w)?;
        }
        assert_eq!(h.live_objects(), 0);
    }
    sq.release(&mut h2)?;
    for w in [ka, kb, k_lo, k_new, va, vb] {
        release_owned(&mut h2, w)?;
    }
    assert_eq!(h2.live_objects(), 0);
    assert_eq!(other_h.live_objects(), 0);
    Ok(())
}
