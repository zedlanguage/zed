//! Functional, negative-control, and OOM-rollback (`live_objects() == 0`)
//! tests for `zed-rt::patch` rank-level `PVec` `patch` & `splice` (`R4-01b`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::{
    EditRank, HeapEditOp, HeapIndexEdit, HeapUpdateFn, OwnedWord, PatchAtoms, PatchError,
    RankPatchOutcome, RtError, RtHeap, SpliceOutcome, patch_pvec_owned, splice_pvec_owned,
};

type TestResult = Result<(), Box<dyn Error>>;

#[derive(Clone, Copy)]
enum HeapOp {
    AddInt(i64),
    SuffixRope(&'static str),
    EmitAtom(u32),
}

impl HeapUpdateFn for HeapOp {
    fn apply_heap_update(&self, heap: &mut RtHeap, old: &OwnedWord) -> Result<OwnedWord, RtError> {
        match *self {
            Self::AddInt(d) => Ok(OwnedWord::int(old.as_int().unwrap_or(0) + d)),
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
fn pvec_patch_and_atomic_splice_canonical_and_oom() -> TestResult {
    let atoms = PatchAtoms::canonical();
    let mut heap = RtHeap::new();
    let w1 = OwnedWord::int(1);
    let w2 = OwnedWord::int(2);
    let w3 = OwnedWord::int(3);
    let w5 = OwnedWord::int(5);
    let w7 = OwnedWord::int(7);
    let xs = heap.alloc_pvec_owned(&[&w1, &w2, &w3])?;

    // Rank-level patch rejects #insert and #delete
    assert_eq!(
        patch_pvec_owned(
            &mut heap,
            &xs,
            &[HeapIndexEdit {
                index: 1,
                rank: EditRank(0),
                op: HeapEditOp::Insert::<HeapOp>(&w7),
            }],
            atoms,
        )
        .err(),
        Some(PatchError::RankLevelInsertDelete)
    );
    assert_eq!(
        patch_pvec_owned(
            &mut heap,
            &xs,
            &[HeapIndexEdit {
                index: 1,
                rank: EditRank(0),
                op: HeapEditOp::Delete::<HeapOp>,
            }],
            atoms,
        )
        .err(),
        Some(PatchError::RankLevelInsertDelete)
    );

    // Rank-level patch bounds check returns #outOfBounds
    assert!(matches!(
        patch_pvec_owned(
            &mut heap,
            &xs,
            &[HeapIndexEdit {
                index: 3,
                rank: EditRank(0),
                op: HeapEditOp::Set::<HeapOp>(&w5),
            }],
            atoms,
        )?,
        RankPatchOutcome::OutOfBounds(a) if a == atoms.out_of_bounds
    ));
    assert!(matches!(
        patch_pvec_owned(
            &mut heap,
            &xs,
            &[HeapIndexEdit {
                index: -1,
                rank: EditRank(0),
                op: HeapEditOp::Set::<HeapOp>(&w5),
            }],
            atoms,
        )?,
        RankPatchOutcome::OutOfBounds(a) if a == atoms.out_of_bounds
    ));

    if let RankPatchOutcome::Applied(same) =
        patch_pvec_owned(&mut heap, &xs, &[] as &[HeapIndexEdit<'_, HeapOp>], atoms)?
    {
        release_owned(&mut heap, same)?;
    }
    let patched = match patch_pvec_owned(
        &mut heap,
        &xs,
        &[
            HeapIndexEdit {
                index: 0,
                rank: EditRank(0),
                op: HeapEditOp::Update(HeapOp::AddInt(10)),
            },
            HeapIndexEdit {
                index: 2,
                rank: EditRank(0),
                op: HeapEditOp::Update(HeapOp::EmitAtom(444)),
            },
            HeapIndexEdit {
                index: 1,
                rank: EditRank(0),
                op: HeapEditOp::Set(&w5),
            },
        ],
        atoms,
    )? {
        RankPatchOutcome::Applied(v) => v,
        RankPatchOutcome::OutOfBounds(_) => return Err("unexpected oob".into()),
    };
    {
        let items = heap.inspect_pvec_items(patched.as_ref(&heap)?)?;
        assert_eq!(items[0].as_int(), Some(11));
        assert_eq!(items[1].as_int(), Some(5));
        assert_eq!(items[2].as_atom(), Some(444));
    }
    release_owned(&mut heap, patched)?;

    // Canonical spec test: [1, 2, 3].splice({ 1 -> [#set(5), #insert(7)] }) == [1, 7, 5, 3]
    let canon = match splice_pvec_owned(
        &mut heap,
        &xs,
        &[
            HeapIndexEdit {
                index: 1,
                rank: EditRank(0),
                op: HeapEditOp::Set::<HeapOp>(&w5),
            },
            HeapIndexEdit {
                index: 1,
                rank: EditRank(1),
                op: HeapEditOp::Insert(&w7),
            },
        ],
        atoms,
    )? {
        SpliceOutcome::Applied(v) => v,
        other => return Err(format!("unexpected splice outcome: {other:?}").into()),
    };
    {
        let vals: Vec<_> = heap
            .inspect_pvec_items(canon.as_ref(&heap)?)?
            .into_iter()
            .filter_map(|w| w.as_int())
            .collect();
        assert_eq!(vals, vec![1, 7, 5, 3]);
    }
    release_owned(&mut heap, canon)?;

    // Tail insert at n, delete at 0, double-delete at 2 (#missing stays data)
    let app = match splice_pvec_owned(
        &mut heap,
        &xs,
        &[
            HeapIndexEdit {
                index: 3,
                rank: EditRank(0),
                op: HeapEditOp::Insert::<HeapOp>(&w7),
            },
            HeapIndexEdit {
                index: 0,
                rank: EditRank(0),
                op: HeapEditOp::Delete,
            },
            HeapIndexEdit {
                index: 2,
                rank: EditRank(0),
                op: HeapEditOp::Delete,
            },
            HeapIndexEdit {
                index: 2,
                rank: EditRank(1),
                op: HeapEditOp::Delete,
            },
        ],
        atoms,
    )? {
        SpliceOutcome::Applied(v) => v,
        other => return Err(format!("unexpected splice: {other:?}").into()),
    };
    {
        let items = heap.inspect_pvec_items(app.as_ref(&heap)?)?;
        assert_eq!(items.len(), 3);
        assert_eq!(items[0].as_int(), Some(2));
        assert_eq!(items[1].as_atom(), Some(atoms.missing));
        assert_eq!(items[2].as_int(), Some(7));
    }
    release_owned(&mut heap, app)?;

    for bad_edit in [
        HeapIndexEdit {
            index: -1,
            rank: EditRank(0),
            op: HeapEditOp::Insert::<HeapOp>(&w7),
        },
        HeapIndexEdit {
            index: 4,
            rank: EditRank(0),
            op: HeapEditOp::Insert(&w7),
        },
        HeapIndexEdit {
            index: 3,
            rank: EditRank(0),
            op: HeapEditOp::Delete,
        },
    ] {
        assert!(matches!(
            splice_pvec_owned(&mut heap, &xs, &[bad_edit], atoms)?,
            SpliceOutcome::OutOfBounds(a) if a == atoms.out_of_bounds
        ));
    }
    if let SpliceOutcome::Applied(same) =
        splice_pvec_owned(&mut heap, &xs, &[] as &[HeapIndexEdit<'_, HeapOp>], atoms)?
    {
        release_owned(&mut heap, same)?;
    }
    release_owned(&mut heap, xs)?;
    assert_eq!(heap.live_objects(), 0);

    // OOM sweep over PVec splice with Rope elements -> live_objects() == 0
    let base_bytes = {
        let mut h = RtHeap::new();
        let r1 = h.alloc_rope_str_owned("alpha")?;
        let r2 = h.alloc_rope_str_owned("beta")?;
        let r3 = h.alloc_rope_str_owned("gamma")?;
        let pv = h.alloc_pvec_owned(&[&r1, &r2])?;
        let b = h.stats().live_bytes;
        for w in [pv, r1, r2, r3] {
            release_owned(&mut h, w)?;
        }
        b
    };
    let mut saw_oom = false;
    for extra in (0..4096u64).step_by(32) {
        let mut h = RtHeap::with_memory_limit(base_bytes + extra);
        let r1 = h.alloc_rope_str_owned("alpha")?;
        let r2 = h.alloc_rope_str_owned("beta")?;
        let r3 = h.alloc_rope_str_owned("gamma")?;
        let pv = h.alloc_pvec_owned(&[&r1, &r2])?;
        let sp = splice_pvec_owned(
            &mut h,
            &pv,
            &[
                HeapIndexEdit {
                    index: 0,
                    rank: EditRank(0),
                    op: HeapEditOp::Update(HeapOp::SuffixRope("!")),
                },
                HeapIndexEdit {
                    index: 1,
                    rank: EditRank(0),
                    op: HeapEditOp::Insert(&r3),
                },
            ],
            atoms,
        );
        match sp {
            Ok(SpliceOutcome::Applied(out)) => {
                release_owned(&mut h, out)?;
                for w in [pv, r1, r2, r3] {
                    release_owned(&mut h, w)?;
                }
                assert_eq!(h.live_objects(), 0);
                break;
            }
            Err(PatchError::Rt(RtError::OutOfMemory { .. })) => {
                saw_oom = true;
                for w in [pv, r1, r2, r3] {
                    release_owned(&mut h, w)?;
                }
                assert_eq!(h.live_objects(), 0);
            }
            other => return Err(format!("unexpected: {other:?}").into()),
        }
    }
    assert!(saw_oom);

    // Additional PVec coverage: empty patch/splice, negative index, duplicate rank,
    // EmitAtom in patch, insert-only + double-delete Failed atom in splice, and patch OOM!
    let mut h2 = RtHeap::new();
    let v1 = h2.alloc_rope_str_owned("one")?;
    let v2 = h2.alloc_rope_str_owned("two")?;
    let pv2 = h2.alloc_pvec_owned(&[&v1, &v2])?;
    if let RankPatchOutcome::Applied(same) =
        patch_pvec_owned(&mut h2, &pv2, &[] as &[HeapIndexEdit<'_, HeapOp>], atoms)?
    {
        assert_eq!(h2.inspect_pvec_items(same.as_ref(&h2)?)?.len(), 2);
        release_owned(&mut h2, same)?;
    }
    if let SpliceOutcome::Applied(same) =
        splice_pvec_owned(&mut h2, &pv2, &[] as &[HeapIndexEdit<'_, HeapOp>], atoms)?
    {
        assert_eq!(h2.inspect_pvec_items(same.as_ref(&h2)?)?.len(), 2);
        release_owned(&mut h2, same)?;
    }
    assert!(matches!(
        splice_pvec_owned(
            &mut h2,
            &pv2,
            &[HeapIndexEdit {
                index: -1,
                rank: EditRank(0),
                op: HeapEditOp::Insert::<HeapOp>(&v1),
            }],
            atoms,
        )?,
        SpliceOutcome::OutOfBounds(_)
    ));
    assert_eq!(
        patch_pvec_owned(
            &mut h2,
            &pv2,
            &[
                HeapIndexEdit {
                    index: 0,
                    rank: EditRank(0),
                    op: HeapEditOp::Set::<HeapOp>(&v2),
                },
                HeapIndexEdit {
                    index: 0,
                    rank: EditRank(0),
                    op: HeapEditOp::Set(&v1),
                },
            ],
            atoms,
        )
        .err(),
        Some(PatchError::DuplicateEditRank)
    );
    let patched_atom = match patch_pvec_owned(
        &mut h2,
        &pv2,
        &[HeapIndexEdit {
            index: 0,
            rank: EditRank(0),
            op: HeapEditOp::Update(HeapOp::EmitAtom(909)),
        }],
        atoms,
    )? {
        RankPatchOutcome::Applied(out) => out,
        other => return Err(format!("unexpected patched_atom: {other:?}").into()),
    };
    assert_eq!(
        h2.inspect_pvec_items(patched_atom.as_ref(&h2)?)?[0].as_atom(),
        Some(909)
    );
    release_owned(&mut h2, patched_atom)?;

    let spliced_edge = match splice_pvec_owned(
        &mut h2,
        &pv2,
        &[
            HeapIndexEdit {
                index: 0,
                rank: EditRank(0),
                op: HeapEditOp::Insert::<HeapOp>(&v2),
            },
            HeapIndexEdit {
                index: 1,
                rank: EditRank(0),
                op: HeapEditOp::Delete,
            },
            HeapIndexEdit {
                index: 1,
                rank: EditRank(1),
                op: HeapEditOp::Delete,
            },
        ],
        atoms,
    )? {
        SpliceOutcome::Applied(out) => out,
        other => return Err(format!("unexpected spliced_edge: {other:?}").into()),
    };
    {
        let items = h2.inspect_pvec_items(spliced_edge.as_ref(&h2)?)?;
        assert_eq!(items.len(), 3);
        assert_eq!(items[2].as_atom(), Some(atoms.missing));
    }
    release_owned(&mut h2, spliced_edge)?;
    for w in [pv2, v1, v2] {
        release_owned(&mut h2, w)?;
    }
    assert_eq!(h2.live_objects(), 0);

    // OOM rollback sweep on patch_pvec_owned (covers both fold_heap_edits & pvec_set_inner OOM).
    let mut saw_patch_oom = false;
    for extra in (0..4096u64).step_by(32) {
        let mut h = RtHeap::with_memory_limit(base_bytes + extra);
        let r1 = h.alloc_rope_str_owned("alpha")?;
        let r2 = h.alloc_rope_str_owned("beta")?;
        let pv = h.alloc_pvec_owned(&[&r1, &r2])?;
        let res = patch_pvec_owned(
            &mut h,
            &pv,
            &[HeapIndexEdit {
                index: 0,
                rank: EditRank(0),
                op: HeapEditOp::Update(HeapOp::SuffixRope("!!!")),
            }],
            atoms,
        );
        match res {
            Ok(RankPatchOutcome::Applied(out)) => {
                release_owned(&mut h, out)?;
                for w in [pv, r1, r2] {
                    release_owned(&mut h, w)?;
                }
                assert_eq!(h.live_objects(), 0);
                break;
            }
            Err(PatchError::Rt(RtError::OutOfMemory { .. })) => {
                saw_patch_oom = true;
                for w in [pv, r1, r2] {
                    release_owned(&mut h, w)?;
                }
                assert_eq!(h.live_objects(), 0);
            }
            other => return Err(format!("unexpected patch_pvec OOM: {other:?}").into()),
        }
    }
    assert!(saw_patch_oom);

    // Cross-heap & wrong-tag negative controls on PVec + splice fold_heap_edits OOM cleanup!
    let mut foreign = RtHeap::new();
    let f_val = foreign.alloc_rope_str_owned("foreign_heap_val_payload")?;
    let mut h3 = RtHeap::new();
    let r1 = h3.alloc_rope_str_owned("aa")?;
    let r2 = h3.alloc_rope_str_owned("bb")?;
    let pv3 = h3.alloc_pvec_owned(&[&r1, &r2])?;
    let empty_idx: &[HeapIndexEdit<'_, HeapOp>] = &[];
    assert!(patch_pvec_owned(&mut h3, &f_val, empty_idx, atoms).is_err());
    assert!(patch_pvec_owned(&mut h3, &r1, empty_idx, atoms).is_err());
    assert!(
        patch_pvec_owned(
            &mut h3,
            &pv3,
            &[HeapIndexEdit {
                index: 0,
                rank: EditRank(0),
                op: HeapEditOp::Set::<HeapOp>(&f_val)
            }],
            atoms
        )
        .is_err()
    );
    assert!(splice_pvec_owned(&mut h3, &f_val, empty_idx, atoms).is_err());
    assert!(splice_pvec_owned(&mut h3, &r1, empty_idx, atoms).is_err());
    assert!(
        splice_pvec_owned(
            &mut h3,
            &pv3,
            &[HeapIndexEdit {
                index: 0,
                rank: EditRank(0),
                op: HeapEditOp::Insert::<HeapOp>(&f_val)
            }],
            atoms
        )
        .is_err()
    );
    for w in [pv3, r1, r2] {
        release_owned(&mut h3, w)?;
    }
    release_owned(&mut foreign, f_val)?;
    assert_eq!(h3.live_objects(), 0);
    assert_eq!(foreign.live_objects(), 0);

    // Splice OOM during index-1 Update AFTER index-0 item was pushed onto `out`!
    for extra in (0..2048u64).step_by(32) {
        let mut h = RtHeap::with_memory_limit(base_bytes + extra);
        let a = h.alloc_rope_str_owned("alpha")?;
        let b = h.alloc_rope_str_owned("beta")?;
        let pv = h.alloc_pvec_owned(&[&a, &b])?;
        let res = splice_pvec_owned(
            &mut h,
            &pv,
            &[HeapIndexEdit {
                index: 1,
                rank: EditRank(0),
                op: HeapEditOp::Update(HeapOp::SuffixRope("!!!!")),
            }],
            atoms,
        );
        if let Ok(SpliceOutcome::Applied(out)) = res {
            release_owned(&mut h, out)?;
        }
        for w in [pv, a, b] {
            release_owned(&mut h, w)?;
        }
        assert_eq!(h.live_objects(), 0);
    }
    Ok(())
}
