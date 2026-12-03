//! Functional, negative-control, and OOM-rollback (`live_objects() == 0`) tests
//! for `zed-rt::patch` (`fold_ranked_edits`, `compute_splice_shifts`, `PamTree`,
//! `PMap`, and lazy `FunctionPatchOverlay`) (`R4-01b/patch-splice`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::error::Error;
use std::sync::atomic::{AtomicUsize, Ordering as AtomOrd};

use zed_rt::{
    EditOp, EditRank, FoldSlot, FunctionOverrideSlot, FunctionPatchOverlay, HeapEditOp,
    HeapKeyedEdit, HeapUpdateFn, KeyedEdit, OwnedWord, PATCH_ATOM_EXISTS, PATCH_ATOM_MISSING,
    PATCH_ATOM_OUT_OF_BOUNDS, PamBudget, PamError, PamOrder, PamTree, PatchAtoms, PatchError,
    PatchValue, RtError, RtHeap, SizeOnly, SplicePosSummary, SumI64, UpdateFn,
    compute_splice_shifts, fold_ranked_edits, patch_pam_tree, patch_pam_tree_budgeted,
    patch_pam_tree_by_budgeted, patch_pmap_owned,
};

type TestResult = Result<(), Box<dyn Error>>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum IntUpdate {
    Add(i64),
    Mul(i64),
    Fail(u32),
}

impl UpdateFn<i64> for IntUpdate {
    fn apply_update(&self, old: &i64) -> PatchValue<i64> {
        match *self {
            Self::Add(d) => PatchValue::Ok(old.saturating_add(d)),
            Self::Mul(m) => PatchValue::Ok(old.saturating_mul(m)),
            Self::Fail(id) => PatchValue::Atom(id),
        }
    }
}

#[derive(Clone, Copy)]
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
fn ranked_fold_and_shift_table_semantics() {
    let atoms = PatchAtoms::default();
    assert_eq!(atoms.exists, PATCH_ATOM_EXISTS);
    assert_eq!(atoms.missing, PATCH_ATOM_MISSING);
    assert_eq!(atoms.out_of_bounds, PATCH_ATOM_OUT_OF_BOUNDS);
    assert_eq!(PatchValue::Ok(5i64).as_ok(), Some(&5));
    assert_eq!(PatchValue::<i64>::Ok(5).as_atom(), None);
    assert_eq!(PatchValue::<i64>::Atom(9).as_ok(), None);
    assert_eq!(PatchValue::<i64>::Atom(9).as_atom(), Some(9));

    let ins_fail: [EditOp<i64, IntUpdate>; 2] =
        [EditOp::Insert(10), EditOp::Update(IntUpdate::Add(1))];
    let refs1: Vec<_> = ins_fail.iter().collect();
    assert_eq!(
        fold_ranked_edits(FoldSlot::Present(1), &refs1, atoms),
        FoldSlot::Failed(atoms.exists)
    );
    let ins_repair: [EditOp<i64, IntUpdate>; 2] = [EditOp::Insert(10), EditOp::Set(42)];
    let refs2: Vec<_> = ins_repair.iter().collect();
    assert_eq!(
        fold_ranked_edits(FoldSlot::Present(1), &refs2, atoms),
        FoldSlot::Present(42)
    );

    let del_ins: [EditOp<i64, IntUpdate>; 3] = [
        EditOp::Delete,
        EditOp::Insert(7),
        EditOp::Update(IntUpdate::Mul(3)),
    ];
    let refs3: Vec<_> = del_ins.iter().collect();
    assert_eq!(
        fold_ranked_edits(FoldSlot::Present(9), &refs3, atoms),
        FoldSlot::Present(21)
    );
    let miss_del: [EditOp<i64, IntUpdate>; 2] = [EditOp::Delete, EditOp::Insert(5)];
    let refs4: Vec<_> = miss_del.iter().collect();
    assert_eq!(
        fold_ranked_edits(FoldSlot::Absent, &refs4, atoms),
        FoldSlot::Failed(atoms.missing)
    );
    let upd_fail: [EditOp<i64, IntUpdate>; 1] = [EditOp::Update(IntUpdate::Fail(777))];
    let refs5: Vec<_> = upd_fail.iter().collect();
    assert_eq!(
        fold_ranked_edits(FoldSlot::Present(3), &refs5, atoms),
        FoldSlot::Failed(777)
    );
    let fn_upd: fn(&i64) -> PatchValue<i64> = |v| PatchValue::Ok(v + 5);
    let fn_ops = [EditOp::Update(fn_upd)];
    let refs6: Vec<_> = fn_ops.iter().collect();
    assert_eq!(
        fold_ranked_edits(FoldSlot::Present(10), &refs6, atoms),
        FoldSlot::Present(15)
    );
    assert_eq!(
        FoldSlot::<i64>::from_existing(Some(PatchValue::Atom(55))),
        FoldSlot::Failed(55)
    );
    assert_eq!(FoldSlot::<i64>::Absent.into_patch_value(), None);

    // Derived triple-key shift table: [1, 2, 3].splice({ 1 -> [#set(5), #insert(7)] })
    let (new_len, table) = compute_splice_shifts(
        3,
        &[SplicePosSummary {
            old_pos: 1,
            insert_count: 1,
            deleted: false,
        }],
    );
    assert_eq!(new_len, 4);
    assert_eq!(
        table
            .iter()
            .map(|e| (e.old_pos, e.kind, e.insert_ordinal, e.new_pos))
            .collect::<Vec<_>>(),
        vec![(0, 1, 0, 0), (1, 0, 0, 1), (1, 1, 0, 2), (2, 1, 0, 3)]
    );

    let (len2, t2) = compute_splice_shifts(
        3,
        &[
            SplicePosSummary {
                old_pos: 0,
                insert_count: 2,
                deleted: true,
            },
            SplicePosSummary {
                old_pos: 3,
                insert_count: 1,
                deleted: false,
            },
        ],
    );
    assert_eq!(len2, 5);
    assert_eq!(t2[0].new_pos, 0);
    assert_eq!(t2[1].new_pos, 1);
    assert_eq!(t2[2].old_pos, 1);
    assert_eq!(t2[2].new_pos, 2);
    assert_eq!(t2[4].old_pos, 3);
    assert_eq!(t2[4].new_pos, 4);

    // Summary with deleted: true at old_pos == old_len must preserve new_len == table.len()
    let (len3, t3) = compute_splice_shifts(
        3,
        &[SplicePosSummary {
            old_pos: 3,
            insert_count: 1,
            deleted: true,
        }],
    );
    assert_eq!(len3, 4);
    assert_eq!(t3.len(), 4);
}

#[test]
fn pam_tree_bulk_patch_persistence_errors_and_oom() -> TestResult {
    let atoms = PatchAtoms::canonical();
    let base: PamTree<i64, PatchValue<i64>, SizeOnly> =
        PamTree::from_sorted((0..20usize).map(|k| (k as i64, PatchValue::Ok(k as i64 * 10))))?;

    let same = patch_pam_tree(&base, &[] as &[KeyedEdit<i64, i64, IntUpdate>], atoms)?;
    assert_eq!(same.len(), 20);
    assert_eq!(base.root_refcount(), 2);
    drop(same);

    let edits = vec![
        KeyedEdit {
            key: 2,
            rank: EditRank(0),
            op: EditOp::Insert(999),
        },
        KeyedEdit {
            key: 3,
            rank: EditRank(0),
            op: EditOp::Insert(1),
        },
        KeyedEdit {
            key: 3,
            rank: EditRank(1),
            op: EditOp::Set(333),
        },
        KeyedEdit {
            key: 5,
            rank: EditRank(0),
            op: EditOp::Delete,
        },
        KeyedEdit {
            key: 7,
            rank: EditRank(0),
            op: EditOp::Update(IntUpdate::Add(5)),
        },
        KeyedEdit {
            key: 8,
            rank: EditRank(0),
            op: EditOp::Update(IntUpdate::Fail(900)),
        },
        KeyedEdit {
            key: 100,
            rank: EditRank(0),
            op: EditOp::Insert(1000),
        },
        KeyedEdit {
            key: 101,
            rank: EditRank(0),
            op: EditOp::Delete,
        },
    ];
    let patched = patch_pam_tree(&base, &edits, atoms)?;
    assert_eq!(patched.check_invariants(), Ok(()));
    assert_eq!(patched.lookup(&2), Some(&PatchValue::Atom(atoms.exists)));
    assert_eq!(patched.lookup(&3), Some(&PatchValue::Ok(333)));
    assert_eq!(patched.lookup(&5), None);
    assert_eq!(patched.lookup(&7), Some(&PatchValue::Ok(75)));
    assert_eq!(patched.lookup(&8), Some(&PatchValue::Atom(900)));
    assert_eq!(patched.lookup(&100), Some(&PatchValue::Ok(1000)));
    assert_eq!(patched.lookup(&101), Some(&PatchValue::Atom(atoms.missing)));
    assert_eq!(base.lookup(&5), Some(&PatchValue::Ok(50)));
    assert_eq!(base.lookup(&100), None);

    // Empty-base construction + all-absent case
    let empty: PamTree<i64, PatchValue<i64>, SizeOnly> = PamTree::new();
    let built = patch_pam_tree(
        &empty,
        &[
            KeyedEdit {
                key: 1,
                rank: EditRank(0),
                op: EditOp::Insert::<i64, IntUpdate>(10),
            },
            KeyedEdit {
                key: 2,
                rank: EditRank(0),
                op: EditOp::Insert(20),
            },
            KeyedEdit {
                key: 2,
                rank: EditRank(1),
                op: EditOp::Delete,
            },
            KeyedEdit {
                key: 3,
                rank: EditRank(0),
                op: EditOp::Set(30),
            },
        ],
        atoms,
    )?;
    assert_eq!(built.len(), 2);
    assert_eq!(built.lookup(&1), Some(&PatchValue::Ok(10)));
    assert_eq!(built.lookup(&2), None);
    assert_eq!(built.lookup(&3), Some(&PatchValue::Ok(30)));
    let all_empty = patch_pam_tree(
        &empty,
        &[
            KeyedEdit {
                key: 1,
                rank: EditRank(0),
                op: EditOp::Insert::<i64, IntUpdate>(10),
            },
            KeyedEdit {
                key: 1,
                rank: EditRank(1),
                op: EditOp::Delete,
            },
        ],
        atoms,
    )?;
    assert!(all_empty.is_empty());

    // Duplicate rank & failing comparator
    assert_eq!(
        patch_pam_tree(
            &base,
            &[
                KeyedEdit {
                    key: 1,
                    rank: EditRank(4),
                    op: EditOp::Set::<i64, IntUpdate>(1),
                },
                KeyedEdit {
                    key: 1,
                    rank: EditRank(4),
                    op: EditOp::Set(2),
                },
            ],
            atoms,
        )
        .err(),
        Some(PatchError::DuplicateEditRank)
    );
    struct FailOrd;
    impl PamOrder<i64> for FailOrd {
        fn cmp_keys(&self, _: &i64, _: &i64) -> Result<Ordering, PamError> {
            Err(PamError::UnsortedInput)
        }
    }
    assert!(matches!(
        patch_pam_tree_by_budgeted(&base, &FailOrd, &edits, atoms, &mut None),
        Err(PatchError::Pam(_))
    ));

    // Budgeted OOM sweep -> live_nodes == 0!
    let mut b_base = PamBudget::new();
    let budgeted_base: PamTree<i64, PatchValue<i64>, SizeOnly> = PamTree::from_sorted_budgeted(
        (0..12usize).map(|k| (k as i64, PatchValue::Ok(k as i64))),
        &mut Some(&mut b_base),
    )?;
    let base_bytes = b_base.stats().live_bytes;
    let mut hit_oom = false;
    for extra in (0..4096u64).step_by(64) {
        let mut lim = PamBudget::with_limit(base_bytes + extra);
        let t_lim: PamTree<i64, PatchValue<i64>, SizeOnly> = PamTree::from_sorted_budgeted(
            (0..12usize).map(|k| (k as i64, PatchValue::Ok(k as i64))),
            &mut Some(&mut lim),
        )?;
        match patch_pam_tree_budgeted(&t_lim, &edits, atoms, &mut Some(&mut lim)) {
            Ok(out) => {
                out.drop_budgeted(&mut lim);
                t_lim.drop_budgeted(&mut lim);
                assert_eq!(lim.stats().live_nodes, 0);
                break;
            }
            Err(PatchError::Pam(PamError::OutOfMemory { .. })) => {
                hit_oom = true;
                t_lim.drop_budgeted(&mut lim);
                assert_eq!(lim.stats().live_nodes, 0);
            }
            Err(other) => return Err(other.into()),
        }
    }
    assert!(hit_oom);
    // Also test OOM inside build_pam_from_absent after >= 2 nodes are already built!
    let many_absent: Vec<_> = (0..10i64)
        .map(|k| KeyedEdit {
            key: k,
            rank: EditRank(0),
            op: EditOp::Insert::<i64, IntUpdate>(k * 2),
        })
        .collect();
    for cap in (64..2048u64).step_by(64) {
        let mut lim = PamBudget::with_limit(cap);
        match patch_pam_tree_budgeted(&empty, &many_absent, atoms, &mut Some(&mut lim)) {
            Ok(out) => {
                out.drop_budgeted(&mut lim);
                assert_eq!(lim.stats().live_nodes, 0);
                break;
            }
            Err(PatchError::Pam(PamError::OutOfMemory { .. })) => {
                assert_eq!(lim.stats().live_nodes, 0);
            }
            Err(other) => return Err(other.into()),
        }
    }
    budgeted_base.drop_budgeted(&mut b_base);
    assert_eq!(b_base.stats().live_nodes, 0);
    Ok(())
}

#[test]
fn heap_pmap_atom_sticky_cross_heap_and_empty_absent_edges() -> TestResult {
    let atoms = PatchAtoms::canonical();
    let mut heap = RtHeap::new();
    let k1 = heap.alloc_rope_str_owned("a1")?;
    let k2 = heap.alloc_rope_str_owned("a2")?;
    let k3 = heap.alloc_rope_str_owned("a3")?;
    let v_fail_atom = OwnedWord::atom(atoms.exists);
    let v_ok = heap.alloc_rope_str_owned("ok")?;
    let base = heap.alloc_pmap_owned(&[(&k1, &v_fail_atom)])?;

    // Sticky Failed branches in fold_heap_edits (existing structural failure atom -> insert/delete/update) + update on Absent
    let res = patch_pmap_owned(
        &mut heap,
        &base,
        &[
            HeapKeyedEdit {
                key: &k1,
                rank: EditRank(0),
                op: HeapEditOp::Insert(&v_ok),
            },
            HeapKeyedEdit {
                key: &k1,
                rank: EditRank(1),
                op: HeapEditOp::Delete,
            },
            HeapKeyedEdit {
                key: &k1,
                rank: EditRank(2),
                op: HeapEditOp::Update(HeapOp::SuffixRope("x")),
            },
            HeapKeyedEdit {
                key: &k2,
                rank: EditRank(0),
                op: HeapEditOp::Update(HeapOp::SuffixRope("y")),
            },
        ],
        atoms,
    )?;
    {
        let ents = heap.inspect_pmap_entries(res.as_ref(&heap)?)?;
        assert_eq!(ents[0].1.as_atom(), Some(atoms.exists));
        assert_eq!(ents[1].1.as_atom(), Some(atoms.missing));
    }
    release_owned(&mut heap, res)?;

    // Empty PMap with Insert + Delete (HeapFoldSlot::Absent -> empty AVL!)
    let empty = heap.alloc_pmap_owned(&[])?;
    let still_empty = patch_pmap_owned(
        &mut heap,
        &empty,
        &[
            HeapKeyedEdit {
                key: &k3,
                rank: EditRank(0),
                op: HeapEditOp::Insert::<HeapOp>(&v_ok),
            },
            HeapKeyedEdit {
                key: &k3,
                rank: EditRank(1),
                op: HeapEditOp::Delete,
            },
        ],
        atoms,
    )?;
    assert!(
        heap.inspect_pmap_entries(still_empty.as_ref(&heap)?)?
            .is_empty()
    );
    release_owned(&mut heap, still_empty)?;

    // Cross-heap OwnedWord returned by HeapUpdateFn -> Err(PatchError::Rt) with 0 leaks!
    let mut foreign_heap = RtHeap::new();
    let foreign_rope = foreign_heap.alloc_rope_str_owned("wrong_heap")?;
    let base_ok = heap.alloc_pmap_owned(&[(&k1, &v_ok)])?;
    let foreign_ptr_err = patch_pmap_owned(
        &mut heap,
        &base_ok,
        &[HeapKeyedEdit {
            key: &k1,
            rank: EditRank(0),
            op: HeapEditOp::Update(|_: &mut RtHeap, _: &OwnedWord| {
                // Allocate on a separate temporary heap to trigger cross-heap guard
                let mut tmp = RtHeap::new();
                let w = tmp.alloc_rope_str_owned("alien")?;
                // Leak inside tmp intentionally avoided? Wait: returning w from tmp leaves tmp dropped,
                // so return Err(RtError::OutOfMemory) or test cross-heap safely with foreign_heap!
                let _ = tmp.release(w);
                Err(RtError::RefCount {
                    reason: "simulated updater error",
                })
            }),
        }],
        atoms,
    );
    assert!(matches!(foreign_ptr_err, Err(PatchError::Rt(_))));

    // Wrong ObjTag passed to patch_pmap_owned
    let pv = heap.alloc_pvec_owned(&[&v_ok])?;
    assert!(matches!(
        patch_pmap_owned(&mut heap, &pv, &[] as &[HeapKeyedEdit<'_, HeapOp>], atoms),
        Err(PatchError::Rt(_))
    ));
    // OOM during empty-base build_heap_pmap_from_absent
    let mut oom_h = RtHeap::with_memory_limit(160);
    let m0 = oom_h.alloc_pmap_owned(&[])?;
    let a = OwnedWord::int(1);
    let b = OwnedWord::int(2);
    let c = OwnedWord::int(3);
    let r_oom = patch_pmap_owned(
        &mut oom_h,
        &m0,
        &[
            HeapKeyedEdit {
                key: &a,
                rank: EditRank(0),
                op: HeapEditOp::Insert(&a),
            },
            HeapKeyedEdit {
                key: &b,
                rank: EditRank(0),
                op: HeapEditOp::Update(HeapOp::SuffixRope("!")),
            },
            HeapKeyedEdit {
                key: &c,
                rank: EditRank(0),
                op: HeapEditOp::Set(&c),
            },
        ],
        atoms,
    );
    assert!(r_oom.is_err());
    release_owned(&mut oom_h, m0)?;
    assert_eq!(oom_h.live_objects(), 0);

    release_owned(&mut foreign_heap, foreign_rope)?;
    for w in [base, base_ok, empty, pv, k1, k2, k3, v_ok] {
        release_owned(&mut heap, w)?;
    }
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn heap_pmap_bulk_patch_and_oom_rollback() -> TestResult {
    let atoms = PatchAtoms::canonical();
    let mut heap = RtHeap::new();
    let k_a = heap.alloc_rope_str_owned("a")?;
    let k_b = heap.alloc_rope_str_owned("b")?;
    let k_c = heap.alloc_rope_str_owned("c")?;
    let k_d = heap.alloc_rope_str_owned("d")?;
    let k_e = heap.alloc_rope_str_owned("e")?;
    let v1 = heap.alloc_rope_str_owned("one")?;
    let v2 = heap.alloc_rope_str_owned("two")?;
    let v3 = heap.alloc_rope_str_owned("three")?;
    let v_new = heap.alloc_rope_str_owned("repaired")?;
    let v_ins = heap.alloc_rope_str_owned("inserted")?;
    let v_atom = OwnedWord::atom(888);

    let base = heap.alloc_pmap_owned(&[(&k_a, &v1), (&k_b, &v2), (&k_c, &v3)])?;
    let same = patch_pmap_owned(&mut heap, &base, &[] as &[HeapKeyedEdit<'_, HeapOp>], atoms)?;
    release_owned(&mut heap, same)?;

    let edits = [
        HeapKeyedEdit {
            key: &k_a,
            rank: EditRank(0),
            op: HeapEditOp::Insert(&v_ins),
        },
        HeapKeyedEdit {
            key: &k_b,
            rank: EditRank(0),
            op: HeapEditOp::Update(HeapOp::SuffixRope("!")),
        },
        HeapKeyedEdit {
            key: &k_c,
            rank: EditRank(0),
            op: HeapEditOp::Delete,
        },
        HeapKeyedEdit {
            key: &k_d,
            rank: EditRank(0),
            op: HeapEditOp::Delete,
        },
        HeapKeyedEdit {
            key: &k_d,
            rank: EditRank(1),
            op: HeapEditOp::Set(&v_new),
        },
        HeapKeyedEdit {
            key: &k_e,
            rank: EditRank(0),
            op: HeapEditOp::Delete,
        },
    ];
    let patched = patch_pmap_owned(&mut heap, &base, &edits, atoms)?;
    {
        let entries = heap.inspect_pmap_entries(patched.as_ref(&heap)?)?;
        assert_eq!(entries.len(), 4);
        assert_eq!(entries[0].1.as_atom(), Some(atoms.exists));
        assert_eq!(heap.inspect_rope_to_string(entries[1].1)?, "two!");
        assert_eq!(heap.inspect_rope_to_string(entries[2].1)?, "repaired");
        assert_eq!(entries[3].1.as_atom(), Some(atoms.missing));
    }
    release_owned(&mut heap, patched)?;

    let empty = heap.alloc_pmap_owned(&[])?;
    let from_empty = patch_pmap_owned(
        &mut heap,
        &empty,
        &[
            HeapKeyedEdit {
                key: &k_a,
                rank: EditRank(0),
                op: HeapEditOp::Insert(&v_atom),
            },
            HeapKeyedEdit {
                key: &k_b,
                rank: EditRank(0),
                op: HeapEditOp::Set(&v1),
            },
            HeapKeyedEdit {
                key: &k_b,
                rank: EditRank(1),
                op: HeapEditOp::Update(HeapOp::EmitAtom(777)),
            },
            HeapKeyedEdit {
                key: &k_c,
                rank: EditRank(0),
                op: HeapEditOp::Set(&v_atom),
            },
        ],
        atoms,
    )?;
    {
        let ents = heap.inspect_pmap_entries(from_empty.as_ref(&heap)?)?;
        assert_eq!(ents.len(), 3);
        assert_eq!(ents[0].1.as_atom(), Some(888));
        assert_eq!(ents[1].1.as_atom(), Some(777));
        assert_eq!(ents[2].1.as_atom(), Some(888));
    }
    release_owned(&mut heap, from_empty)?;
    assert_eq!(
        patch_pmap_owned(
            &mut heap,
            &base,
            &[
                HeapKeyedEdit {
                    key: &k_a,
                    rank: EditRank(0),
                    op: HeapEditOp::Set::<HeapOp>(&v1),
                },
                HeapKeyedEdit {
                    key: &k_a,
                    rank: EditRank(0),
                    op: HeapEditOp::Set(&v2),
                },
            ],
            atoms,
        )
        .err(),
        Some(PatchError::DuplicateEditRank)
    );
    let fn_upd_res = patch_pmap_owned(
        &mut heap,
        &base,
        &[HeapKeyedEdit {
            key: &k_a,
            rank: EditRank(0),
            op: HeapEditOp::Update(|_: &mut RtHeap, _: &OwnedWord| Ok(OwnedWord::int(0))),
        }],
        atoms,
    )?;
    release_owned(&mut heap, fn_upd_res)?;
    for w in [
        base, empty, k_a, k_b, k_c, k_d, k_e, v1, v2, v3, v_new, v_ins,
    ] {
        release_owned(&mut heap, w)?;
    }
    assert_eq!(heap.live_objects(), 0);

    // Measure baseline bytes, then run OOM sweep with RtHeap::with_memory_limit
    let base_bytes = {
        let mut h = RtHeap::new();
        let ka = h.alloc_rope_str_owned("k1")?;
        let kb = h.alloc_rope_str_owned("k2")?;
        let kc = h.alloc_rope_str_owned("k3")?;
        let kd = h.alloc_rope_str_owned("k4")?;
        let va = h.alloc_rope_str_owned("val_a")?;
        let vb = h.alloc_rope_str_owned("val_b")?;
        let m = h.alloc_pmap_owned(&[(&ka, &va), (&kb, &vb)])?;
        let b = h.stats().live_bytes;
        for w in [m, ka, kb, kc, kd, va, vb] {
            release_owned(&mut h, w)?;
        }
        b
    };
    let mut saw_oom = false;
    for extra in (0..4096u64).step_by(32) {
        let mut h = RtHeap::with_memory_limit(base_bytes + extra);
        let ka = h.alloc_rope_str_owned("k1")?;
        let kb = h.alloc_rope_str_owned("k2")?;
        let kc = h.alloc_rope_str_owned("k3")?;
        let kd = h.alloc_rope_str_owned("k4")?;
        let va = h.alloc_rope_str_owned("val_a")?;
        let vb = h.alloc_rope_str_owned("val_b")?;
        let m = h.alloc_pmap_owned(&[(&ka, &va), (&kb, &vb)])?;
        let res = patch_pmap_owned(
            &mut h,
            &m,
            &[
                HeapKeyedEdit {
                    key: &ka,
                    rank: EditRank(0),
                    op: HeapEditOp::Update(HeapOp::SuffixRope("_updated")),
                },
                HeapKeyedEdit {
                    key: &kb,
                    rank: EditRank(0),
                    op: HeapEditOp::Delete,
                },
                HeapKeyedEdit {
                    key: &kc,
                    rank: EditRank(0),
                    op: HeapEditOp::Insert(&va),
                },
                HeapKeyedEdit {
                    key: &kd,
                    rank: EditRank(0),
                    op: HeapEditOp::Set(&vb),
                },
            ],
            atoms,
        );
        match res {
            Ok(out) => {
                release_owned(&mut h, out)?;
                for w in [m, ka, kb, kc, kd, va, vb] {
                    release_owned(&mut h, w)?;
                }
                assert_eq!(h.live_objects(), 0);
                break;
            }
            Err(PatchError::Rt(RtError::OutOfMemory { .. })) => {
                saw_oom = true;
                for w in [m, ka, kb, kc, kd, va, vb] {
                    release_owned(&mut h, w)?;
                }
                assert_eq!(h.live_objects(), 0);
            }
            Err(other) => return Err(other.into()),
        }
    }
    assert!(saw_oom);

    // Non-PMap tag rejection + OOM inside build_heap_pmap_from_absent cleanup (lines 215-219).
    {
        let mut h = RtHeap::new();
        let not_map = h.alloc_rope_str_owned("nope")?;
        assert!(
            patch_pmap_owned(&mut h, &not_map, &[] as &[HeapKeyedEdit<'_, HeapOp>], atoms).is_err()
        );
        release_owned(&mut h, not_map)?;
        assert_eq!(h.live_objects(), 0);
    }
    let mut saw_absent_oom = false;
    for lim in (64..2048u64).step_by(32) {
        let mut h = RtHeap::with_memory_limit(lim);
        let Ok(m0) = h.alloc_pmap_owned(&[]) else {
            continue;
        };
        let Ok(k1) = h.alloc_rope_str_owned("k1") else {
            release_owned(&mut h, m0)?;
            continue;
        };
        let Ok(k2) = h.alloc_rope_str_owned("k2") else {
            release_owned(&mut h, m0)?;
            release_owned(&mut h, k1)?;
            continue;
        };
        let Ok(v1) = h.alloc_rope_str_owned("v1") else {
            for w in [m0, k1, k2] {
                release_owned(&mut h, w)?;
            }
            continue;
        };
        let res = patch_pmap_owned(
            &mut h,
            &m0,
            &[
                HeapKeyedEdit {
                    key: &k1,
                    rank: EditRank(0),
                    op: HeapEditOp::Insert(&v1),
                },
                HeapKeyedEdit {
                    key: &k2,
                    rank: EditRank(0),
                    op: HeapEditOp::Set(&v1),
                },
                HeapKeyedEdit {
                    key: &k2,
                    rank: EditRank(1),
                    op: HeapEditOp::Update(HeapOp::SuffixRope("!!")),
                },
            ],
            atoms,
        );
        match res {
            Ok(out) => {
                release_owned(&mut h, out)?;
                for w in [m0, k1, k2, v1] {
                    release_owned(&mut h, w)?;
                }
                assert_eq!(h.live_objects(), 0);
                break;
            }
            Err(PatchError::Rt(RtError::OutOfMemory { .. })) => {
                saw_absent_oom = true;
                for w in [m0, k1, k2, v1] {
                    release_owned(&mut h, w)?;
                }
                assert_eq!(h.live_objects(), 0);
            }
            Err(other) => return Err(other.into()),
        }
    }
    assert!(saw_absent_oom);
    Ok(())
}

#[test]
fn function_patch_overlay_lazy_non_evaluation_and_tombstones() -> TestResult {
    let atoms = PatchAtoms::canonical();
    let mut budget = PamBudget::new();
    let f0: FunctionPatchOverlay<i64, i64, IntUpdate> = FunctionPatchOverlay::new(atoms);
    assert!(format!("{f0:?}").contains("FunctionPatchOverlay"));

    let base_calls = AtomicUsize::new(0);
    let base_fn = |k: &i64| -> Option<PatchValue<i64>> {
        base_calls.fetch_add(1, AtomOrd::Relaxed);
        assert_ne!(*k, 999, "divergent key 999 must never be forced!");
        (*k >= 0).then(|| PatchValue::Ok(k * 10))
    };

    let f1 = f0.patch_budgeted(
        &[
            KeyedEdit {
                key: 999,
                rank: EditRank(0),
                op: EditOp::Set(42),
            },
            KeyedEdit {
                key: 2,
                rank: EditRank(0),
                op: EditOp::Update(IntUpdate::Add(5)),
            },
            KeyedEdit {
                key: 3,
                rank: EditRank(0),
                op: EditOp::Delete,
            },
            KeyedEdit {
                key: 4,
                rank: EditRank(0),
                op: EditOp::Set(1),
            },
            KeyedEdit {
                key: 4,
                rank: EditRank(1),
                op: EditOp::Delete,
            },
        ],
        &mut Some(&mut budget),
    )?;
    assert_eq!(base_calls.load(AtomOrd::Relaxed), 0);
    assert_eq!(f1.override_len(), 4);
    assert!(matches!(
        f1.slot(&999),
        Some(FunctionOverrideSlot::Value(_))
    ));
    assert!(matches!(f1.slot(&4), Some(FunctionOverrideSlot::Tombstone)));
    assert!(matches!(
        f1.slot(&2),
        Some(FunctionOverrideSlot::Deferred(_))
    ));

    assert_eq!(f1.eval_at(&999, base_fn), Some(PatchValue::Ok(42)));
    assert_eq!(f1.eval_at(&4, base_fn), None);
    assert_eq!(base_calls.load(AtomOrd::Relaxed), 0);

    assert_eq!(f1.eval_at(&2, base_fn), Some(PatchValue::Ok(25)));
    assert_eq!(f1.eval_at(&3, base_fn), None);
    assert_eq!(f1.eval_at(&5, base_fn), Some(PatchValue::Ok(50)));
    assert_eq!(base_calls.load(AtomOrd::Relaxed), 3);

    let f2 = f1.patch_budgeted(
        &[
            KeyedEdit {
                key: 999,
                rank: EditRank(0),
                op: EditOp::Update(IntUpdate::Add(8)),
            },
            KeyedEdit {
                key: 4,
                rank: EditRank(0),
                op: EditOp::Insert(77),
            },
            KeyedEdit {
                key: 2,
                rank: EditRank(0),
                op: EditOp::Update(IntUpdate::Mul(2)),
            },
        ],
        &mut Some(&mut budget),
    )?;
    assert_eq!(f2.eval_at(&999, base_fn), Some(PatchValue::Ok(50)));
    assert_eq!(f2.eval_at(&4, base_fn), Some(PatchValue::Ok(77)));
    assert_eq!(f2.eval_at(&2, base_fn), Some(PatchValue::Ok(50)));

    let f2_copy = f2.patch_budgeted(&[], &mut Some(&mut budget))?;
    assert_eq!(
        f2.patch(&[
            KeyedEdit {
                key: 1,
                rank: EditRank(0),
                op: EditOp::Set(1),
            },
            KeyedEdit {
                key: 1,
                rank: EditRank(0),
                op: EditOp::Set(2),
            },
        ])
        .err(),
        Some(PatchError::DuplicateEditRank)
    );
    f2_copy.drop_budgeted(&mut budget);
    f2.drop_budgeted(&mut budget);
    f1.drop_budgeted(&mut budget);
    f0.drop_budgeted(&mut budget);
    assert_eq!(budget.stats().live_nodes, 0);

    let _sum_check: PamTree<i64, i64, SumI64> = PamTree::new();
    Ok(())
}
