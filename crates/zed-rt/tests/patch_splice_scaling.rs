//! Hardware-PMU (`RetiredInstructions`) & heap-allocation `1x -> 8x` scaling
//! benchmarks for `zed-rt::patch` (`R4-01b/patch-splice`).
//!
//! Enforces:
//! - Small `m = 4` `patch` on `PamTree` (`n = 1024 -> 8192`): **`O(log n)` `<= 2.0x`**
//!   work & heap bytes (proving unmodified subtrees are shared, never `O(n)`-copied).
//! - Small `m = 4` `patch` on `RtHeap` `PMap` (`n = 1024 -> 8192`): **`O(log n)` `<= 2.0x`**
//!   work & heap bytes.
//! - Proportional bulk `patch` (`m = n/4` on `PamTree`, `n = 1024 -> 8192`): **`<= 9.0x`**.
//! - Positional `PVec` `splice` (`n = 512 -> 4096`): **`<= 9.0x`**.
//! - Origin-keyed `HeapOriginSeq` (`PamSeq`) `splice` (`n = 256 -> 2048`): **`<= 9.0x`**.
//! - Zero-allocation `O(log n)` `rank_of_origin` query (`n = 512 -> 4096`): **`ExpectZero` & `<= 2.0x`**.
//! - Explicit quadratic negative control rejecting `O(n^2)` with `BenchError::WorkLimitExceeded`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating, check_scaling_fresh,
};
use zed_rt::{
    EditOp, EditRank, FunctionPatchOverlay, HeapEditOp, HeapIndexEdit, HeapKeyedEdit,
    HeapOriginSeq, HeapSeqSpliceEdit, HeapSpliceKey, HeapUpdateFn, KeyedEdit, OwnedWord, PamTree,
    PatchAtoms, PatchValue, RtError, RtHeap, SizeOnly, SpliceOutcome, UpdateFn, patch_pam_tree,
    patch_pmap_owned, splice_pvec_owned,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

#[derive(Clone, Copy)]
struct AddOne;

impl UpdateFn<i64> for AddOne {
    fn apply_update(&self, old: &i64) -> PatchValue<i64> {
        PatchValue::Ok(old.wrapping_add(1))
    }
}

impl HeapUpdateFn for AddOne {
    fn apply_heap_update(&self, _heap: &mut RtHeap, old: &OwnedWord) -> Result<OwnedWord, RtError> {
        Ok(OwnedWord::int(old.as_int().unwrap_or(0).wrapping_add(1)))
    }
}

fn assert_report(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    work_exp: WorkExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestResult {
    eprintln!(
        "[rt_patch_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {:.2}x",
        rep.name,
        rep.work_ratio,
        max_work
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {:.2}x",
            rep.name,
            br,
            max_bytes
        );
    }
    Ok(())
}

#[test]
fn rt_patch_splice_hardware_pmu_scaling_suite() -> TestResult {
    let atoms = PatchAtoms::canonical();

    // 1. O(log n) small-m=4 PamTree bulk patch (n = 1024 -> 8192): <= 2.0x work & bytes!
    let rep_pam_log = check_scaling_allocating(
        "pam_patch_small_m4_1024_to_8192",
        1_024,
        3,
        |n| {
            let tree: Option<PamTree<i64, PatchValue<i64>, SizeOnly>> =
                PamTree::from_sorted((0..n).map(|k| (k as i64, PatchValue::Ok(k as i64)))).ok();
            let q = (n / 4) as i64;
            let edits = vec![
                KeyedEdit {
                    key: q,
                    rank: EditRank(0),
                    op: EditOp::Set(999),
                },
                KeyedEdit {
                    key: q * 2,
                    rank: EditRank(0),
                    op: EditOp::Update(AddOne),
                },
                KeyedEdit {
                    key: q * 3,
                    rank: EditRank(0),
                    op: EditOp::Delete,
                },
                KeyedEdit {
                    key: n as i64 + 7,
                    rank: EditRank(0),
                    op: EditOp::Insert(42),
                },
            ];
            (tree, edits)
        },
        |(tree_opt, edits)| {
            let mut results = Vec::with_capacity(200);
            if let Some(tree) = tree_opt {
                for _ in 0..200 {
                    let out = patch_pam_tree(tree, edits, atoms).ok();
                    results.push(out);
                }
            }
            black_box(results)
        },
    )?;
    assert_report(
        &rep_pam_log,
        BytesExpectation::MustAllocate,
        WorkExpectation::Sublinear { max_ratio: 2.0 },
        2.0,
        2.0,
    )?;

    // 2. O(log n) small-m=4 RtHeap PMap bulk patch (n = 1024 -> 8192): <= 2.0x work & bytes!
    let rep_pmap_log = check_scaling_fresh(
        "pmap_patch_small_m4_1024_to_8192",
        1_024,
        3,
        |n| {
            let mut heap = RtHeap::new();
            let mut ks = Vec::with_capacity(n);
            let mut vs = Vec::with_capacity(n);
            for i in 0..n as i64 {
                ks.push(OwnedWord::int(i));
                vs.push(OwnedWord::int(i * 2));
            }
            let pairs: Vec<_> = ks.iter().zip(vs.iter()).collect();
            let map = heap.alloc_pmap_owned(&pairs).ok();
            let q = (n / 4) as i64;
            let e_keys = [
                OwnedWord::int(q),
                OwnedWord::int(q * 2),
                OwnedWord::int(q * 3),
                OwnedWord::int(n as i64 + 5),
            ];
            let v_set = OwnedWord::int(999);
            let v_ins = OwnedWord::int(42);
            (heap, map, e_keys, v_set, v_ins)
        },
        |(mut heap, map_opt, e_keys, v_set, v_ins)| {
            let mut outs = Vec::with_capacity(100);
            if let Some(map) = map_opt.as_ref() {
                let edits = [
                    HeapKeyedEdit {
                        key: &e_keys[0],
                        rank: EditRank(0),
                        op: HeapEditOp::Set(&v_set),
                    },
                    HeapKeyedEdit {
                        key: &e_keys[1],
                        rank: EditRank(0),
                        op: HeapEditOp::Update(AddOne),
                    },
                    HeapKeyedEdit {
                        key: &e_keys[2],
                        rank: EditRank(0),
                        op: HeapEditOp::Delete,
                    },
                    HeapKeyedEdit {
                        key: &e_keys[3],
                        rank: EditRank(0),
                        op: HeapEditOp::Insert(&v_ins),
                    },
                ];
                for _ in 0..100 {
                    outs.push(patch_pmap_owned(&mut heap, map, &edits, atoms).ok());
                }
            }
            // Return everything so zero teardown runs inside the measured PMU window!
            black_box((outs, map_opt, e_keys, v_set, v_ins, heap))
        },
    )?;
    assert_report(
        &rep_pmap_log,
        BytesExpectation::MustAllocate,
        WorkExpectation::Sublinear { max_ratio: 2.0 },
        2.0,
        2.0,
    )?;

    // 3. Proportional bulk patch (m = n/4 on PamTree, n = 1024 -> 8192): <= 9.0x!
    let rep_pam_bulk = check_scaling_allocating(
        "pam_patch_proportional_1024_to_8192",
        1_024,
        3,
        |n| {
            let tree: Option<PamTree<i64, PatchValue<i64>, SizeOnly>> =
                PamTree::from_sorted((0..n).map(|k| (k as i64, PatchValue::Ok(k as i64)))).ok();
            let edits: Vec<_> = (0..(n / 4) as i64)
                .map(|i| KeyedEdit {
                    key: i * 4,
                    rank: EditRank(0),
                    op: match i % 3 {
                        0 => EditOp::Set(i + 100),
                        1 => EditOp::Update(AddOne),
                        _ => EditOp::Delete,
                    },
                })
                .collect();
            (tree, edits)
        },
        |(tree_opt, edits)| {
            let out = tree_opt
                .as_ref()
                .and_then(|t| patch_pam_tree(t, edits, atoms).ok());
            black_box(out)
        },
    )?;
    assert_report(
        &rep_pam_bulk,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 4.0 },
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 4. Positional PVec splice (n = 512 -> 4096): <= 9.0x!
    let rep_pvec = check_scaling_fresh(
        "pvec_splice_512_to_4096",
        512,
        3,
        |n| {
            let mut heap = RtHeap::new();
            let items: Vec<OwnedWord> = (0..n as i64).map(OwnedWord::int).collect();
            let refs: Vec<&OwnedWord> = items.iter().collect();
            let pv = heap.alloc_pvec_owned(&refs).ok();
            let v_ins = OwnedWord::int(777);
            let v_set = OwnedWord::int(555);
            (heap, pv, n, v_ins, v_set)
        },
        |(mut heap, pv_opt, n, v_ins, v_set)| {
            let mut out = None;
            if let Some(pv) = pv_opt.as_ref() {
                let mut edits: Vec<HeapIndexEdit<'_, AddOne>> = Vec::with_capacity(n / 4);
                for i in (0..n as i64).step_by(4) {
                    edits.push(HeapIndexEdit {
                        index: i,
                        rank: EditRank(0),
                        op: HeapEditOp::Insert(&v_ins),
                    });
                    edits.push(HeapIndexEdit {
                        index: i,
                        rank: EditRank(1),
                        op: HeapEditOp::Set(&v_set),
                    });
                }
                out = splice_pvec_owned(&mut heap, pv, &edits, atoms).ok();
            }
            black_box((out, pv_opt, v_ins, v_set, heap))
        },
    )?;
    assert_report(
        &rep_pvec,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 4.0 },
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 5. Origin-keyed PamSeq splice (n = 256 -> 2048): <= 9.0x!
    let rep_seq = check_scaling_fresh(
        "pam_seq_splice_256_to_2048",
        256,
        3,
        |n| {
            let mut heap = RtHeap::new();
            let keys: Vec<OwnedWord> = (0..n as i64).map(OwnedWord::int).collect();
            let vals: Vec<OwnedWord> = (0..n as i64).map(|i| OwnedWord::int(i * 3)).collect();
            let pairs: Vec<_> = keys.iter().zip(vals.iter()).collect();
            let seq = HeapOriginSeq::from_entries(&mut heap, &pairs).ok();
            let new_keys: Vec<OwnedWord> = (0..(n / 8) as i64)
                .map(|i| OwnedWord::int(100_000 + i))
                .collect();
            let v_ins = OwnedWord::int(99);
            (heap, seq, keys, new_keys, v_ins)
        },
        |(mut heap, seq_opt, keys, new_keys, v_ins)| {
            let mut out = None;
            if let Some(seq) = seq_opt.as_ref() {
                let mut edits = Vec::with_capacity(new_keys.len() * 2);
                for (j, nk) in new_keys.iter().enumerate() {
                    let target_k = &keys[j * 8];
                    edits.push(HeapSeqSpliceEdit {
                        target: HeapSpliceKey::Origin(target_k),
                        rank: EditRank(0),
                        op: HeapEditOp::Update(AddOne),
                        insert_origin_key: None,
                    });
                    edits.push(HeapSeqSpliceEdit {
                        target: HeapSpliceKey::Origin(target_k),
                        rank: EditRank(1),
                        op: HeapEditOp::Insert(&v_ins),
                        insert_origin_key: Some(nk),
                    });
                }
                out = seq.splice(&mut heap, &edits, atoms).ok();
            }
            assert!(matches!(out, Some(SpliceOutcome::Applied(_))));
            black_box((out, seq_opt, keys, new_keys, v_ins, heap))
        },
    )?;
    assert_report(
        &rep_seq,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 4.0 },
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 6. Zero-allocation O(log n) origin-index lookup (n = 512 -> 4096): ExpectZero & <= 2.0x!
    let rep_lookup = check_scaling(
        "pam_seq_origin_lookup_512_to_4096",
        512,
        3,
        |n| {
            let mut heap = RtHeap::new();
            let keys: Vec<OwnedWord> = (0..n as i64).map(OwnedWord::int).collect();
            let vals: Vec<OwnedWord> = (0..n as i64).map(OwnedWord::int).collect();
            let pairs: Vec<_> = keys.iter().zip(vals.iter()).collect();
            let seq = HeapOriginSeq::from_entries(&mut heap, &pairs).ok();
            (heap, seq, keys)
        },
        |(heap, seq_opt, keys)| {
            let mut acc = 0u64;
            if let Some(seq) = seq_opt {
                let n = keys.len();
                for i in 0..8_000usize {
                    let k = &keys[(i.wrapping_mul(73)) % n];
                    if let Ok(Some(r)) = seq.rank_of_origin(heap, k) {
                        acc = acc.wrapping_add(r);
                    }
                }
            }
            black_box(acc)
        },
    )?;
    assert_report(
        &rep_lookup,
        BytesExpectation::ExpectZero,
        WorkExpectation::Sublinear { max_ratio: 2.0 },
        2.0,
        1.0,
    )?;

    // 6b. Sparse 1-insert splice on shared HeapOriginSeq (`2048 -> 16384`):
    //     strictly `O(log n)` (`<= 2.0x` work AND bytes, `MustAllocate`)!
    let rep_seq_sparse = check_scaling_fresh(
        "pam_seq_sparse_single_splice_2048_to_16384",
        2_048,
        5,
        |n| {
            let mut heap = RtHeap::new();
            let keys: Vec<OwnedWord> = (0..n as i64).map(OwnedWord::int).collect();
            let vals: Vec<OwnedWord> = (0..n as i64).map(|i| OwnedWord::int(i * 5)).collect();
            let pairs: Vec<_> = keys.iter().zip(vals.iter()).collect();
            let seq = HeapOriginSeq::from_entries(&mut heap, &pairs).unwrap();
            let target_key = OwnedWord::int((n / 2) as i64);
            let new_key = OwnedWord::int(999_999);
            let new_val = OwnedWord::int(42);
            (heap, seq, target_key, new_key, new_val)
        },
        |(mut heap, seq, target_key, new_key, new_val)| {
            let edit = [HeapSeqSpliceEdit {
                target: HeapSpliceKey::Origin(&target_key),
                rank: EditRank(0),
                op: HeapEditOp::Insert::<AddOne>(&new_val),
                insert_origin_key: Some(&new_key),
            }];
            let out = seq.splice(&mut heap, &edit, atoms).unwrap();
            assert!(matches!(out, SpliceOutcome::Applied(_)));
            black_box((out, seq, target_key, new_key, new_val, heap))
        },
    )?;
    assert_report(
        &rep_seq_sparse,
        BytesExpectation::MustAllocate,
        WorkExpectation::Sublinear { max_ratio: 2.0 },
        2.0,
        2.0,
    )?;

    // 6c. Sparse 1-insert splice at mid on shared PVec (`2048 -> 16384`):
    //     strictly `O(log n)` (`<= 2.0x` work AND bytes, `MustAllocate`)!
    let rep_pvec_sparse = check_scaling_fresh(
        "pvec_sparse_single_splice_2048_to_16384",
        2_048,
        5,
        |n| {
            let mut heap = RtHeap::new();
            let items: Vec<OwnedWord> = (0..n as i64).map(OwnedWord::int).collect();
            let refs: Vec<&OwnedWord> = items.iter().collect();
            let pv = heap.alloc_pvec_owned(&refs).unwrap();
            let v_ins = OwnedWord::int(123_456);
            (heap, pv, n as i64 / 2, v_ins)
        },
        |(mut heap, pv, mid, v_ins)| {
            let edit = [HeapIndexEdit {
                index: mid,
                rank: EditRank(0),
                op: HeapEditOp::Insert::<AddOne>(&v_ins),
            }];
            let out = splice_pvec_owned(&mut heap, &pv, &edit, atoms).unwrap();
            assert!(matches!(out, SpliceOutcome::Applied(_)));
            black_box((out, pv, v_ins, heap))
        },
    )?;
    assert_report(
        &rep_pvec_sparse,
        BytesExpectation::MustAllocate,
        WorkExpectation::Sublinear { max_ratio: 2.0 },
        2.0,
        2.0,
    )?;

    // 6d. Repeated singleton deferred updates on FunctionPatchOverlay (`256 -> 2048`):
    //     persistent radix-16 chain achieves `<= 9.0x` work AND bytes (NOT `O(q^2)`)!
    let rep_fn_chain = check_scaling_fresh(
        "fn_overlay_repeated_deferred_singleton_256_to_2048",
        256,
        3,
        |q| q,
        |q| {
            let mut cur: FunctionPatchOverlay<i64, i64, AddOne> = FunctionPatchOverlay::new(atoms);
            let mut history = Vec::with_capacity(q);
            for _ in 0..q {
                let next = cur
                    .patch(&[KeyedEdit {
                        key: 7,
                        rank: EditRank(0),
                        op: EditOp::Update(AddOne),
                    }])
                    .unwrap();
                history.push(cur);
                cur = next;
            }
            black_box((cur, history))
        },
    )?;
    assert_report(
        &rep_fn_chain,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 4.0 },
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 6e. `FunctionPatchOverlay::eval_at` over deferred chain (`256 -> 2048`):
    //     strictly `<= 9.0x` work AND `0 -> 0` B (`BytesExpectation::ExpectZero`)!
    let rep_fn_eval = check_scaling(
        "fn_overlay_eval_deferred_chain_zero_alloc_256_to_2048",
        256,
        5,
        |q| {
            let mut cur: FunctionPatchOverlay<i64, i64, AddOne> = FunctionPatchOverlay::new(atoms);
            for _ in 0..q {
                cur = cur
                    .patch(&[KeyedEdit {
                        key: 7,
                        rank: EditRank(0),
                        op: EditOp::Update(AddOne),
                    }])
                    .unwrap();
            }
            (cur, q as i64)
        },
        |(overlay, q)| {
            let got = overlay.eval_at(&7, |_| Some(PatchValue::Ok(0)));
            assert_eq!(got, Some(PatchValue::Ok(*q)));
            black_box(got)
        },
    )?;
    assert_report(
        &rep_fn_eval,
        BytesExpectation::ExpectZero,
        WorkExpectation::Linear { min_ratio: 4.0 },
        PREFERRED_RATIO,
        1.0,
    )?;

    // 6f. `512 -> 4096` repeated single-insert splices strictly inside the SAME gap immediately
    //     before the same right-hand origin key (pre-narrowed to `diff == 1` in setup on an
    //     8,192-entry base seq so 100% of measured splices exercise dense fractional keys and
    //     `O(log N)` tree height stays ~constant): tiered prefix-free fractional order keys stay
    //     `O(log k)` bytes long so total work & heap bytes remain strictly `<= 9.0x` (NOT `O(k^2)`)!
    let rep_same_gap = check_scaling_fresh(
        "pam_seq_same_gap_repeated_splices_512_to_4096",
        512,
        3,
        |k| {
            let mut heap = RtHeap::new();
            const BASE_N: usize = 8_192;
            let keys: Vec<OwnedWord> = (0..BASE_N as i64).map(OwnedWord::int).collect();
            let vals: Vec<OwnedWord> = (0..BASE_N as i64).map(|i| OwnedWord::int(i * 2)).collect();
            let pairs: Vec<_> = keys.iter().zip(vals.iter()).collect();
            let mut seq = HeapOriginSeq::from_entries(&mut heap, &pairs).unwrap();
            let k_right = OwnedWord::int((BASE_N / 2) as i64);
            let ins_val = OwnedWord::int(77);
            // Exhaust the 30-bit integer runway before `k_right` outside measurement so every
            // measured splice hits the dense fractional key path directly.
            for w in 0..31i64 {
                let wk = OwnedWord::int(100_000 + w);
                let edit = [HeapSeqSpliceEdit {
                    target: HeapSpliceKey::Origin(&k_right),
                    rank: EditRank(0),
                    op: HeapEditOp::Insert::<AddOne>(&ins_val),
                    insert_origin_key: Some(&wk),
                }];
                let SpliceOutcome::Applied(next) = seq.splice(&mut heap, &edit, atoms).unwrap()
                else {
                    unreachable!("setup splice always applies");
                };
                seq.release(&mut heap).unwrap();
                seq = next;
            }
            let expected_len = (BASE_N + 31 + k) as u64;
            let ins_keys: Vec<OwnedWord> =
                (0..k as i64).map(|i| OwnedWord::int(200_000 + i)).collect();
            (heap, seq, k_right, ins_keys, ins_val, expected_len)
        },
        |(mut heap, mut seq, k_right, ins_keys, ins_val, expected_len)| {
            let mut history = Vec::with_capacity(ins_keys.len());
            for nk in &ins_keys {
                let edit = [HeapSeqSpliceEdit {
                    target: HeapSpliceKey::Origin(&k_right),
                    rank: EditRank(0),
                    op: HeapEditOp::Insert::<AddOne>(&ins_val),
                    insert_origin_key: Some(nk),
                }];
                let SpliceOutcome::Applied(next) = seq.splice(&mut heap, &edit, atoms).unwrap()
                else {
                    unreachable!("right-hand origin is always present");
                };
                history.push(seq);
                seq = next;
            }
            assert_eq!(seq.len(&heap).unwrap(), expected_len);
            black_box((seq, history, k_right, ins_keys, ins_val, heap))
        },
    )?;
    assert_report(
        &rep_same_gap,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 4.0 },
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // Verify zero leaks after releasing a full 4,096-step same-gap splice chain.
    {
        let mut heap = RtHeap::new();
        let k_left = OwnedWord::int(0);
        let k_right = OwnedWord::int(1);
        let v0 = OwnedWord::int(10);
        let v1 = OwnedWord::int(20);
        let mut seq = HeapOriginSeq::from_entries(&mut heap, &[(&k_left, &v0), (&k_right, &v1)])?;
        let ins_val = OwnedWord::int(77);
        for i in 0..4_096i64 {
            let nk = OwnedWord::int(1_000 + i);
            let edit = [HeapSeqSpliceEdit {
                target: HeapSpliceKey::Origin(&k_right),
                rank: EditRank(0),
                op: HeapEditOp::Insert::<AddOne>(&ins_val),
                insert_origin_key: Some(&nk),
            }];
            let SpliceOutcome::Applied(next) = seq.splice(&mut heap, &edit, atoms)? else {
                return Err("unexpected non-applied same-gap splice".into());
            };
            seq.release(&mut heap)?;
            seq = next;
        }
        assert_eq!(seq.len(&heap)?, 4_098);
        assert_eq!(seq.rank_of_origin(&heap, &k_right)?, Some(4_097));
        seq.release(&mut heap)?;
        assert_eq!(heap.live_objects(), 0);
        assert_eq!(heap.stats().live_bytes, 0);
    }

    // 7. Quadratic negative control: MUST fail with WorkLimitExceeded!
    let neg = check_scaling(
        "rt_patch_quadratic_negative_control",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(s)
        },
    );
    match neg {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("rt_patch_quadratic_negative_control: rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    Ok(())
}
