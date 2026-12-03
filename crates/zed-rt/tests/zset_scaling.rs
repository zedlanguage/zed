//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification for
//! `zed_rt::zset` (`R5-02a/zset`, `design/03-05 §5.3`).
//!
//! Enforces:
//! - `zset_batch_add_and_consolidate_linear_2048_to_16384`: `O(n)` (`<= 9.0x` work
//!   & bytes, `MustAllocate`) for canonical delta addition and consolidation,
//! - `zset_diff_distinct_delta_sublinear_2048_to_16384`: `O(|Δ| log |state|)`
//!   (`<= 2.0x` work & bytes, `MustAllocate`) for single-arrangement `diff_distinct`
//!   of fixed `|Δ| = 16` against an `8x`-larger persistent trace,
//! - `zset_altneu_3way_delta_join_sublinear_1024_to_8192`: `O(|Δ| log |state|)`
//!   (`<= 2.0x` work & bytes, `MustAllocate`) for 3-way linear `AltNeu` join delta,
//! - `zset_float_tree_incremental_update_sublinear_2048_to_16384`: `O(|Δ| log |state|)`
//!   (`<= 2.0x` work & bytes, `MustAllocate`) for bit-identical incremental `ZFloatTree`
//!   updates + tail edits across `CanonicalTree`, `Compensated`, and `Exact`,
//! - `zset_weight_lookup_zero_alloc_2048_to_16384`: `O(log n)` (`<= 2.0x` work,
//!   strictly `0 -> 0` B `ExpectZero`) for point lookups across `ZBatch` & `ZArrangement`,
//! - Negative controls proving the linear (`< 10.5x`), sublinear (`<= 2.0x`), and
//!   zero-alloc (`ExpectZero`) bounds all reject regressions.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_rt::{
    AltNeu, CanonF64, FloatFoldPolicy, ZArrangement, ZBatch, ZEntry, ZFloatTree, ZSetError,
    altneu_join3_delta,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

const SUBLINEAR_MAX: f64 = 2.0;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[zset_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn assert_linear(rep: &ScalingReport, max_work: f64, max_bytes: f64) -> TestResult {
    log_report(rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn assert_sublinear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestResult {
    log_report(rep);
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: max_work,
    })?;
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn build_batch_range(
    n: usize,
    val_offset: i64,
    weight: i64,
) -> Result<ZBatch<i64, i64>, ZSetError> {
    let entries: Vec<ZEntry<i64, i64>> = (0..n)
        .map(|i| ZEntry::new(i as i64, (i as i64) + val_offset, weight))
        .collect();
    ZBatch::from_canonical_checked(entries)
}

fn build_fixed_delta(
    n: usize,
    count: usize,
    step: usize,
    weight: i64,
) -> Result<ZBatch<i64, i64>, ZSetError> {
    let entries: Vec<ZEntry<i64, i64>> = (0..count)
        .map(|j| {
            let k = ((j * step) % n) as i64;
            ZEntry::new(k, k, weight)
        })
        .collect();
    ZBatch::from_unsorted(entries)
}

#[test]
fn zset_hardware_pmu_scaling_suite() -> TestResult {
    // 1. O(n) ZBatch addition + cancellation (2_048 -> 16_384 entries).
    let r_add = check_scaling(
        "zset_batch_add_and_consolidate_linear_2048_to_16384",
        2_048,
        3,
        |n| {
            let a = build_batch_range(n, 0, 2).expect("build_batch_range a");
            let b_entries: Vec<ZEntry<i64, i64>> = (0..n)
                .map(|i| {
                    let w = if i % 2 == 0 { -2 } else { 3 };
                    ZEntry::new(i as i64, i as i64, w)
                })
                .collect();
            let b = ZBatch::from_canonical_checked(b_entries).expect("canonical b");
            (a, b)
        },
        |(a, b)| {
            let sum = a.add(b).expect("zbatch add");
            black_box(sum)
        },
    )?;
    assert_linear(&r_add, PREFERRED_RATIO, PREFERRED_RATIO)?;

    // 2. O(|Δ| log |state|) single-arrangement diff_distinct with fixed |Δ| = 16 across 8x state.
    let r_distinct = check_scaling_fresh(
        "zset_diff_distinct_delta_sublinear_2048_to_16384",
        2_048,
        3,
        |n| {
            let base = build_batch_range(n, 0, 1).expect("base batch");
            let arr = ZArrangement::from_batch(&base).expect("base arrangement");
            let mut d_entries = Vec::with_capacity(16);
            for j in 0..16usize {
                let k = ((j * 97) % n) as i64;
                let w = if j % 2 == 0 { -1 } else { 1 };
                d_entries.push(ZEntry::new(k, k, w));
            }
            let delta = ZBatch::from_unsorted(d_entries).expect("distinct delta");
            (arr, delta)
        },
        |(mut arr, delta)| {
            let mut outs: [Option<ZBatch<i64, i64>>; 8] = std::array::from_fn(|_| None);
            for slot in &mut outs {
                *slot = Some(arr.diff_distinct(&delta).expect("diff_distinct"));
            }
            black_box((arr, delta, outs))
        },
    )?;
    assert_sublinear(
        &r_distinct,
        BytesExpectation::MustAllocate,
        SUBLINEAR_MAX,
        SUBLINEAR_MAX,
    )?;

    // 3. O(|Δ| log |state|) 3-way linear AltNeu join delta with fixed |Δ| = 8 per relation across 8x state.
    let r_altneu = check_scaling_fresh(
        "zset_altneu_3way_delta_join_sublinear_1024_to_8192",
        1_024,
        3,
        |n| {
            let ba = build_batch_range(n, 0, 1).expect("ba");
            let bb = build_batch_range(n, 100, 1).expect("bb");
            let bc = build_batch_range(n, 200, 1).expect("bc");
            let a = AltNeu::from_arrangement(ZArrangement::from_batch(&ba).expect("arr a"))
                .expect("altneu a");
            let b = AltNeu::from_arrangement(ZArrangement::from_batch(&bb).expect("arr b"))
                .expect("altneu b");
            let c = AltNeu::from_arrangement(ZArrangement::from_batch(&bc).expect("arr c"))
                .expect("altneu c");
            let da = build_fixed_delta(n, 8, 73, 1).expect("da");
            let db = build_fixed_delta(n, 8, 89, 1).expect("db");
            let dc = build_fixed_delta(n, 8, 101, 1).expect("dc");
            (a, b, c, da, db, dc)
        },
        |(mut a, mut b, mut c, da, db, dc)| {
            a.stage_delta(&da).expect("stage da");
            b.stage_delta(&db).expect("stage db");
            c.stage_delta(&dc).expect("stage dc");
            let out = altneu_join3_delta(&a, &da, &b, &db, &c, &dc).expect("altneu_join3");
            a.commit().expect("commit a");
            b.commit().expect("commit b");
            c.commit().expect("commit c");
            black_box((a, b, c, da, db, dc, out))
        },
    )?;
    assert_sublinear(
        &r_altneu,
        BytesExpectation::MustAllocate,
        SUBLINEAR_MAX,
        SUBLINEAR_MAX,
    )?;

    // 4. O(|Δ| log |state|) bit-identical ZFloatTree updates + tail edits across 8x state.
    let r_float = check_scaling_fresh(
        "zset_float_tree_incremental_update_sublinear_2048_to_16384",
        2_048,
        3,
        |n| {
            let ft = ZFloatTree::from_sorted((0..n).map(|i| (i as i64, (i as f64) * 0.125 + 1.0)))
                .expect("zfloat_tree from_sorted");
            let mut entries = Vec::with_capacity(34);
            for j in 0..16usize {
                let k = ((j * 113) % n) as i64;
                let old_v = (k as f64) * 0.125 + 1.0;
                entries.push(ZEntry::new(k, CanonF64::new(old_v), -1));
                entries.push(ZEntry::new(k, CanonF64::new(old_v + 0.5), 1));
            }
            let tail_k = n as i64;
            entries.push(ZEntry::new(tail_k, CanonF64::new(42.5), 1));
            let delta = ZBatch::from_unsorted(entries).expect("float delta");
            (ft, delta, tail_k)
        },
        |(mut ft, delta, tail_k)| {
            ft.apply_delta(&delta).expect("apply_delta");
            let c_sum = ft.fold(FloatFoldPolicy::CanonicalTree);
            let n_sum = ft.fold(FloatFoldPolicy::Compensated);
            let e_sum = ft.fold(FloatFoldPolicy::Exact);
            let removed = ft.retract(&tail_k).expect("retract tail");
            assert!(removed.is_some());
            black_box((
                ft,
                delta,
                removed,
                c_sum.to_bits() ^ n_sum.to_bits() ^ e_sum.to_bits(),
            ))
        },
    )?;
    assert_sublinear(
        &r_float,
        BytesExpectation::MustAllocate,
        SUBLINEAR_MAX,
        SUBLINEAR_MAX,
    )?;

    // 5. O(log n) zero-allocation point weight & key lookups across ZBatch & ZArrangement.
    let r_lookup = check_scaling(
        "zset_weight_lookup_zero_alloc_2048_to_16384",
        2_048,
        3,
        |n| {
            let batch = build_batch_range(n, 0, 3).expect("lookup batch");
            let arr = ZArrangement::from_batch(&batch).expect("lookup arrangement");
            (n, batch, arr)
        },
        |(n, batch, arr)| {
            let mut acc = 0i64;
            let n_i64 = *n as i64;
            for step in 0..8_000i64 {
                let k = (step * 131) % n_i64;
                acc = acc.wrapping_add(batch.weight_of(&k, &k));
                acc = acc.wrapping_add(arr.weight_of(&k, &k));
                if arr.has_key(&k) {
                    acc = acc.wrapping_add(1);
                }
            }
            black_box(acc)
        },
    )?;
    assert_sublinear(&r_lookup, BytesExpectation::ExpectZero, SUBLINEAR_MAX, 1.0)?;

    // 6. Negative control A: linear scan MUST fail Sublinear(<= 2.0x)!
    let neg_sub = check_scaling(
        "zset_linear_neg_control_for_sublinear",
        512,
        3,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |xs| {
            let mut sum = 0i64;
            for &x in xs {
                sum = sum.wrapping_add(x);
            }
            black_box(sum)
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear {
            max_ratio: SUBLINEAR_MAX,
        }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));

    // 7. Negative control B: heap allocation MUST fail ExpectZero!
    let neg_alloc = check_scaling(
        "zset_alloc_neg_control_for_expect_zero",
        64,
        3,
        |n| n,
        |&n| black_box(vec![1u64; n]),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 8. Negative control C: quadratic loop MUST fail zed-benchkit's < 10.5x hard cap!
    let neg_quad = check_scaling(
        "zset_quadratic_neg_control",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    match neg_quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[zset_scaling] quadratic negative control rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    Ok(())
}
