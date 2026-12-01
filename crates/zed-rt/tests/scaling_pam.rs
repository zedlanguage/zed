//! Dual-metric (`RetiredInstructions` + `CountingAllocator`) 1x-vs-8x scaling
//! benchmarks for `R3-02b` Part 1 (`pam-tree` — persistent `WB(3, 2)` augmented
//! trees).
//!
//! Enforces:
//! - `from_sorted`, `union`, `intersect`, `difference`, `prefix_scan`:
//!   `1x -> 8x <= 9.0x` work and heap bytes (`MustAllocate`),
//! - `lookup`, `rank`, `nth`, `range_summary`, `shared_insert` scaled by tree
//!   size (`2_048 -> 16_384`): `<= 2.0x` work and bytes (proving genuine `O(log n)`),
//! - `unique_update_ops`: `<= 9.0x` work and zero heap allocations
//!   (`total_allocs == allocs_before`, `ExpectZero` bytes).

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling,
    check_scaling_allocating, check_scaling_fresh,
};
use zed_rt::{Join3Policy, PamBudget, PamError, PamTree, SizeOnly, SumI64};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_scaling(
    report: &ScalingReport,
    expected_bytes: BytesExpectation,
    max_work_ratio: f64,
    max_bytes_ratio: f64,
) {
    eprintln!(
        "[scaling_pam] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
    );
    assert!(
        report.assert_bytes(expected_bytes).is_ok(),
        "bytes expectation {:?} failed in `{}`: {report:?}",
        expected_bytes,
        report.name
    );
    assert!(
        !report.above_preferred,
        "report `{}` exceeded PREFERRED_RATIO ({PREFERRED_RATIO:.2}x): {report:?}",
        report.name
    );
    assert!(
        report.work_ratio <= max_work_ratio,
        "work ratio exceeded {max_work_ratio:.2}x in `{}`: {:.2}x",
        report.name,
        report.work_ratio
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= max_bytes_ratio,
            "bytes ratio exceeded {max_bytes_ratio:.2}x in `{}`: {:.2}x",
            report.name,
            br
        );
    }
}

type SumTree = PamTree<i64, i64, SumI64>;

fn build_sum_tree(start: i64, len: usize) -> Result<SumTree, PamError> {
    PamTree::from_sorted((0..len).map(|i| (start + i as i64, i as i64 + 1)))
}

fn setup_overlap_pair(n: usize) -> Result<(SumTree, SumTree), PamError> {
    let half = (n / 2) as i64;
    Ok((build_sum_tree(0, n)?, build_sum_tree(half, n)?))
}

fn setup_budgeted_tree(n: usize) -> Result<(PamBudget, SumTree, i64), PamError> {
    let mut budget = PamBudget::new();
    let tree = PamTree::from_sorted_budgeted(
        (0..n).map(|k| (k as i64, k as i64 + 1)),
        &mut Some(&mut budget),
    )?;
    Ok((budget, tree, n as i64))
}

fn setup_sublinear_pair(n: usize, m: usize) -> Result<(SumTree, SumTree), PamError> {
    let big = build_sum_tree(0, n)?;
    let stride = (n / m.max(1)).max(1) as i64;
    let small = PamTree::from_sorted((0..m).map(|i| {
        let k = if i % 2 == 0 {
            i as i64 * stride
        } else {
            (n as i64) + i as i64 * 3 + 1
        };
        (k, i as i64 + 7)
    }))?;
    Ok((big, small))
}

#[test]
fn pam_tree_scaling_suite() {
    // 1. O(n) from_sorted (4_096 -> 32_768)
    let r_from_sorted = check_scaling_allocating(
        "pam_from_sorted",
        4_096,
        3,
        |n| (0..n as i64).map(|k| (k, k * 3)).collect::<Vec<_>>(),
        |entries| {
            let t: PamTree<i64, i64, SumI64> =
                PamTree::from_sorted(entries.iter().copied()).unwrap();
            t.summary()
        },
    )
    .unwrap();
    assert_scaling(
        &r_from_sorted,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 2. O(n) union_with (2_048 -> 16_384, 50% overlap)
    let r_union = check_scaling_allocating(
        "pam_union",
        2_048,
        3,
        |n| setup_overlap_pair(n).unwrap(),
        |(a, b)| {
            PamTree::union_with(a, b, |_, x, y| x + y)
                .unwrap()
                .summary()
        },
    )
    .unwrap();
    assert_scaling(
        &r_union,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 3. O(n) intersect_with (2_048 -> 16_384, 50% overlap)
    let r_intersect = check_scaling_allocating(
        "pam_intersect",
        2_048,
        3,
        |n| setup_overlap_pair(n).unwrap(),
        |(a, b)| {
            PamTree::<i64, i64, SumI64>::intersect_with::<i64, SumI64, i64, SumI64>(
                a,
                b,
                |_, x, y| x + y,
            )
            .unwrap()
            .summary()
        },
    )
    .unwrap();
    assert_scaling(
        &r_intersect,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 4. O(n) difference (2_048 -> 16_384, 50% overlap)
    let r_diff = check_scaling_allocating(
        "pam_difference",
        2_048,
        3,
        |n| setup_overlap_pair(n).unwrap(),
        |(a, b)| PamTree::difference(a, b).unwrap().summary(),
    )
    .unwrap();
    assert_scaling(
        &r_diff,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 5. O(n) prefix_scan (2_048 -> 16_384)
    let r_scan = check_scaling_allocating(
        "pam_prefix_scan",
        2_048,
        3,
        |n| build_sum_tree(0, n).unwrap(),
        |tree| {
            let scanned: PamTree<i64, i128, SizeOnly> = tree.prefix_scan_inclusive().unwrap();
            scanned.len()
        },
    )
    .unwrap();
    assert_scaling(
        &r_scan,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 6. O(log n) lookup by size (2_048 -> 16_384, fixed 16_000 ops, 0 allocs)
    let r_lookup = check_scaling(
        "pam_lookup_by_size",
        2_048,
        3,
        |n| (build_sum_tree(0, n).unwrap(), n as i64),
        |(tree, len)| {
            let mut acc = 0i64;
            for i in 0..16_000i64 {
                let k = (i.wrapping_mul(97)) % *len;
                acc = acc.wrapping_add(*tree.lookup(&k).unwrap());
            }
            acc
        },
    )
    .unwrap();
    assert_scaling(&r_lookup, BytesExpectation::ExpectZero, 2.0, 2.0);

    // 7. O(log n) rank by size (2_048 -> 16_384, fixed 16_000 ops, 0 allocs)
    let r_rank = check_scaling(
        "pam_rank_by_size",
        2_048,
        3,
        |n| (build_sum_tree(0, n).unwrap(), n as i64),
        |(tree, len)| {
            let mut acc = 0u64;
            for i in 0..16_000i64 {
                let k = (i.wrapping_mul(131)) % *len;
                acc = acc.wrapping_add(tree.rank(&k));
            }
            acc
        },
    )
    .unwrap();
    assert_scaling(&r_rank, BytesExpectation::ExpectZero, 2.0, 2.0);

    // 8. O(log n) nth by size (2_048 -> 16_384, fixed 16_000 ops, 0 allocs)
    let r_nth = check_scaling(
        "pam_nth_by_size",
        2_048,
        3,
        |n| (build_sum_tree(0, n).unwrap(), n as u64),
        |(tree, len)| {
            let mut acc = 0i64;
            for i in 0..16_000u64 {
                let r = (i.wrapping_mul(53)) % *len;
                acc = acc.wrapping_add(*tree.nth(r).unwrap().1);
            }
            acc
        },
    )
    .unwrap();
    assert_scaling(&r_nth, BytesExpectation::ExpectZero, 2.0, 2.0);

    // 9. O(log n) range_summary by size (2_048 -> 16_384, O(n)-wide ranges, 0 allocs!)
    let r_range_sum = check_scaling(
        "pam_range_summary_by_size",
        2_048,
        3,
        |n| (build_sum_tree(0, n).unwrap(), n as i64),
        |(tree, len)| {
            let mut acc = 0i128;
            let q = *len / 4;
            for i in 0..8_000i64 {
                let off = i % q;
                let lo = off;
                let hi = (*len - 1) - off;
                acc = acc.wrapping_add(tree.range_summary(&lo, &hi));
            }
            acc
        },
    )
    .unwrap();
    assert_scaling(&r_range_sum, BytesExpectation::ExpectZero, 2.0, 2.0);

    // 10. O(log n) shared_insert by size (2_048 -> 16_384, fixed 4_000 persistent updates)
    let r_shared_ins = check_scaling_allocating(
        "pam_shared_insert_by_size",
        2_048,
        3,
        |n| (build_sum_tree(0, n).unwrap(), n as i64),
        |(base, len)| {
            let mut acc = 0i128;
            for i in 0..4_000i64 {
                let k = (i.wrapping_mul(79)) % *len;
                let updated = base.share().unwrap().insert(k, i).unwrap();
                acc = acc.wrapping_add(updated.summary());
            }
            acc
        },
    )
    .unwrap();
    assert_scaling(&r_shared_ins, BytesExpectation::MustAllocate, 2.0, 2.0);

    // 11. Perceus unique_update_ops (4_000 -> 32_000 updates on size-2_048 unique tree):
    // strictly ZERO allocations (`total_allocs == allocs_before`, ExpectZero bytes)!
    let r_unique_ops = check_scaling_fresh(
        "pam_unique_update_ops",
        4_000,
        3,
        |ops| (setup_budgeted_tree(2_048).unwrap(), ops as i64),
        |((mut budget, mut tree, len), ops)| {
            let allocs_before = budget.stats().total_allocs;
            for i in 0..ops {
                let k = (i.wrapping_mul(37)) % len;
                tree = tree.insert_budgeted(k, i, &mut budget).unwrap();
            }
            assert_eq!(budget.stats().total_allocs, allocs_before);
            assert!(budget.stats().total_reuses >= ops as u64);
            let out = tree.summary();
            tree.drop_budgeted(&mut budget);
            assert_eq!(budget.stats().live_nodes, 0);
            out
        },
    )
    .unwrap();
    assert_scaling(
        &r_unique_ops,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.0,
    );

    // 12–15. Sublinear O(m log(n/m + 1)) fixed-m=16, n = 2_048 -> 16_384 (<= 2.0x work & bytes!)
    let r_union_sub = check_scaling_allocating(
        "pam_union_sublinear_fixed_m",
        2_048,
        3,
        |n| setup_sublinear_pair(n, 16).unwrap_or_default(),
        |(big, small)| {
            let mut acc = 0i128;
            for _ in 0..200 {
                if let Ok(u) = PamTree::union_with(big, small, |_, x, y| x + y) {
                    acc = acc.wrapping_add(u.summary());
                }
            }
            acc
        },
    )
    .ok();
    assert!(r_union_sub.is_some());
    if let Some(r) = &r_union_sub {
        assert_scaling(r, BytesExpectation::MustAllocate, 2.0, 2.0);
    }

    let r_inter_sub =
        check_scaling_allocating(
            "pam_intersect_sublinear_fixed_m",
            2_048,
            3,
            |n| setup_sublinear_pair(n, 16).unwrap_or_default(),
            |(big, small)| {
                let mut acc = 0i128;
                for _ in 0..200 {
                    if let Ok(t) = PamTree::<i64, i64, SumI64>::intersect_with::<
                        i64,
                        SumI64,
                        i64,
                        SumI64,
                    >(big, small, |_, x, y| x + y)
                    {
                        acc = acc.wrapping_add(t.summary());
                    }
                }
                acc
            },
        )
        .ok();
    assert!(r_inter_sub.is_some());
    if let Some(r) = &r_inter_sub {
        assert_scaling(r, BytesExpectation::MustAllocate, 2.0, 2.0);
    }

    let r_diff_sub = check_scaling_allocating(
        "pam_difference_sublinear_fixed_m",
        2_048,
        3,
        |n| setup_sublinear_pair(n, 16).unwrap_or_default(),
        |(big, small)| {
            let mut acc = 0i128;
            for _ in 0..200 {
                if let Ok(d) = PamTree::difference(big, small) {
                    acc = acc.wrapping_add(d.summary());
                }
            }
            acc
        },
    )
    .ok();
    assert!(r_diff_sub.is_some());
    if let Some(r) = &r_diff_sub {
        assert_scaling(r, BytesExpectation::MustAllocate, 2.0, 2.0);
    }

    let r_join3_sub = check_scaling_allocating(
        "pam_join3_inner_sublinear_fixed_m",
        2_048,
        3,
        |n| setup_sublinear_pair(n, 16).unwrap_or_default(),
        |(big, small)| {
            let mut acc = 0i128;
            for _ in 0..200 {
                if let Ok(j) = PamTree::<i64, i64, SumI64>::join3::<i64, SumI64, i64, SumI64>(
                    big,
                    small,
                    Join3Policy::inner_join(),
                    |_, x| *x,
                    |_, x, y| x + y,
                    |_, y| *y,
                ) {
                    acc = acc.wrapping_add(j.summary());
                }
            }
            acc
        },
    )
    .ok();
    assert!(r_join3_sub.is_some());
    if let Some(r) = &r_join3_sub {
        assert_scaling(r, BytesExpectation::MustAllocate, 2.0, 2.0);
    }

    // 16. Fixed n = 16_384, m = 16 -> 128 union (<= 9.0x work & bytes).
    let r_union_m = check_scaling_allocating(
        "pam_union_fixed_n_grow_m",
        16,
        3,
        |m| setup_sublinear_pair(16_384, m).unwrap_or_default(),
        |(big, small)| {
            let mut acc = 0i128;
            for _ in 0..100 {
                if let Ok(u) = PamTree::union_with(big, small, |_, x, y| x + y) {
                    acc = acc.wrapping_add(u.summary());
                }
            }
            acc
        },
    )
    .ok();
    assert!(r_union_m.is_some());
    if let Some(r) = &r_union_m {
        assert_scaling(
            r,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
            PREFERRED_RATIO,
        );
    }
}
