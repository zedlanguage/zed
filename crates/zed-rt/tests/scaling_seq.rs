//! Dual-metric (`RetiredInstructions` + `CountingAllocator`) `1x -> 8x`
//! hardware-PMU scaling benchmarks for persistent order-aware [`Seq`].
//!
//! Enforces:
//! - `seq_range_slice_ologn`: `1x -> 8x <= 2.0x` work and bytes (proving
//!   genuine `O(log n)` structural sharing with zero full-copy),
//! - `seq_range_summary_ologn`: `<= 2.0x` work and `ExpectZero` bytes,
//! - `seq_slice_by_key_bounds_ologn`: `<= 2.0x` work and bytes,
//! - `seq_sort_pruning_noop_o1`: `<= 1.5x` work and `ExpectZero` bytes
//!   (proving genuine `O(1)` zero-copy sort elision),
//! - `seq_sort_pruning_reverse_strict_on`: `<= 9.0x` work (Perceus `rc == 1`
//!   in-place reversal with zero PAM node allocations),
//! - `seq_chunk_by_borrowed_on` and `seq_chunk_by_owned_on`: `<= 9.0x` work
//!   and bytes (proving `O(r log(n/r + 1)) <= O(n)` grouping).

use std::ops::Bound;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    check_scaling, check_scaling_allocating, check_scaling_fresh,
};
use zed_rt::{OrderTag, PamBudget, Seq, SeqError, SortStrategy, StdOrd, SumI64};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_scaling(
    report: &ScalingReport,
    expected_bytes: BytesExpectation,
    max_work_ratio: f64,
    max_bytes_ratio: f64,
) {
    eprintln!(
        "[scaling_seq] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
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

fn build_ordered_seq(n: usize, order: OrderTag) -> Result<Seq<i64, SumI64>, SeqError> {
    let vals: Vec<i64> = match order {
        OrderTag::Descending | OrderTag::StrictlyDescending => (0..n as i64).rev().collect(),
        _ => (0..n as i64).collect(),
    };
    Seq::from_vec_with_trusted_order(vals, order)
}

fn build_budgeted_strict_desc(n: usize) -> Result<(PamBudget, Seq<i64, SumI64>), SeqError> {
    let mut budget = PamBudget::new();
    let vals: Vec<i64> = (0..n as i64).rev().collect();
    let seq = Seq::from_vec_with_trusted_order_budgeted(
        vals,
        OrderTag::StrictlyDescending,
        &mut Some(&mut budget),
    )?;
    Ok((budget, seq))
}

#[test]
fn seq_order_scaling_suite() {
    // 1. O(log n) persistent range_slice (n = 4_096 -> 32_768, 2_000 O(n)-wide views):
    // <= 2.0x work AND <= 2.0x bytes!
    let r_slice = check_scaling_allocating(
        "seq_range_slice_ologn",
        4_096,
        3,
        |n| {
            (
                build_ordered_seq(n, OrderTag::StrictlyAscending).unwrap(),
                n as u64,
            )
        },
        |(seq, len)| {
            let mut acc = 0i128;
            let q = *len / 4;
            for i in 0..2_000u64 {
                let off = i % q;
                let lo = off;
                let hi = *len - off;
                let view = seq.range_slice(lo, hi).unwrap();
                acc = acc.wrapping_add(view.summary());
            }
            acc
        },
    )
    .unwrap();
    assert_scaling(&r_slice, BytesExpectation::MustAllocate, 2.0, 2.0);

    // 2. O(log n) zero-allocation range_summary (n = 4_096 -> 32_768, 8_000 queries)
    let r_summary = check_scaling(
        "seq_range_summary_ologn",
        4_096,
        3,
        |n| {
            (
                build_ordered_seq(n, OrderTag::StrictlyAscending).unwrap(),
                n as u64,
            )
        },
        |(seq, len)| {
            let mut acc = 0i128;
            let q = *len / 4;
            for i in 0..8_000u64 {
                let off = i % q;
                acc = acc.wrapping_add(seq.range_summary(off, *len - off));
            }
            acc
        },
    )
    .unwrap();
    assert_scaling(&r_summary, BytesExpectation::ExpectZero, 2.0, 1.0);

    // 3. O(log n) slice_by_key_bounds on KeyOrdered seq (n = 4_096 -> 32_768, 2_000 views)
    let r_key_slice = check_scaling_allocating(
        "seq_slice_by_key_bounds_ologn",
        4_096,
        3,
        |n| {
            let tag = OrderTag::KeyOrdered {
                key_id: 17,
                ascending: true,
                strict: true,
            };
            (build_ordered_seq(n, tag).unwrap(), n as i64)
        },
        |(seq, len)| {
            let mut acc = 0i128;
            let q = *len / 4;
            for i in 0..2_000i64 {
                let lo = i % q;
                let hi = (*len - 1) - lo;
                let view = seq
                    .slice_by_key_bounds(17, Bound::Included(&lo), Bound::Included(&hi), |v, k| {
                        Ok(v.cmp(k))
                    })
                    .unwrap();
                acc = acc.wrapping_add(view.summary());
            }
            acc
        },
    )
    .unwrap();
    assert_scaling(&r_key_slice, BytesExpectation::MustAllocate, 2.0, 2.0);

    // 4. O(1) sort-pruning no-op (n = 4_096 -> 32_768, 10_000 elided sorts):
    // <= 1.5x work AND strictly 0 heap bytes!
    // Return `seq` so O(n) tree Drop runs outside the PMU measurement window.
    let r_noop = check_scaling_fresh(
        "seq_sort_pruning_noop_o1",
        4_096,
        3,
        |n| build_ordered_seq(n, OrderTag::StrictlyAscending).unwrap(),
        |mut seq| {
            for _ in 0..10_000 {
                let (next, strat) = seq
                    .sort_with_known_order_report(
                        OrderTag::Ascending,
                        |a, b| Ok(a.cmp(b)),
                        &mut None,
                    )
                    .unwrap();
                assert_eq!(strat, SortStrategy::ElideNoOp);
                seq = next;
            }
            let sum = seq.summary();
            (sum, seq)
        },
    )
    .unwrap();
    assert_scaling(&r_noop, BytesExpectation::ExpectZero, 1.5, 1.0);

    // 5. O(n) sort-pruning ReverseStrict with Perceus rc == 1 in-place reuse
    // (n = 4_096 -> 32_768): 0 PAM node allocations, <= 9.0x work!
    let r_rev = check_scaling_fresh(
        "seq_sort_pruning_reverse_strict_on",
        4_096,
        3,
        |n| build_budgeted_strict_desc(n).unwrap(),
        |(mut budget, seq)| {
            let allocs_before = budget.stats().total_allocs;
            let (out, strat) = seq
                .sort_with_known_order_report(
                    OrderTag::Ascending,
                    |a, b| Ok(a.cmp(b)),
                    &mut Some(&mut budget),
                )
                .unwrap();
            assert_eq!(strat, SortStrategy::ReverseStrict);
            assert_eq!(budget.stats().total_allocs, allocs_before);
            let sum = out.summary();
            out.drop_budgeted(&mut budget);
            assert_eq!(budget.stats().live_nodes, 0);
            sum
        },
    )
    .unwrap();
    assert_scaling(
        &r_rev,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 6. O(n) borrowed chunk_by (n = 2_048 -> 16_384, runs of size 8 -> r = n/8):
    // <= 9.0x work and bytes!
    let r_chunk_borrowed = check_scaling_allocating(
        "seq_chunk_by_borrowed_on",
        2_048,
        3,
        |n| {
            let vals: Vec<i64> = (0..n as i64).map(|i| i / 8).collect();
            Seq::<i64, SumI64>::from_vec_with_trusted_order(vals, OrderTag::Ascending).unwrap()
        },
        |seq| {
            let chunks = seq.chunk_by(|v| *v).unwrap();
            chunks.iter().map(|c| c.elements.summary()).sum::<i128>()
        },
    )
    .unwrap();
    assert_scaling(
        &r_chunk_borrowed,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 7. O(n) owned into_chunk_by with Perceus rc == 1 reuse (n = 2_048 -> 16_384, r = n/8)
    let r_chunk_owned = check_scaling_fresh(
        "seq_chunk_by_owned_on",
        2_048,
        3,
        |n| {
            let vals: Vec<i64> = (0..n as i64).map(|i| i / 8).collect();
            Seq::<i64, SumI64>::from_vec_with_trusted_order(vals, OrderTag::Ascending).unwrap()
        },
        |seq| {
            let chunks = seq.into_chunk_by(|v| *v).unwrap();
            let sum = chunks.iter().map(|c| c.elements.summary()).sum::<i128>();
            (sum, chunks)
        },
    )
    .unwrap();
    assert_scaling(
        &r_chunk_owned,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 8. O(n log n) deterministic stable merge sort (n = 2_048 -> 16_384):
    // theoretical 8 * (14/11) = 10.18x work (<= MAX_ACCEPTABLE_RATIO 12.0x) and <= 9.0x bytes!
    let r_sort = check_scaling_fresh(
        "seq_stable_merge_sort_onlogn",
        2_048,
        3,
        |n| {
            let vals: Vec<i64> = (0..n as i64)
                .map(|i| (i.wrapping_mul(2_654_435_761)) % (n as i64 / 4 + 1))
                .collect();
            Seq::<i64, SumI64>::from_vec(vals).unwrap()
        },
        |seq| {
            let sorted = seq.sort_by_order(&StdOrd, OrderTag::Ascending).unwrap();
            sorted.summary()
        },
    )
    .unwrap();
    assert_scaling(
        &r_sort,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        PREFERRED_RATIO,
    );
}

#[test]
fn scaling_negative_controls_prove_harness_can_fail() -> Result<(), Box<dyn std::error::Error>> {
    use zed_benchkit::{BenchError, BytesExpectation, black_box, check_scaling};
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        2,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc",
        64,
        2,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
