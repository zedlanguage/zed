//! Hardware-PMU `1x -> 8x` scaling benchmarks for `zed_check::join` static
//! 3-region domain propagation, structural `diff` typing, and range-algebra joins.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, check_scaling,
};
use zed_check::join::{
    DiffCheckOutcome, DiffMode, Join3CheckOutcome, Join3Policy, JoinInput, RangeAlgebraOutcome,
    check_binary_join3, check_diff, check_range_algebra_join,
};
use zed_check::order::{OrderKeyId, OrderRelation, SeqOrderFact};
use zed_domains::{Bound, Interval};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_types::TypeArena;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn log_report(r: &ScalingReport) {
    println!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        r.name,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large,
        r.metric,
    );
}

#[test]
fn zed_check_join_scaling_suite() -> Result<(), Box<dyn Error>> {
    let sp = Span::new(FileId(0), BytePos(0), BytePos(4));
    let asc = SeqOrderFact::Ordered(OrderRelation::strict_asc(OrderKeyId::identity()));

    // 1. Batch 3-region binary join domain algebra (n = 128 -> 1024).
    let bin_res = check_scaling(
        "check_binary_join3_batch_1x_to_8x",
        128,
        5,
        |n| n,
        |&n| {
            let mut arena = TypeArena::new();
            let mut interner = Interner::new();
            let mut count = 0usize;
            for i in 0..n as i64 {
                let k1 = arena.int_interval(Interval::closed(
                    Bound::Finite(Int::from(i)),
                    Bound::Finite(Int::from(i + 20)),
                ));
                let k2 = arena.int_interval(Interval::closed(
                    Bound::Finite(Int::from(i + 5)),
                    Bound::Finite(Int::from(i + 30)),
                ));
                let ma = arena.bounded_morphism(k1, k1, arena.int_ty, true);
                let mb = arena.bounded_morphism(k2, k2, arena.bool_ty, true);
                let a = JoinInput::new(ma, asc.clone(), sp);
                let b = JoinInput::new(mb, asc.clone(), sp);
                if let Join3CheckOutcome::Checked(p) = check_binary_join3(
                    &mut arena,
                    &mut interner,
                    &a,
                    &b,
                    Join3Policy::outer_join(),
                    sp,
                ) {
                    count += usize::from(p.bounds.finite);
                }
            }
            black_box(count)
        },
    )?;
    log_report(&bin_res);
    bin_res.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    bin_res.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(!bin_res.above_preferred);

    // 2. Batch range-algebra + diff typing (n = 128 -> 1024).
    let ra_res = check_scaling(
        "check_range_algebra_and_diff_1x_to_8x",
        128,
        5,
        |n| n,
        |&n| {
            let mut arena = TypeArena::new();
            let mut interner = Interner::new();
            let mut count = 0usize;
            for i in 0..n as i64 {
                let k1 = arena.int_interval(Interval::closed(
                    Bound::Finite(Int::from(i * 4)),
                    Bound::Finite(Int::from(i * 4 + 10)),
                ));
                let k2 = arena.int_interval(Interval::closed(
                    Bound::Finite(Int::from(i * 4 + 3)),
                    Bound::Finite(Int::from(i * 4 + 7)),
                ));
                let ma = arena.bounded_morphism(k1, k1, arena.int_ty, true);
                let mb = arena.bounded_morphism(k2, k2, arena.bool_ty, true);
                let a = JoinInput::new(ma, asc.clone(), sp);
                let b = JoinInput::new(mb, asc.clone(), sp);
                if let RangeAlgebraOutcome::Checked(p) = check_range_algebra_join(
                    &mut arena,
                    &mut interner,
                    &a,
                    &b,
                    Join3Policy::left_anti_join(),
                    sp,
                ) {
                    count += p.permission_intervals.as_ref().map_or(0, Vec::len);
                }
                if let DiffCheckOutcome::Checked(d) =
                    check_diff(&mut arena, &mut interner, &a, &b, DiffMode::Symmetric, sp)
                {
                    count += usize::from(d.may_have_removed);
                }
            }
            black_box(count)
        },
    )?;
    log_report(&ra_res);
    ra_res.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    ra_res.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(!ra_res.above_preferred);
    Ok(())
}

#[test]
fn scaling_negative_controls_prove_harness_can_fail() -> Result<(), Box<dyn std::error::Error>> {
    let neg_quad = zed_benchkit::check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        2,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(zed_benchkit::black_box(i ^ j));
                }
            }
            zed_benchkit::black_box(acc)
        },
    );
    assert!(
        matches!(
            neg_quad,
            Err(zed_benchkit::BenchError::WorkLimitExceeded { .. })
        ),
        "expected quadratic negative control to fail WorkLimitExceeded, got {neg_quad:?}"
    );
    let neg_alloc = zed_benchkit::check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        2,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            zed_benchkit::black_box(buf.len())
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(zed_benchkit::BytesExpectation::ExpectZero),
            Err(zed_benchkit::BenchError::UnexpectedAllocation { .. })
        ),
        "expected allocating closure to fail ExpectZero"
    );
    Ok(())
}
