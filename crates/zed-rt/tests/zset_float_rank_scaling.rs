//! Hardware-PMU & heap-allocation `1x -> 8x` scaling benchmarks for [`ZFloatTree`]
//! separating `O(log n)` in-place updates from `O(log n + (n - r))` rank-shifting
//! inserts (`design/03-05 §5.3`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_rt::{ZFloatTree, ZSetError};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SUBLINEAR_MAX: f64 = 2.0;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[zset_float_rank_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

#[test]
fn zfloat_inplace_update_256_to_2048_sublinear() -> TestRes {
    let rep = check_scaling_fresh(
        "zfloat_inplace_update_256_to_2048",
        256,
        3,
        |n| {
            let tree =
                ZFloatTree::from_sorted((0..n).map(|k| ((k as i64) * 2, (k as f64) * 0.25 + 1.0)));
            (tree, n)
        },
        |(tree_res, n)| -> Result<(ZFloatTree<i64>, u64), ZSetError> {
            let mut tree = tree_res?;
            let mut bits = 0u64;
            for i in 0..512usize {
                let k = ((i.wrapping_mul(37) % n) as i64) * 2;
                let _ = tree.insert_or_update(k, (i as f64) * 0.125 + 0.5)?;
                bits ^= tree.canonical_sum().to_bits();
            }
            Ok(black_box((tree, bits)))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: SUBLINEAR_MAX,
    })?;
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= SUBLINEAR_MAX, "in-place update bytes {br:.2}x > 2.0x");
    }
    Ok(())
}

#[test]
fn zfloat_rank0_insert_256_to_2048_linear_and_neg_control() -> TestRes {
    let rep = check_scaling_fresh(
        "zfloat_rank0_insert_256_to_2048",
        256,
        3,
        |n| ZFloatTree::from_sorted((1..n + 1).map(|k| ((k as i64) * 2, (k as f64) * 0.125 + 1.0))),
        |tree_res| -> Result<(ZFloatTree<i64>, u64), ZSetError> {
            let mut tree = tree_res?;
            let _ = tree.insert_or_update(0, 1.5)?;
            let bits = tree.canonical_sum().to_bits();
            Ok(black_box((tree, bits)))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= PREFERRED_RATIO, "rank-0 insert bytes {br:.2}x > 9.0x");
    }

    // Domain negative control: rank-0 insert MUST fail Sublinear(<= 2.0x).
    assert!(matches!(
        rep.assert_work(WorkExpectation::Sublinear {
            max_ratio: SUBLINEAR_MAX,
        }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));

    // Allocator negative control: allocating closure MUST fail ExpectZero.
    let neg_alloc = check_scaling(
        "zfloat_neg_alloc_for_expect_zero",
        64,
        3,
        |n| n,
        |&n| black_box(vec![1.0_f64; n]),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
