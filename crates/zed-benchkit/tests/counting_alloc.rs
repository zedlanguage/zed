//! Integration tests exercising [`zed_benchkit::CountingAllocator`] as the
//! process global allocator to verify byte-scaling measurement, `alloc_zeroed`
//! accounting, [`BytesExpectation`], and failure detection.

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, allocated_bytes,
    check_scaling, check_scaling_allocating, check_scaling_fresh,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[test]
fn counting_allocator_tracks_linear_zeroed_fresh_and_rejects_quadratic_allocations() {
    let linear = check_scaling_allocating(
        "linear_alloc",
        512,
        2,
        |n| n,
        |&n| {
            let mut v = Vec::new();
            for i in 0..n {
                v.push(i as u64);
            }
            v
        },
    )
    .unwrap();
    assert!(linear.bytes_small > 0);
    assert!(linear.bytes_large > linear.bytes_small);
    let br = linear.bytes_ratio.unwrap();
    assert!(br < HARD_LIMIT_RATIO);
    assert!(linear.assert_bytes(BytesExpectation::MustAllocate).is_ok());

    // Verify `GlobalAlloc::alloc_zeroed` records bytes accurately via `vec![0u8; n]`.
    let b0 = allocated_bytes();
    let zeroed = vec![0u8; 4_096];
    let b1 = allocated_bytes();
    assert!(b1.saturating_sub(b0) >= 4_096);
    assert_eq!(zeroed[0], 0);
    assert_eq!(zeroed[4_095], 0);

    // Verify zero-allocation workload satisfies `BytesExpectation::ExpectZero` with fresh inputs.
    let zero_rep = check_scaling_fresh(
        "fresh_zero_alloc_sum",
        4_096,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for x in xs {
                acc = acc.wrapping_add(x);
            }
            acc
        },
    )
    .unwrap();
    assert!(zero_rep.assert_bytes(BytesExpectation::ExpectZero).is_ok());
    assert!(zero_rep.work_ratio < HARD_LIMIT_RATIO);

    let quad = check_scaling(
        "quadratic_alloc",
        64,
        2,
        |n| n,
        |&n| {
            let mut rows = Vec::with_capacity(n);
            for _ in 0..n {
                rows.push(vec![0u8; n]);
            }
            rows
        },
    );
    assert!(matches!(
        quad,
        Err(BenchError::WorkLimitExceeded { .. } | BenchError::BytesLimitExceeded { .. })
    ));
}
