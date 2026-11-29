//! Integration tests exercising [`zed_benchkit::CountingAllocator`] as the
//! process global allocator to verify byte-scaling measurement and failure detection.

use std::hint::black_box;

use zed_benchkit::{BenchError, CountingAllocator, HARD_LIMIT_RATIO, check_scaling};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[test]
fn counting_allocator_tracks_linear_and_rejects_quadratic_allocations() {
    let linear = check_scaling(
        "linear_alloc",
        512,
        2,
        |n| n,
        |&n| {
            let mut v = Vec::new();
            for i in 0..n {
                v.push(i as u64);
            }
            black_box(v);
        },
    )
    .unwrap();
    assert!(linear.bytes_small > 0);
    assert!(linear.bytes_large > linear.bytes_small);
    let br = linear.bytes_ratio.unwrap();
    assert!(br < HARD_LIMIT_RATIO);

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
            black_box(rows);
        },
    );
    assert!(matches!(
        quad,
        Err(BenchError::WorkLimitExceeded { .. } | BenchError::BytesLimitExceeded { .. })
    ));
}
