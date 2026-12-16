//! Integration tests exercising [`zed_benchkit::CountingAllocator`] as the
//! process global allocator to verify byte-scaling measurement, `alloc_zeroed`
//! accounting, [`BytesExpectation`], [`WorkExpectation`], and separate
//! `WorkLimitExceeded` vs `BytesLimitExceeded` detection (`S1-04`, `S1-05`,
//! `S1-17`).

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, WorkExpectation,
    allocated_bytes, check_scaling, check_scaling_allocating, check_scaling_fresh,
    check_scaling_three_point,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[test]
fn counting_allocator_tracks_bytes_expectations_and_separate_failure_modes() {
    // 1. Linear allocating workload passes both work and byte scaling.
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
    assert!(
        linear
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok()
    );

    // 2. `GlobalAlloc::alloc_zeroed` records bytes accurately via `vec![0u8; n]`.
    let b0 = allocated_bytes();
    let zeroed = vec![0u8; 4_096];
    let b1 = allocated_bytes();
    assert!(b1.saturating_sub(b0) >= 4_096);
    assert_eq!(zeroed[0], 0);
    assert_eq!(zeroed[4_095], 0);

    // 3. Zero-allocation workload satisfies `ExpectZero` and fails `check_scaling_allocating`
    //    specifically with `UnexpectedZeroBytes` under an installed `CountingAllocator` (`S1-17`).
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

    let zero_alloc_err = check_scaling_allocating(
        "installed_allocator_zero_bytes",
        2_048,
        2,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| xs.iter().copied().fold(0u64, u64::wrapping_add),
    );
    assert_eq!(
        zero_alloc_err,
        Err(BenchError::UnexpectedZeroBytes {
            name: "installed_allocator_zero_bytes".to_owned(),
        })
    );

    // 4. Separate `WorkLimitExceeded` control (zero-alloc quadratic CPU work, `S1-17`).
    let quad_work = check_scaling(
        "quadratic_work_only",
        256,
        2,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                for &y in xs {
                    acc = acc.wrapping_add(x ^ y);
                }
            }
            acc
        },
    );
    assert!(matches!(
        quad_work,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // 5. Separate `BytesLimitExceeded` control (`O(n)` CPU work + `O(n^2)` lazy OS zero-page
    //    `calloc` allocation, isolating byte-scaling failure from work-scaling failure, `S1-17`).
    let quad_bytes = check_scaling(
        "quadratic_bytes_only",
        512,
        2,
        |n| n,
        |&n| {
            let buf = vec![0u8; n * n];
            let mut acc = u64::from(buf[0]);
            for i in 0..(n * 64) {
                acc = acc.wrapping_add(i as u64);
            }
            (buf, acc)
        },
    );
    assert!(matches!(
        quad_bytes,
        Err(BenchError::BytesLimitExceeded { .. })
    ));

    // 6. Opt-in 3-point check under installed `CountingAllocator` (`S1-04`).
    let tp = check_scaling_three_point(
        "three_point_alloc",
        128,
        2,
        0.25,
        |n| n,
        |&n| {
            let mut v = Vec::with_capacity(n);
            for i in 0..n {
                v.push(i as u64);
            }
            v
        },
    )
    .unwrap();
    assert!(tp.first.bytes_ratio.is_some());
    assert!(tp.second.bytes_ratio.is_some());

    // 7. `C1-10(1)`: return-value `Drop` runs strictly AFTER stopping PMU, wall,
    //    and byte counters so O(n) destructors cannot contaminate O(1)/O(log n) updates.
    struct HeavyDrop(usize);
    impl Drop for HeavyDrop {
        fn drop(&mut self) {
            let mut v = Vec::with_capacity(self.0);
            for i in 0..self.0 {
                v.push(i as u64);
            }
            std::hint::black_box(v);
        }
    }
    let drop_rep = check_scaling_fresh(
        "drop_outside_measured_window",
        1_024,
        3,
        |n| n,
        |n| {
            // Constant O(1) work + 0 heap bytes inside `run`; Drop allocates O(n) bytes + O(n) work!
            let mut acc = 0u64;
            for i in 0..512u64 {
                acc = acc.wrapping_add(i ^ (n as u64));
            }
            std::hint::black_box(acc);
            HeavyDrop(n)
        },
    )
    .unwrap();
    assert!(drop_rep.assert_bytes(BytesExpectation::ExpectZero).is_ok());
    assert!(
        drop_rep
            .assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })
            .is_ok(),
        "Drop leaked into measured window: work_ratio={:.2}x",
        drop_rep.work_ratio
    );

    // 8. Rejected overlapping `check_scaling` inside an active `ExpectZero` window must
    //    return `BenchError::ConcurrentMeasurement` with zero heap allocations so `ExpectZero`
    //    is never contaminated by `name.to_owned()`.
    let overlap_rep = check_scaling(
        "outer_expect_zero_with_rejected_overlap",
        1_024,
        2,
        |n| n,
        |&n| {
            let nested = check_scaling("overlapping_must_not_alloc", 0, 1, |m| m, |&m| m);
            assert_eq!(nested, Err(BenchError::ConcurrentMeasurement));
            let mut acc = 0u64;
            for i in 0..(n as u64) {
                acc = acc.wrapping_add(i.wrapping_mul(3));
            }
            acc
        },
    )
    .unwrap();
    assert!(
        overlap_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_ok(),
        "ConcurrentMeasurement contaminated active ExpectZero window: {overlap_rep:?}"
    );
}

#[test]
fn failed_oom_allocation_does_not_inflate_allocated_bytes() {
    let before = zed_benchkit::allocated_bytes();
    let mut v: Vec<u8> = Vec::new();
    // 256 TiB exceeds virtual address space on 64-bit Linux, forcing System::alloc -> null.
    let res = v.try_reserve_exact(1usize << 48);
    assert!(res.is_err(), "256 TiB reservation must fail cleanly");
    let after = zed_benchkit::allocated_bytes();
    assert_eq!(
        after, before,
        "failed null allocation must not inflate CountingAllocator bytes"
    );
}
