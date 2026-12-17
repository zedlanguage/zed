//! Hardware-PMU `1x -> 8x` scaling and fail-closed negative-control audit tests
//! for `zed-benchkit`.

#![forbid(unsafe_code)]

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
    check_scaling_allocating, check_scaling_three_point,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[inline(always)]
fn must_ok<T, E: std::fmt::Debug>(res: Result<T, E>) -> T {
    match res {
        Ok(val) => val,
        Err(err) => unreachable!("unexpected error: {err:?}"),
    }
}

#[test]
fn pmu_scaling_linear_sublinear_three_point_and_negative_controls() {
    // 1. O(n) zero-allocation workload: linear work ratio + ExpectZero bytes.
    let rep_lin = must_ok(check_scaling(
        "benchkit_audit_linear_zero_alloc",
        4_096,
        3,
        |n| {
            (0..n)
                .map(|i| (i as u64).wrapping_mul(31) ^ 0x9E37_79B9)
                .collect::<Vec<u64>>()
        },
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                acc = acc.wrapping_add(x.rotate_left(7));
            }
            black_box(acc)
        },
    ));
    must_ok(rep_lin.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }));
    must_ok(rep_lin.assert_bytes(BytesExpectation::ExpectZero));

    // 2. O(n) allocating workload via `check_scaling_allocating` (MustAllocate).
    let rep_alloc = must_ok(check_scaling_allocating(
        "benchkit_audit_linear_allocating",
        2_048,
        3,
        |n| (0..n).map(|i| i as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut out = Vec::with_capacity(xs.len());
            for &x in xs {
                out.push(x.wrapping_mul(3).wrapping_add(1));
            }
            black_box(out)
        },
    ));
    must_ok(rep_alloc.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }));
    must_ok(rep_alloc.assert_bytes(BytesExpectation::MustAllocate));

    // 3. O(log n) binary-search workload: Sublinear (<= 2.0x) + ExpectZero.
    let rep_log = must_ok(check_scaling(
        "benchkit_audit_log_n_binary_search",
        1_024,
        3,
        |n| (0..n).map(|i| (i as u64) * 2).collect::<Vec<u64>>(),
        |xs| {
            let mut hits = 0usize;
            for q in 0..64u64 {
                let target = (q * 17) % ((xs.len() as u64) * 2);
                if xs.binary_search(&target).is_ok() {
                    hits += 1;
                }
            }
            black_box(hits)
        },
    ));
    must_ok(rep_log.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }));
    must_ok(rep_log.assert_bytes(BytesExpectation::ExpectZero));

    // 4. 3-point (n, 8n, 64n) linear non-accelerating check.
    let tp = must_ok(check_scaling_three_point(
        "benchkit_audit_three_point_linear",
        256,
        3,
        0.25,
        |n| (0..n).map(|i| i as u64).collect::<Vec<u64>>(),
        |xs| black_box(xs.iter().copied().fold(0u64, u64::wrapping_add)),
    ));
    assert!(tp.acceleration <= tp.max_acceleration);

    // 5. Negative control A: O(n^2) workload MUST fail closed with WorkLimitExceeded.
    let quad = check_scaling(
        "benchkit_audit_neg_quadratic",
        128,
        2,
        |n| (0..n).map(|i| i as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a ^ b);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    // 6. Negative control B: allocating closure MUST fail ExpectZero.
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 7. Negative control C: zero-alloc closure MUST fail MustAllocate.
    assert!(matches!(
        rep_lin.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));

    // 8. Negative control D: linear closure MUST fail Sublinear(2.0).
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));

    // 9. Negative control E: nested measurement MUST fail with ConcurrentMeasurement.
    let nested = check_scaling(
        "benchkit_audit_neg_concurrent_outer",
        64,
        1,
        |n| n,
        |&n| {
            let inner = check_scaling("benchkit_audit_neg_concurrent_inner", n, 1, |k| k, |&k| k);
            assert!(matches!(inner, Err(BenchError::ConcurrentMeasurement)));
            black_box(n)
        },
    );
    assert!(nested.is_ok() || matches!(nested, Err(BenchError::WorkLimitExceeded { .. })));
}
