use super::*;

fn id_usize(n: usize) -> usize {
    n
}

fn noop_ref(n: &usize) -> usize {
    *n
}

#[test]
fn linear_workload_passes_and_quadratic_control_fails() {
    let ok = check_scaling(
        "linear_sum",
        4_000,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                acc = acc.wrapping_add(x);
            }
            acc
        },
    )
    .unwrap();
    assert!(ok.work_ratio < HARD_LIMIT_RATIO);

    let bad = check_scaling(
        "quadratic_negative_control",
        200,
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
    assert!(matches!(bad, Err(BenchError::WorkLimitExceeded { .. })));
}

#[test]
fn fresh_input_scaling_builds_owned_inputs_outside_measurement() {
    let mut setup_calls = 0usize;
    let rep = check_scaling_fresh(
        "fresh_sort",
        1_024,
        3,
        |n| {
            setup_calls += 1;
            (0..n as u64).rev().collect::<Vec<_>>()
        },
        |mut xs| {
            xs.sort_unstable();
            xs[0] ^ xs[xs.len() - 1]
        },
    )
    .unwrap();
    assert!(rep.work_ratio < HARD_LIMIT_RATIO);
    // 2 sizes * (1 warmup + 3 measured reps) = 8 fresh inputs built outside measurement.
    assert_eq!(setup_calls, 8);

    // Exercise `reps == 1` path on `check_scaling_fresh` (no warmup call).
    let mut single_calls = 0usize;
    let single_rep = check_scaling_fresh(
        "fresh_single_rep",
        1_024,
        1,
        |n| {
            single_calls += 1;
            (0..n as u64).collect::<Vec<_>>()
        },
        |xs| xs.iter().copied().fold(0u64, u64::wrapping_add),
    )
    .unwrap();
    assert!(single_rep.work_ratio < HARD_LIMIT_RATIO);
    assert_eq!(single_calls, 2);

    let zero_fresh = check_scaling_fresh("zf", 0, 1, id_usize, id_usize);
    assert_eq!(
        zero_fresh,
        Err(BenchError::ZeroInputSize {
            name: "zf".to_owned()
        })
    );
}

#[test]
fn metric_coupling_never_mixes_instructions_and_nanos() {
    let mut small = BestSamples::default();
    // Rep 0: valid retired instructions (100_000), wall 8_000ns.
    accumulate_sample(
        &mut small,
        RawSample {
            instrs: Some(100_000),
            nanos: 8_000,
            bytes: 512,
        },
    );
    // Rep 1: transient PMU failure with numerically smaller wall nanos (7_500 < 100_000).
    // Must NEVER overwrite the RetiredInstructions sample!
    accumulate_sample(
        &mut small,
        RawSample {
            instrs: None,
            nanos: 7_500,
            bytes: 512,
        },
    );
    // Rep 2: faster RetiredInstructions rep (95_000) updates instrs cleanly.
    accumulate_sample(
        &mut small,
        RawSample {
            instrs: Some(95_000),
            nanos: 7_800,
            bytes: 512,
        },
    );
    assert_eq!(small.instrs, Some((95_000, 512)));
    assert_eq!(small.nanos, Some((7_500, 512)));

    // Case 1: both have RetiredInstructions -> uses RetiredInstructions on both.
    let large_ok = BestSamples {
        instrs: Some((760_000, 4_096)),
        nanos: Some((60_000, 4_096)),
    };
    assert_eq!(
        select_coupled_metric(small, large_ok),
        (
            WorkMetric::RetiredInstructions,
            (95_000, 512),
            (760_000, 4_096)
        )
    );

    // Case 2: large fell back to WallNanos -> BOTH use WallNanos (no cross-unit division!).
    let large_wall_only = BestSamples {
        instrs: None,
        nanos: Some((60_000, 4_096)),
    };
    assert_eq!(
        select_coupled_metric(small, large_wall_only),
        (WorkMetric::WallNanos, (7_500, 512), (60_000, 4_096))
    );

    // Case 3: small fell back to WallNanos -> BOTH use WallNanos.
    let small_wall_only = BestSamples {
        instrs: None,
        nanos: Some((7_500, 512)),
    };
    assert_eq!(
        select_coupled_metric(small_wall_only, large_ok),
        (WorkMetric::WallNanos, (7_500, 512), (60_000, 4_096))
    );

    // Case 4: neither has RetiredInstructions -> BOTH use WallNanos.
    assert_eq!(
        select_coupled_metric(small_wall_only, large_wall_only),
        (WorkMetric::WallNanos, (7_500, 512), (60_000, 4_096))
    );
}

#[test]
fn rejects_zero_input_overflow_zero_measurement_and_byte_expectations() {
    let zero_n = check_scaling("z", 0, 1, id_usize, noop_ref);
    assert_eq!(
        zero_n,
        Err(BenchError::ZeroInputSize {
            name: "z".to_owned()
        })
    );

    let ovf = check_scaling("ovf", usize::MAX, 1, id_usize, noop_ref);
    assert_eq!(
        ovf,
        Err(BenchError::InputOverflow {
            name: "ovf".to_owned(),
            n: usize::MAX,
        })
    );
    assert_eq!(noop_ref(&id_usize(7)), 7);
    let _alloc = CountingAllocator;

    let zero_work = evaluate_measurements(
        "zw",
        10,
        80,
        WorkMetric::RetiredInstructions,
        (0, 0),
        (0, 0),
    );
    assert!(matches!(zero_work, Err(BenchError::ZeroMeasurement { .. })));

    let bytes_bad = evaluate_measurements(
        "b",
        10,
        80,
        WorkMetric::RetiredInstructions,
        (100, 100),
        (800, 1_100),
    );
    assert!(matches!(
        bytes_bad,
        Err(BenchError::BytesLimitExceeded { .. })
    ));

    let near = evaluate_measurements(
        "near",
        10,
        80,
        WorkMetric::RetiredInstructions,
        (100, 100),
        (800, 950),
    )
    .unwrap();
    assert!(near.above_preferred);
    assert_eq!(near.bytes_ratio, Some(9.5));
    assert!(near.assert_bytes(BytesExpectation::MustAllocate).is_ok());
    assert_eq!(
        near.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation {
            name: "near".to_owned(),
            bytes_small: 100,
            bytes_large: 950,
        })
    );

    let zero_bytes = evaluate_measurements(
        "zb",
        10,
        80,
        WorkMetric::RetiredInstructions,
        (100, 0),
        (800, 0),
    )
    .unwrap();
    assert!(
        zero_bytes
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_ok()
    );
    assert_eq!(
        zero_bytes.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes {
            name: "zb".to_owned()
        })
    );

    let alloc_err = check_scaling_allocating("no_alloc", 64, 1, |n| n, |&n| n + 1);
    assert_eq!(
        alloc_err,
        Err(BenchError::UnexpectedZeroBytes {
            name: "no_alloc".to_owned()
        })
    );
}
