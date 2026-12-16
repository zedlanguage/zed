//! Wave Q1 hardware-PMU `1x -> 8x` scaling and fail-closed negative-control
//! suite (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Covers:
//! 1. Zero-allocation sequential quantifier scan (`BytesExpectation::ExpectZero`,
//!    linear `1x -> 8x` scaling `<= PREFERRED_RATIO`).
//! 2. Early-exit absorbing short-circuit (`O(1)` work ratio `<= 1.5x`,
//!    `BytesExpectation::ExpectZero`).
//! 3. DBSP `DbspWitnessCounter` incremental `step_delta` over `1x -> 8x` base
//!    collection sizes (`O(1)` delta scaling `<= 1.5x`, zero full rescans).
//! 4. Fail-closed negative controls: `O(N^2)` quadratic scan fails the linear
//!    bound, and deliberate heap allocation fails `BytesExpectation::ExpectZero`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box, check_scaling,
};
use zed_rt::Word;
use zed_rt::dbsp::quant::{DbspQuantKind, DbspWitnessCounter};
use zed_rt::par_fold_quant::{par_bool_words, par_quant_slice};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const BASE_N: usize = 2_048;
const DBSP_BASE_N: usize = 4_096;
const QUAD_BASE_N: usize = 128;

#[test]
fn wave_q1_quant_linear_zero_alloc_pmu_scaling() -> TestRes {
    let rep = check_scaling(
        "wave_q1_par_bool_words_linear_zero_alloc",
        BASE_N,
        3,
        |n| vec![Word::bool(false); n],
        |words| black_box(par_bool_words(None, false, black_box(words))),
    )?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "linear par_bool_words ratio {:.2}x > {:.1}x",
        rep.work_ratio,
        PREFERRED_RATIO
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!("PMU_REPORT: {rep:?}");
    Ok(())
}

#[test]
fn wave_q1_quant_early_short_circuit_o1_pmu_scaling() -> TestRes {
    let rep = check_scaling(
        "wave_q1_par_quant_slice_early_exit_o1",
        BASE_N,
        5,
        |n| {
            let mut v = vec![0i64; n];
            v[0] = 1;
            v
        },
        |items| {
            black_box(par_quant_slice(
                None,
                black_box(items),
                false,
                false,
                |&x| x == 1,
            ))
        },
    )?;
    assert!(
        rep.work_ratio <= 1.5,
        "early short-circuit must be O(1) (<= 1.5x), got {:.2}x",
        rep.work_ratio
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!("PMU_REPORT: {rep:?}");
    Ok(())
}

#[test]
fn wave_q1_dbsp_witness_incremental_o1_delta_pmu_scaling() -> TestRes {
    let rep = check_scaling(
        "wave_q1_dbsp_witness_o1_delta",
        DBSP_BASE_N,
        3,
        |n| {
            let mut c = DbspWitnessCounter::with_capacity(n + 16, |v: &i64| *v > 100);
            for i in 0..n as i64 {
                c.apply_entry(i, 1);
            }
            RefCell::new(c)
        },
        |cell| {
            let mut c = cell.borrow_mut();
            // Mutate a constant-size delta on an existing key (0 heap alloc, O(1) regardless of N).
            let mut acc = false;
            for step in 0..64i64 {
                let key = (step & 15) + 1;
                acc ^= c.step_delta(&[(key, 1)], DbspQuantKind::Any);
                acc ^= c.step_delta(&[(key, -1)], DbspQuantKind::Any);
            }
            black_box(acc)
        },
    )?;
    assert!(
        rep.work_ratio <= 1.5,
        "DBSP witness counter delta must be O(1) independent of base N (<= 1.5x), got {:.2}x",
        rep.work_ratio
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!("PMU_REPORT: {rep:?}");
    Ok(())
}

#[test]
fn wave_q1_negative_controls_fail_closed() -> TestRes {
    // Negative control 1: O(N^2) nested scan exceeds HARD_CAP_RATIO (10.5x).
    let quad = check_scaling(
        "wave_q1_neg_quadratic_exceeds_hard_cap",
        QUAD_BASE_N,
        3,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |xs| {
            let mut hits = 0usize;
            for &a in xs {
                for &b in xs {
                    if black_box(a) == black_box(b) {
                        hits += 1;
                    }
                }
            }
            black_box(hits)
        },
    );
    assert!(
        quad.is_err(),
        "quadratic negative control must fail closed with WorkLimitExceeded, got {:?}",
        quad
    );
    eprintln!("PMU_NEG_QUAD: {:?}", quad.unwrap_err());

    // Negative control 2: deliberate heap allocation fails BytesExpectation::ExpectZero
    // and passes BytesExpectation::MustAllocate.
    let alloc_rep = check_scaling(
        "wave_q1_neg_heap_alloc_detected",
        BASE_N,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(black_box).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "heap allocation negative control must fail ExpectZero"
    );
    alloc_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    Ok(())
}
