//! Core-0 Hardware-PMU scaling & zero-alloc hot-path audit for `zed-intern`.

use std::fmt::Debug;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_intern::{Interner, SymId};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const RUNS: usize = 5;

#[expect(clippy::panic, reason = "integration test assertion helper")]
fn must<T, E: Debug>(res: Result<T, E>, ctx: &str) -> T {
    match res {
        Ok(v) => v,
        Err(e) => panic!("{ctx}: {e:?}"),
    }
}

fn report_and_assert(r: &ScalingReport, expect_bytes: BytesExpectation) {
    println!(
        "PMU_METRIC {} | metric={:?} | work_1x={} | work_8x={} | work_ratio={:.2}x | bytes_1x={} | bytes_8x={} | bytes_ratio={:?}",
        r.name,
        r.metric,
        r.work_small,
        r.work_large,
        r.work_ratio,
        r.bytes_small,
        r.bytes_large,
        r.bytes_ratio
    );
    assert!(
        !r.above_preferred && r.work_ratio <= PREFERRED_RATIO,
        "{}: {r:?}",
        r.name
    );
    assert!(
        r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{}: {r:?}",
        r.name
    );
    assert!(r.assert_bytes(expect_bytes).is_ok(), "{}: {r:?}", r.name);
    if matches!(expect_bytes, BytesExpectation::MustAllocate) {
        assert!(
            r.bytes_ratio.is_some_and(|x| x <= PREFERRED_RATIO),
            "{}: {r:?}",
            r.name
        );
    }
}

#[test]
fn zed_intern_hot_path_pmu_scaling_and_negative_controls() {
    let hit_report = must(
        check_scaling_fresh(
            "intern_hit_get_resolve",
            2_048,
            RUNS,
            |n| {
                let symbols: Vec<String> = (0..n).map(|i| format!("mod::fn_sym_{i:05}")).collect();
                let mut interner = Interner::with_capacity(n, n * 19);
                for s in &symbols {
                    interner.intern(s);
                }
                (interner, symbols)
            },
            |(mut interner, symbols)| {
                let mut acc = 0usize;
                for s in &symbols {
                    let id = interner.intern(s);
                    let g = interner.get(s).unwrap_or(SymId(0));
                    acc = acc.wrapping_add(id.index() ^ g.index());
                    acc = acc.wrapping_add(interner.resolve_or_empty(id).len());
                }
                black_box((acc, interner.len()))
            },
        ),
        "intern_hit_get_resolve",
    );
    report_and_assert(&hit_report, BytesExpectation::ExpectZero);

    let miss_report = must(
        check_scaling_fresh(
            "intern_miss_burst",
            2_048,
            RUNS,
            |n| -> Vec<String> { (0..n).map(|i| format!("mod::fn_sym_{i:05}")).collect() },
            |symbols| {
                let mut interner = Interner::with_capacity(symbols.len(), symbols.len() * 19);
                let mut acc = 0u32;
                for s in &symbols {
                    acc = acc.wrapping_add(interner.intern(s).raw());
                }
                black_box((acc, interner.len()))
            },
        ),
        "intern_miss_burst",
    );
    report_and_assert(&miss_report, BytesExpectation::MustAllocate);

    let quad = check_scaling(
        "intern_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..(n as u64) {
                for j in 0..(n as u64) {
                    acc = acc.wrapping_add(black_box(i).wrapping_mul(j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        quad,
        Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > HARD_LIMIT_RATIO
    ));
}
