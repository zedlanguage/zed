//! Core-0 Hardware-PMU scaling & negative-control audit for `zed-span`.

use std::fmt::Debug;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_allocating,
};
use zed_span::{BytePos, LineIndex, SourceMap, Span};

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
        "PMU_METRIC {} | metric={:?} | work_1x={} | work_8x={} \
         | work_ratio={:.2}x | bytes_1x={} | bytes_8x={} | bytes_ratio={:?}",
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

fn make_ascii_source(lines: usize) -> String {
    let mut s = String::with_capacity(lines * 42);
    for i in 0..lines {
        s.push_str("let value_");
        s.push_str(&i.to_string());
        s.push_str(" = compute_step(x, y);\n");
    }
    s
}

#[test]
fn zed_span_hot_path_pmu_scaling_and_negative_controls() {
    let build_report = must(
        check_scaling_allocating(
            "span_line_index_build_ascii",
            2_048,
            RUNS,
            make_ascii_source,
            |src| black_box(LineIndex::new(src).line_count()),
        ),
        "span_line_index_build_ascii",
    );
    report_and_assert(&build_report, BytesExpectation::MustAllocate);

    let lookup_report = must(
        check_scaling(
            "span_line_col_and_merge_burst",
            2_048,
            RUNS,
            |n| {
                let src = make_ascii_source(n);
                let mut sm = SourceMap::new();
                let fid = must(sm.add_file("bench.zed", src), "add_file");
                let len = sm.get(fid).map_or(1, |f| f.len());
                let offsets: Vec<BytePos> = (0..n)
                    .map(|i| BytePos(((i as u64 * 37) % u64::from(len)) as u32))
                    .collect();
                (sm, fid, offsets)
            },
            |(sm, fid, offsets)| {
                let mut acc = 0u64;
                let mut merged = Span::new(*fid, BytePos(0), BytePos(0));
                for &pos in offsets {
                    if let Some(lc) = sm.line_col(*fid, pos) {
                        acc = acc.wrapping_add(u64::from(lc.line) ^ u64::from(lc.col));
                    }
                    let sp = Span::new(*fid, pos, BytePos(pos.0.saturating_add(4)));
                    merged = merged.merge(sp);
                }
                black_box((acc, merged.len()))
            },
        ),
        "span_line_col_and_merge_burst",
    );
    report_and_assert(&lookup_report, BytesExpectation::ExpectZero);

    // Negative controls: WorkLimitExceeded, UnexpectedAllocation, UnexpectedZeroBytes.
    let quad = check_scaling(
        "span_neg_ctrl_quadratic",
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

    let alloc_rep = must(
        check_scaling(
            "span_neg_ctrl_unexpected_alloc",
            128,
            3,
            |n| n,
            |&n| black_box((0..(n as u64)).collect::<Vec<u64>>()),
        ),
        "allocating linear closure",
    );
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let zero_rep = must(
        check_scaling(
            "span_neg_ctrl_missing_alloc",
            512,
            3,
            |n| n,
            |&n| {
                let mut s = 0u64;
                for i in 0..(n as u64) {
                    s = s.wrapping_add(i);
                }
                black_box(s)
            },
        ),
        "zero-alloc linear closure",
    );
    assert!(matches!(
        zero_rep.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
}
