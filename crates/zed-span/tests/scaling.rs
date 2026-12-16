//! 1x-vs-8x `O(n log n)` scaling benchmarks for `zed-span`.
//!
//! Benchmarks execute sequentially in a single test entrypoint so the global
//! [`CountingAllocator`] measures exact per-benchmark heap allocations with
//! zero cross-thread interference.

use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, WorkExpectation,
    check_scaling,
};
use zed_span::{BytePos, LineIndex, SourceMap, Span};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_span_scaling(report: &ScalingReport, expect_bytes: bool) {
    println!(
        "SCALE {} ({:?}): work={:.2}x bytes={:?}",
        report.name, report.metric, report.work_ratio, report.bytes_ratio
    );
    assert!(
        !report.above_preferred && report.work_ratio <= PREFERRED_RATIO,
        "{} exceeded 9.0x preferred target: {report:?}",
        report.name
    );
    assert!(
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work did not scale linearly: {report:?}",
        report.name
    );
    if expect_bytes {
        assert!(
            report.assert_bytes(BytesExpectation::MustAllocate).is_ok()
                && report.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
            "{} bytes exceeded preferred target: {report:?}",
            report.name
        );
    } else {
        assert!(
            report.assert_bytes(BytesExpectation::ExpectZero).is_ok(),
            "{} unexpectedly allocated heap bytes: {report:?}",
            report.name
        );
    }
}

fn make_ascii_source(lines: usize) -> String {
    let mut out = String::with_capacity(lines * 28);
    for i in 0..lines {
        let _ = writeln!(out, "let var_{i:06} = {i} + 1;");
    }
    out
}

fn make_utf8_source(lines: usize) -> String {
    let mut out = String::with_capacity(lines * 36);
    for i in 0..lines {
        let _ = writeln!(out, "let α_{i:06} = \"λ_{i}\" + 1;");
    }
    out
}

#[test]
fn zed_span_scaling_suite() {
    // 1. LineIndex::new build on ASCII source (O(n) time and bytes).
    let build_ascii = check_scaling(
        "line_index_build_ascii",
        4_096,
        3,
        make_ascii_source,
        |src| {
            let idx = LineIndex::new(src);
            black_box(idx.line_count());
        },
    )
    .expect("line_index_build_ascii must scale within < 10.5x");
    assert_span_scaling(&build_ascii, true);

    // 2. LineIndex::new build on multi-byte UTF-8 source (O(n) time and bytes).
    let build_utf8 = check_scaling("line_index_build_utf8", 4_096, 3, make_utf8_source, |src| {
        let idx = LineIndex::new(src);
        black_box(idx.line_count());
    })
    .expect("line_index_build_utf8 must scale within < 10.5x");
    assert_span_scaling(&build_utf8, true);

    // 3. Batch O(1) line_col lookups on ASCII source (0 bytes allocated).
    let lookup_ascii = check_scaling(
        "line_index_lookup_ascii",
        8_192,
        3,
        |n| {
            let src = make_ascii_source(n);
            let len = src.len();
            let idx = LineIndex::new(&src);
            let queries: Vec<BytePos> = (0..n)
                .map(|i| BytePos(((i.wrapping_mul(1_047_293)) % len.max(1)) as u32))
                .collect();
            (idx, queries)
        },
        |(idx, queries)| {
            let mut acc = 0u64;
            for &pos in queries {
                let lc = idx.line_col(pos);
                acc = acc
                    .wrapping_add(u64::from(lc.line))
                    .wrapping_add(u64::from(lc.col));
            }
            black_box(acc);
        },
    )
    .expect("line_index_lookup_ascii must scale within < 10.5x");
    assert_span_scaling(&lookup_ascii, false);

    // 4. Batch O(1) line_col lookups on UTF-8 source (0 bytes allocated).
    let lookup_utf8 = check_scaling(
        "line_index_lookup_utf8",
        8_192,
        3,
        |n| {
            let src = make_utf8_source(n);
            let len = src.len();
            let idx = LineIndex::new(&src);
            let queries: Vec<BytePos> = (0..n)
                .map(|i| BytePos(((i.wrapping_mul(1_047_293)) % len.max(1)) as u32))
                .collect();
            (idx, queries)
        },
        |(idx, queries)| {
            let mut acc = 0u64;
            for &pos in queries {
                let lc = idx.line_col(pos);
                acc = acc
                    .wrapping_add(u64::from(lc.line))
                    .wrapping_add(u64::from(lc.col));
            }
            black_box(acc);
        },
    )
    .expect("line_index_lookup_utf8 must scale within < 10.5x");
    assert_span_scaling(&lookup_utf8, false);

    // 5. SourceMap batch ingest + O(1) slice/line_text lookup (O(n) time and bytes).
    let sm_report = check_scaling(
        "source_map_ingest_and_slice",
        1_024,
        3,
        |n| {
            (0..n)
                .map(|i| (format!("unit_{i:05}.zed"), format!("x_{i} = {i} + 1;\n")))
                .collect::<Vec<_>>()
        },
        |files| {
            let mut map = SourceMap::new();
            let mut total = 0usize;
            for (name, body) in files {
                let id = map.add_file(name.as_str(), body.as_str()).expect("valid");
                let span = Span::new(id, BytePos(0), BytePos(4));
                total += map.slice_clamped(span).len();
                total += map.line_text(id, 1).map_or(0, str::len);
            }
            black_box(total);
        },
    )
    .expect("source_map_ingest_and_slice must scale within < 10.5x");
    assert_span_scaling(&sm_report, true);
}

#[test]
fn scaling_negative_controls_prove_harness_can_fail() -> Result<(), Box<dyn std::error::Error>> {
    use zed_benchkit::{BenchError, BytesExpectation, black_box, check_scaling};
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        2,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc",
        64,
        2,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
