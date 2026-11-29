//! 1x-vs-8x `O(n log n)` scaling benchmarks for `zed-diag`.
//!
//! Benchmarks execute sequentially in a single test entrypoint so the global
//! [`CountingAllocator`] measures exact per-benchmark heap allocations with
//! zero cross-thread interference.

use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, check_scaling};
use zed_diag::{
    DiagBag, DiagDoc, RepairOption, render_ansi_batch, render_json_batch, render_plain_batch,
};
use zed_span::{BytePos, SourceMap, Span};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn build_fixture(n: usize) -> (SourceMap, Vec<DiagDoc>) {
    let mut source = String::with_capacity(n * 32);
    let mut spans = Vec::with_capacity(n);
    for i in 0..n {
        let start = source.len() as u32;
        let _ = writeln!(source, "let α_{i:06} = {i} / 0;");
        let end = start + 12;
        spans.push((start, end));
    }
    let mut map = SourceMap::new();
    let Ok(file) = map.add_file("scale.zed", source) else {
        return (map, Vec::new());
    };

    let mut docs = Vec::with_capacity(n);
    for (i, &(start, end)) in spans.iter().enumerate() {
        let span = Span::new(file, BytePos(start), BytePos(end));
        let doc = DiagDoc::error("E_DIV0", span, format!("division by zero at item {i}"))
            .with_secondary_label(span, "denominator is 0")
            .with_derivation_step(Some(span), "literal 0 implies divisor == 0")
            .with_note("guard divisor before dividing")
            .with_repair(RepairOption::single(span, "1", "replace zero divisor"));
        docs.push(doc);
    }
    (map, docs)
}

#[test]
fn zed_diag_scaling_suite() {
    // 1. DiagBag deterministic sort + dedup (O(n log n)).
    let sort_report = check_scaling(
        "diag_bag_sort_dedup",
        512,
        3,
        |n| {
            let (_, mut docs) = build_fixture(n);
            assert_eq!(docs.len(), n);
            docs.reverse();
            docs
        },
        |docs| {
            let mut bag = DiagBag::new();
            for doc in docs {
                bag.push(doc.clone());
            }
            let sorted = bag.into_sorted();
            black_box(sorted.len());
        },
    )
    .expect("diag_bag_sort_dedup must scale within < 10.5x");
    println!(
        "SCALE {} ({:?}): work={:.2}x bytes={:?}",
        sort_report.name, sort_report.metric, sort_report.work_ratio, sort_report.bytes_ratio
    );
    assert!(
        !sort_report.above_preferred && sort_report.work_ratio <= PREFERRED_RATIO,
        "diag_bag_sort_dedup exceeded 9.0x preferred target: {sort_report:?}"
    );
    assert!(
        sort_report
            .bytes_ratio
            .is_some_and(|r| r <= PREFERRED_RATIO)
    );

    // 2. Batch plain-text rendering against shared SourceMap (O(n)).
    let plain_report = check_scaling(
        "diag_render_plain_batch",
        512,
        3,
        build_fixture,
        |(sources, docs)| {
            let rendered = render_plain_batch(docs, sources);
            black_box(rendered.len());
        },
    )
    .expect("diag_render_plain_batch must scale within < 10.5x");
    println!(
        "SCALE {} ({:?}): work={:.2}x bytes={:?}",
        plain_report.name, plain_report.metric, plain_report.work_ratio, plain_report.bytes_ratio
    );
    assert!(
        !plain_report.above_preferred && plain_report.work_ratio <= PREFERRED_RATIO,
        "diag_render_plain_batch exceeded 9.0x preferred target: {plain_report:?}"
    );
    assert!(
        plain_report
            .bytes_ratio
            .is_some_and(|r| r <= PREFERRED_RATIO)
    );

    // 3. Batch ANSI colored rendering against shared SourceMap (O(n)).
    let ansi_report = check_scaling(
        "diag_render_ansi_batch",
        512,
        3,
        build_fixture,
        |(sources, docs)| {
            let rendered = render_ansi_batch(docs, sources);
            black_box(rendered.len());
        },
    )
    .expect("diag_render_ansi_batch must scale within < 10.5x");
    println!(
        "SCALE {} ({:?}): work={:.2}x bytes={:?}",
        ansi_report.name, ansi_report.metric, ansi_report.work_ratio, ansi_report.bytes_ratio
    );
    assert!(
        !ansi_report.above_preferred && ansi_report.work_ratio <= PREFERRED_RATIO,
        "diag_render_ansi_batch exceeded 9.0x preferred target: {ansi_report:?}"
    );
    assert!(
        ansi_report
            .bytes_ratio
            .is_some_and(|r| r <= PREFERRED_RATIO)
    );

    // 4. Batch deterministic JSON rendering against shared SourceMap (O(n)).
    let json_report = check_scaling(
        "diag_render_json_batch",
        512,
        3,
        build_fixture,
        |(sources, docs)| {
            let rendered = render_json_batch(docs, sources);
            black_box(rendered.len());
        },
    )
    .expect("diag_render_json_batch must scale within < 10.5x");
    println!(
        "SCALE {} ({:?}): work={:.2}x bytes={:?}",
        json_report.name, json_report.metric, json_report.work_ratio, json_report.bytes_ratio
    );
    assert!(
        !json_report.above_preferred && json_report.work_ratio <= PREFERRED_RATIO,
        "diag_render_json_batch exceeded 9.0x preferred target: {json_report:?}"
    );
    assert!(
        json_report
            .bytes_ratio
            .is_some_and(|r| r <= PREFERRED_RATIO)
    );
}
