//! 1x-vs-8x `O(n log n)` scaling benchmarks for `zed-diag`.
//!
//! Benchmarks execute sequentially in a single test entrypoint so the global
//! [`CountingAllocator`] measures exact per-benchmark heap allocations with
//! zero cross-thread interference.

use std::fmt::Write as _;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling_allocating,
    check_scaling_fresh,
};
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

fn assert_preferred_alloc(report: &ScalingReport) {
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
        report.assert_bytes(BytesExpectation::MustAllocate).is_ok()
            && report.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "{} bytes scaling violated <= 9.0x: {report:?}",
        report.name
    );
}

#[test]
fn zed_diag_scaling_suite() {
    // 1. DiagBag deterministic sort + dedup (O(n log n)) with fresh owned DiagBag per rep
    //    constructed OUTSIDE the timed/counted window (zero `doc.clone()` dilution).
    let sort_report = check_scaling_fresh(
        "diag_bag_sort_dedup",
        512,
        3,
        |n| {
            let (_, mut docs) = build_fixture(n);
            assert_eq!(docs.len(), n);
            docs.reverse();
            let mut bag = DiagBag::new();
            bag.extend_docs(docs);
            bag
        },
        |bag| {
            let expected = bag.len();
            let sorted = bag.into_sorted();
            assert_eq!(sorted.len(), expected);
            sorted.len()
        },
    )
    .expect("diag_bag_sort_dedup must scale within < 10.5x");
    assert_preferred_alloc(&sort_report);

    // 2. Batch plain-text rendering against shared SourceMap (O(n)).
    let plain_report = check_scaling_allocating(
        "diag_render_plain_batch",
        512,
        3,
        build_fixture,
        |(sources, docs)| {
            let rendered = render_plain_batch(docs, sources);
            assert!(!rendered.is_empty());
            rendered.len()
        },
    )
    .expect("diag_render_plain_batch must scale within < 10.5x");
    assert_preferred_alloc(&plain_report);

    // 3. Batch ANSI colored rendering against shared SourceMap (O(n)).
    let ansi_report = check_scaling_allocating(
        "diag_render_ansi_batch",
        512,
        3,
        build_fixture,
        |(sources, docs)| {
            let rendered = render_ansi_batch(docs, sources);
            assert!(!rendered.is_empty());
            rendered.len()
        },
    )
    .expect("diag_render_ansi_batch must scale within < 10.5x");
    assert_preferred_alloc(&ansi_report);

    // 4. Batch deterministic JSON rendering against shared SourceMap (O(n)).
    let json_report = check_scaling_allocating(
        "diag_render_json_batch",
        512,
        3,
        build_fixture,
        |(sources, docs)| {
            let rendered = render_json_batch(docs, sources);
            assert!(!rendered.is_empty());
            rendered.len()
        },
    )
    .expect("diag_render_json_batch must scale within < 10.5x");
    assert_preferred_alloc(&json_report);
}
