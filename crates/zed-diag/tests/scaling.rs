//! 1x-vs-8x `O(n log n)` scaling benchmarks for `zed-diag`.
//!
//! Benchmarks execute sequentially in a single test entrypoint so the global
//! [`CountingAllocator`] measures exact per-benchmark heap allocations with
//! zero cross-thread interference.

use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_allocating, check_scaling_fresh,
};
use zed_diag::{
    DiagBag, DiagDoc, DiagnosticFixPlan, RepairOption, RepairSafety, render_ansi_batch,
    render_json_batch, render_plain_batch,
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
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} fell below linear min work ratio 4.0x: {report:?}",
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
            sorted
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
            rendered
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
            rendered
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
            rendered
        },
    )
    .expect("diag_render_json_batch must scale within < 10.5x");
    assert_preferred_alloc(&json_report);

    // 5. Long-line bounded window elision (`S1-13`): scale BOTH line length `L = 64 * n`
    //    AND diagnostic count `d = n` (`n = 256 -> 2048`, distributed spans across the line),
    //    so any `O(L * d)` scan or unwindowed output trips ~64x in work and heap bytes.
    let long_line_report = check_scaling_allocating(
        "diag_render_long_line_windowed",
        256,
        3,
        |n| {
            let stride = 64usize;
            let line_len = stride * n;
            let mut src = String::with_capacity(line_len + 16);
            for i in 0..n {
                let _ = write!(src, "tok_{i:04}");
                for _ in 0..(stride - 8) {
                    src.push('x');
                }
            }
            src.push('\n');
            let mut map = SourceMap::new();
            let file = map.add_file("minified.zed", src).unwrap();
            let docs: Vec<DiagDoc> = (0..n)
                .map(|i| {
                    let pos = (i * stride) as u32;
                    let sp = Span::new(file, BytePos(pos), BytePos(pos + 8));
                    DiagDoc::error("E_LONG", sp, format!("err {i}"))
                })
                .collect();
            (map, docs)
        },
        |(sources, docs)| {
            let rendered = render_plain_batch(docs, sources);
            // Output stays bounded (< 320 bytes/diag, vs O(L) bytes/diag without windowing).
            assert!(rendered.len() < docs.len() * 320);
            rendered
        },
    )
    .expect("diag_render_long_line_windowed must scale within < 10.5x");
    assert_preferred_alloc(&long_line_report);

    // 6. Sweep-line multi-label single-doc rendering (`S1-25`): `n` labels across
    //    `n` distinct lines in one DiagDoc scales O(n log n) instead of O(n^2).
    let sweep_report = check_scaling_allocating(
        "diag_render_many_labels_sweep",
        128,
        3,
        |n| {
            let mut src = String::with_capacity(n * 20);
            let mut spans = Vec::with_capacity(n);
            for i in 0..n {
                let s = src.len() as u32;
                let _ = writeln!(src, "let v{i:04} = {i};");
                spans.push((s, s + 9));
            }
            let mut map = SourceMap::new();
            let file = map.add_file("many_labels.zed", src).unwrap();
            let first = Span::new(file, BytePos(spans[0].0), BytePos(spans[0].1));
            let mut doc = DiagDoc::error("E_MANY", first, "many labels");
            for &(s, e) in spans.iter().skip(1) {
                doc = doc.with_secondary_label(Span::new(file, BytePos(s), BytePos(e)), "ref");
            }
            (map, doc)
        },
        |(sources, doc)| {
            let rendered = zed_diag::render_plain(doc, sources);
            assert!(!rendered.is_empty());
            rendered
        },
    )
    .expect("diag_render_many_labels_sweep must scale within < 10.5x");
    assert_preferred_alloc(&sweep_report);

    // 7. Overlapping file-spanning + single-line + nested multi-line labels (`A1-05`/`C1-09`):
    //    previously Θ(m^2) underline rows; bounded per-label events stay O(m log m).
    let overlap_report = check_scaling_allocating(
        "diag_render_overlapping_multiline",
        256,
        3,
        |m| {
            let mut src = String::with_capacity(m * 16);
            let mut starts = Vec::with_capacity(m);
            for i in 0..m {
                starts.push(src.len() as u32);
                let _ = writeln!(src, "v{i:04} = {i};");
            }
            let end_all = (src.len() - 1) as u32;
            let mut map = SourceMap::new();
            let file = map.add_file("overlap_scale.zed", src).unwrap();
            let full = Span::new(file, BytePos(0), BytePos(end_all));
            let mut doc = DiagDoc::error("E_OV", full, "overlapping multiline labels");
            for &s in &starts {
                doc = doc.with_secondary_label(full, "spanning");
                doc = doc.with_secondary_label(Span::new(file, BytePos(s), BytePos(s + 5)), "line");
                doc =
                    doc.with_secondary_label(Span::new(file, BytePos(s), BytePos(end_all)), "nest");
            }
            (map, doc, m)
        },
        |(sources, doc, m)| {
            let rendered = zed_diag::render_plain(doc, sources);
            assert!(rendered.lines().count() < m * 12);
            rendered
        },
    )
    .expect("diag_render_overlapping_multiline must scale within < 10.5x");
    assert_preferred_alloc(&overlap_report);

    // 8. Severity::Remark text + ANSI + JSON batch rendering (`A2`): strictly O(n) work & bytes.
    let remark_report = check_scaling_allocating(
        "diag_render_remark_plain_ansi_json_batch",
        512,
        3,
        |n| {
            let mut src = String::with_capacity(n * 28);
            let mut docs = Vec::with_capacity(n);
            let mut spans = Vec::with_capacity(n);
            for i in 0..n {
                let s = src.len() as u32;
                let _ = writeln!(src, "fn_opt_{i:04}(x: int) -> int = x;");
                spans.push((s, s + 11));
            }
            let mut map = SourceMap::new();
            let file = map.add_file("remarks_scale.zed", src).unwrap();
            for (i, &(s, e)) in spans.iter().enumerate() {
                let sp = Span::new(file, BytePos(s), BytePos(e));
                docs.push(
                    DiagDoc::remark(
                        "R_OPT_TAILCALL",
                        sp,
                        format!("lowered self-tail-call in fn_opt_{i:04}"),
                    )
                    .with_note("category: opt.tailcall"),
                );
            }
            (map, docs)
        },
        |(sources, docs)| {
            let plain = render_plain_batch(docs, sources);
            let ansi = render_ansi_batch(docs, sources);
            let json = render_json_batch(docs, sources);
            assert!(plain.contains("remark[R_OPT_TAILCALL]"));
            assert!(ansi.contains("\x1b[36m"));
            assert!(json.contains("\"severity\":\"remark\""));
            (plain, ansi, json)
        },
    )
    .expect("diag_render_remark_plain_ansi_json_batch must scale within < 10.5x");
    assert_preferred_alloc(&remark_report);

    // 9. A1-20: `DiagnosticFixPlan::from_diagnostics` deduplicates headlines per diagnostic
    //    (`n = 512 -> 4096`: 1 diagnostic with an `n`-byte headline and `n` repairs) in O(n)
    //    work & heap bytes instead of `Theta(n^2)` headline cloning.
    let fix_plan_report = check_scaling_allocating(
        "diag_fix_plan_dedup_headline_scaling",
        512,
        3,
        |n| {
            let sp = Span::new(zed_span::FileId(0), BytePos(0), BytePos(4));
            let headline = "h".repeat(n);
            let mut doc = DiagDoc::error("E_DEDUP", sp, headline);
            for i in 0..n {
                doc = doc.with_repair(
                    RepairOption::single(sp, format!("r{i}"), format!("fix {i}"))
                        .with_safety(RepairSafety::BehaviorPreserving),
                );
            }
            vec![doc]
        },
        |docs| {
            let plan = DiagnosticFixPlan::from_diagnostics(docs, RepairSafety::BehaviorPreserving);
            assert_eq!(plan.entries.len(), docs[0].repairs.len());
            assert!(plan.entries.iter().all(|e| e.headline_index == 0));
            plan
        },
    )
    .expect("diag_fix_plan_dedup_headline_scaling must scale within < 10.5x");
    assert_preferred_alloc(&fix_plan_report);

    // 10. Negative control: deliberate O(n^2) workload must be rejected by `zed-benchkit`.
    let quad_ctrl = check_scaling(
        "zed_diag_quadratic_negative_control",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(i ^ j);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_ctrl, Err(BenchError::WorkLimitExceeded { .. })),
        "zed-diag quadratic negative control must fail with WorkLimitExceeded, got {quad_ctrl:?}"
    );

    // 11. Negative control: ExpectZero must reject unexpected heap allocation.
    let alloc_ctrl = check_scaling(
        "zed_diag_expect_zero_negative_control",
        64,
        3,
        |n| n,
        |&n| black_box(vec![0u8; n].len()),
    )
    .expect("zed_diag_expect_zero_negative_control scaling");
    assert!(
        matches!(
            alloc_ctrl.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "zed-diag ExpectZero negative control must fail closed, got {alloc_ctrl:?}"
    );
}
