//! Core-0 Hardware-PMU scaling & negative-control audit for `zed-diag`.

use std::fmt::Debug;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_allocating,
};
use zed_diag::{
    DiagDoc, DiagnosticFixPlan, RepairOption, RepairSafety, TextEdit, render_json_batch,
    render_plain_batch,
};
use zed_span::{BytePos, FileId, SourceMap, Span};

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

fn build_diag_fixture(n: usize) -> (SourceMap, FileId, Vec<DiagDoc>) {
    let mut src = String::with_capacity(n * 44);
    let mut line_offsets = Vec::with_capacity(n);
    for i in 0..n {
        line_offsets.push(src.len() as u32);
        src.push_str("let item_");
        src.push_str(&i.to_string());
        src.push_str(" = call_helper(arg_a, arg_b);\n");
    }
    let mut sm = SourceMap::new();
    let fid = must(sm.add_file("src/module.zed", src), "add_file");
    let mut diags = Vec::with_capacity(n);
    for (i, &off) in line_offsets.iter().enumerate() {
        let sp = Span::new(fid, BytePos(off + 4), BytePos(off + 12));
        let repair =
            RepairOption::single(sp, "renamed_var", "rename identifier to match convention")
                .with_safety(RepairSafety::BehaviorPreserving);
        let doc = DiagDoc::error("Z0001", sp, "type mismatch in function call argument")
            .with_primary_label(sp, "expected Int, found Str")
            .with_note("arguments must match the declared parameter types")
            .with_repair(repair);
        if i % 4 == 0 {
            let sec = Span::new(fid, BytePos(off + 16), BytePos(off + 24));
            diags.push(doc.with_secondary_label(sec, "declared here"));
        } else {
            diags.push(doc);
        }
    }
    (sm, fid, diags)
}

#[test]
fn zed_diag_hot_path_pmu_scaling_and_negative_controls() {
    let json_report = must(
        check_scaling_allocating(
            "diag_render_json_batch",
            128,
            RUNS,
            build_diag_fixture,
            |(sm, _, diags)| black_box(render_json_batch(diags, sm).len()),
        ),
        "diag_render_json_batch",
    );
    report_and_assert(&json_report, BytesExpectation::MustAllocate);

    let plain_report = must(
        check_scaling_allocating(
            "diag_render_plain_batch",
            128,
            RUNS,
            build_diag_fixture,
            |(sm, _, diags)| black_box(render_plain_batch(diags, sm).len()),
        ),
        "diag_render_plain_batch",
    );
    report_and_assert(&plain_report, BytesExpectation::MustAllocate);

    let fix_report = must(
        check_scaling_allocating(
            "diag_fix_plan_and_apply",
            128,
            RUNS,
            build_diag_fixture,
            |(sm, fid, diags)| {
                let plan = DiagnosticFixPlan::from_diagnostics(diags, RepairSafety::ApiChanging);
                let rendered = plan.render_plain(sm);
                let src = sm.get(*fid).map_or("", |f| f.text());
                let edits: Vec<TextEdit> = diags
                    .iter()
                    .take(16)
                    .filter_map(|d| d.repairs.first().and_then(|r| r.edits.first().cloned()))
                    .collect();
                let multi = RepairOption::multi("batch", edits);
                let patched = must(multi.apply(src, *fid), "apply");
                black_box((rendered.len(), patched.len()))
            },
        ),
        "diag_fix_plan_and_apply",
    );
    report_and_assert(&fix_report, BytesExpectation::MustAllocate);

    // Negative controls: WorkLimitExceeded, UnexpectedAllocation, UnexpectedZeroBytes.
    let quad = check_scaling(
        "diag_neg_ctrl_quadratic",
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
            "diag_neg_ctrl_unexpected_alloc",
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
            "diag_neg_ctrl_missing_alloc",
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
