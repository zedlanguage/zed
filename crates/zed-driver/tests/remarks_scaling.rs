//! Hardware-PMU `1x -> 8x` scaling benchmarks for `A2` (`Severity::Remark` zero-alloc
//! when disabled + linear emission when enabled) and `A3` (`render_inspect_report`).

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_allocating,
};
use zed_codegen::{EmitKind, FuncCodegenInfo, OptLevel, OptStats};
use zed_driver::{
    CompileConfig, DiagFormat, RemarkFilter, collect_unit_opt_remarks, compile_source,
    remarks_from_opt_stats, render_inspect_report, render_unit_opt_remarks,
};
use zed_span::{BytePos, FileId, Span};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear_alloc(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} exceeded {:.1}x preferred work target: {rep:?}",
        rep.name,
        PREFERRED_RATIO
    );
    assert!(
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} fell outside linear work bounds: {rep:?}",
        rep.name
    );
    assert!(
        rep.assert_bytes(BytesExpectation::MustAllocate).is_ok()
            && rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "{} bytes scaling violated <= 9.0x: {rep:?}",
        rep.name
    );
}

#[test]
fn zed_driver_remarks_and_inspect_scaling_suite() -> TestRes {
    // 1. Zero-allocation guarantee when `--remarks=none` (`BytesExpectation::ExpectZero`):
    //    repeatedly calling `collect_unit_opt_remarks` & `render_unit_opt_remarks` with
    //    `RemarkFilter::None` allocates strictly 0 heap bytes.
    let src = "\
sum_tail(n: int, acc: int) -> int = if n <= 0 { acc } else { sum_tail(n - 1, acc + n) };
main() -> int = sum_tail(10, 0);
";
    let compiled = compile_source("zero_alloc.zed", src, CompileConfig::default())?;
    assert!(!compiled.has_errors());

    let zero_rep = check_scaling(
        "zed_driver_remarks_disabled_zero_alloc",
        1_024,
        3,
        |n| n,
        |&n| {
            let mut total = 0usize;
            for _ in 0..n {
                let docs =
                    collect_unit_opt_remarks(&compiled, OptLevel::Speed, true, RemarkFilter::None)
                        .expect("collect_unit_opt_remarks");
                let text = render_unit_opt_remarks(
                    &compiled,
                    DiagFormat::Plain,
                    OptLevel::Speed,
                    true,
                    RemarkFilter::None,
                )
                .expect("render_unit_opt_remarks");
                total += docs.len() + text.len();
            }
            black_box(total)
        },
    )?;
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x bytes=({}->{})",
        zero_rep.name,
        zero_rep.metric,
        zero_rep.work_ratio,
        zero_rep.bytes_small,
        zero_rep.bytes_large
    );
    assert!(
        zero_rep.assert_bytes(BytesExpectation::ExpectZero).is_ok(),
        "RemarkFilter::None must allocate 0 heap bytes: {zero_rep:?}"
    );
    assert!(
        zero_rep.work_ratio <= PREFERRED_RATIO,
        "RemarkFilter::None work ratio exceeded 9.0x: {zero_rep:?}"
    );

    // 2. Linear `1x -> 8x` scaling for `remarks_from_opt_stats` across `256 -> 2048` functions.
    let stats = OptStats {
        reuse_sites: 2,
        contified_lambdas: 1,
        tail_calls_lowered: 1,
        elided_bounds_checks: 3,
        ..OptStats::default()
    };
    let rem_rep = check_scaling_allocating(
        "zed_driver_remarks_from_opt_stats_batch",
        256,
        3,
        |n| {
            let names: Vec<String> = (0..n).map(|i| format!("fn_{i:04}")).collect();
            let sp = Span::new(FileId(0), BytePos(0), BytePos(8));
            (names, sp)
        },
        |(names, sp)| {
            let mut total = 0usize;
            for name in names {
                let docs = remarks_from_opt_stats(
                    *sp,
                    Some(name.as_str()),
                    stats,
                    OptLevel::Speed,
                    RemarkFilter::All,
                );
                total += docs.len();
            }
            black_box(total)
        },
    )?;
    assert_linear_alloc(&rem_rep);

    // 3. Linear `1x -> 8x` scaling for `render_inspect_report` JSON serialization across `64 -> 512` functions.
    let report_rep = check_scaling_allocating(
        "zed_driver_render_inspect_report_json",
        64,
        3,
        |n| {
            (0..n)
                .map(|i| FuncCodegenInfo {
                    name: format!("fn_{i:04}"),
                    clif: format!(
                        "function u0:{i}(i64) -> i64 {{\nblock0(v0: i64):\n    return v0\n}}\n"
                    ),
                    vcode: Some(format!("block0:\n  movq %rdi, %rax\n  ret ; fn_{i:04}\n")),
                    code_bytes: 16,
                    opt_stats: stats,
                })
                .collect::<Vec<_>>()
        },
        |items| {
            let rendered = render_inspect_report(items, EmitKind::VCode, true);
            assert!(rendered.contains("zedc.inspect.v1"));
            black_box(rendered.len())
        },
    )?;
    assert_linear_alloc(&report_rep);

    // 4. Negative control: quadratic loop must exceed HARD_LIMIT_RATIO.
    let quad = check_scaling(
        "neg_control_driver_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i.wrapping_mul(j)));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        quad.is_err()
            || quad
                .as_ref()
                .is_ok_and(|r| r.work_ratio >= HARD_LIMIT_RATIO),
        "quadratic negative control must exceed {HARD_LIMIT_RATIO}x hard cap"
    );
    Ok(())
}
