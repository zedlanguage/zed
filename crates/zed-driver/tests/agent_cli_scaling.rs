//! Hardware-PMU (`ZED_BENCH_REQUIRE_PMU=1`) 1x-vs-8x scaling suite for
//! `R3-02h/diag-cli-agent` Part B (`zedc view --handles`, `zedc query`,
//! `zedc dev`, and `zedc mem`), enforcing `<= 9.0x` work & heap bytes.

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling_allocating,
};
use zed_driver::{
    EditOp, EditOptions, QueryMode, ViewMode, ViewOptions, dev_snapshot_source, edit_source,
    hash_source_hex, mem_report_source, query_source, render_dev_snapshot, render_edit,
    render_mem_report, render_query, render_size_report, render_view, size_source, view_source,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn gen_agent_program(n: usize) -> String {
    let mut s = String::with_capacity(n * 96 + 64);
    s.push_str("base(x: int) -> int = x + 1;\n");
    for i in 0..n {
        let _ = writeln!(s, "/// Helper {i}.");
        let _ = writeln!(s, "f{i}(x: int) -> int = base(x) + {i};");
    }
    let last = n.saturating_sub(1);
    let _ = writeln!(s, "main() -> int = f{last}(10);");
    s
}

fn gen_deep_chain_program(n: usize) -> String {
    let mut s = String::with_capacity(n * 96 + 64);
    let _ = writeln!(s, "local c{n}(x: int) -> int = x + 1;");
    for i in (0..n).rev() {
        let next = i + 1;
        let _ = writeln!(
            s,
            "local c{i}(x: int) -> int = if x > 0 {{ c{next}(x - 1) + 1 }} else {{ c{next}(0) }};"
        );
    }
    let _ = writeln!(s, "entry_chain(x: int) -> int = c0(x);");
    s
}

fn assert_scaling(rep: &ScalingReport) {
    eprintln!(
        "[agent_cli_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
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
        rep.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} bytes check failed: {rep:?}",
        rep.name
    );
    assert!(
        !rep.above_preferred && rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO,
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO,
        );
    }
}

#[test]
fn agent_cli_pmu_scaling_suite() -> Result<(), Box<dyn Error>> {
    // 1. `zedc view --outline --handles` (includes O(n log n) shortest-unique-prefix handles)
    let view_rep = check_scaling_allocating(
        "zedc_view_handles",
        64,
        3,
        |n| (n, gen_agent_program(n)),
        |(n, src)| {
            let res = view_source(
                "scale_view.zed",
                src,
                &ViewOptions {
                    mode: ViewMode::Outline,
                    handles: true,
                },
            );
            assert!(res.is_ok(), "view_source failed: {res:?}");
            let Ok(out) = res else {
                return 0;
            };
            assert_eq!(out.decls.len(), *n + 2);
            let rendered = render_view(&out, true);
            assert!(rendered.contains("zedc.view.v1"));
            rendered.len()
        },
    )?;
    assert_scaling(&view_rep);

    // 2. `zedc query --refs` & `--calls`
    let query_rep = check_scaling_allocating(
        "zedc_query_refs_calls",
        48,
        3,
        |n| (n, gen_agent_program(n)),
        |(n, src)| {
            let refs_res =
                query_source("scale_query.zed", src, &QueryMode::Refs("base".to_owned()));
            let calls_res =
                query_source("scale_query.zed", src, &QueryMode::Calls("base".to_owned()));
            assert!(refs_res.is_ok() && calls_res.is_ok());
            let (Ok(refs), Ok(calls)) = (refs_res, calls_res) else {
                return 0;
            };
            assert!(refs.hits.len() >= *n && calls.hits.len() >= *n);
            render_query(&refs, true).len() + render_query(&calls, true).len()
        },
    )?;
    assert_scaling(&query_rep);

    // 3. `zedc dev --json` stateless snapshot
    let dev_rep = check_scaling_allocating(
        "zedc_dev_snapshot",
        48,
        3,
        |n| (n, gen_agent_program(n)),
        |(n, src)| {
            let res = dev_snapshot_source("scale_dev.zed", src);
            assert!(res.is_ok(), "dev_snapshot_source failed: {res:?}");
            let Ok(snap) = res else {
                return 0;
            };
            assert_eq!(snap.error_count, 0);
            assert_eq!(snap.outline.len(), *n + 2);
            let json = render_dev_snapshot(&snap, true);
            assert!(json.contains("zedc.dev.v1"));
            json.len()
        },
    )?;
    assert_scaling(&dev_rep);

    // 4. `zedc mem --json` `ModuleRcPlan` projection
    let mem_rep = check_scaling_allocating(
        "zedc_mem_projection",
        48,
        3,
        |n| (n, gen_agent_program(n)),
        |(n, src)| {
            let res = mem_report_source("scale_mem.zed", src);
            assert!(res.is_ok(), "mem_report_source failed: {res:?}");
            let Ok(report) = res else {
                return 0;
            };
            assert_eq!(report.func_count, *n + 2);
            let json = render_mem_report(&report, true);
            assert!(json.contains("zedc.mem.v1"));
            json.len()
        },
    )?;
    assert_scaling(&mem_rep);

    // 5. `zedc size --json` over an `N`-deep call chain (verifies O(V + E) BFS + bounded elision)
    let size_rep = check_scaling_allocating(
        "zedc_size_deep_chain",
        16,
        3,
        gen_deep_chain_program,
        |src| {
            let res = size_source("scale_size.zed", src);
            assert!(res.is_ok(), "size_source failed: {res:?}");
            let Ok(report) = res else {
                return 0;
            };
            assert!(
                report
                    .items
                    .iter()
                    .any(|i| i.retention_reason.contains("... (+"))
            );
            let json = render_size_report(&report, true);
            assert!(json.contains("zedc.size.v1"));
            json.len()
        },
    )?;
    assert_scaling(&size_rep);

    // 6. `zedc edit --rename` + `--add-param` (capture-safe O(n log n) verification + call-site updates)
    let edit_rep = check_scaling_allocating(
        "zedc_edit_rename_and_add_param",
        32,
        3,
        |n| {
            let src = gen_agent_program(n);
            let hash = hash_source_hex(&src);
            (n, src, hash)
        },
        |(n, src, hash)| {
            let ren = edit_source(
                "scale_edit.zed",
                src,
                &EditOptions {
                    expect_hash: hash.clone(),
                    op: EditOp::Rename {
                        old: "base".to_owned(),
                        new: "core_base".to_owned(),
                    },
                    dry_run: true,
                    force: false,
                },
            );
            assert!(ren.is_ok(), "rename failed: {ren:?}");
            let Ok(ren_out) = ren else {
                return 0;
            };
            assert_eq!(ren_out.edits_applied, *n + 1);
            let add = edit_source(
                "scale_edit.zed",
                src,
                &EditOptions {
                    expect_hash: hash.clone(),
                    op: EditOp::AddParam {
                        func: "base".to_owned(),
                        param_name: "bias".to_owned(),
                        param_type: "int".to_owned(),
                        default_expr: "0".to_owned(),
                    },
                    dry_run: true,
                    force: false,
                },
            );
            assert!(add.is_ok(), "add-param failed: {add:?}");
            let Ok(add_out) = add else {
                return 0;
            };
            assert_eq!(add_out.edits_applied, *n + 1);
            render_edit(&ren_out, true).len() + render_edit(&add_out, true).len()
        },
    )?;
    assert_scaling(&edit_rep);

    Ok(())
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
