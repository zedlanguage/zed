//! Hardware-PMU `1x -> 8x` scaling benchmarks for Step 6 (Gardel Tier-A Tooling):
//! 1. `diff --compat` over declaration count (`32 -> 256` exported declarations).
//! 2. `abi bindings --lang c` and `--lang python` over declaration count (`16 -> 128`).
//! 3. `doc` Trust-Boundary extraction + HTML & Markdown rendering (`32 -> 256` decls).
//! 4. `O(1)` zero-allocation (`<= 1.5x`, `ExpectZero`) refinement interval check.
//! 5. Negative controls proving `WorkLimitExceeded` and `UnexpectedAllocation` fire cleanly.
//!
//! Run serialized on Core 0 with hardware PMU enforced:
//! `ZED_BENCH_REQUIRE_PMU=1 flock /tmp/zed_pmu.lock taskset -c 0 <bin> --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, keep,
};
use zed_driver::{
    CompatType, DocSiteConfig, SyntaxMode, compat_is_subtype, diff_compat_sources,
    extract_doc_module_source, render_compat_diff_json, render_module_markdown,
    render_trust_boundary_html,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn report_line(rep: &ScalingReport) {
    let b_str = match rep.bytes_ratio {
        Some(r) => format!("{r:.2}x"),
        None => "0/0".to_owned(),
    };
    println!(
        "[r10_gardel_tooling_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        b_str,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn assert_nlogn_allocating(rep: &ScalingReport) -> BenchRes {
    report_line(rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio < HARD_LIMIT_RATIO,
        "{}: work_ratio {:.2}x exceeded hard cap {HARD_LIMIT_RATIO}x",
        rep.name,
        rep.work_ratio
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{}: work_ratio {:.2}x exceeded preferred ceiling {PREFERRED_RATIO}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{}: bytes_ratio {br:.2}x exceeded preferred ceiling {PREFERRED_RATIO}x",
            rep.name
        );
    }
    Ok(())
}

fn gen_compat_pair(n: usize) -> (String, String) {
    let mut old = String::with_capacity(n * 96);
    let mut new = String::with_capacity(n * 96);
    for i in 0..n {
        let _ = writeln!(
            old,
            "@foreign struct Pkt_{i} {{ a: u32, b: i64 }}\nfn_{i}(x: int[0..=10]) -> int[0..=100] | #err_{i} = x;"
        );
        let _ = writeln!(
            new,
            "@foreign struct Pkt_{i} {{ a: u32, b: i64 }}\nfn_{i}(x: int[0..=20]) -> int[0..=50] = x;"
        );
    }
    (old, new)
}

fn gen_export_unit(n: usize) -> String {
    let mut out = String::with_capacity(n * 96);
    for i in 0..n {
        let _ = writeln!(
            out,
            "struct Rec_{i} {{ a: i64, b: f64 }}\n@export(\"c\")\nfn_{i}(x: i64, y: i64) -> i64 = x + y;"
        );
    }
    out
}

fn gen_doc_trust_unit(n: usize) -> String {
    let mut out = String::with_capacity(n * 160);
    out.push_str("//! Scaling benchmark module for doc Trust-Boundary boxes.\n");
    out.push_str("@foreign(\"libm.so.6\", \"cos\")\nc_cos: (x: f64) -> f64;\n");
    for i in 0..n {
        if i % 3 == 0 {
            let _ = writeln!(
                out,
                "/// Constant-time function {i}.\n@cryptosafe\nfn_{i}(x: int[0..=100]) -> int[0..=100] = x;"
            );
        } else if i % 3 == 1 {
            let _ = writeln!(
                out,
                "/// Fallible foreign wrapper {i}.\nfn_{i}(x: int) -> int | #rangeErr = if c_cos(1.0) > 0.0 then x else #rangeErr;"
            );
        } else {
            let _ = writeln!(
                out,
                "/// Port writer {i}.\nfn_{i}(m: MainArgs, x: int) -> int {{ m.stdout <- \"ok\"; x }}"
            );
        }
    }
    out
}

#[test]
fn scale_diff_compat_1x_to_8x_over_declarations() -> BenchRes {
    let rep = check_scaling(
        "gardel_diff_compat_32_to_256",
        32,
        5,
        gen_compat_pair,
        |(old, new)| {
            let res = diff_compat_sources(
                black_box("old.zed"),
                black_box(old.as_str()),
                black_box("new.zed"),
                black_box(new.as_str()),
                SyntaxMode::DotAssign,
            );
            let json = res
                .as_ref()
                .map(render_compat_diff_json)
                .unwrap_or_default();
            keep(&json);
            black_box(json.len())
        },
    )?;
    assert_nlogn_allocating(&rep)
}

#[test]
fn scale_abi_bindings_c_and_python_1x_to_8x_over_declarations() -> BenchRes {
    let rep_c = check_scaling(
        "gardel_abi_bindings_c_16_to_128",
        16,
        5,
        gen_export_unit,
        |src| {
            let hdr = zedc::bench_emit_abi_bindings(
                black_box(src.as_str()),
                black_box("scale_abi"),
                black_box("c"),
            )
            .unwrap_or_default();
            keep(&hdr);
            black_box(hdr.len())
        },
    )?;
    assert_nlogn_allocating(&rep_c)?;

    let rep_py = check_scaling(
        "gardel_abi_bindings_python_16_to_128",
        16,
        5,
        gen_export_unit,
        |src| {
            let py = zedc::bench_emit_abi_bindings(
                black_box(src.as_str()),
                black_box("scale_abi"),
                black_box("python"),
            )
            .unwrap_or_default();
            keep(&py);
            black_box(py.len())
        },
    )?;
    assert_nlogn_allocating(&rep_py)
}

#[test]
fn scale_doc_trust_boundary_extract_html_and_markdown_1x_to_8x() -> BenchRes {
    let rep = check_scaling(
        "gardel_doc_trust_boundary_32_to_256",
        32,
        5,
        gen_doc_trust_unit,
        |src| {
            let dm = extract_doc_module_source(
                black_box("pkg"),
                black_box("tb"),
                black_box("tb.zed"),
                black_box(src.as_str()),
                DocSiteConfig::default(),
            );
            match dm {
                Ok(m) => {
                    let md = render_module_markdown(&m);
                    let mut html = String::with_capacity(m.items.len() * 128);
                    render_trust_boundary_html(&mut html, "module", &m.trust_boundary);
                    for it in &m.items {
                        render_trust_boundary_html(
                            &mut html,
                            &it.qualified_name,
                            &it.trust_boundary,
                        );
                    }
                    keep(&md);
                    keep(&html);
                    black_box(md.len() + html.len())
                }
                Err(_) => 0,
            }
        },
    )?;
    assert_nlogn_allocating(&rep)
}

#[test]
fn scale_compat_interval_subtype_o1_zero_alloc() -> BenchRes {
    let rep = check_scaling(
        "gardel_compat_subtype_o1_zero_alloc",
        64,
        5,
        |n| {
            let table: Vec<(CompatType, CompatType)> = (0..n)
                .map(|i| {
                    let lo = i as i128;
                    (
                        CompatType::IntRange {
                            lo: Some(lo),
                            hi: Some(lo + 10),
                            c_width: None,
                        },
                        CompatType::IntRange {
                            lo: Some(0),
                            hi: Some(lo + 100),
                            c_width: None,
                        },
                    )
                })
                .collect();
            table
        },
        |table| {
            let idx = black_box(table.len() / 2);
            let mut acc = 0u64;
            for _ in 0..4096 {
                let (ref a, ref b) = table[idx];
                acc = acc.wrapping_add(u64::from(compat_is_subtype(black_box(a), black_box(b))));
            }
            black_box(acc)
        },
    )?;
    report_line(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn negative_controls_work_limit_and_unexpected_allocation() -> BenchRes {
    // 1. Quadratic O(n^2) workload MUST fail with `BenchError::WorkLimitExceeded`.
    let quad_err = check_scaling(
        "gardel_neg_ctrl_quadratic",
        64,
        3,
        |n| vec![1u64; n],
        |xs| {
            let mut sum = 0u64;
            for &a in xs {
                for &b in xs {
                    sum = sum.wrapping_add(black_box(a).wrapping_mul(black_box(b)));
                }
            }
            black_box(sum)
        },
    );
    match quad_err {
        Err(BenchError::WorkLimitExceeded { .. }) => {}
        other => {
            return Err(format!(
                "expected BenchError::WorkLimitExceeded for quadratic control, got {other:?}"
            )
            .into());
        }
    }

    // 2. Heap allocation inside an ExpectZero benchmark MUST fail with `BenchError::UnexpectedAllocation`.
    let alloc_rep = check_scaling(
        "gardel_neg_ctrl_unexpected_alloc",
        32,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..black_box(n as u64)).collect();
            keep(&v);
            black_box(v.len())
        },
    )?;
    match alloc_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => Ok(()),
        other => Err(format!(
            "expected BenchError::UnexpectedAllocation for allocating control, got {other:?}"
        )
        .into()),
    }
}
