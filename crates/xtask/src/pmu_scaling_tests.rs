//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for `xtask` scanners.
//!
//! Run with hardware PMU enforcement:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test -p xtask pmu_scaling -- --test-threads=1 --nocapture`

use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, keep,
};

use crate::cov::meets_min_coverage;
use crate::cov_json::parse_llvm_cov_export;
use crate::gfm_highlight::convert_markdown_zed_blocks;
use crate::gfm_width::validate_markdown_zed_line_widths;
use crate::hygiene::find_forbidden_interior_mutability;
use crate::hygiene_docs::is_banned_model_token;
use crate::hygiene_prose::find_banned_prose;
use crate::lean_gate::compute_lean_baseline;
use crate::lean_gate_lex::strip_lean_comments_and_strings;
use crate::lean_gate_sha256::sha256_hex;
use crate::mathjax::{validate_markdown_mathjax, validate_tex_expr};

#[global_allocator]
static TEST_ALLOC: CountingAllocator = CountingAllocator;

fn log_report(rep: &ScalingReport) {
    let b = rep
        .bytes_ratio
        .map_or_else(|| "0/0".to_owned(), |r| format!("{r:.2}x"));
    println!(
        "[xtask_pmu_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        b,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn assert_linear(rep: &ScalingReport, bytes: BytesExpectation) {
    log_report(rep);
    rep.assert_bytes(bytes).unwrap();
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })
        .unwrap();
    assert!(rep.work_ratio < HARD_LIMIT_RATIO);
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{}: bytes {br:.2}x > {PREFERRED_RATIO}x",
            rep.name
        );
    }
}

fn gen_markdown_doc(n: usize) -> String {
    let mut s = String::with_capacity(n * 110);
    s.push_str("# Scaling Doc\n\n| Col A | Col B |\n| --- | --- |\n");
    for i in 0..n {
        let _ = writeln!(s, "| row_{i} | $x + {i} = y$ |");
    }
    s.push_str("\n```math\n\\sum_{i=1}^{n} i = \\frac{n(n+1)}{2}\n```\n");
    s
}

fn gen_lean_doc(n: usize) -> String {
    let mut s = String::with_capacity(n * 96);
    for i in 0..n {
        let _ = writeln!(
            s,
            "def f_{i} (x : Nat) : Nat := x + {i}\ntheorem t_{i} (x : Nat) : f_{i} x = x + {i} := rfl\n#print axioms t_{i}"
        );
    }
    s
}

fn gen_rust_src(n: usize) -> String {
    let mut s = String::with_capacity(n * 64);
    for i in 0..n {
        let _ = writeln!(
            s,
            "pub fn item_{i}(x: i64) -> i64 {{ x.wrapping_add({i}) }}"
        );
    }
    s
}

fn gen_gfm_zed_doc(n: usize) -> String {
    let mut s = String::with_capacity(n * 140);
    s.push_str("# Width Scaling\n\n<pre><code>");
    for i in 0..n {
        if i > 0 {
            s.push('\n');
        }
        let _ = write!(
            s,
            "<b>if</b> x_{i} &lt; 10 &amp;&amp; y &gt; 0 {{ <b>int</b> }} <i>// ok</i>"
        );
    }
    s.push_str("</code></pre>\n\n```zed\n");
    for i in 0..n {
        let _ = writeln!(s, "f_{i}(x: int) -> int = x + {i};");
    }
    s.push_str("```\n");
    s
}

fn gen_cov_json(n: usize) -> String {
    let mut s = String::with_capacity(n * 128);
    s.push_str("{\"data\":[{\"files\":[");
    for i in 0..n {
        if i > 0 {
            s.push(',');
        }
        let _ = write!(
            s,
            "{{\"filename\":\"crates/a/src/f_{i}.rs\",\"summary\":{{\"regions\":{{\"count\":20,\"covered\":20}},\"functions\":{{\"count\":4,\"covered\":4}},\"lines\":{{\"count\":15,\"covered\":15}}}}}}"
        );
    }
    s.push_str("]}]}");
    s
}

#[test]
fn xtask_pmu_scaling_linear_and_o1_scanners() {
    let rep_md = check_scaling("xtask_mathjax_linear", 64, 512, gen_markdown_doc, |md| {
        black_box(validate_markdown_mathjax("doc.md", black_box(md)).unwrap())
    })
    .unwrap();
    assert_linear(&rep_md, BytesExpectation::MustAllocate);

    let rep_lean = check_scaling("xtask_lean_gate_linear", 32, 256, gen_lean_doc, |src| {
        let b = compute_lean_baseline(black_box(src)).unwrap();
        keep(&b);
        b.theorem_count
    })
    .unwrap();
    assert_linear(&rep_lean, BytesExpectation::MustAllocate);

    let rep_hyg = check_scaling(
        "xtask_hygiene_linear_zero_alloc",
        128,
        1024,
        gen_rust_src,
        |src| black_box(find_forbidden_interior_mutability(black_box(src))),
    )
    .unwrap();
    assert_linear(&rep_hyg, BytesExpectation::ExpectZero);

    let rep_js = check_scaling("xtask_cov_json_linear", 64, 512, gen_cov_json, |js| {
        let v = parse_llvm_cov_export(black_box(js)).unwrap();
        keep(&v);
        v.len()
    })
    .unwrap();
    assert_linear(&rep_js, BytesExpectation::MustAllocate);

    let rep_width = check_scaling(
        "xtask_gfm_width_linear_zero_alloc",
        64,
        512,
        gen_gfm_zed_doc,
        |md| black_box(validate_markdown_zed_line_widths("doc.md", black_box(md)).unwrap()),
    )
    .unwrap();
    assert_linear(&rep_width, BytesExpectation::ExpectZero);

    let rep_o1 = check_scaling(
        "xtask_o1_predicates_zero_alloc",
        100,
        800,
        |n| n,
        |&_n| {
            let mut acc = 0usize;
            for k in 0..4000u64 {
                acc += usize::from(meets_min_coverage(black_box(19 + k % 2), 20));
                acc += usize::from(is_banned_model_token(black_box("ordinary_token")));
            }
            black_box(acc)
        },
    )
    .unwrap();
    log_report(&rep_o1);
    rep_o1.assert_bytes(BytesExpectation::ExpectZero).unwrap();
    rep_o1
        .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
        .unwrap();

    let rep_hl = check_scaling(
        "xtask_gfm_highlight_linear",
        64,
        512,
        gen_gfm_zed_doc,
        |md| {
            let (out, n) = convert_markdown_zed_blocks(black_box(md));
            keep(&out);
            n
        },
    )
    .unwrap();
    assert_linear(&rep_hl, BytesExpectation::MustAllocate);

    let rep_prose = check_scaling(
        "xtask_hygiene_prose_linear",
        128,
        1024,
        gen_rust_src,
        |src| black_box(find_banned_prose(black_box(src))),
    )
    .unwrap();
    assert_linear(&rep_prose, BytesExpectation::ExpectZero);

    let rep_lex = check_scaling("xtask_lean_gate_lex_linear", 64, 512, gen_lean_doc, |src| {
        let stripped = strip_lean_comments_and_strings(black_box(src)).unwrap();
        keep(&stripped);
        stripped.len()
    })
    .unwrap();
    assert_linear(&rep_lex, BytesExpectation::MustAllocate);

    let rep_sha = check_scaling(
        "xtask_lean_gate_sha256_linear",
        1024,
        8192,
        |n| vec![0x5Au8; n],
        |buf| {
            let hex = sha256_hex(black_box(buf.as_slice()));
            keep(&hex);
            hex.len()
        },
    )
    .unwrap();
    assert_linear(&rep_sha, BytesExpectation::MustAllocate);

    let rep_nested_tex = check_scaling(
        "xtask_mathjax_nested_text_linear",
        64,
        512,
        |n| format!("{}x{}", "\\text{".repeat(n), "}".repeat(n)),
        |expr| {
            validate_tex_expr("nested.md", 1, black_box(expr.as_str())).unwrap();
            black_box(expr.len())
        },
    )
    .unwrap();
    assert_linear(&rep_nested_tex, BytesExpectation::ExpectZero);
}

#[test]
fn xtask_pmu_scaling_negative_controls() {
    // 1. Quadratic growth must trip `WorkLimitExceeded`.
    let quad = check_scaling(
        "neg_quadratic",
        40,
        320,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    // 2. Unexpected heap allocation must fail `BytesExpectation::ExpectZero`.
    let alloc_rep = check_scaling(
        "neg_unexpected_alloc",
        256,
        2048,
        |n| n,
        |&n| {
            let v = vec![1u8; black_box(n)];
            keep(&v);
            v.len()
        },
    )
    .unwrap();
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 3. Linear work must fail `WorkExpectation::Sublinear { max_ratio: 1.5 }`.
    let lin_rep = check_scaling(
        "neg_sublinear_violation",
        2000,
        16000,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                s = s.wrapping_add(black_box(i));
            }
            black_box(s)
        },
    )
    .unwrap();
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));

    // 4. Zero-alloc closure must fail `BytesExpectation::MustAllocate`.
    assert!(
        lin_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
}

#[test]
fn xtask_cov_json_multibyte_utf8_scales_linearly_and_rejects_invalid_utf8() {
    let rep = check_scaling(
        "cov_json_multibyte_utf8",
        256,
        2048,
        |n| {
            let uni = "λé🦀".repeat(n);
            format!(
                "{{\"data\":[{{\"files\":[{{\"filename\":\"{uni}.rs\",\"summary\":{{\"regions\":{{\"covered\":95,\"count\":100}},\"functions\":{{\"covered\":19,\"count\":20}},\"lines\":{{\"covered\":95,\"count\":100}}}}}}]}}]}}"
            )
        },
        |json| {
            let m = parse_llvm_cov_export(black_box(json.as_str())).unwrap();
            black_box(m.len())
        },
    )
    .unwrap();
    assert_linear(&rep, BytesExpectation::MustAllocate);

    // Negative control: invalid UTF-8 inside JSON string fails closed cleanly.
    let bad = String::from_utf8_lossy(b"{\"a\":\"\xff\"}").into_owned();
    assert!(parse_llvm_cov_export(&bad).is_err());
}
