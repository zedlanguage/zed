//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! Markdown-aware comment auto-wrap/unwrap (`reflow_comment_block`,
//! `format_source_canonical_with_mode`) and cursor-preserving LSP reflow
//! (`reflow_comment_at_cursor`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_span::FileId;
use zed_syntax::{
    CANON_LINE_WIDTH, SyntaxMode, format_source_canonical_with_mode, reflow_comment_at_cursor,
    reflow_comment_block,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;

fn assert_linear(rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[r9_fmt_comment_reflow_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.5 })?;
    assert!(rep.work_ratio < HARD_LIMIT_RATIO);
    if !cfg!(debug_assertions) {
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "{} work {:.2}x > preferred {:.1}x",
            rep.name,
            rep.work_ratio,
            PREFERRED_RATIO
        );
    }
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = rep.bytes_ratio.ok_or("missing bytes ratio")?;
    assert!(
        br <= PREFERRED_RATIO,
        "{} bytes {br:.2}x > preferred",
        rep.name
    );
    Ok(())
}

fn build_comment_bodies(n: usize) -> Vec<String> {
    let mut lines = Vec::with_capacity(n * 8);
    for i in 0..n {
        lines.push(format!(
            "Paragraph {i} with inline `code_{i}(a, b)` and math $x_{i} + 1$ and link [sym_{i}] that exceeds one hundred and ten columns so it must wrap cleanly."
        ));
        lines.push(format!("Ragged continuation {i} that unwraps cleanly."));
        lines.push(String::new());
        lines.push("```zed".to_owned());
        lines.push(format!("  f_{i}(x) = x + {i};"));
        lines.push("```".to_owned());
        lines.push(format!(
            "- [p_{i}]: bullet item description for entry {i} that wraps cleanly with hanging indent."
        ));
        lines.push(String::new());
    }
    lines
}

fn build_commented_module(n: usize) -> String {
    let mut out = String::with_capacity(n * 320 + 64);
    for i in 0..n {
        let _ = writeln!(out, "/// Documentation summary line one for f{i:04}");
        let _ = writeln!(out, "/// and ragged line two with `arg_{i}` and [f{i:04}].");
        let _ = writeln!(out, "///");
        let _ = writeln!(
            out,
            "/// - [x]: long parameter description for function f{i:04} that intentionally wraps past one hundred and ten columns."
        );
        let _ = writeln!(out, "f{i:04}(x: int) -> int {{");
        let _ = writeln!(
            out,
            "  // Indented inner comment line for f{i:04} that wraps cleanly accounting for the two-space block indentation inside the body."
        );
        let _ = writeln!(out, "  x + {i}");
        out.push_str("}\n\n");
    }
    out
}

fn build_large_paragraph_doc(n: usize) -> String {
    let mut out = String::with_capacity(n * 42 + 64);
    for i in 0..n {
        let _ = writeln!(out, "/// word_{i:04} alpha beta `span_{i}`");
    }
    out.push_str("f(x: int) -> int = x;\n");
    out
}

fn build_file_with_fixed_top_comment(n: usize) -> String {
    let mut out = String::with_capacity(n * 32 + 256);
    out.push_str("/// Top ragged line one\n/// and line two.\n");
    out.push_str("top(x: int) -> int = x;\n");
    for i in 0..n {
        let _ = writeln!(out, "g{i:04}(x: int) -> int = x + {i};");
    }
    out
}

#[test]
fn scaling_reflow_block_and_canon_fmt_linear_1x_to_8x() -> BenchRes {
    let rep_block = check_scaling(
        "reflow_comment_block_mixed_32_to_256",
        32,
        RUNS,
        build_comment_bodies,
        |owned| {
            let refs: Vec<&str> = owned.iter().map(String::as_str).collect();
            let lines = reflow_comment_block("///", black_box(&refs), 2, CANON_LINE_WIDTH);
            black_box(lines.len())
        },
    )?;
    assert_linear(&rep_block)?;

    let rep_canon = check_scaling(
        "canon_fmt_comment_reflow_24_to_192",
        24,
        RUNS,
        build_commented_module,
        |src| {
            let out = format_source_canonical_with_mode(
                FileId(0),
                black_box(src.as_str()),
                SyntaxMode::DotAssign,
            );
            black_box(out.map_or(0, |o| o.formatted.len()))
        },
    )?;
    assert_linear(&rep_canon)
}

#[test]
fn scaling_cursor_reflow_linear_paragraph_and_o1_file_isolation() -> BenchRes {
    let rep_para = check_scaling(
        "cursor_reflow_paragraph_64_to_512",
        64,
        RUNS,
        build_large_paragraph_doc,
        |src| {
            let ed = reflow_comment_at_cursor(black_box(src.as_str()), 10, 12, CANON_LINE_WIDTH);
            black_box(ed.map_or(0, |e| e.replacement.len()))
        },
    )?;
    assert_linear(&rep_para)?;

    // Cursor on line 0 of an `N`-decl file must stay `O(1)` in total file size.
    let rep_o1 = check_scaling(
        "cursor_reflow_top_paragraph_o1_in_file_size",
        128,
        RUNS,
        build_file_with_fixed_top_comment,
        |src| {
            let mut sum = 0usize;
            for _ in 0..32 {
                let ed = reflow_comment_at_cursor(black_box(src.as_str()), 1, 8, CANON_LINE_WIDTH);
                sum += ed.map_or(0, |e| e.new_cursor_col);
            }
            black_box(sum)
        },
    )?;
    eprintln!(
        "[r9_fmt_comment_reflow_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep_o1.name,
        rep_o1.metric,
        rep_o1.work_ratio,
        rep_o1.work_small,
        rep_o1.work_large,
        rep_o1.bytes_ratio,
        rep_o1.bytes_small,
        rep_o1.bytes_large,
    );
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::MustAllocate)?;
    let o1_br = rep_o1.bytes_ratio.ok_or("missing o1 bytes ratio")?;
    assert!(
        o1_br <= 1.5,
        "O(1) paragraph bytes ratio {o1_br:.2}x > 1.5x"
    );

    // Non-comment code line check must be `O(1)` and strictly zero-alloc (`ExpectZero`).
    let rep_zero = check_scaling(
        "cursor_reflow_non_comment_zero_alloc",
        128,
        RUNS,
        build_file_with_fixed_top_comment,
        |src| {
            let mut none_cnt = 0usize;
            for _ in 0..256 {
                if reflow_comment_at_cursor(black_box(src.as_str()), 2, 4, CANON_LINE_WIDTH)
                    .is_none()
                {
                    none_cnt += 1;
                }
            }
            black_box(none_cnt)
        },
    )?;
    rep_zero.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_zero.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn scaling_negative_controls_prove_every_check_can_fail() -> BenchRes {
    let quad = check_scaling(
        "neg_reflow_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let lin = check_scaling(
        "neg_reflow_linear_as_sublinear",
        1_024,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add(black_box(i as u64));
            }
            black_box(acc)
        },
    )?;
    assert!(
        lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    assert!(lin.assert_bytes(BytesExpectation::MustAllocate).is_err());

    let alloc = check_scaling(
        "neg_reflow_alloc_as_zero",
        64,
        RUNS,
        |n| n,
        |&n| (0..n as u64).map(black_box).collect::<Vec<u64>>(),
    )?;
    assert!(alloc.assert_bytes(BytesExpectation::ExpectZero).is_err());
    Ok(())
}

fn build_adversarial_unclosed_spans(n: usize) -> String {
    let mut s = String::with_capacity(n * 16);
    for _ in 0..n {
        s.push_str("[[[ ");
    }
    for _ in 0..n {
        s.push_str("[a]( ");
    }
    // Distinct-length unmatched backtick runs bounded by `n` total tick bytes.
    let (mut emitted, mut run_len) = (0usize, 3usize);
    while emitted + run_len <= n {
        for _ in 0..run_len {
            s.push('`');
        }
        s.push(' ');
        emitted += run_len;
        run_len += 1;
    }
    // Nested matched long `[...]` with trailing space (exercises O(1) `next_ws`).
    for _ in 0..32 {
        s.push('[');
    }
    for _ in 0..n {
        s.push('a');
    }
    s.push_str(" x");
    for _ in 0..32 {
        s.push(']');
    }
    s
}

#[test]
fn scaling_adversarial_unclosed_inline_spans_linear_1x_to_8x() -> BenchRes {
    let rep = check_scaling(
        "adversarial_unclosed_inline_spans_128_to_1024",
        128,
        RUNS,
        build_adversarial_unclosed_spans,
        |body| {
            let lines = reflow_comment_block("///", &[black_box(body.as_str())], 0, 110);
            black_box(lines.len())
        },
    )?;
    assert_linear(&rep)
}
