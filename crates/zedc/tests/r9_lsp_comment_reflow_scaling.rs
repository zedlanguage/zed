//! Hardware-PMU `1x -> 8x` scaling and negative-control suite for `zedc lsp`
//! live comment reflow (`zed/reflowComment`), proving:
//! 1. `O(1)` scaling (`<= 1.5x` `RetiredInstructions` and bytes) in growing file
//!    size when reflowing a fixed top-of-file paragraph via open-document store;
//! 2. Linear `O(paragraph_bytes)` scaling (`<= 9.0x` preferred / `< 10.5x` cap,
//!    `MustAllocate`) in paragraph size;
//! 3. `O(1)` strictly zero-allocation (`ExpectZero`) rejection on non-comment
//!    code lines in a growing file;
//! 4. Negative controls proving every scaling and allocation check can fail.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_syntax::{CANON_LINE_WIDTH, SyntaxMode};
use zedc::{LspServer, bench_lsp_non_comment_reflow_check};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r9_lsp_comment_reflow_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn assert_linear(rep: &ScalingReport) -> BenchRes {
    log_report(rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep.name,
        rep.work_ratio
    );
    let br = rep.bytes_ratio.ok_or("missing bytes ratio")?;
    assert!(
        br <= PREFERRED_RATIO,
        "{} bytes {:.2}x > {PREFERRED_RATIO:.2}x",
        rep.name,
        br
    );
    Ok(())
}

fn build_file_with_top_comment(decls: usize) -> String {
    let mut s = String::with_capacity(decls * 36 + 256);
    s.push_str("/// Top comment paragraph line one\n/// short line two\n");
    for i in 0..decls {
        let _ = writeln!(s, "f_{i}(x: int) -> int = x + {i};");
    }
    s
}

fn build_large_comment_paragraph(lines: usize) -> String {
    let mut s = String::with_capacity(lines * 42 + 32);
    for i in 0..lines {
        let _ = writeln!(s, "/// paragraph word_{i} token_{i} item");
    }
    s.push_str("f(x: int) -> int = x;\n");
    s
}

fn setup_lsp_with_doc(uri: &str, text: &str) -> LspServer {
    let mut srv = LspServer::new(CANON_LINE_WIDTH, SyntaxMode::DotAssign);
    let open = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{uri:?},"text":{text:?}}}}}}}"#
    );
    let _ = srv.handle_message(&open);
    srv
}

#[test]
fn scaling_lsp_reflow_o1_in_file_size_and_linear_in_paragraph_size() -> BenchRes {
    // 1. O(1) in total file size (128 -> 1024 trailing decls): fixed top paragraph.
    let req_top = r#"{"jsonrpc":"2.0","id":1,"method":"zed/reflowComment","params":{"textDocument":{"uri":"file:///o1.zed"},"position":{"line":1,"character":10}}}"#;
    let rep_o1 = check_scaling(
        "lsp_reflow_fixed_top_paragraph_in_growing_file_128_to_1024",
        128,
        RUNS,
        |n| setup_lsp_with_doc("file:///o1.zed", &build_file_with_top_comment(n)),
        |srv| {
            let mut sum = 0usize;
            for _ in 0..32 {
                let resp = srv.handle_readonly_request(black_box(req_top));
                sum += resp.len();
            }
            black_box(sum)
        },
    )?;
    log_report(&rep_o1);
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::MustAllocate)?;
    let o1_br = rep_o1.bytes_ratio.ok_or("missing o1 bytes ratio")?;
    assert!(
        o1_br <= 1.5,
        "O(1) LSP file-size bytes ratio {o1_br:.2}x > 1.5x"
    );

    // 2. Linear `O(paragraph_bytes)` in paragraph size (64 -> 512 lines).
    let req_para = r#"{"jsonrpc":"2.0","id":2,"method":"zed/reflowComment","params":{"textDocument":{"uri":"file:///p.zed"},"position":{"line":10,"character":12}}}"#;
    let rep_para = check_scaling(
        "lsp_reflow_paragraph_size_64_to_512",
        64,
        RUNS,
        |n| setup_lsp_with_doc("file:///p.zed", &build_large_comment_paragraph(n)),
        |srv| {
            let resp = srv.handle_readonly_request(black_box(req_para));
            black_box(resp.len())
        },
    )?;
    assert_linear(&rep_para)
}

#[test]
fn scaling_lsp_non_comment_check_o1_zero_alloc() -> BenchRes {
    let rep_zero = check_scaling(
        "lsp_non_comment_check_o1_zero_alloc_128_to_1024",
        128,
        RUNS,
        build_file_with_top_comment,
        |src| {
            let mut hits = 0usize;
            for _ in 0..256 {
                if !bench_lsp_non_comment_reflow_check(
                    black_box(src.as_str()),
                    2,
                    4,
                    CANON_LINE_WIDTH,
                ) {
                    hits += 1;
                }
            }
            black_box(hits)
        },
    )?;
    log_report(&rep_zero);
    rep_zero.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_zero.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn scaling_negative_controls_prove_every_check_can_fail() -> BenchRes {
    let quad = check_scaling(
        "neg_lsp_quadratic",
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
        "neg_lsp_linear_as_sublinear",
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
        "neg_lsp_alloc_as_zero",
        64,
        RUNS,
        |n| n,
        |&n| (0..n as u64).map(black_box).collect::<Vec<u64>>(),
    )?;
    assert!(alloc.assert_bytes(BytesExpectation::ExpectZero).is_err());
    Ok(())
}
