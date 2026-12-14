//! Regression tests and `zed-benchkit` `1x -> 8x` scaling verification for:
//! 1. LSP semantic tokens UTF-16 `delta_start` and `length` on multibyte UTF-8
//!    (`crates/zed-driver/src/lsp_session/tokens.rs`);
//! 2. `CanonFmt` postfix chain comment draining linear scaling (`1x -> 8x`);
//! 3. `LspWorkspaceSession::semantic_tokens` UTF-16 linear scaling (`1x -> 8x`);
//! 4. Explicit `zed-benchkit` negative controls (`WorkLimitExceeded` and
//!    `UnexpectedAllocation`).

#![forbid(unsafe_code)]

use std::error::Error;
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_driver::{LspSessionConfig, LspWorkspaceSession, SemanticTokenEntry};
use zed_span::FileId;
use zed_syntax::{SyntaxMode, format_source_canonical_with_mode};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn decode_abs_tokens(tokens: &[SemanticTokenEntry]) -> Vec<(u32, u32, u32, u32)> {
    let mut out = Vec::with_capacity(tokens.len());
    let mut line = 0u32;
    let mut start = 0u32;
    for t in tokens {
        if t.delta_line > 0 {
            line += t.delta_line;
            start = t.delta_start;
        } else {
            start += t.delta_start;
        }
        out.push((line, start, t.length, t.token_type));
    }
    out
}

#[test]
fn semantic_tokens_use_utf16_columns_and_lengths_on_multibyte_lines() -> TestRes {
    let src = "struct Box { v: int }\n@pure demo(b: Box) -> int | #err {\n    let a = \"🚀\"; let x: int = 1;\n    let b2 = \"café\"; let y: int = 2;\n    _ = (a, b2);\n    if b.v > 0 { x + y } else { #err }\n}\n";
    let cfg = LspSessionConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..LspSessionConfig::default()
    };
    let mut session = LspWorkspaceSession::new(cfg);
    session.open_unit("file:///utf16_tokens.zed", src, &[])?;
    let tokens = session.semantic_tokens("file:///utf16_tokens.zed");
    let abs = decode_abs_tokens(&tokens);

    let line1 = src.lines().nth(2).ok_or("missing line 1")?;
    let x_byte = line1.find("x: int").ok_or("missing x on line 1")?;
    let expected_x_utf16 = line1[..x_byte].encode_utf16().count() as u32;
    let expected_x_scalar = line1[..x_byte].chars().count() as u32;
    assert_eq!(
        expected_x_utf16,
        expected_x_scalar + 1,
        "emoji adds 1 UTF-16 unit"
    );

    assert!(
        abs.iter()
            .any(|&(ln, col, len, _)| ln == 2 && col == expected_x_utf16 && len == 1),
        "expected token `x` at line 1 UTF-16 col {expected_x_utf16}, got: {abs:?}"
    );
    assert!(
        !abs.iter()
            .any(|&(ln, col, len, _)| ln == 2 && col == expected_x_scalar && len == 1),
        "must not emit scalar col {expected_x_scalar} for `x`: {abs:?}"
    );

    let line2 = src.lines().nth(3).ok_or("missing line 2")?;
    let y_byte = line2.find("y: int").ok_or("missing y on line 2")?;
    let expected_y_utf16 = line2[..y_byte].encode_utf16().count() as u32;
    assert!(
        abs.iter()
            .any(|&(ln, col, len, _)| ln == 3 && col == expected_y_utf16 && len == 1),
        "expected token `y` at line 3 UTF-16 col {expected_y_utf16}, got: {abs:?}"
    );
    session.open_unit("file:///empty.zed", "", &[])?;
    assert!(session.semantic_tokens("file:///empty.zed").is_empty());
    Ok(())
}

fn build_postfix_comment_module(n_chains: usize) -> String {
    let mut s = String::with_capacity(n_chains * 96 + 128);
    s.push_str("struct S { v: int }\nS.inc() -> S = this;\n");
    s.push_str("run_chains(x: S) -> int {\n    .s0 = 0;\n");
    for i in 0..n_chains {
        let next = i + 1;
        s.push_str(&format!(
            "    .s{next} = s{i} + x // c{i}\n        .inc() // d{i}\n        .v;\n"
        ));
    }
    s.push_str(&format!("    s{n_chains}\n}}\n"));
    s
}

fn build_utf16_tokens_module(n_stmts: usize) -> String {
    let mut s = String::with_capacity(n_stmts * 72 + 128);
    s.push_str("utf16_many() -> int {\n    let t0 = 0;\n");
    for i in 0..n_stmts {
        let next = i + 1;
        s.push_str(&format!(
            "    let s{i} = \"🚀café\"; let v{i}: int = {i}; _ = s{i}; let t{next} = t{i} + v{i};\n"
        ));
    }
    s.push_str(&format!("    t{n_stmts}\n}}\n"));
    s
}

fn assert_linear(rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[stdlib_tooling_audit_lsp] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio < HARD_LIMIT_RATIO,
        "{}: work {:.2}x >= {HARD_LIMIT_RATIO}",
        rep.name,
        rep.work_ratio
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{}: work {:.2}x > preferred {PREFERRED_RATIO}",
        rep.name,
        rep.work_ratio
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn scaling_canon_fmt_postfix_comments_linear_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "canon_fmt_postfix_comments_1x_8x",
        24,
        5,
        build_postfix_comment_module,
        |src| {
            let out = format_source_canonical_with_mode(FileId(0), src, SyntaxMode::DotAssign);
            assert!(out.is_ok(), "format failed: {out:?}");
            black_box(out.map_or(0, |o| o.formatted.len()))
        },
    )?;
    assert_linear(&rep)
}

#[test]
fn scaling_semantic_tokens_utf16_linear_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "semantic_tokens_utf16_1x_8x",
        20,
        5,
        |n| {
            let src = build_utf16_tokens_module(n);
            let cfg = LspSessionConfig {
                syntax_mode: SyntaxMode::DotAssign,
                ..LspSessionConfig::default()
            };
            let mut sess = LspWorkspaceSession::new(cfg);
            let opened = sess.open_unit("file:///tok.zed", &src, &[]);
            assert!(opened.is_ok(), "open_unit failed: {opened:?}");
            sess
        },
        |sess| {
            let toks = sess.semantic_tokens("file:///tok.zed");
            black_box(toks.len())
        },
    )?;
    assert_linear(&rep)
}

#[test]
fn scaling_negative_controls_catch_superlinear_and_allocation() -> TestRes {
    let quad_res = check_scaling(
        "neg_ctrl_quadratic",
        128,
        3,
        |n| n as u64,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {quad_res:?}"
    );

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![1; n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
