//! Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls
//! for `zed-syntax` Slice A (`lex_recovering`, packrat `CompiledPeg::parse`,
//! `CompiledUserGrammar::parse_text` + `serialize_text`, iterative
//! `check_exprs_structurally_equal`, and `O(1)` zero-allocation `CharSet256`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, assert_bytes_ratio, assert_work_expectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_span::{FileId, Span};
use zed_syntax::ast::{AstArena as RichAstArena, BinOp as RichBinOp, Expr as RichExpr};
use zed_syntax::user_grammar::{
    CharClass, CharSet256, CompiledUserGrammar, parse_user_grammar_spec,
};
use zed_syntax::{CompiledPeg, check_exprs_structurally_equal, lex_recovering, parse_peg};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
type ExprPair = (
    RichAstArena,
    Interner,
    zed_syntax::ast::ExprId,
    RichAstArena,
    Interner,
    zed_syntax::ast::ExprId,
);

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    assert_work_expectation(rep, WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_bytes_ratio(rep, bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

fn build_zed_source(n: usize) -> String {
    let mut out = String::with_capacity(n * 32);
    for i in 0..n {
        out.push_str("v_");
        out.push_str(&i.to_string());
        out.push_str(" = 12345 + \"str_");
        out.push_str(&i.to_string());
        out.push_str("\";\n");
    }
    out
}

fn build_deep_expr_pair(n: usize) -> ExprPair {
    let syn = Span::synthetic();
    let mut a = RichAstArena::new();
    let mut b = RichAstArena::new();
    let mut ia = Interner::new();
    let mut ib = Interner::new();
    let s0a = ia.intern("0");
    let s0b = ib.intern("0");
    let s1a = ia.intern("1");
    let s1b = ib.intern("1");
    let mut ea = a.alloc_expr(RichExpr::Int(s0a), syn);
    let mut eb = b.alloc_expr(RichExpr::Int(s0b), syn);
    for _ in 0..n {
        let ra = a.alloc_expr(RichExpr::Int(s1a), syn);
        let rb = b.alloc_expr(RichExpr::Int(s1b), syn);
        ea = a.alloc_expr(
            RichExpr::Binary {
                op: RichBinOp::Add,
                lhs: ea,
                rhs: ra,
            },
            syn,
        );
        eb = b.alloc_expr(
            RichExpr::Binary {
                op: RichBinOp::Add,
                lhs: eb,
                rhs: rb,
            },
            syn,
        );
    }
    (a, ia, ea, b, ib, eb)
}

#[test]
fn t01_pmu_lex_recovering_scales_linearly_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "audit_lex_recovering_linear",
        400,
        3,
        build_zed_source,
        |src| {
            let mut interner = Interner::new();
            let lexed = lex_recovering(FileId(0), src, &mut interner);
            assert!(lexed.errors.is_empty());
            let _ = black_box(lexed.tokens.len());
        },
    )?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn t02_pmu_peg_packrat_backtracking_scales_linearly_1x_to_8x() -> TestRes {
    let peg = parse_peg("S = A*\nA = \"a\" \"a\" \"b\" | \"a\" \"a\" \"c\"\n")?;
    let compiled = CompiledPeg::compile(&peg)?;
    let rep = check_scaling(
        "audit_peg_packrat_linear",
        200,
        3,
        |n| "aac".repeat(n),
        |input| {
            let res = compiled.parse("S", input);
            assert!(res.is_ok(), "PEG parse failed: {res:?}");
            let Ok(res) = res else {
                return;
            };
            assert!(res.full_match);
            let _ = black_box(res.stats.cache_hits);
        },
    )?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn t03_pmu_user_grammar_text_roundtrip_scales_linearly_1x_to_8x() -> TestRes {
    let spec = parse_user_grammar_spec(
        r#"
        struct Pair grammar { "k" "=" v: int }
        struct Doc grammar { "[" items: Pair* sep "," "]" }
        "#,
    )?;
    let g = CompiledUserGrammar::compile(&spec)?;
    let rep = check_scaling(
        "audit_user_grammar_text_linear",
        200,
        3,
        |n| {
            let mut s = String::with_capacity(n * 8 + 2);
            s.push('[');
            for i in 0..n {
                if i > 0 {
                    s.push(',');
                }
                s.push_str("k=");
                s.push_str(&i.to_string());
            }
            s.push(']');
            s
        },
        |input| {
            let Ok(doc) = g.parse_text("Doc", input) else {
                return;
            };
            let Ok(out) = g.serialize_text(&doc) else {
                return;
            };
            let _ = black_box(out.len());
        },
    )?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn t04_pmu_ast_eq_iterative_scales_linearly_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "audit_ast_eq_linear",
        500,
        3,
        build_deep_expr_pair,
        |(a, ia, ea, b, ib, eb)| {
            let ok = check_exprs_structurally_equal(a, ia, *ea, b, ib, *eb).is_ok();
            assert!(ok);
            let _ = black_box(ok);
        },
    )?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn t05_pmu_charset256_intersects_is_o1_zero_alloc() -> TestRes {
    let alpha = CharSet256::from_char_class(CharClass::Alpha);
    let digit = CharSet256::from_char_class(CharClass::Digit);
    let alnum = CharSet256::from_char_class(CharClass::Alnum);
    let rep = check_scaling(
        "audit_charset256_o1_zero_alloc",
        1,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for _ in 0..4_000 {
                let a = black_box(alpha);
                let d = black_box(digit);
                let an = black_box(alnum);
                acc = acc
                    .wrapping_add(u64::from(a.intersects(d)))
                    .wrapping_add(u64::from(a.intersects(an)))
                    .wrapping_add(u64::from(an.may_match_utf8_lead_byte((n & 0x7f) as u8)));
            }
            let _ = black_box(acc);
        },
    )?;
    eprintln!("{rep:?}");
    assert_work_expectation(&rep, WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    assert_bytes_ratio(&rep, BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn t06_neg_ctrl_quadratic_fails_closed() -> TestRes {
    let res = check_scaling(
        "audit_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            let _ = black_box(acc);
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {res:?}"
    );
    Ok(())
}

#[test]
fn t07_neg_ctrl_unexpected_alloc_fails_closed() -> TestRes {
    let rep = check_scaling(
        "audit_neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(black_box).collect();
            let _ = black_box(v.len());
        },
    )?;
    eprintln!("{rep:?}");
    let err = assert_bytes_ratio(&rep, BytesExpectation::ExpectZero);
    assert!(
        matches!(err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {err:?}"
    );
    Ok(())
}
