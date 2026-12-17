//! Pre-v0.0.1 audit: `>= 95.00%` unrounded R/F/L coverage closure, soundness
//! round-trip tests, and Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks +
//! fail-closed negative controls for `zed-syntax` (lexer, parser, canonical
//! formatter, PEG, and `struct ... grammar`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, assert_bytes_ratio, assert_work_expectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{AstArena, DeclId};
use zed_syntax::user_grammar::{CompiledUserGrammar, parse_user_grammar_spec};
use zed_syntax::{
    CompiledPeg, Keyword, check_modules_structurally_equal, format_module, format_module_canonical,
    lex_recovering, parse_module, parse_peg,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn parse_ok(src: &str) -> (AstArena, Vec<DeclId>, Interner) {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors on `{src}`: {:?}",
        parsed.errors
    );
    (parsed.arena, parsed.top_decls, interner)
}

fn parse_with_errors(src: &str) -> Vec<zed_syntax::SyntaxError> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    parsed.errors
}

fn assert_roundtrip_and_idempotent(src: &str) {
    let (a1, d1, i1) = parse_ok(src);
    let plain = format_module(&a1, &i1, &d1);
    let (a2, d2, i2) = parse_ok(&plain);
    assert!(
        check_modules_structurally_equal(&a1, &i1, &d1, &a2, &i2, &d2).is_ok(),
        "plain format drift:\norig:\n{src}\nplain:\n{plain}"
    );
    let canon1 = format_module_canonical(&a1, &i1, &d1);
    let (a3, d3, i3) = parse_ok(&canon1);
    assert!(
        check_modules_structurally_equal(&a1, &i1, &d1, &a3, &i3, &d3).is_ok(),
        "canon format drift:\norig:\n{src}\ncanon:\n{canon1}"
    );
    let canon2 = format_module_canonical(&a3, &i3, &d3);
    assert_eq!(
        canon1, canon2,
        "canon format not idempotent:\n{canon1}\n---\n{canon2}"
    );
}

#[test]
fn t01_display_bimap_and_body_brace_coverage_and_roundtrip() {
    assert_roundtrip_and_idempotent(
        "f() = { 1 <-> \"a\", 2 <-> \"b\" };\n\
         g() = { x = 1; { x <-> 2 } };\n\
         h(xs) = for x in xs { x };\n\
         type Bi = int <-> Utf8String;\n\
         type BiNested = (int | bool) <-> (Utf8String <-> int);\n\
         type DiffChain = A \\ B \\ C;\n",
    );

    // Mixed display literals trigger MixedDisplayEntries cleanly.
    for bad in [
        "f() = { 1, 2 <-> 3 }\n",
        "f() = { 1 -> 2, 3 <-> 4 }\n",
        "f() = { 1 <-> 2, 3 }\n",
        "f() = { 1 <-> 2, 3 -> 4 }\n",
    ] {
        let errs = parse_with_errors(bad);
        assert!(!errs.is_empty(), "expected mixed display error on `{bad}`");
    }

    // Body-position BiMap display triggers DisplayInBody cleanly.
    let errs = parse_with_errors("f() = if true { 1 <-> 2 } else { 3 }\n");
    assert!(
        !errs.is_empty(),
        "expected DisplayInBody on `{{ 1 <-> 2 }}`"
    );

    // Body-brace scanner branches: `then` inside `for` head, `as` remap, `BiArrow` after remap/for.
    assert_roundtrip_and_idempotent(
        "f(c, a, b) = if true { for x in if c then a else b { x } } else { [] };\n\
         g(m) = if true { m as k -> v into v -> k } else { m };\n\
         h(xs) = if true { for x in xs { { x <-> x } } } else { [] };\n",
    );

    // Unterminated / malformed record and block braces recover cleanly without panicking.
    for malformed in [
        "f() = { a: 1\n",
        "f() = { a b }\n",
        "f() = { a: 1, b c }\n",
        "f() = if true { x\n",
        "f() = if true 1 else { 2 }\n",
        "f() = { x = 1; ) }\n",
    ] {
        let errs = parse_with_errors(malformed);
        assert!(!errs.is_empty(), "expected recovery error on `{malformed}`");
    }
}

#[test]
fn t02_expr_primary_holes_par_opfuncs_where_match_and_interp_depth() {
    // Hole (`?`) and parallel boolean operator functions `(&&&)` / `(|||)` roundtrip cleanly.
    assert_roundtrip_and_idempotent(
        "f(xs) = (&&&)(true, false);\n\
         g(xs) = (|||)(false, true);\n\
         h() = ?;\n",
    );

    // `for ... where` and `for ... where match` error recovery paths.
    for bad in [
        "f(xs) = for x in xs where x + )\n",
        "f(xs) = for _ in xs where match { 1 -> 2 }\n",
        "f(xs, ys) = for x in xs, y in ys where match { 1 -> 2 }\n",
        "f(xs) = for x in xs where match x 1\n",
    ] {
        let errs = parse_with_errors(bad);
        assert!(!errs.is_empty(), "expected parse error on `{bad}`");
    }

    // Deeply nested string interpolation hits depth guard cleanly without stack overflow.
    let depth = 300usize;
    let mut deep = String::from("f() = ");
    for _ in 0..depth {
        deep.push_str("\"${");
    }
    deep.push('1');
    for _ in 0..depth {
        deep.push_str("}\"");
    }
    deep.push('\n');
    let errs = parse_with_errors(&deep);
    assert!(
        !errs.is_empty(),
        "expected depth guard error on 300-deep interpolation"
    );

    // Plain string inside an interpolation hole exercises saved_plan restore on empty segments.
    assert_roundtrip_and_idempotent("f() = \"a${\"plain\"}b${\"c${1}d\"}e\";\n");
}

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

fn build_zed_program(n: usize) -> String {
    let mut out = String::with_capacity(n * 48);
    for i in 0..n {
        out.push_str("f_");
        out.push_str(&i.to_string());
        out.push_str("(x: int) -> int = { y = x + ");
        out.push_str(&i.to_string());
        out.push_str("; y * 2 };\n");
    }
    out
}

fn build_struct_grammar_program(n: usize) -> String {
    let mut out = String::with_capacity(n * 64);
    for i in 0..n {
        out.push_str("struct Rec_");
        out.push_str(&i.to_string());
        out.push_str(" grammar { a: int \":\" b: int }\n");
    }
    out
}

#[test]
fn t03_pmu_lexer_1x_to_8x_linear() -> TestRes {
    let rep = check_scaling("cov95_lexer_1x_8x", 128, 3, build_zed_program, |src| {
        let mut interner = Interner::new();
        let res = lex_recovering(FileId(0), src, &mut interner);
        assert!(res.errors.is_empty());
        let _ = black_box(res.tokens.len());
    })?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn t04_pmu_parser_1x_to_8x_linear() -> TestRes {
    let rep = check_scaling("cov95_parser_1x_8x", 128, 3, build_zed_program, |src| {
        let mut interner = Interner::new();
        let res = parse_module(FileId(0), src, &mut interner);
        assert!(res.errors.is_empty());
        let _ = black_box(res.top_decls.len());
    })?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn t05_pmu_canon_formatter_1x_to_8x_linear() -> TestRes {
    let rep = check_scaling(
        "cov95_canon_fmt_1x_8x",
        128,
        3,
        |n| parse_ok(&build_zed_program(n)),
        |(arena, decls, interner)| {
            let out = format_module_canonical(arena, interner, decls);
            let _ = black_box(out.len());
        },
    )?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn t06_pmu_peg_1x_to_8x_linear() -> TestRes {
    let grammar = parse_peg("S = A*\nA = \"a\" \"a\" \"b\" | \"a\" \"a\" \"c\"\n")?;
    let peg = CompiledPeg::compile(&grammar)?;
    let rep = check_scaling(
        "cov95_peg_1x_8x",
        200,
        3,
        |n| "aabaac".repeat(n),
        |input| {
            let res = peg.parse("S", input);
            assert!(res.as_ref().is_ok_and(|r| r.full_match));
            let _ = black_box(res.is_ok());
        },
    )?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn t07_pmu_struct_grammar_1x_to_8x_linear() -> TestRes {
    let rep_parse = check_scaling(
        "cov95_struct_grammar_parse_1x_8x",
        64,
        3,
        build_struct_grammar_program,
        |src| {
            let mut interner = Interner::new();
            let res = parse_module(FileId(0), src, &mut interner);
            assert!(res.errors.is_empty(), "{:?}", res.errors);
            let _ = black_box(res.top_decls.len());
        },
    )?;
    eprintln!("{rep_parse:?}");
    assert_linear(&rep_parse, BytesExpectation::MustAllocate)?;

    let spec = parse_user_grammar_spec(
        "struct Pair grammar { \"k\" \"=\" v: int }\n\
         struct Doc grammar { \"[\" items: Pair* sep \",\" \"]\" }\n",
    )?;
    let compiled = CompiledUserGrammar::compile(&spec)?;
    let rep_exec = check_scaling(
        "cov95_user_grammar_exec_1x_8x",
        128,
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
            let ok = compiled.parse_text("Doc", input).is_ok();
            assert!(ok);
            let _ = black_box(ok);
        },
    )?;
    eprintln!("{rep_exec:?}");
    assert_linear(&rep_exec, BytesExpectation::MustAllocate)
}

#[test]
fn t08_pmu_o1_zero_alloc_and_fail_closed_negative_controls() -> TestRes {
    // O(1) zero-allocation check: keyword lookup.
    let rep_o1 = check_scaling(
        "cov95_o1_zero_alloc",
        1,
        3,
        |n| n,
        |&_n| {
            let mut acc = 0usize;
            for _ in 0..2_000 {
                acc = acc.wrapping_add(usize::from(black_box(Keyword::lookup("match").is_some())));
            }
            let _ = black_box(acc);
        },
    )?;
    eprintln!("{rep_o1:?}");
    assert_work_expectation(&rep_o1, WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    assert_bytes_ratio(&rep_o1, BytesExpectation::ExpectZero)?;

    // Fail-closed negative control 1: O(n^2) work must fail Linear bound.
    let quad = check_scaling(
        "cov95_neg_ctrl_quadratic",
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
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail closed with WorkLimitExceeded, got {quad:?}"
    );

    // Fail-closed negative control 2: unexpected allocation under ExpectZero must fail closed.
    let alloc_rep = check_scaling(
        "cov95_neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![1; n];
            let _ = black_box(v.len());
        },
    )?;
    assert!(
        matches!(
            assert_bytes_ratio(&alloc_rep, BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "unexpected allocation negative control must fail closed"
    );
    Ok(())
}
