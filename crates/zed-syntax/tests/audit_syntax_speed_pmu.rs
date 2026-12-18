//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks, fail-closed negative
//! controls, packed-import canonical idempotence, and coverage exercises for
//! `zed-syntax` lexer, parser, and canonical packed-import formatter.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, assert_bytes_ratio, assert_work_expectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::SyntaxMode;
use zed_syntax::ast::{AstArena, DeclId};
use zed_syntax::format::{
    CanonicalFormatError, DocArena, format_module_canonical, format_module_with_mode,
    format_source_canonical, verify_formatted_ast_equality,
};
use zed_syntax::lexer::lex_recovering;
use zed_syntax::parser::{parse_module, parse_module_with_mode};
use zed_syntax::token::Keyword;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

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

fn build_packed_import_module(n: usize) -> String {
    let mut out = String::with_capacity(n * 140);
    let imports = (n / 4).max(4);
    for i in 0..imports {
        out.push_str("import pkg.mod_");
        out.push_str(&i.to_string());
        out.push_str(";\n\n");
    }
    for i in 0..n {
        out.push_str("/// Computes step ");
        out.push_str(&i.to_string());
        out.push_str(" with arithmetic and tuple packing.\n");
        out.push_str("f_");
        out.push_str(&i.to_string());
        out.push_str("(x: int, y: int) -> int = {\n");
        out.push_str("  a = x + y * 3; // trailing note\n");
        out.push_str("  b = if a > 10 { a - 1 } else { a + 2 };\n");
        out.push_str("  return b;\n");
        out.push_str("};\n\n");
    }
    out
}

fn build_parsed_module(n: usize) -> (AstArena, Interner, Vec<DeclId>) {
    let src = build_packed_import_module(n);
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    (parsed.arena, interner, parsed.top_decls)
}

fn build_formatted_pair(n: usize) -> (String, String) {
    let src = build_packed_import_module(n);
    let res = format_source_canonical(FileId(0), &src);
    assert!(res.is_ok(), "setup canonical format failed: {res:?}");
    let formatted = res.map_or_else(|_| String::new(), |o| o.formatted);
    (src, formatted)
}

#[test]
fn t01_pmu_lex_recovering_mixed_program_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "speed_lex_mixed_program",
        100,
        3,
        build_packed_import_module,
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
fn t02_pmu_parse_module_packed_imports_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "speed_parse_module_packed",
        80,
        3,
        build_packed_import_module,
        |src| {
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), src, &mut interner);
            assert!(parsed.errors.is_empty());
            let _ = black_box(parsed.top_decls.len());
        },
    )?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn t03_pmu_format_source_canonical_packed_imports_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "speed_format_source_canonical",
        40,
        3,
        build_packed_import_module,
        |src| {
            let res = format_source_canonical(FileId(0), src);
            assert!(res.is_ok());
            if let Ok(out) = res {
                let _ = black_box(out.formatted.len());
            }
        },
    )?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn t04_pmu_format_module_canonical_doc_render_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "speed_format_module_canonical",
        60,
        3,
        build_parsed_module,
        |(arena, interner, decls)| {
            let rendered = format_module_canonical(arena, interner, decls);
            let _ = black_box(rendered.len());
        },
    )?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn t05_pmu_verify_formatted_ast_equality_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "speed_verify_formatted_ast_eq",
        40,
        3,
        build_formatted_pair,
        |(orig, formatted)| {
            let res = verify_formatted_ast_equality(FileId(0), orig, formatted);
            assert!(res.is_ok());
            let _ = black_box(res.is_ok());
        },
    )?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn t06_pmu_o1_zero_alloc_keyword_and_doc_singletons() -> TestRes {
    let rep = check_scaling(
        "speed_o1_zero_alloc_lookups",
        100,
        3,
        |n| {
            let mut words = Vec::with_capacity(n);
            for i in 0..n {
                words.push(if i % 3 == 0 {
                    "import"
                } else if i % 3 == 1 {
                    "return"
                } else {
                    "not_a_keyword_ident"
                });
            }
            (words, DocArena::new())
        },
        |(words, docs)| {
            let mut acc = 0u64;
            for step in 0..512usize {
                let w = words[step % words.len()];
                if Keyword::lookup(w).is_some() {
                    acc = acc.wrapping_add(1);
                }
                acc = acc.wrapping_add(u64::from(docs.empty() != docs.line()));
                acc = acc.wrapping_add(u64::from(docs.soft_line() != docs.hard_line()));
                acc = acc.wrapping_add(u64::from(docs.hard_line() != docs.blank_line()));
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
fn t07_negative_control_quadratic_rejected() -> TestRes {
    let res = check_scaling(
        "neg_ctrl_quadratic_rejected",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            let _ = black_box(acc);
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded for quadratic workload, got: {res:?}"
    );
    Ok(())
}

#[test]
fn t08_negative_control_bytes_expectation_rejected() -> TestRes {
    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        32,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u8> = vec![1u8; n * 32];
            let _ = black_box(buf.len());
        },
    )?;
    let zero_err = assert_bytes_ratio(&alloc_rep, BytesExpectation::ExpectZero)
        .err()
        .ok_or("expected allocating closure to fail ExpectZero")?;
    assert!(
        matches!(zero_err, BenchError::UnexpectedAllocation { .. }),
        "unexpected error variant: {zero_err:?}"
    );

    let zero_rep = check_scaling(
        "neg_ctrl_missing_alloc",
        32,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                acc = acc.wrapping_add(i);
            }
            let _ = black_box(acc);
        },
    )?;
    let must_err = assert_bytes_ratio(&zero_rep, BytesExpectation::MustAllocate)
        .err()
        .ok_or("expected zero-alloc closure to fail MustAllocate")?;
    assert!(
        matches!(must_err, BenchError::UnexpectedZeroBytes { .. }),
        "unexpected error variant: {must_err:?}"
    );
    Ok(())
}

#[test]
fn t09_packed_imports_idempotence_and_error_paths() -> TestRes {
    let src = "\
// Header comment
import alpha.one;

import beta.two;


import gamma.three;
/// Function doc
add(a: int, b: int) -> int = {
  return a + b; // trailing
};
";
    let first = format_source_canonical(FileId(0), src)?;
    assert!(first.changed);
    assert!(
        first.formatted.contains(
            "import alpha.one;\nimport beta.two;\nimport gamma.three;\n\n/// Function doc"
        ),
        "consecutive top-level imports must be packed:\n{}",
        first.formatted
    );
    let second = format_source_canonical(FileId(1), &first.formatted)?;
    assert!(!second.changed);
    assert_eq!(first.formatted, second.formatted);
    verify_formatted_ast_equality(FileId(2), src, &first.formatted)?;

    // Error paths for verify_formatted_ast_equality & format_source_canonical:
    let lex_err = format_source_canonical(FileId(3), "f() = \"unterminated");
    assert!(matches!(lex_err, Err(CanonicalFormatError::ParseFailed(_))));

    let parse_err = format_source_canonical(FileId(4), "f( = ;");
    assert!(matches!(
        parse_err,
        Err(CanonicalFormatError::ParseFailed(_))
    ));

    let bad_orig = verify_formatted_ast_equality(FileId(5), "f( = ;", "f() = 1;");
    assert!(matches!(
        bad_orig,
        Err(CanonicalFormatError::ParseFailed(_))
    ));

    let bad_fmt = verify_formatted_ast_equality(FileId(6), "f() = 1;", "f( = ;");
    assert!(matches!(
        bad_fmt,
        Err(CanonicalFormatError::ReparseFailed { .. })
    ));

    let mismatch = verify_formatted_ast_equality(FileId(7), "f() = 1;", "f() = 2;");
    assert!(matches!(
        mismatch,
        Err(CanonicalFormatError::AstMismatch { .. })
    ));

    let relocated =
        verify_formatted_ast_equality(FileId(8), "// c1\nf() = 1;\n", "f() = 1;\n// c1\n");
    assert!(matches!(
        relocated,
        Err(CanonicalFormatError::CommentRelocated { .. })
    ));
    Ok(())
}

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths = Vec::new();
    for entry in entries.flatten() {
        paths.push(entry.path());
    }
    paths.sort();
    for p in paths {
        if p.is_dir() {
            collect_zed_files(&p, out);
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(p);
        }
    }
}

#[test]
fn t10_all_zed_repo_files_canon_idempotence() -> TestRes {
    let zed_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed");
    let mut files = Vec::new();
    collect_zed_files(&zed_dir, &mut files);
    assert!(
        files.len() >= 5900,
        "expected >= 5900 .zed files under zed/, found {}",
        files.len()
    );
    let full_corpus =
        cfg!(not(debug_assertions)) || std::env::var("ZED_SYNTAX_FULL_CORPUS").is_ok();
    let stride = if full_corpus { 1 } else { 16 };
    let mut checked = 0usize;
    let mut skipped_parse_err = 0usize;
    for (idx, path) in files.iter().enumerate().step_by(stride) {
        let src = fs::read_to_string(path)?;
        let fid = FileId(u32::try_from(idx).unwrap_or(u32::MAX));
        match format_source_canonical(fid, &src) {
            Ok(pass1) => {
                let pass2 = format_source_canonical(fid, &pass1.formatted)?;
                if pass1.formatted != pass2.formatted {
                    return Err(
                        format!("canon(canon(x)) != canon(x) for {}", path.display()).into(),
                    );
                }
                checked += 1;
            }
            Err(CanonicalFormatError::ParseFailed(_)) => {
                skipped_parse_err += 1;
            }
            Err(other) => {
                return Err(
                    format!("canonical format failed for {}: {other}", path.display()).into(),
                );
            }
        }
    }
    eprintln!(
        "all_zed_repo_files_canon_idempotence: total={} checked={} skipped_parse_err={}",
        files.len(),
        checked,
        skipped_parse_err
    );
    let min_checked = if full_corpus { 5000 } else { 300 };
    assert!(
        checked > min_checked,
        "expected > {min_checked} valid .zed files, got {checked}"
    );
    Ok(())
}

#[test]
fn t11_doc_render_and_format_edge_coverage() -> TestRes {
    let mut a = DocArena::new();
    let hl = a.hard_line();
    let ln = a.line();
    let emp = a.empty();
    let lam = a.text("λ");
    let empty_txt = a.text("");
    let c32 = a.concat(&[hl, lam, empty_txt]);
    let i32_doc = a.nest(32, c32);
    let tz = a.text("z");
    let c36 = a.concat(&[hl, tz]);
    let i36_doc = a.nest(36, c36);

    let taa = a.text("aa");
    let tbb = a.text("bb");
    let tcc = a.text("cc");
    let ic = a.concat(&[taa, ln, tbb]);
    let inner = a.group(ic);
    let fc = a.concat(&[inner, tcc]);
    let flat_fit = a.group(fc);

    let t1 = a.text("12345");
    let t2 = a.text("67890");
    let t3 = a.text("tail");
    let bc1 = a.concat(&[t1, ln, t2]);
    let bg1 = a.group(bc1);
    let bc2 = a.concat(&[bg1, t3]);
    let flat_brk = a.group(bc2);

    let rf = a.comment_reflow("//", "short comment");
    let ec = a.concat(&[emp, rf]);
    let empty_and_reflow = a.group(ec);

    let root = a.concat(&[
        i32_doc,
        i36_doc,
        hl,
        flat_fit,
        hl,
        flat_brk,
        hl,
        empty_and_reflow,
    ]);
    let rendered = a.render(root, 12);
    assert!(rendered.contains("                                λ"));
    assert!(rendered.contains("                                    z"));

    let src = concat!(
        "f(@erased n: T(k: int)) -> int = {\n",
        "    x = a.b.c;\n",
        "    g = (y: int = 1) -> y;\n",
        "    g(x: x, ...)\n",
        "};\n",
    );
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(99), src, &mut interner, SyntaxMode::DotAssign);
    assert!(parsed.errors.is_empty(), "errors: {:?}", parsed.errors);
    let out = format_module_with_mode(
        &parsed.arena,
        &interner,
        &parsed.top_decls,
        SyntaxMode::DotAssign,
    );
    assert!(out.contains("a.b.c") && out.contains("@erased "));
    Ok(())
}
