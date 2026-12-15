//! Exhaustive formatter round-trip idempotency, AST preservation, comment preservation,
//! and adversarial edge-case audit across the entire `zed/` tree.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::SyntaxMode;
use zed_syntax::check_modules_structurally_equal_with_mode;
use zed_syntax::format::{format_module_with_mode, format_source_canonical_with_mode};
use zed_syntax::parser::parse_module_with_mode;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
    paths.sort();
    for p in paths {
        if p.is_dir() {
            collect_zed_files(&p, out);
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(p);
        }
    }
}

fn count_comment_lines(src: &str) -> usize {
    src.lines()
        .filter(|l| {
            let t = l.trim_start();
            t.starts_with("//") || t.starts_with("/*")
        })
        .count()
}

fn assert_canon_and_std_roundtrip(
    name: &str,
    src: &str,
    mode: SyntaxMode,
) -> Result<String, String> {
    let fmt1 = format_source_canonical_with_mode(FileId(0), src, mode)
        .map_err(|e| format!("[{name}] ({mode:?}) canon pass 1 failed: {e:?}\nSRC:\n{src}"))?;
    let fmt2 =
        format_source_canonical_with_mode(FileId(1), &fmt1.formatted, mode).map_err(|e| {
            format!(
                "[{name}] ({mode:?}) canon pass 2 failed: {e}\nFMT1:\n{}",
                fmt1.formatted
            )
        })?;
    assert_eq!(
        fmt1.formatted, fmt2.formatted,
        "[{name}] ({mode:?}) canon formatter NOT idempotent!\n--- FMT1 ---\n{}\n--- FMT2 ---\n{}",
        fmt1.formatted, fmt2.formatted
    );

    let mut int1 = Interner::new();
    let out1 = parse_module_with_mode(FileId(0), src, &mut int1, mode);
    assert!(
        out1.errors.is_empty(),
        "[{name}] ({mode:?}) parse1 errors: {:?}",
        out1.errors
    );
    let std1 = format_module_with_mode(&out1.arena, &int1, &out1.top_decls, mode);
    let mut int2 = Interner::new();
    let out2 = parse_module_with_mode(FileId(2), &std1, &mut int2, mode);
    assert!(
        out2.errors.is_empty(),
        "[{name}] ({mode:?}) std reparse errors: {:?}\nSTD1:\n{std1}",
        out2.errors
    );
    check_modules_structurally_equal_with_mode(
        &out1.arena,
        &int1,
        &out1.top_decls,
        &out2.arena,
        &int2,
        &out2.top_decls,
        mode,
    )
    .map_err(|m| format!("[{name}] ({mode:?}) std AST mismatch: {m}\nSTD1:\n{std1}"))?;
    let std2 = format_module_with_mode(&out2.arena, &int2, &out2.top_decls, mode);
    assert_eq!(
        std1, std2,
        "[{name}] ({mode:?}) std formatter NOT idempotent!\n--- STD1 ---\n{std1}\n--- STD2 ---\n{std2}"
    );
    Ok(fmt1.formatted)
}

#[test]
fn exhaustive_zed_tree_canon_fmt_idempotency_and_ast_preservation() {
    let root = repo_root();
    let zed_dir = root.join("zed");
    let mut files = Vec::new();
    collect_zed_files(&zed_dir, &mut files);
    assert!(
        files.len() > 500,
        "expected >500 .zed files, found {}",
        files.len()
    );

    let mut parsed_dot = 0usize;
    let mut parsed_legacy_only: Vec<String> = Vec::new();
    let mut parse_rejected: Vec<String> = Vec::new();
    let mut canon_errors: Vec<String> = Vec::new();
    let mut idempotency_failures: Vec<String> = Vec::new();
    let mut std_fmt_failures: Vec<String> = Vec::new();
    let mut over_110_files: Vec<(String, usize, usize)> = Vec::new();
    let mut dir_counts: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    let mut comment_drop_suspects: Vec<(String, usize, usize)> = Vec::new();

    for path in &files {
        let rel = path
            .strip_prefix(&root)
            .unwrap_or(path)
            .to_string_lossy()
            .into_owned();
        let top_dir = rel.split('/').take(2).collect::<Vec<_>>().join("/");
        let Ok(src) = fs::read_to_string(path) else {
            continue;
        };

        let mut interner = Interner::new();
        let dot_out = parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
        let (mode, parsed_out) = if dot_out.errors.is_empty() {
            parsed_dot += 1;
            (SyntaxMode::DotAssign, dot_out)
        } else {
            let mut leg_interner = Interner::new();
            let leg_out =
                parse_module_with_mode(FileId(0), &src, &mut leg_interner, SyntaxMode::Legacy);
            if leg_out.errors.is_empty() {
                parsed_legacy_only.push(rel.clone());
                interner = leg_interner;
                (SyntaxMode::Legacy, leg_out)
            } else {
                parse_rejected.push(rel.clone());
                let e = dir_counts.entry(top_dir).or_insert((0, 0));
                e.1 += 1;
                continue;
            }
        };
        let e = dir_counts.entry(top_dir).or_insert((0, 0));
        e.0 += 1;

        let fmt1 = match format_source_canonical_with_mode(FileId(0), &src, mode) {
            Ok(out) => out,
            Err(err) => {
                canon_errors.push(format!("{rel} ({mode:?}): {err}"));
                continue;
            }
        };

        match format_source_canonical_with_mode(FileId(1), &fmt1.formatted, mode) {
            Ok(fmt2) => {
                if fmt2.formatted != fmt1.formatted {
                    idempotency_failures.push(format!("{rel} ({mode:?})"));
                }
            }
            Err(err) => {
                idempotency_failures.push(format!("{rel} ({mode:?}) pass2 err: {err}"));
            }
        }

        let std1 =
            format_module_with_mode(&parsed_out.arena, &interner, &parsed_out.top_decls, mode);
        let mut std_int = Interner::new();
        let std_parsed = parse_module_with_mode(FileId(2), &std1, &mut std_int, mode);
        if !std_parsed.errors.is_empty() {
            std_fmt_failures.push(format!(
                "{rel} ({mode:?}) std reparse err: {:?}",
                std_parsed.errors
            ));
        } else if let Err(m) = check_modules_structurally_equal_with_mode(
            &parsed_out.arena,
            &interner,
            &parsed_out.top_decls,
            &std_parsed.arena,
            &std_int,
            &std_parsed.top_decls,
            mode,
        ) {
            std_fmt_failures.push(format!("{rel} ({mode:?}) std AST mismatch: {m}"));
        } else {
            let std2 =
                format_module_with_mode(&std_parsed.arena, &std_int, &std_parsed.top_decls, mode);
            if std2 != std1 {
                std_fmt_failures.push(format!("{rel} ({mode:?}) std non-idempotent"));
            }
        }

        let mut max_col = 0usize;
        let mut over_lines = 0usize;
        for line in fmt1.formatted.lines() {
            let cols = line.chars().count();
            if cols > max_col {
                max_col = cols;
            }
            if cols > 110 {
                over_lines += 1;
            }
        }
        if over_lines > 0 {
            over_110_files.push((rel.clone(), max_col, over_lines));
        }

        let c_before = count_comment_lines(&src);
        let c_after = count_comment_lines(&fmt1.formatted);
        if c_before > 0 && c_after == 0 {
            comment_drop_suspects.push((rel.clone(), c_before, c_after));
        }
    }

    println!("=== EXHAUSTIVE ZED TREE FORMATTER AUDIT ===");
    println!(
        "total={} parsed_dot={} parsed_legacy_only={} parse_rejected={}",
        files.len(),
        parsed_dot,
        parsed_legacy_only.len(),
        parse_rejected.len()
    );
    for f in &parsed_legacy_only {
        println!("  LEGACY_ONLY: {f}");
    }
    for f in &parse_rejected {
        println!("  REJECTED: {f}");
    }
    for (dir, (ok, rej)) in &dir_counts {
        println!("  {dir}: valid={ok} rejected={rej}");
    }

    assert!(canon_errors.is_empty(), "canon_errors: {canon_errors:#?}");
    assert!(
        idempotency_failures.is_empty(),
        "idempotency_failures: {idempotency_failures:#?}"
    );
    assert!(
        std_fmt_failures.is_empty(),
        "std_fmt_failures: {std_fmt_failures:#?}"
    );
    assert!(
        comment_drop_suspects.is_empty(),
        "comment_drop_suspects: {comment_drop_suspects:#?}"
    );
    assert!(
        over_110_files.is_empty(),
        "over_110_files: {over_110_files:#?}"
    );
}

#[test]
fn adversarial_complex_constructs_roundtrip_and_comment_preservation() -> Result<(), String> {
    let cases: &[(&str, &str)] = &[
        (
            "multi_arm_else_and_match_interaction",
            r#"//! Module doc for multi-arm else stress test.
/// Handles multi-arm else inside match arms, with comments and or-patterns.
f(xs: [int], k: int) -> int {
  // leading comment before match
  match k {
    0 -> xs[0] else {
      // first arm comment
      #outOfBounds -> -1,
      // second arm comment
      #divByZero -> -2,
      #overflow -> -4,
      // wildcard arm
      #_ -> -3,
    },
    (1 | 3) -> (xs[1] else #outOfBounds -> 0),
    2 -> (xs[2] else #outOfBounds -> (xs[0] else #outOfBounds -> 42)),
    _ -> xs[k] else {
      #outOfBounds(msg) -> -99,
      #outOfBounds -> 99,
    },
  }
}
"#,
        ),
        (
            "loops_for_while_with_comments_and_dot_assign",
            r#"run_loops(xs: [int], n: int) -> int {
  st = loop i {
    // initial accumulator
    initial .acc = 0;
    initial .prev = 0;
    while i < xs.len;
    v = xs[i] else #outOfBounds -> 0;
    acc' = acc + (v - prev);
    prev' = v;
  };
  s2 = for x in xs where x > 0 {
    initial .sum = 0;
    sum' = sum + x;
  };
  st.acc + s2.sum + n
}
"#,
        ),
        (
            "pipes_lambdas_structs_with_and_annotations",
            r#"@pure
struct Point {
  /// X coordinate.
  x: int,
  /// Y coordinate.
  y: int = 0,
}

transform(p: Point, xs: [int]) -> Point {
  // pipe chain with lambda and else
  total = xs
    .map((v: int) -> v * 2 + 1)
    .filter((v: int) -> v > 3)
    .fold(0, (a: int, b: int) -> a + b);
  // record update via with
  p with { x = p.x + total, y = p.y - 1 }
}
"#,
        ),
        (
            "multiline_strings_dedent_and_interpolation",
            r#"render_msg(name: String, count: int) -> String {
  // triple-quoted dedented string with interpolation
  msg = """
    Hello, {name}!
    You have {count} items.
    Done.
  """;
  // single-line interpolation with nested block
  inline = "val={ { a = count + 1; a * 2 } }";
  msg + inline
}
"#,
        ),
        (
            "deeply_nested_blocks_and_110_col_wrapping",
            r#"very_long_function_name_for_wrapping_audit(
  first_parameter_with_long_name: int,
  second_parameter_with_long_name: int,
  third_parameter_with_long_name: int,
) -> int {
  // This is a deliberately very long comment line that exceeds one hundred and ten columns so comment reflow must wrap it cleanly and idempotently.
  if first_parameter_with_long_name > 0 {
    if second_parameter_with_long_name > 0 {
      if third_parameter_with_long_name > 0 {
        first_parameter_with_long_name + second_parameter_with_long_name + third_parameter_with_long_name
      } else {
        first_parameter_with_long_name - second_parameter_with_long_name
      }
    } else {
      second_parameter_with_long_name * third_parameter_with_long_name
    }
  } else {
    0
  }
}
"#,
        ),
        (
            "trailing_and_leading_block_comments",
            r#"block_and_trailing_comments(a: int, b: int) -> int {
  x = a + b;  // trailing sum comment
  y = x * 2;  /* trailing block comment */
  /* leading block comment */
  y + 1
}
"#,
        ),
    ];

    for &(name, src) in cases {
        let formatted = assert_canon_and_std_roundtrip(name, src, SyntaxMode::DotAssign)?;
        // Verify key comment markers survived verbatim
        if name == "multi_arm_else_and_match_interaction" {
            assert!(
                formatted.contains("first arm comment"),
                "lost comment:\n{formatted}"
            );
            assert!(
                formatted.contains("second arm comment"),
                "lost comment:\n{formatted}"
            );
            assert!(
                formatted.contains("wildcard arm"),
                "lost comment:\n{formatted}"
            );
        }
        if name == "trailing_and_leading_block_comments" {
            assert!(
                formatted.contains("trailing sum comment"),
                "lost trailing comment:\n{formatted}"
            );
            assert!(
                formatted.contains("trailing block comment"),
                "lost trailing block comment:\n{formatted}"
            );
            assert!(
                formatted.contains("leading block comment"),
                "lost leading block comment:\n{formatted}"
            );
        }
    }
    Ok(())
}

#[test]
fn negative_controls_reject_comment_relocation_and_ast_corruption() {
    // 1. Inline block comment inside param list must fail closed with CommentRelocated
    //    rather than silently relocating the comment past `-> int`.
    let inline_param_comment = "f(a: int /* first */, b: int) -> int = a + b;\n";
    let err =
        format_source_canonical_with_mode(FileId(0), inline_param_comment, SyntaxMode::DotAssign);
    assert!(
        matches!(
            err,
            Err(zed_syntax::CanonicalFormatError::CommentRelocated { .. })
        ),
        "expected fail-closed CommentRelocated, got {err:?}"
    );

    // 2. Structural AST equality verifier must reject semantic differences.
    let mut i1 = Interner::new();
    let mut i2 = Interner::new();
    let a = parse_module_with_mode(
        FileId(0),
        "f(x: int) -> int = x + 1;\n",
        &mut i1,
        SyntaxMode::DotAssign,
    );
    let b = parse_module_with_mode(
        FileId(1),
        "f(x: int) -> int = x + 2;\n",
        &mut i2,
        SyntaxMode::DotAssign,
    );
    assert!(
        check_modules_structurally_equal_with_mode(
            &a.arena,
            &i1,
            &a.top_decls,
            &b.arena,
            &i2,
            &b.top_decls,
            SyntaxMode::DotAssign,
        )
        .is_err(),
        "expected AST equality check to reject semantic mutation"
    );
}
