//! Comprehensive integration tests for `R9-01b/canon-fmt`:
//! - Full corpus (`zed/corpus/**/*.zed`) & prelude (`zed/prelude/**/*.zed`)
//!   idempotence, fail-closed AST equality, comment conservation, and whitespace hygiene
//! - 100-column Wadler–Lindig wrapping, diff-clean trailing commas, fluent chains,
//!   leading-operator alignment, minimal parentheses, and 2-space indentation
//! - Lossless `//`, `///`, and nested `/* ... */` comment preservation
//! - 2,000-deep AST & `DocArena` stack safety (`O(1)` call stack)
//! - Exhaustive `ast_eq` structural mismatch negative controls across every AST category.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

type TestRes = Result<(), Box<dyn Error>>;

use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{AstArena, BinOp, Decl, Expr};
use zed_syntax::{
    CANON_INDENT_WIDTH, CANON_LINE_WIDTH, CanonicalFormatError, DocArena, SyntaxMode,
    check_exprs_structurally_equal, check_modules_structurally_equal,
    check_modules_structurally_equal_with_mode, format_module_canonical,
    format_module_canonical_with_mode, format_source_canonical, format_source_canonical_with_mode,
    parse_expr, parse_module_with_mode, verify_formatted_ast_equality,
};

fn collect_zed_files_sorted(dir: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut out = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(cur) = stack.pop() {
        for entry in fs::read_dir(&cur)? {
            let entry = entry?;
            let path = entry.path();
            let ft = entry.file_type()?;
            if ft.is_dir() {
                stack.push(path);
            } else if ft.is_file() && path.extension().and_then(|e| e.to_str()) == Some("zed") {
                out.push(path);
            }
        }
    }
    out.sort();
    Ok(out)
}

fn assert_whitespace_hygiene(tag: &str, text: &str) {
    assert!(
        !text.contains('\r'),
        "[{tag}] CRLF found in formatted output"
    );
    assert!(
        !text.contains('\t'),
        "[{tag}] tab found in formatted output"
    );
    assert!(
        !text.contains("\n\n\n"),
        "[{tag}] >= 2 consecutive blank lines found:\n{text}"
    );
    if !text.is_empty() {
        assert!(text.ends_with('\n'), "[{tag}] missing trailing newline");
        assert!(
            !text.ends_with("\n\n"),
            "[{tag}] extra blank line at EOF:\n{text}"
        );
    }
    for (idx, line) in text.lines().enumerate() {
        assert!(
            !line.ends_with(' ') && !line.ends_with('\t'),
            "[{tag}] trailing horizontal whitespace on line {}: `{line}`",
            idx + 1
        );
    }
}

fn assert_canon_idempotent_with_mode(
    tag: &str,
    src: &str,
    mode: SyntaxMode,
) -> Result<String, Box<dyn Error>> {
    let out1 = format_source_canonical_with_mode(FileId(0), src, mode)
        .map_err(|e| format!("[{tag}] pass 1 ({mode:?}) failed: {e:?}\nsource:\n{src}"))?;
    assert_whitespace_hygiene(tag, &out1.formatted);
    if mode == SyntaxMode::Legacy {
        verify_formatted_ast_equality(FileId(0), src, &out1.formatted)
            .map_err(|e| format!("[{tag}] AST verification failed: {e}"))?;
    }

    let out2 =
        format_source_canonical_with_mode(FileId(0), &out1.formatted, mode).map_err(|e| {
            format!(
                "[{tag}] pass 2 ({mode:?}) failed: {e}\nformatted pass 1:\n{}",
                out1.formatted
            )
        })?;
    assert_eq!(
        out2.formatted, out1.formatted,
        "[{tag}] formatter is not idempotent!\n--- pass 1 ---\n{}\n--- pass 2 ---\n{}",
        out1.formatted, out2.formatted
    );
    assert!(!out2.changed, "[{tag}] pass 2 reported changed=true");
    Ok(out1.formatted)
}

fn assert_canon_idempotent(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    assert_canon_idempotent_with_mode(tag, src, SyntaxMode::Legacy)
}

#[test]
fn corpus_and_prelude_all_files_pass_ast_eq_and_idempotence() -> TestRes {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .ok_or("missing workspace root")?;
    let corpus_files = collect_zed_files_sorted(&repo_root.join("zed/corpus"))?;
    let prelude_files = collect_zed_files_sorted(&repo_root.join("zed/prelude"))?;
    assert!(
        corpus_files.len() >= 30,
        "expected >= 30 corpus files, got {}",
        corpus_files.len()
    );
    assert!(
        prelude_files.len() >= 5,
        "expected >= 5 prelude files, got {}",
        prelude_files.len()
    );

    let mut formatted_count = 0usize;
    let mut skipped_unparsed = 0usize;
    let tagged_files = corpus_files
        .into_iter()
        .map(|p| (p, SyntaxMode::DotAssign))
        .chain(prelude_files.into_iter().map(|p| (p, SyntaxMode::Legacy)));
    for (path, mode) in tagged_files {
        let tag = path.display().to_string();
        let src = fs::read_to_string(&path)?;
        let mut check_int = Interner::new();
        let parsed = parse_module_with_mode(FileId(0), &src, &mut check_int, mode);
        if !parsed.errors.is_empty() {
            // Unimplemented future-ring grammar files (e.g. `grammar { ... }`) must fail closed.
            assert!(matches!(
                format_source_canonical_with_mode(FileId(0), &src, mode),
                Err(CanonicalFormatError::ParseFailed(_))
            ));
            skipped_unparsed += 1;
            continue;
        }
        formatted_count += 1;
        let formatted = assert_canon_idempotent_with_mode(&tag, &src, mode)?;

        // Verify every `//` line-comment non-whitespace token from `src` was conserved in order.
        let comment_tokens = |text: &str| -> Vec<String> {
            let mut toks = Vec::new();
            for raw_line in text.lines() {
                let trimmed = raw_line.trim();
                let body = if let Some(r) = trimmed.strip_prefix("///") {
                    Some(r)
                } else if let Some(r) = trimmed.strip_prefix("//!") {
                    Some(r)
                } else {
                    trimmed.strip_prefix("//")
                };
                if let Some(b) = body {
                    toks.extend(b.split_whitespace().map(str::to_owned));
                }
            }
            toks
        };
        assert_eq!(
            comment_tokens(&src),
            comment_tokens(&formatted),
            "[{tag}] line-comment token stream diverged after reflow:\n{formatted}"
        );

        // Also check direct trivia-free `format_module_canonical_with_mode` AST round-trip.
        let no_trivia =
            format_module_canonical_with_mode(&parsed.arena, &check_int, &parsed.top_decls, mode);
        let mut int2 = Interner::new();
        let p2 = parse_module_with_mode(FileId(0), &no_trivia, &mut int2, mode);
        assert!(p2.errors.is_empty(), "[{tag}] no-trivia reparse failed");
        assert!(
            check_modules_structurally_equal_with_mode(
                &parsed.arena,
                &check_int,
                &parsed.top_decls,
                &p2.arena,
                &int2,
                &p2.top_decls,
                mode,
            )
            .is_ok(),
            "[{tag}] no-trivia AST mismatch"
        );
    }
    assert!(
        formatted_count >= 35,
        "expected >= 35 parseable corpus+prelude files formatted, got {formatted_count} (skipped {skipped_unparsed})"
    );
    Ok(())
}

#[test]
fn line_width_wrapping_and_diff_clean_trailing_commas() -> TestRes {
    assert_eq!(CANON_LINE_WIDTH, 110);
    assert_eq!(CANON_INDENT_WIDTH, 2);

    // 1. Short containers stay single-line without trailing commas (except 1-tuples).
    let short = "struct Pt { x: int, y: int }\n\
                 f(a: int, b: int) = ([1, 2, 3], (a,), (), { x: a, y: b }, {});\n";
    let fmt_short = assert_canon_idempotent("short_containers", short)?;
    assert!(fmt_short.contains("struct Pt { x: int, y: int }"));
    assert!(fmt_short.contains("[1, 2, 3]"));
    assert!(fmt_short.contains("(a,)"));
    assert!(fmt_short.contains("{ x: a, y: b }"));

    // 2. Long struct (> 110 cols) breaks with 2-space indent + trailing comma.
    let long_struct = "struct VeryLongConfigurationRecord { alpha_field_name: int, beta_field_name: int, gamma_field_name: int, delta_field_name: int = 42 }\n";
    let fmt_struct = assert_canon_idempotent("long_struct", long_struct)?;
    assert!(
        fmt_struct.contains("struct VeryLongConfigurationRecord {\n  alpha_field_name: int,\n"),
        "expected wrapped struct:\n{fmt_struct}"
    );
    assert!(
        fmt_struct.contains("  delta_field_name: int = 42,\n}"),
        "expected trailing comma on wrapped struct:\n{fmt_struct}"
    );

    // 3. Long function params, call args, arrays, tuples, records, match, with, test, imports.
    let long_all = "\
import alpha.beta.gamma.{first_symbol, second_symbol, third_symbol, fourth_symbol, fifth_symbol, sixth_symbol};\n\
compute(first_param_name: int, second_param_name: int, third_param_name: int, fourth_param_name: int, fifth_param_name: int) -> int {\n\
  arr = [1000000001, 1000000002, 1000000003, 1000000004, 1000000005, 1000000006, 1000000007, 1000000008, 1000000009];\n\
  tup = (first_param_name + 100, second_param_name + 200, third_param_name + 300, fourth_param_name + 400, 500);\n\
  rec = { alpha_key: first_param_name, beta_key: second_param_name, gamma_key: third_param_name, delta_key: fourth_param_name };\n\
  upd = rec with { alpha_key = first_param_name + 1, beta_key = second_param_name + 2, gamma_key = third_param_name + 3 };\n\
  res = match first_param_name { 0 -> second_param_name + third_param_name + fourth_param_name, 1 -> second_param_name * 2, _ -> third_param_name + 99 };\n\
  call_res = helper(alpha: first_param_name, beta: second_param_name, gamma: third_param_name, delta: fourth_param_name, eps: res);\n\
  call_res + arr[0] + tup[0] + upd.alpha_key + fifth_param_name\n\
} test { (1000, 2000, 3000, 4000) -> 10000, (5000, 6000, 7000, 8000) -> 26000, (9000, 10000, 11000, 12000) -> 42000 }\n";
    let fmt_long = assert_canon_idempotent("long_all", long_all)?;
    assert!(fmt_long.contains("  sixth_symbol,\n}"));
    assert!(fmt_long.contains("  fifth_param_name: int,\n) -> int {"));
    assert!(fmt_long.contains("  1000000009,\n  ];"));
    assert!(fmt_long.contains("  500,\n  );"));
    assert!(fmt_long.contains("  delta_key: fourth_param_name,\n  };"));
    assert!(fmt_long.contains("  gamma_key = third_param_name + 3,\n  };"));
    assert!(fmt_long.contains("  _ -> third_param_name + 99,\n  };"));
    assert!(fmt_long.contains("  eps: res,\n  );"));
    assert!(fmt_long.contains("  (9000, 10000, 11000, 12000) -> 42000,\n}"));
    Ok(())
}

#[test]
fn fluent_chains_and_leading_operator_alignment() -> TestRes {
    // Fluent method chain: inline when <= 110 cols, aligned `.method(...)` at +2 when > 110 cols.
    let chains = "\
short_chain(xs) = xs.filter(x -> x > 0).map(x -> x + 1);\n\
long_chain(input_items) = input_items.filter(item -> item > 0).map(item -> item * 2 + 1).filter(item -> item < 1000).fold(0, (acc, item) -> acc + item);\n\
bool_chain(a, b, c, d, e) = first_very_long_condition(a) && second_very_long_condition(b) && third_very_long_condition(c) && fourth_very_long_condition(d) && e;\n\
par_chain(a, b, c, d) = first_parallel_condition_name(a) &&& second_parallel_condition_name(b) &&& third_parallel_condition_name(c) &&& d;\n\
pow_tight(x) = 2 ^ 48 + (x + 1) ^ 2;\n\
else_chain(a, b, c) = try_very_long_primary_operation(a) else #notFound -> try_very_long_secondary_operation(b) else #timeout -> fallback_default_value(c);\n\
type BigUnion = FirstVeryLongVariantName | SecondVeryLongVariantName | ThirdVeryLongVariantName | FourthVeryLongVariantName;\n";
    let out = assert_canon_idempotent("chains_and_ops", chains)?;
    assert!(out.contains("short_chain(xs) = xs.filter(x -> x > 0).map(x -> x + 1);"));
    assert!(
        out.contains("input_items\n  .filter(item -> item > 0)\n  .map("),
        "expected aligned fluent method chain:\n{out}"
    );
    assert!(
        out.contains("\n  && second_very_long_condition(b)\n  && third_very_long_condition(c)"),
        "expected leading-operator && alignment:\n{out}"
    );
    assert!(
        out.contains("\n  &&& second_parallel_condition_name(b)"),
        "expected leading-operator &&& alignment:\n{out}"
    );
    assert!(
        out.contains("2^48 + (x + 1)^2"),
        "expected tight exponentiation:\n{out}"
    );
    assert!(
        out.contains("\n  else #notFound ->"),
        "expected leading else alignment:\n{out}"
    );
    assert!(
        out.contains("type BigUnion = FirstVeryLongVariantName\n  | SecondVeryLongVariantName"),
        "expected leading | on continuation lines only:\n{out}"
    );
    Ok(())
}

#[test]
fn comments_doc_comments_nested_blocks_and_blank_lines_preserved() -> TestRes {
    let src = "\
// File header note\r\n\
\r\n\
\r\n\
/// Doc comment with code fence:\r\n\
/// ```zed\r\n\
///   foo(1) == 2   // verbatim inside doc\r\n\
/// ```\r\n\
@pure\r\n\
foo(x: int) -> int { // enter foo\r\n\
\t/* outer /* nested */ comment */\r\n\
\ta = x + 1;   // increment\r\n\
\r\n\
\r\n\
\r\n\
\t// paragraph two\r\n\
\ts = \"// not a comment /* nope */\";\r\n\
\tif a > 0 { a } // positive branch\r\n\
\telse if a == 0 { 0 } // zero branch\r\n\
\telse { -a }\r\n\
\t// trailing dangling inside block\r\n\
}\r\n\
\r\n\
/* trailing file block comment */\r\n";
    let out = assert_canon_idempotent("comments_and_blanks", src)?;
    assert!(out.contains("// File header note\n\n/// Doc comment with code fence:"));
    assert!(out.contains("///   foo(1) == 2   // verbatim inside doc"));
    assert!(out.contains("foo(x: int) -> int {  // enter foo"));
    assert!(out.contains("  /* outer /* nested */ comment */"));
    assert!(out.contains("  a = x + 1;  // increment\n\n  // paragraph two"));
    assert!(out.contains("s = \"// not a comment /* nope */\";"));
    assert!(
        out.contains("if a > 0 { a }  // positive branch\n  else if a == 0 { 0 }  // zero branch")
    );
    assert!(out.contains("  // trailing dangling inside block\n}"));
    assert!(out.ends_with("/* trailing file block comment */\n"));

    // Bare CR (`\r`) line breaks normalize identically to CRLF and LF (`design/02-01 §1`).
    let cr_src = src.replace("\r\n", "\r");
    let cr_out = assert_canon_idempotent("comments_and_blanks_bare_cr", &cr_src)?;
    assert_eq!(cr_out, out);

    let cr_doc = assert_canon_idempotent("doc_comment_bare_cr", "a = 1;\r/// doc for b\rb = 2;\r")?;
    let lf_doc = assert_canon_idempotent("doc_comment_lf", "a = 1;\n/// doc for b\nb = 2;\n")?;
    assert_eq!(cr_doc, lf_doc);
    Ok(())
}

#[test]
fn full_surface_syntax_coverage_types_pats_stmts_and_exprs() -> TestRes {
    let src = "\
@unit_flag;\n\
import std.math as m @hash(\"abc123\");\n\
import std.io @custom_pin(\"deadbeef\");\n\
local struct Base(A, B) { local x: A, y: B = 1, import Other(A) }\n\
struct Empty {}\n\
local type Alias(T) = (int, T) ->? [T; n: 4, _] with sorted(asc x) for T in (int[0..=255] & !0) \\ int[_..<0];\n\
type MoreTypes = {..} | (..) | #_ | #tag(..) | #tag(int) | (int,) | (int .. 10 -> bool) | -5 | -1r | -2.5 | true | false | \"s\" | _ | { a: int, b: bool };\n\
local sig_only: int -> int;\n\
local Vec.len -> int = 0;\n\
Vec.scale(k: int = 1, (a, b): (int, int)) -> int {\n\
  local x, _ = (1, 2);\n\
  dp[i in 0..<10][0] = i with dp[-1][0] = 0, dp[10][0] = 1;\n\
  loop step {\n\
    initial acc: int = 0;\n\
    initial p, q = (1, 2) with carryForward;\n\
    initial step::frames[-1].v = 0;\n\
    initial arr[0] = 0;\n\
    while acc < 10;\n\
    until acc == 10;\n\
    break;\n\
    m.out::port[0] <- acc;\n\
    ({ a: 1 });\n\
    return acc, p;\n\
  };\n\
  s1 = { 1, 2, 3 };\n\
  m1 = { \"a\" -> 1, \"b\" -> 2 };\n\
  e1 = (x ~myOp~ (-y) || !b) ||| c;\n\
  e2 = x is not int;\n\
  e3 = (a.f)(1, asc x, desc, label:, k: 2);\n\
  e4 = a*.push(1)*.pop().field?.opt::facet[0];\n\
  e5 = (for i -> v in xs, _ in ys where v > 0 { v + i }) with meta(1);\n\
  e6 = @inline @hint(1) (x -> (x + 1));\n\
  e7 = (+) (1, 2);\n\
  e8 = \"hi ${x + 1}\";\n\
  e9 = match x {\n\
    _ -> 0,\n\
    -1 -> 1,\n\
    -1r -> 2,\n\
    -1.5 -> 3,\n\
    true -> 4,\n\
    \"k\" -> 5,\n\
    #p(0..=9) -> 6,\n\
    #some(n is int) -> n,\n\
    #pair(a:, b: 2) -> a,\n\
    #pos(1, 2) -> 8,\n\
    Ctor(f:, g: 1) -> f,\n\
    (t,) -> t,\n\
    [h, ..rest] -> h,\n\
    { rx:, ry: 2 } -> rx,\n\
    (1 | 2) where k > 0 -> k,\n\
    (is int) -> 7,\n\
  };\n\
  ({ x: 1 })\n\
}\n\
m.out <- 1;\n\
local top_dp[i in 0..<4] = i;\n\
local top_bind: int = 1;\n\
({ x: 1 });\n\
main() {}\n";
    let out = assert_canon_idempotent("full_surface_syntax", src)?;
    assert!(out.contains("@unit_flag;"));
    assert!(out.contains("import std.math as m @hash(\"abc123\");"));
    assert!(out.contains("import std.io @custom_pin(\"deadbeef\");"));
    assert!(out.contains("#p(0..=9) -> 6,"));
    assert!(out.contains("[h, ..rest] -> h,"));
    assert!(out.contains("main() {}"));
    Ok(())
}

#[test]
fn deep_ast_and_doc_arena_are_stack_safe_at_2000_depth() {
    // 1. 2,000-deep synthetic AstArena binary chain formatted & structurally compared iteratively.
    let mut arena1 = AstArena::new();
    let mut int1 = Interner::new();
    let x1 = int1.intern("x");
    let one1 = int1.intern("1");
    let sp = Span::new(FileId(0), BytePos(0), BytePos(1));
    let mut e1 = arena1.alloc_expr(Expr::Name(x1), sp);
    for _ in 0..2000 {
        let rhs = arena1.alloc_expr(Expr::Int(one1), sp);
        e1 = arena1.alloc_expr(
            Expr::Binary {
                op: BinOp::Add,
                lhs: e1,
                rhs,
            },
            sp,
        );
    }
    let d1 = arena1.alloc_decl(
        Decl::Bind {
            local: false,
            targets: vec![zed_syntax::ast::BindTarget::Name(x1)],
            ty: None,
            value: e1,
        },
        sp,
    );

    let formatted = format_module_canonical(&arena1, &int1, &[d1]);
    assert!(formatted.contains("x = x"));
    assert!(formatted.contains("+ 1"));

    // Clone into a second arena/interner and verify iterative structural AST equality at depth 2,000.
    let mut arena2 = AstArena::new();
    let mut int2 = Interner::new();
    let x2 = int2.intern("x");
    let one2 = int2.intern("1");
    let mut e2 = arena2.alloc_expr(Expr::Name(x2), sp);
    for _ in 0..2000 {
        let rhs = arena2.alloc_expr(Expr::Int(one2), sp);
        e2 = arena2.alloc_expr(
            Expr::Binary {
                op: BinOp::Add,
                lhs: e2,
                rhs,
            },
            sp,
        );
    }
    let d2 = arena2.alloc_decl(
        Decl::Bind {
            local: false,
            targets: vec![zed_syntax::ast::BindTarget::Name(x2)],
            ty: None,
            value: e2,
        },
        sp,
    );
    assert!(check_modules_structurally_equal(&arena1, &int1, &[d1], &arena2, &int2, &[d2]).is_ok());

    // 2. 2,000-deep nested DocArena renders cleanly in O(1) call stack.
    let mut docs = DocArena::new();
    let mut cur = docs.static_text("leaf");
    for _ in 0..2000 {
        let a = docs.static_text("(");
        let b = docs.static_text(")");
        let c = docs.concat(&[a, cur, b]);
        cur = docs.group(c);
    }
    let rendered = docs.render(cur, CANON_LINE_WIDTH);
    assert!(rendered.contains("leaf"));
    assert_eq!(rendered.matches('(').count(), 2000);
}

#[test]
fn ast_eq_rejects_every_semantic_difference_and_syntax_errors() {
    // Parse failure returns `CanonicalFormatError::ParseFailed`.
    let bad_parse = format_source_canonical(FileId(0), "f(x = ;");
    assert!(matches!(
        bad_parse,
        Err(CanonicalFormatError::ParseFailed(_))
    ));
    assert!(bad_parse.unwrap_err().to_string().contains("syntax error"));

    // `verify_formatted_ast_equality` rejects parse error, reparse error, and AST mismatch.
    assert!(matches!(
        verify_formatted_ast_equality(FileId(0), "f(x = ;", "f(x) = x;\n"),
        Err(CanonicalFormatError::ParseFailed(_))
    ));
    let reparse_err = verify_formatted_ast_equality(FileId(0), "f(x) = x;\n", "f(x = ;");
    assert!(matches!(
        reparse_err,
        Err(CanonicalFormatError::ReparseFailed { .. })
    ));
    assert!(
        reparse_err
            .unwrap_err()
            .to_string()
            .contains("syntax error")
    );

    // Exhaustive structural difference pairs must ALL fail with `AstMismatch`.
    let diff_pairs: &[(&str, &str)] = &[
        ("a = 1;\n", "a = 1;\nb = 2;\n"),
        ("a = 1;\n", "local a = 1;\n"),
        ("a = 1;\n", "b = 1;\n"),
        ("a = 1;\n", "a = 2;\n"),
        ("a = 1;\n", "a: int = 1;\n"),
        ("a, b = p;\n", "a, _ = p;\n"),
        ("import a.b;\n", "import a.c;\n"),
        ("import a.b;\n", "import a.b as c;\n"),
        ("import a.b;\n", "import a.b.{x};\n"),
        ("import a.b @hash(\"aa\");\n", "import a.b @hash(\"bb\");\n"),
        ("import a.b @hash(\"aa\");\n", "import a.b @pin(\"aa\");\n"),
        ("struct S { x: int }\n", "local struct S { x: int }\n"),
        ("struct S(A) { x: A }\n", "struct S(B) { x: B }\n"),
        ("struct S { x: int }\n", "struct S { x: int = 1 }\n"),
        ("struct S { x: int }\n", "struct S { import Base }\n"),
        ("type T = int;\n", "type T = bool;\n"),
        ("type T = int;\n", "local type T = int;\n"),
        ("f(x) = x;\n", "f(y) = y;\n"),
        ("f((a, b)) = a;\n", "f(a) = a;\n"),
        ("f(x) = x;\n", "f(x) -> int = x;\n"),
        ("f(x) = x test { 1 -> 1 }\n", "f(x) = x test { 1 -> 2 }\n"),
        ("T.m = 1;\n", "U.m = 1;\n"),
        ("@a\nf(x) = x;\n", "@b\nf(x) = x;\n"),
        ("@a()\nf(x) = x;\n", "@a\nf(x) = x;\n"),
        ("@a(asc x)\nf(x) = x;\n", "@a(desc x)\nf(x) = x;\n"),
        ("@u;\n", "@v;\n"),
        ("f: int;\n", "f: bool;\n"),
        ("a[i in 0..<4] = i;\n", "a[i in 0..=4] = i;\n"),
        (
            "a[i in 0..<4] = i with a[-1] = 0;\n",
            "a[i in 0..<4] = i with a[-1] = 1;\n",
        ),
        ("m.out <- 1;\n", "m.out::p <- 1;\n"),
        (
            "f() { initial x = 0; }\n",
            "f() { initial x = 0 with carryForward; }\n",
        ),
        ("f() { while x; }\n", "f() { until x; }\n"),
        ("f() { break; }\n", "f() { return; }\n"),
        ("f() { return 1; }\n", "f() { return 1, 2; }\n"),
        ("x = 1 + 2;\n", "x = 1 - 2;\n"),
        ("x = -a;\n", "x = !a;\n"),
        ("x = a &&& b;\n", "x = a ||| b;\n"),
        ("x = a is int;\n", "x = a is not int;\n"),
        ("x = a ~f~ b;\n", "x = a ~g~ b;\n"),
        ("x = f(asc a);\n", "x = f(desc a);\n"),
        ("x = f(a: 1);\n", "x = f(b: 1);\n"),
        ("x = a.f(1);\n", "x = a*.f(1);\n"),
        ("x = a.b;\n", "x = a?.b;\n"),
        ("x = a.b;\n", "x = a::b;\n"),
        ("x = { 1, 2 };\n", "x = { 1 -> 2 };\n"),
        ("x = if a { 1 };\n", "x = if a { 1 } else { 2 };\n"),
        ("x = a else _ -> 1;\n", "x = a else #e -> 1;\n"),
        (
            "x = match a { 1 -> 2 };\n",
            "x = match a { 1 where ok -> 2 };\n",
        ),
        ("x = r with { a = 1 };\n", "x = r with f(1);\n"),
        (
            "x = for i in xs { i };\n",
            "x = for i in xs where ok { i };\n",
        ),
        ("x = loop s { 1 };\n", "x = loop { 1 };\n"),
        ("x = (+);\n", "x = (-);\n"),
        ("x = \"a ${1}\";\n", "x = \"a ${2}\";\n"),
        ("type T = [int; 4];\n", "type T = [int; 8];\n"),
        ("type T = int -> int;\n", "type T = int ->? int;\n"),
        (
            "type T = int .. 10 -> int;\n",
            "type T = int .. 20 -> int;\n",
        ),
        ("type T = (..);\n", "type T = ();\n"),
        ("type T = #a(..);\n", "type T = #a(int);\n"),
        ("type T = int with f(1);\n", "type T = int with f(2);\n"),
        ("type T = A for A in int;\n", "type T = A for A in bool;\n"),
        (
            "x = match a { [h, ..r] -> h };\n",
            "x = match a { [h, ..s] -> h };\n",
        ),
        (
            "x = match a { (n is int) -> n };\n",
            "x = match a { (is int) -> 0 };\n",
        ),
    ];

    for (lhs, rhs) in diff_pairs {
        let res = verify_formatted_ast_equality(FileId(0), lhs, rhs);
        assert!(
            matches!(res, Err(CanonicalFormatError::AstMismatch { .. })),
            "expected AstMismatch for:\n  LHS: {lhs}  RHS: {rhs}  got: {res:?}"
        );
        assert!(res.unwrap_err().to_string().contains("AST equality"));
    }

    // Direct expression equality positive + negative + Error-node rejection.
    let mut i1 = Interner::new();
    let (a1, e1, errs1) = parse_expr(FileId(0), "(1 + 2) * 3", &mut i1);
    assert!(errs1.is_empty());
    let mut i2 = Interner::new();
    let (a2, e2, errs2) = parse_expr(FileId(0), "(1+2)*3", &mut i2);
    assert!(errs2.is_empty());
    assert!(check_exprs_structurally_equal(&a1, &i1, e1, &a2, &i2, e2).is_ok());

    let mut i3 = Interner::new();
    let (a3, e3, errs3) = parse_expr(FileId(0), "1 + 2 * 3", &mut i3);
    assert!(errs3.is_empty());
    assert!(check_exprs_structurally_equal(&a1, &i1, e1, &a3, &i3, e3).is_err());

    // Error nodes MUST fail closed (never compare equal to each other!).
    let mut ea1 = AstArena::new();
    let sp = Span::new(FileId(0), BytePos(0), BytePos(0));
    let err_e1 = ea1.alloc_expr(Expr::Error, sp);
    let err_d1 = ea1.alloc_decl(Decl::Error, sp);
    let mut ea2 = AstArena::new();
    let err_e2 = ea2.alloc_expr(Expr::Error, sp);
    let err_d2 = ea2.alloc_decl(Decl::Error, sp);
    assert!(check_exprs_structurally_equal(&ea1, &i1, err_e1, &ea2, &i2, err_e2).is_err());
    assert!(check_modules_structurally_equal(&ea1, &i1, &[err_d1], &ea2, &i2, &[err_d2]).is_err());
}

#[test]
fn doc_arena_trivia_synthetic_interp_and_edge_branches() -> TestRes {
    // 1. Direct `DocArena` primitives: default, empty, multiline leaves, leading hard/blank lines, fits.
    let mut docs = DocArena::default();
    let empty = docs.empty();
    assert_eq!(docs.static_text(""), empty);
    assert_eq!(docs.text(""), empty);
    let ta = docs.static_text("a");
    assert_eq!(docs.nest(0, ta), ta);
    assert_eq!(docs.nest(2, empty), empty);
    assert_eq!(docs.group(empty), empty);
    assert_eq!(docs.concat(&[]), empty);
    assert_eq!(docs.render(empty, CANON_LINE_WIDTH), "");

    let hl = docs.hard_line();
    let bl = docs.blank_line();
    let ml_txt = docs.text("line1\nline2\n");
    let end_txt = docs.static_text("end  ");
    let lead = docs.concat(&[hl, bl, ml_txt, end_txt]);
    assert_eq!(docs.render(lead, CANON_LINE_WIDTH), "line1\nline2\nend\n");

    let tx = docs.static_text("x");
    let ln = docs.line();
    let ty = docs.static_text("y");
    let g_inner = docs.concat(&[tx, ln, ty]);
    let g1 = docs.group(g_inner);
    let after_txt = docs.static_text("after");
    let ml2 = docs.text("ml1\nml2");
    let g_rest = docs.concat(&[empty, after_txt, ml2]);
    let g2 = docs.group(g_rest);
    let flat_pair = docs.concat(&[g1, g2]);
    assert!(docs.render(flat_pair, 40).contains("x y"));
    let pad1 = docs.static_text("1234567890");
    let g3 = docs.group(g_inner);
    let pad2 = docs.static_text("1234567890");
    let tight = docs.concat(&[pad1, g3, pad2]);
    assert!(docs.render(tight, 12).contains("x\ny"));

    // 2. Synthetic `Expr::StringInterp` with empty `raw`, plus `Type::Error` / `Pat::Error` / `Decl::Error` / `Stmt::Error`.
    let mut arena = AstArena::new();
    let mut int = Interner::new();
    let empty_sym = int.intern("");
    let lit1 = int.intern("a\nb\rc\td\0\\e\"f${g}\u{00E9}\u{1F600}$");
    let lit2 = int.intern("tail");
    let x_sym = int.intern("x");
    let sp = Span::new(FileId(0), BytePos(0), BytePos(1));
    let hole = arena.alloc_expr(Expr::Name(x_sym), sp);
    let interp = arena.alloc_expr(
        Expr::StringInterp {
            raw: empty_sym,
            parts: vec![
                zed_syntax::ast::StringPart::Literal(lit1),
                zed_syntax::ast::StringPart::Hole(hole),
                zed_syntax::ast::StringPart::Literal(lit2),
            ],
        },
        sp,
    );
    let err_ty = arena.alloc_type(zed_syntax::ast::Type::Error, sp);
    let err_pat = arena.alloc_pat(zed_syntax::ast::Pat::Error, sp);
    let err_stmt = arena.alloc_stmt(zed_syntax::ast::Stmt::Error, sp);
    let err_decl = arena.alloc_decl(Decl::Error, sp);
    let blk = arena.alloc_expr(
        Expr::Block {
            stmts: vec![err_stmt],
            tail: Some(interp),
        },
        sp,
    );
    let m_expr = arena.alloc_expr(
        Expr::Match {
            scrutinee: hole,
            arms: vec![zed_syntax::ast::MatchArm {
                pat: err_pat,
                guard: None,
                body: blk,
                span: sp,
            }],
        },
        sp,
    );
    let sig = arena.alloc_decl(
        Decl::Signature {
            local: false,
            name: x_sym,
            ty: err_ty,
        },
        sp,
    );
    let d_expr = arena.alloc_decl(Decl::Expr(m_expr), sp);
    let rendered = format_module_canonical(&arena, &int, &[sig, d_expr, err_decl]);
    assert!(rendered.contains("\\u{00E9}") && rendered.contains("\\u{1F600}"));
    assert!(rendered.contains("/* error */"));

    // 3. Exhaustive comment trivia positions + extra surface syntax & type/pat/expr edges.
    let trivia_src = "\
/* multi-line\nblock comment */\n\
@ann(asc x, desc y)\n\
f(x) {\n\
  a = [/* inline */ 1, // after comma\n\
    2,\n\
  ];\n\
  b = a*.push(1);\n\
  c = a?.field;\n\
  d = (p &&& q) && r;\n\
  e = x /* inline op */ + y // trail op\n\
    + z\n\
    // mid op\n\
    + w;\n\
  g = if x > 0 { 1 } /* mid if */ else { 2 };\n\
  h = if x > 0 { 1 }\n\
  // between if and else\n\
  else { 2 };\n\
  m = match x {\n\
    () -> 0,\n\
    [] -> 1,\n\
    {} -> 2,\n\
    Empty() -> 3,\n\
    (0..) -> 4,\n\
    CtorVeryLongName(alpha_field_name: 1, beta_field_name: 2, gamma_field_name: 3, delta_field_name: 4) -> 5,\n\
    { rec_alpha_name: 1, rec_beta_name: 2, rec_gamma_name: 3, rec_delta_name: 4, rec_eps_name: 5 } -> 6,\n\
    [elem_one_name, elem_two_name, elem_three_name, elem_four_name, elem_five_name, elem_six_name] -> 7,\n\
    (tup_alpha_name, tup_beta_name, tup_gamma_name, tup_delta_name, tup_epsilon_name, tup_zeta_name) -> 8,\n\
  };\n\
  m + b + c + d + e + g + h\n\
\n\
  // dangling 1\n\
\n\
  // dangling 2\n\
  // dangling 3\n\
}\n\
type TDiff = (int \\ 0) \\ 1;\n\
type TRange = int[0..<_] | int[_..=9] | int[0..];\n\
type TArrow = (a: int, b: bool) -> int for a in int, b in bool;\n\
// eof 1\n\
\n\
// eof 2\n\
// eof 3\n";
    let out = assert_canon_idempotent("trivia_and_edges", trivia_src)?;
    assert!(out.contains("/* multi-line\nblock comment */"));
    assert!(out.contains("// dangling 1\n\n  // dangling 2 dangling 3"));
    assert!(out.contains("// eof 1\n\n// eof 2 eof 3\n"));

    // 4. Extra type/pattern mismatch edges for `ast_eq/ty_pat.rs` coverage.
    let extra_diffs: &[(&str, &str)] = &[
        ("type T = [int; 4];\n", "type T = [int; 4, 5];\n"),
        ("type T = [int; n: 4];\n", "type T = [int; m: 4];\n"),
        ("type T = [int; 4];\n", "type T = [int];\n"),
        ("type T = int with f(1);\n", "type T = int;\n"),
        ("type T = A for A in int;\n", "type T = A;\n"),
        ("type T = (int, bool);\n", "type T = (int, bool, int);\n"),
        ("type T = int;\n", "type T = [int];\n"),
        ("x = match a { 1 -> 0 };\n", "x = match a { \"1\" -> 0 };\n"),
        (
            "x = match a { (1, 2) -> 0 };\n",
            "x = match a { (1, 2, 3) -> 0 };\n",
        ),
    ];
    for (lhs, rhs) in extra_diffs {
        assert!(matches!(
            verify_formatted_ast_equality(FileId(0), lhs, rhs),
            Err(CanonicalFormatError::AstMismatch { .. })
        ));
    }
    Ok(())
}
