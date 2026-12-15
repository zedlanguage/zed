//! Adversarial regression tests for `CanonFmt` and `Fmt` round-trip preservation
//! when comma-separated expressions end in an unparenthesized `else` clause
//! (directly or as the body of one or more lambdas) followed by a parenthesized
//! lambda head whose prefix matches `else_pattern_arrow_end_at`.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::SyntaxMode;
use zed_syntax::check_modules_structurally_equal_with_mode;
use zed_syntax::format::{format_module_with_mode, format_source_canonical_with_mode};
use zed_syntax::parser::parse_module_with_mode;

fn assert_both_formatters_preserve_ast(name: &str, src: &str) {
    let mode = SyntaxMode::DotAssign;
    let canon = format_source_canonical_with_mode(FileId(0), src, mode);
    assert!(
        canon.is_ok(),
        "[{name}] CanonFmt failed round-trip: {:?}\nSRC:\n{src}",
        canon.err()
    );
    let Ok(fmt1) = canon else {
        return;
    };
    let canon2 = format_source_canonical_with_mode(FileId(1), &fmt1.formatted, mode);
    assert!(
        canon2.is_ok(),
        "[{name}] CanonFmt pass 2 failed: {:?}\nFMT1:\n{}",
        canon2.err(),
        fmt1.formatted
    );
    if let Ok(fmt2) = canon2 {
        assert_eq!(
            fmt1.formatted, fmt2.formatted,
            "[{name}] CanonFmt not idempotent"
        );
    }

    let mut int1 = Interner::new();
    let out1 = parse_module_with_mode(FileId(0), src, &mut int1, mode);
    assert!(
        out1.errors.is_empty(),
        "[{name}] parse1 errors: {:?}",
        out1.errors
    );
    let std1 = format_module_with_mode(&out1.arena, &int1, &out1.top_decls, mode);
    let mut int2 = Interner::new();
    let out2 = parse_module_with_mode(FileId(2), &std1, &mut int2, mode);
    assert!(
        out2.errors.is_empty(),
        "[{name}] std reparse errors: {:?}\nSTD1:\n{std1}",
        out2.errors
    );
    let eq = check_modules_structurally_equal_with_mode(
        &out1.arena,
        &int1,
        &out1.top_decls,
        &out2.arena,
        &int2,
        &out2.top_decls,
        mode,
    );
    assert!(
        eq.is_ok(),
        "[{name}] std Fmt AST mismatch: {:?}\nSTD1:\n{std1}",
        eq.err()
    );
}

#[test]
fn call_arg_lambda_ending_in_else_before_paren_lambda() {
    assert_both_formatters_preserve_ast(
        "call_lambda_else_before_paren_lambda",
        "g() { f((x -> a else #e -> 0), (y, z) -> y + z) }\n",
    );
}

#[test]
fn call_arg_nested_lambda_ending_in_else_before_default_paren_lambda() {
    assert_both_formatters_preserve_ast(
        "call_nested_lambda_else_before_default_paren_lambda",
        "g() { f((x -> y -> a else #e -> 0), (z = 1) -> z) }\n",
    );
}

#[test]
fn tuple_lambda_ending_in_else_before_paren_lambda() {
    assert_both_formatters_preserve_ast(
        "tuple_lambda_else_before_paren_lambda",
        "g() { ((x -> a else #e -> 0), (y, z) -> y + z) }\n",
    );
}

#[test]
fn tuple_nested_lambda_ending_in_else_before_typed_lambda() {
    assert_both_formatters_preserve_ast(
        "tuple_nested_lambda_else_before_typed_lambda",
        "g() { ((x -> y -> a else #e -> 0), (z: int) -> z + 1) }\n",
    );
}

#[test]
fn named_call_arg_lambda_ending_in_else_before_zero_arg_lambda() {
    assert_both_formatters_preserve_ast(
        "named_call_arg_lambda_else_before_zero_arg_lambda",
        "g() { f(k: (x -> a else #e -> 0), () -> 42) }\n",
    );
}
