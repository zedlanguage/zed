//! Adversarial audit and coverage closure tests for `zed-syntax` formatting and parsing.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{
    FormatOptions, SyntaxMode, format_expr_with_mode, format_module, format_module_with_mode,
    format_stmt_with_mode, parse_module, parse_module_with_mode,
};

#[test]
fn format_dot_assign_options_and_mode_bridges() {
    let legacy_opts = FormatOptions::legacy();
    assert_eq!(legacy_opts.mode, SyntaxMode::Legacy);
    let dot_opts = FormatOptions::dot_assign();
    assert_eq!(dot_opts.mode, SyntaxMode::DotAssign);

    // Parse in Legacy mode (no stmt_dot_meta) and format in DotAssign mode to exercise fallback path.
    let src_legacy = "f() {\n    local a: int = 1;\n    b, _ = (2, 3);\n    a + b\n}\n";
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(1), src_legacy, &mut interner, SyntaxMode::Legacy);
    assert!(parsed.errors.is_empty(), "errors: {:?}", parsed.errors);
    let out_dot = format_module_with_mode(
        &parsed.arena,
        &interner,
        &parsed.top_decls,
        SyntaxMode::DotAssign,
    );
    assert!(out_dot.contains(".b, _ = (2, 3);"), "got:\n{out_dot}");

    // Exercise format_stmt_with_mode and format_expr_with_mode directly.
    if let Some(zed_syntax::ast::Decl::Function { body, .. }) =
        parsed.arena.decl(parsed.top_decls[0])
    {
        let e_txt = format_expr_with_mode(&parsed.arena, &interner, *body, SyntaxMode::DotAssign);
        assert!(e_txt.contains("a: int = 1;"), "got:\n{e_txt}");
        if let Some(zed_syntax::ast::Expr::Block { stmts, .. }) = parsed.arena.expr(*body) {
            let s_txt =
                format_stmt_with_mode(&parsed.arena, &interner, stmts[0], SyntaxMode::DotAssign);
            assert_eq!(s_txt, "a: int = 1;");
        }
    }
}

#[test]
fn format_dot_assign_typed_wild_rec_destruct_and_ack_push() {
    let src_dot = "\
val: int = 1;
f(r: { x: int, y: int, z: int }) {
    .ack = port <- 42;
    { x: .rx, y: _, .z } = r;
    .(p, _) = (rx, z);
    p + ack
}
";
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(2), src_dot, &mut interner, SyntaxMode::DotAssign);
    assert!(parsed.errors.is_empty(), "errors: {:?}", parsed.errors);
    let out = format_module_with_mode(
        &parsed.arena,
        &interner,
        &parsed.top_decls,
        SyntaxMode::DotAssign,
    );
    assert!(out.contains("val: int = 1;"), "got:\n{out}");
    assert!(out.contains(".ack = port <- 42;"), "got:\n{out}");
    assert!(out.contains("{ x: .rx, y: _, .z } = r;"), "got:\n{out}");

    // Exercise plain multi-target + wild Decl::Bind and Decl::Push exposed ack directly.
    let src_leg = "a, _ = (1, 2);\n";
    let mut interner_l = Interner::new();
    let parsed_l = parse_module_with_mode(FileId(6), src_leg, &mut interner_l, SyntaxMode::Legacy);
    assert!(
        parsed_l.errors.is_empty(),
        "legacy errors: {:?}",
        parsed_l.errors
    );
    let out_l = format_module_with_mode(
        &parsed_l.arena,
        &interner_l,
        &parsed_l.top_decls,
        SyntaxMode::Legacy,
    );
    assert!(out_l.contains("a, _ = (1, 2);"), "got:\n{out_l}");

    let mut interner_p = Interner::new();
    let parsed_p = parse_module_with_mode(
        FileId(7),
        "f() {\n    @tag\n    .ack = port <- 7;\n    ack\n}\n",
        &mut interner_p,
        SyntaxMode::DotAssign,
    );
    assert!(parsed_p.errors.is_empty(), "errors: {:?}", parsed_p.errors);
    let out_p = format_module_with_mode(
        &parsed_p.arena,
        &interner_p,
        &parsed_p.top_decls,
        SyntaxMode::DotAssign,
    );
    assert!(out_p.contains(".ack = port <- 7;"), "got:\n{out_p}");

    // Re-parse formatted output to guarantee syntactic round-trip fidelity.
    let mut interner2 = Interner::new();
    let reparsed = parse_module_with_mode(FileId(3), &out, &mut interner2, SyntaxMode::DotAssign);
    assert!(
        reparsed.errors.is_empty(),
        "reparse errors: {:?}\n{out}",
        reparsed.errors
    );
}

#[test]
fn format_decl_local_sig_local_method_grammar_and_multi_type_params() {
    let src = "\
import foo.bar.{a, b};
local sig_val: int;
local type Pair(A, B) = (A, B);
local struct GrammarTok grammar { \"ok\" }
local struct Rec(A, B) { x: A, y: B }
local Rec.sum(a: int, b: int) -> int = a + b;
Rec.zero -> int = 0;
";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(4), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let formatted = format_module(&parsed.arena, &interner, &parsed.top_decls);
    assert!(
        formatted.contains("local sig_val: int;"),
        "got:\n{formatted}"
    );
    assert!(
        formatted.contains("local type Pair(A, B) = (A, B);"),
        "got:\n{formatted}"
    );
    assert!(
        formatted.contains("local struct GrammarTok grammar { "),
        "got:\n{formatted}"
    );
    assert!(
        formatted.contains("local Rec.sum(a: int, b: int) -> int"),
        "got:\n{formatted}"
    );
    assert!(
        formatted.contains("import foo.bar.{a, b};"),
        "got:\n{formatted}"
    );

    let mut interner2 = Interner::new();
    let reparsed = parse_module(FileId(5), &formatted, &mut interner2);
    assert!(
        reparsed.errors.is_empty(),
        "reparse errors: {:?}\n{formatted}",
        reparsed.errors
    );
}
