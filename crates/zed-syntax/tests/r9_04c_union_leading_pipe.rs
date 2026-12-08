//! Regression and PEG-parity tests for `C3` (optional leading `|` on union `type` aliases).
//!
//! Covers single-line and multi-line leading-`|` aliases (`design/03-02` `Signal`,
//! `design/03-06` `IoReason`), plain `format_module` and canonical `CanonFmt` round-trip
//! idempotence and comment preservation, negative rejections (`||`, empty `|`, repeated `|`,
//! missing `=`, non-alias type positions), and `zed/grammar/syntax.peg` structural parity.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::Path;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::peg::{PegExpr, parse_peg, verify_peg};
use zed_syntax::{
    SyntaxMode, check_modules_structurally_equal_with_mode, format_module_with_mode,
    format_source_canonical_with_mode, parse_module_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

const SIGNAL_ALIAS: &str = "\
type Signal =
  | #sigint  | #sigterm | #sighup  | #sigkill | #sigquit | #sigpipe
  | #sigabrt | #sigsegv | #sigfpe  | #sigill  | #sigbus  | #sigalrm
  | #sigusr1 | #sigusr2 | #sigchld | #sigstop | #sigtstp | #sigcont
  | #sigxcpu | #sigxfsz | #other(number: int);
";

const IO_REASON_ALIAS: &str = "\
type IoReason =
  | #notFound | #notAFile | #notADirectory | #denied | #exists | #busy
  | #noSpace | #limit | #tooLarge | #badName | #notExecutable | #refused
  | #unreachable | #lost | #deviceError | #unsupported | #other(code: int);
";

fn assert_ast_equal(a_src: &str, b_src: &str, mode: SyntaxMode) -> TestRes {
    let mut ia = Interner::new();
    let pa = parse_module_with_mode(FileId(0), a_src, &mut ia, mode);
    assert!(
        pa.errors.is_empty(),
        "parse A failed in {mode:?}: {:?}",
        pa.errors
    );
    let mut ib = Interner::new();
    let pb = parse_module_with_mode(FileId(1), b_src, &mut ib, mode);
    assert!(
        pb.errors.is_empty(),
        "parse B failed in {mode:?}: {:?}",
        pb.errors
    );
    check_modules_structurally_equal_with_mode(
        &pa.arena,
        &ia,
        &pa.top_decls,
        &pb.arena,
        &ib,
        &pb.top_decls,
        mode,
    )
    .map_err(|m| format!("AST mismatch: {m:?}"))?;
    Ok(())
}

fn assert_roundtrip_both_formatters(src: &str, mode: SyntaxMode) -> TestRes {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, mode);
    assert!(
        parsed.errors.is_empty(),
        "parse failed in {mode:?}: {:?}",
        parsed.errors
    );

    let plain_out = format_module_with_mode(&parsed.arena, &interner, &parsed.top_decls, mode);
    assert_ast_equal(src, &plain_out, mode)?;
    let mut interner2 = Interner::new();
    let reparsed = parse_module_with_mode(FileId(1), &plain_out, &mut interner2, mode);
    assert!(
        reparsed.errors.is_empty(),
        "plain formatted output failed reparse: {:?}",
        reparsed.errors
    );
    let plain_twice =
        format_module_with_mode(&reparsed.arena, &interner2, &reparsed.top_decls, mode);
    assert_eq!(plain_out, plain_twice, "plain Fmt must be idempotent");

    let canon1 = format_source_canonical_with_mode(FileId(0), src, mode)?;
    assert_ast_equal(src, &canon1.formatted, mode)?;
    let canon2 = format_source_canonical_with_mode(FileId(1), &canon1.formatted, mode)?;
    assert_eq!(
        canon1.formatted, canon2.formatted,
        "CanonFmt must be idempotent"
    );
    Ok(())
}

#[test]
fn leading_pipe_type_aliases_parse_and_match_non_leading_ast() -> TestRes {
    let pairs = [
        (
            "type Signal = | #sigint | #sigterm;",
            "type Signal = #sigint | #sigterm;",
        ),
        (
            "local type Status = | #ok | #err(int);",
            "local type Status = #ok | #err(int);",
        ),
        (
            "type Opt(T) = | #some(T) | #none;",
            "type Opt(T) = #some(T) | #none;",
        ),
        ("type Single = | #only;", "type Single = #only;"),
        (
            "type FnU = | (int -> int) | (bool -> bool);",
            "type FnU = (int -> int) | (bool -> bool);",
        ),
        (
            "type Res(A) = | #ok(A) | #err for A in int | bool;",
            "type Res(A) = #ok(A) | #err for A in int | bool;",
        ),
    ];

    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        for (lead, plain) in pairs {
            assert_ast_equal(lead, plain, mode)?;
            assert_roundtrip_both_formatters(lead, mode)?;
        }
    }
    Ok(())
}

#[test]
fn design_signal_and_io_reason_multiline_aliases_roundtrip_cleanly() -> TestRes {
    let commented = "\
// Signal family with leading pipe per design/03-02.
type Signal =
  | #sigint
  | #sigterm
  | #other(number: int);
";
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        assert_roundtrip_both_formatters(SIGNAL_ALIAS, mode)?;
        assert_roundtrip_both_formatters(IO_REASON_ALIAS, mode)?;
        assert_roundtrip_both_formatters(commented, mode)?;
        let canon = format_source_canonical_with_mode(FileId(0), commented, mode)?;
        assert!(
            canon
                .formatted
                .contains("// Signal family with leading pipe per design/03-02."),
            "CanonFmt dropped comment on leading-pipe alias"
        );
    }
    Ok(())
}

#[test]
fn invalid_leading_pipe_forms_and_non_alias_positions_are_rejected() {
    let invalid_cases = [
        "type Empty = |;",
        "type DoublePipe = || #a;",
        "type TwoPipes = | | #a;",
        "type TrailingPipe = | #a | #b |;",
        "type MissingEq | #a;",
        "f(x: | #a | #b) -> int = 0;",
        "f() -> | #a | #b = #a;",
        "struct S { x: | #a | #b }",
        "x: | #a | #b = #a;",
        "f(x: any) -> bool = x is | #a | #b;",
    ];
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        for src in invalid_cases {
            let mut interner = Interner::new();
            let parsed = parse_module_with_mode(FileId(0), src, &mut interner, mode);
            assert!(
                !parsed.errors.is_empty(),
                "expected syntax error in {mode:?} for invalid input `{src}`"
            );
        }
    }
}

#[test]
fn syntax_peg_type_decl_allows_optional_leading_pipe_and_verifies_cleanly() -> TestRes {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/grammar/syntax.peg");
    let src = fs::read_to_string(&path)?;
    let grammar = parse_peg(&src)?;
    let report = verify_peg(&grammar, zed_syntax::SYNTAX_EXTERNAL_RULES)
        .map_err(|errs| format!("PEG verification failed: {errs:?}"))?;
    assert!(!report.rules.is_empty());
    let type_decl = grammar
        .rules
        .iter()
        .find(|r| r.name == "TypeDecl")
        .ok_or("missing TypeDecl rule in zed/grammar/syntax.peg")?;
    let has_opt_pipe = type_decl.alternatives.iter().any(|alt| {
        matches!(
            &alt.expr,
            PegExpr::Seq(items) if items.iter().any(|item| matches!(
                item,
                PegExpr::Optional(inner) if matches!(inner.as_ref(), PegExpr::Literal(s) if s == "|")
            ))
        )
    });
    assert!(
        has_opt_pipe,
        "TypeDecl rule must include optional leading `|` (`'|'?`)"
    );
    Ok(())
}
