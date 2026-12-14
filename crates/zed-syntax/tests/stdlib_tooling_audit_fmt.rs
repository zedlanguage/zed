//! Regression tests for `CanonFmt` postfix chain comment anchoring
//! (`crates/zed-syntax/src/format/canon_expr.rs`).

#![forbid(unsafe_code)]

use std::error::Error;
use zed_span::FileId;
use zed_syntax::{SyntaxMode, format_source_canonical_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

fn fmt_idempotent(src: &str) -> Result<String, Box<dyn Error>> {
    let once = format_source_canonical_with_mode(FileId(0), src, SyntaxMode::DotAssign)?.formatted;
    let twice =
        format_source_canonical_with_mode(FileId(0), &once, SyntaxMode::DotAssign)?.formatted;
    assert_eq!(once, twice, "CanonFmt must be strictly idempotent");
    for (idx, line) in once.lines().enumerate() {
        assert!(
            line.chars().count() <= 110,
            "line {} exceeds 110 cols ({} cols): {line}",
            idx + 1,
            line.chars().count()
        );
    }
    Ok(once)
}

#[test]
fn canon_fmt_preserves_comments_across_postfix_field_and_loop_chains() -> TestRes {
    let src = "\
sum_loop(xs: [int]) -> int {
    for x in xs {
        acc' = acc + x;
    } // trailing loop comment
    .acc
}
";
    let out = fmt_idempotent(src)?;
    assert!(out.contains("// trailing loop comment"), "{out}");
    assert!(out.contains(".acc"), "{out}");
    Ok(())
}

#[test]
fn canon_fmt_preserves_comments_on_index_optional_field_and_fluent_chains() -> TestRes {
    let src = "\
struct Boxed { val: int }
Boxed.bump(d: int) -> Boxed = this;

pick(xs: [Boxed], b: Boxed) -> int {
    .a = xs // before index
        [0] // before field
        .val;
    .c = b // before method
        .bump(1) // before chained method
        .bump(2) // before final field
        .val;
    a + c
}
";
    let out = fmt_idempotent(src)?;
    for expected in [
        "// before index",
        "// before field",
        "// before method",
        "// before chained method",
        "// before final field",
    ] {
        assert!(out.contains(expected), "missing `{expected}` in:\n{out}");
    }
    Ok(())
}

#[test]
fn canon_fmt_does_not_steal_comments_inside_index_or_call_args() -> TestRes {
    let src = "\
struct Acc { v: int }
Acc.add(n: int) -> Acc = this;

nested(xs: [Acc]) -> int {
    .a = xs[
        // inside index expr
        0
    ].add(
        // inside call arg
        7
    ).v;
    a
}
";
    let out = fmt_idempotent(src)?;
    let idx_open = out.find("xs[").ok_or("missing index open bracket")?;
    let inside_idx = out
        .find("// inside index expr")
        .ok_or("missing inside index comment")?;
    let idx_close = out.find("0]").ok_or("missing index close bracket")?;
    assert!(
        idx_open < inside_idx && inside_idx < idx_close,
        "comment inside `[...]` must stay inside brackets:\n{out}"
    );
    let call_open = out.find(".add(").ok_or("missing method call open")?;
    let inside_call = out
        .find("// inside call arg")
        .ok_or("missing inside call comment")?;
    let field_v = out.find(".v").ok_or("missing trailing .v")?;
    assert!(
        call_open < inside_call && inside_call < field_v,
        "comment inside `.add(...)` must stay inside call:\n{out}"
    );
    Ok(())
}
