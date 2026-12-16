//! Failing-first adversarial round-trip & idempotence tests for `else` expressions
//! in `for` comprehension generators before arrow-bound generators (`k -> v in m`, `_ -> v in m`).

use zed_intern::StringInterner;
use zed_span::FileId;
use zed_syntax::{
    check_modules_structurally_equal, format_module, format_source_canonical, parse_module,
};

fn assert_roundtrip_and_idempotent(src: &str) -> Result<(), String> {
    let mut i0 = StringInterner::new();
    let p0 = parse_module(FileId(1), src, &mut i0);
    assert!(
        p0.errors.is_empty(),
        "initial parse errors: {:?}",
        p0.errors
    );

    // 1. Canonical formatter (`format_source_canonical`)
    let c1 = format_source_canonical(FileId(1), src).map_err(|e| format!("{e:?}"))?;
    let mut i1 = StringInterner::new();
    let p1 = parse_module(FileId(2), &c1.formatted, &mut i1);
    assert!(
        p1.errors.is_empty(),
        "canon output failed to parse:\n{}\nerrors: {:?}",
        c1.formatted,
        p1.errors
    );
    assert!(
        check_modules_structurally_equal(
            &p0.arena,
            &i0,
            &p0.top_decls,
            &p1.arena,
            &i1,
            &p1.top_decls
        )
        .is_ok(),
        "canon changed AST semantics!\ninput:\n{src}\ncanon:\n{}",
        c1.formatted
    );
    let c2 = format_source_canonical(FileId(2), &c1.formatted).map_err(|e| format!("{e:?}"))?;
    assert_eq!(c1.formatted, c2.formatted, "canon is not idempotent");

    // 2. AST formatter (`format_module`)
    let f1 = format_module(&p0.arena, &i0, &p0.top_decls);
    let mut i2 = StringInterner::new();
    let pf1 = parse_module(FileId(3), &f1, &mut i2);
    assert!(
        pf1.errors.is_empty(),
        "format_module output failed to parse:\n{f1}\nerrors: {:?}",
        pf1.errors
    );
    assert!(
        check_modules_structurally_equal(
            &p0.arena,
            &i0,
            &p0.top_decls,
            &pf1.arena,
            &i2,
            &pf1.top_decls
        )
        .is_ok(),
        "format_module changed AST semantics!\ninput:\n{src}\nformatted:\n{f1}"
    );
    Ok(())
}

#[test]
fn else_before_wild_arrow_generator_in_for_preserves_ast() -> Result<(), String> {
    assert_roundtrip_and_idempotent(
        "f(a: int, m: int) = for x in (a else #e -> 1), _ -> v in m { v };\n",
    )
}

#[test]
fn else_before_named_arrow_generator_in_for_preserves_ast() -> Result<(), String> {
    assert_roundtrip_and_idempotent(
        "f(a: int, m: int) = for x in (a else #e -> 1), k -> v in m { k + v };\n",
    )
}

#[test]
fn else_before_plain_generator_in_for_remains_clean() -> Result<(), String> {
    assert_roundtrip_and_idempotent(
        "f(a: int, ys: [int]) = for x in a else #e -> 1, y in ys { x + y };\n",
    )
}
