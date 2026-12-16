//! Regression tests for P1-1: `E_UNKNOWN_FIELD` ranks actual struct/record fields strictly
//! ahead of unary UFCS functions and excludes the enclosing recursive function.

#![forbid(unsafe_code)]

use std::error::Error;
use zed_check::check_module_source;
use zed_intern::Interner;
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

fn check_repairs(src: &str) -> Result<Vec<String>, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (_parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    let diag = typed
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code.as_str() == "E_UNKNOWN_FIELD")
        .ok_or("expected E_UNKNOWN_FIELD diagnostic")?;
    Ok(diag.repairs.iter().map(|r| r.description.clone()).collect())
}

#[test]
fn unknown_field_ranks_struct_fields_before_ufcs_and_excludes_enclosing_fn() -> TestRes {
    let src = "struct Point { x: int, y: int }\nf(p: Point) -> int = p.z;\n";
    let repairs = check_repairs(src)?;
    assert!(!repairs.is_empty(), "expected field typo repairs");
    assert!(
        repairs.iter().all(|r| !r.contains("`f`")),
        "enclosing function `f` must never be suggested: {repairs:?}"
    );
    assert!(
        repairs[0].contains("`x`") || repairs[0].contains("`y`"),
        "actual struct field must be ranked first: {repairs:?}"
    );
    Ok(())
}

#[test]
fn unknown_field_still_suggests_non_enclosing_ufcs_when_no_field_matches() -> TestRes {
    let src = "\
struct Boxed { value: int }
length(b: Boxed) -> int = b.value;
caller(b: Boxed) -> int = b.lenth;
";
    let repairs = check_repairs(src)?;
    assert!(
        repairs.iter().any(|r| r.contains("`length`")),
        "expected UFCS typo repair `length`, got {repairs:?}"
    );
    Ok(())
}

#[test]
fn unknown_field_caps_combined_field_and_ufcs_suggestions_at_three() -> TestRes {
    let src = "\
struct Rec { xa: int, xb: int }
xc(r: Rec) -> int = r.xa;
xd(r: Rec) -> int = r.xb;
caller(r: Rec) -> int = r.xz;
";
    let repairs = check_repairs(src)?;
    assert_eq!(repairs.len(), 3, "expected 3 capped repairs: {repairs:?}");
    assert!(
        repairs[0].contains("`xa`") || repairs[0].contains("`xb`"),
        "first repair must be a struct field: {repairs:?}"
    );
    assert!(
        repairs[1].contains("`xa`") || repairs[1].contains("`xb`"),
        "second repair must be a struct field: {repairs:?}"
    );
    Ok(())
}

#[test]
fn unknown_field_in_record_with_update_suggests_struct_fields() -> TestRes {
    let src = "struct Point { x: int, y: int }\nf(p: Point) -> Point = p with { z = 1 };\n";
    let repairs = check_repairs(src)?;
    assert!(
        repairs
            .iter()
            .any(|r| r.contains("`x`") || r.contains("`y`")),
        "expected struct field suggestion in `with` update, got {repairs:?}"
    );
    Ok(())
}

#[test]
fn record_ctor_label_positional_and_duplicate_field_diagnostics() -> TestRes {
    let cases = [
        "struct Point { x: int, y: int }\nf() -> Point = Point(1, 2);\n",
        "struct Point { x: int, y: int }\nf() -> Point = Point(xa: 1, y: 2);\n",
        "f() -> { x: int } = { x: 1, x: 2 };\n",
        "struct Point { x: int, y: int }\nf(p: Point) -> Point = p with { x = 1, x = 2 };\n",
        "struct Inner { a: int }\nstruct Outer { inner: Inner }\nf(o: Outer) -> Outer = o with { inner.b = 1 };\n",
        "struct Inner { a: int }\nstruct Outer { inner: Inner }\nf(o: Outer) -> Outer = o with { inner.a = 1, inner.b = 2 };\n",
    ];
    for src in cases {
        let mut interner = Interner::new();
        let (_p, _r, typed) = check_module_source(FileId(0), src, &mut interner);
        assert!(
            !typed.diags.is_empty(),
            "expected diagnostic for case:\n{src}"
        );
    }
    Ok(())
}
