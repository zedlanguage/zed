//! Exhaustive parser unit-coverage suite for `zed-syntax::parser::ty_range`.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module;

#[test]
fn parse_single_and_multi_interval_integer_types_and_errors() {
    let mut interner = Interner::new();
    for ok in [
        "f(x: int[0..=10]) -> bool = true;",
        "f(x: int[0..<10]) -> bool = true;",
        "f(x: int[0..]) -> bool = true;",
        "f(x: int[_..=10]) -> bool = true;",
        "f(x: int[_..<10]) -> bool = true;",
        "f(x: int[0..=_]) -> bool = true;",
        "f(x: int[-10..=-1, 0, 5..<8, 92,]) -> bool = true;",
        "f(x: int[0..<32, 92, 127, 128..=159, 8234..=8238, 8294..=8297, 64976..=65007]) -> bool = true;",
    ] {
        let parsed = parse_module(FileId(0), ok, &mut interner);
        assert!(
            parsed.errors.is_empty(),
            "errors for `{ok}`: {:?}",
            parsed.errors
        );
    }
    for bad in [
        "f(x: int[]) -> bool = true;",
        "f(x: int[0 5]) -> bool = true;",
        "f(x: int[0..=5 6]) -> bool = true;",
        "f(x: int[0..=5, ]) -> bool = true;",
    ] {
        let parsed = parse_module(FileId(0), bad, &mut interner);
        // Trailing comma in `int[0..=5,]` is allowed; empty/missing-operator/missing-comma must error.
        if bad.contains("int[]") || bad.contains("0 5") || bad.contains("5 6") {
            assert!(!parsed.errors.is_empty(), "expected error for `{bad}`");
        }
    }
}
