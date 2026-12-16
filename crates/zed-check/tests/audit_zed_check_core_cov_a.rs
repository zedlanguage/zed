//! Coverage tests (part A) for `codec/surface.rs` and `where_refine/container.rs`
//! (disjoint `zed-check` core soundness audit).

#![forbid(unsafe_code)]

use zed_check::{check_unit, standard_prelude_with_collections};
use zed_diag::Severity;
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::ast::SyntaxMode;
use zed_syntax::parser::{parse_module_with_mode, parse_module_with_prelude};

fn check_src(src: &str) -> Vec<String> {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let out = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
    );
    out.diags
        .as_slice()
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| format!("{}: {}", d.code, d.headline))
        .collect()
}

fn check_with_prelude(user_src: &str, prelude_src: &str) -> Vec<String> {
    let mut full = String::with_capacity(user_src.len() + prelude_src.len() + 2);
    full.push_str(user_src);
    full.push('\n');
    let start = full.len() as u32;
    full.push_str(prelude_src);
    let mut interner = Interner::new();
    let parsed = parse_module_with_prelude(
        FileId(0),
        &full,
        &mut interner,
        SyntaxMode::DotAssign,
        Some(start),
    );
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let out = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
    );
    out.diags
        .as_slice()
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| format!("{}: {}", d.code, d.headline))
        .collect()
}

#[test]
fn cov_where_refine_container_nested_extra_implies() {
    let src = r#"
struct Boxed { items: [int][len > 0] }
struct BoxedBig { items: [int][len > 5] }
ok_nested_elem(xs: [[[int][len > 5]]]) -> [[[int][len > 0]]] { xs }
bad_nested_elem(xs: [[[int][len > 0]]]) -> [[[int][len > 5]]] { xs }
ok_nested_tuple(xs: [([int][len > 5], int)]) -> [([int][len > 0], int)] { xs }
bad_nested_tuple(xs: [([int][len > 0], int)]) -> [([int][len > 5], int)] { xs }
bad_nested_scalar(xs: [[int][len > 0]]) -> [[int][len > 5]] { xs }
ok_nested_struct(xs: [BoxedBig]) -> [BoxedBig] { xs }
"#;
    let errs = check_src(src);
    assert!(
        errs.len() >= 3,
        "expected >= 3 nested extra errors, got: {errs:?}"
    );
}

#[test]
fn cov_where_refine_container_extra_implies_and_card_keys() {
    let ok_src = r#"
card_keys_b() -> Set(bool)[card == 2] { {true, false} }
card_keys_a() -> Set(#a | #b)[card == 2] { {#a, #b} }
nested_elem_ok(xs: [[(x: int where x > 10)]]) -> [[(x: int where x > 0)]] {
    xs
}
nested_tuple_ok(
    t: [((x: int where x > 10), (y: int where y > 5))]
) -> [((x: int where x > 0), (y: int where y > 0))] {
    t
}
"#;
    let errs = check_src(ok_src);
    assert!(errs.is_empty(), "unexpected errors: {errs:?}");

    let bad_src = r#"
nested_elem_bad(xs: [[[(x: int where x > 0)]]]) -> [[[(x: int where x > 10)]]] {
    xs
}
nested_elem_ok3(xs: [[[(x: int where x > 10)]]]) -> [[[(x: int where x > 0)]]] {
    xs
}
nested_tuple_bad(
    t: [((x: int where x > 0), (y: int where y > 0))]
) -> [((x: int where x > 10), (y: int where y > 5))] {
    t
}
nested_tuple_bad2(
    t: [[((x: int where x > 0), (y: int where y > 0))]]
) -> [[((x: int where x > 10), (y: int where y > 5))]] {
    t
}
nested_scalar_bad(xs: [[int][len > 0]]) -> [[int][len > 5]] {
    xs
}
nested_rec_ok(xs: [{ a: (x: int where x > 10) }]) -> [{ a: (x: int where x > 0) }] {
    xs
}
nested_rec_bad(xs: [{ a: (x: int where x > 0) }]) -> [{ a: (x: int where x > 10) }] {
    xs
}
"#;
    let bad_errs = check_src(bad_src);
    assert!(
        bad_errs.len() >= 3,
        "expected >= 3 errors, got: {bad_errs:?}"
    );
}

#[test]
fn cov_codec_surface_constructors_compose_and_errors() {
    let prelude = r#"
bin_u8() -> int { 0 }
bin_f32() -> int { 0 }
bin_hex() -> int { 0 }
utf8Text() -> int { 0 }
utf8TextReplace() -> int { 0 }
utf16Text() -> int { 0 }
utf16Units() -> int { 0 }
escaped() -> int { 0 }
lines() -> int { 0 }
textLines() -> int { 0 }
csv() -> int { 0 }
gzip() -> int { 0 }
tar() -> int { 0 }
other_fn(x: int) -> int { x }
then(a: int, b: int) -> int { a + b }
via(x: Bytes | String | int, c: int) -> int { c }
decode(c: int, x: Bytes | String | int) -> int { c }
encode(c: int, x: Bytes | String | int) -> int { c }
prelude_internal() -> int { bin_u8() }
"#;
    let user = r#"
user_helper() -> int { 1 }
ok_codecs(raw: Bytes, text: String, n: int) -> int {
    c1 = bin_u8();
    c2 = bin_f32();
    c3 = bin_hex();
    c4 = utf8Text();
    c5 = utf8TextReplace();
    c6 = utf16Text();
    c7 = utf16Units();
    c8 = escaped();
    c9 = lines();
    c10 = textLines();
    c11 = csv();
    c12 = gzip();
    c13 = tar();
    _o = other_fn(user_helper());
    chain = then(c3, c4);
    _v1 = via(raw, chain);
    _v2 = raw.via(c4);
    _v3 = raw.via(c5);
    _v4 = via(raw, c1);
    _d1 = decode(c4, raw);
    _e1 = encode(c4, text);
    _d2 = decode(c8, text);
    _e2 = encode(c8, text);
    _k = c2 + c6 + c7 + c9 + c10 + c11 + c12 + c13 + n;
    0
}
bad_codecs(raw: Bytes, text: String) -> int {
    c1 = bin_u8();
    c4 = utf8Text();
    not_codec = 42;
    _bad_then_1 = then(not_codec, c4);
    _bad_then_2 = then(c4, not_codec);
    _bad_then_compat = then(c4, c1);
    _bad_dec = decode(c4, text);
    _bad_enc = encode(c4, raw);
    _bad_via = via(text, c4);
    0
}
"#;
    let errs = check_with_prelude(user, prelude);
    let codec_errs: Vec<_> = errs
        .iter()
        .filter(|e| e.contains("codec") || e.contains("decode wire mismatch"))
        .collect();
    assert!(
        codec_errs.len() >= 6,
        "expected >= 6 codec errors, got: {errs:?}"
    );
}
