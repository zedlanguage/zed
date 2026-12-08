//! Name resolution and content-address export-hash tests for all 4 refinement
//! surface forms (`R9-04c` Bucket `A3`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::StringInterner;
use zed_resolve::{PreludeConfig, compute_unit_export_address, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::SyntaxMode;
use zed_syntax::parse_module_with_mode;

type TestRes = Result<(), Box<dyn Error>>;

fn resolve_src(src: &str, mode: SyntaxMode) -> (usize, zed_hash::Digest) {
    let mut interner = StringInterner::new();
    let prelude = PreludeConfig::standard(&mut interner);
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, mode);
    assert!(
        parsed.errors.is_empty(),
        "parse failed: {:?}",
        parsed.errors
    );
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let digest = compute_unit_export_address(&parsed.arena, &parsed.top_decls, &interner);
    (resolved.errors.len(), digest)
}

#[test]
fn resolves_all_four_refinement_forms_cleanly_in_legacy_and_dot_assign() -> TestRes {
    let src = r#"
MAX = 80;
MIN = 1;
type PosF64 = f64[> 0.0];
type FinF64 = f64[finite];
type NamedBound = int[x <= MAX];
type ShortStr = Utf8String[len MIN..=MAX];
type NonEmpty = Utf8String[len > 0];
type BoundedRat = rat[num 0.., den MIN..=MAX];
type RawLine = (s: Utf8String where !s.contains("\n"));
type Even = (x: int where x mod 2 == 0);
type ArrowWhere = (x: int where x mod 2 == 0) -> int;
type UnusedBinder = (x: int where true);
f(a: FinF64, b: RawLine, c: Even) -> int = c;
"#;
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let (errs, _) = resolve_src(src, mode);
        assert_eq!(errs, 0, "[{mode:?}] unexpected resolve errors");
    }
    Ok(())
}

#[test]
fn flags_unresolved_names_inside_refinements_and_prevents_binder_leak() -> TestRes {
    let (e1, _) = resolve_src("type T = int[x <= MISSING];\n", SyntaxMode::Legacy);
    assert!(e1 > 0, "expected unresolved error for MISSING");

    let (e2, _) = resolve_src(
        "type T = Utf8String[len 1..=MISSING];\n",
        SyntaxMode::Legacy,
    );
    assert!(e2 > 0, "expected unresolved error for MISSING");

    let (e3, _) = resolve_src(
        "type Even = (x: int where x mod 2 == 0);\nleaked = x;\n",
        SyntaxMode::Legacy,
    );
    assert!(
        e3 > 0,
        "binder `x` must not leak outside parenthesized where type"
    );
    Ok(())
}

#[test]
fn export_hash_distinguishes_refinements_and_alpha_normalizes_where_binders() -> TestRes {
    let (_, h_plain) = resolve_src("type T = f64;\n", SyntaxMode::Legacy);
    let (_, h_gt) = resolve_src("type T = f64[> 0.0];\n", SyntaxMode::Legacy);
    let (_, h_ge) = resolve_src("type T = f64[>= 0.0];\n", SyntaxMode::Legacy);
    let (_, h_fin) = resolve_src("type T = f64[finite];\n", SyntaxMode::Legacy);
    let (_, h_bogus) = resolve_src("type T = f64[bogus];\n", SyntaxMode::Legacy);
    assert_ne!(h_plain, h_gt);
    assert_ne!(h_gt, h_ge);
    assert_ne!(h_fin, h_plain);
    assert_ne!(h_fin, h_bogus);

    let (_, h_len_rng) = resolve_src("type T = Utf8String[len 1..=80];\n", SyntaxMode::Legacy);
    let (_, h_len_cmp) = resolve_src("type T = Utf8String[len > 0];\n", SyntaxMode::Legacy);
    assert_ne!(h_len_rng, h_len_cmp);

    let (_, h_even_x) = resolve_src(
        "type T = (x: int where x mod 2 == 0);\n",
        SyntaxMode::Legacy,
    );
    let (_, h_even_y) = resolve_src(
        "type T = (y: int where y mod 2 == 0);\n",
        SyntaxMode::Legacy,
    );
    let (_, h_mod3) = resolve_src(
        "type T = (x: int where x mod 3 == 0);\n",
        SyntaxMode::Legacy,
    );
    assert_eq!(h_even_x, h_even_y, "where binders must be alpha-normalized");
    assert_ne!(h_even_x, h_mod3);

    // Local helper referenced inside every refinement form enters export hash deterministically.
    let scc_tpl = r#"
local LIM = 10;
local helper(
  a: f64[> LIM],
  b: int[0..=LIM, > 2],
  c: Utf8String[len 1..=LIM],
  d: Utf8String[len > LIM],
  e: (w: int where w < LIM),
  g: int where LIM > 0,
  k: f64[finite],
  u: f64[bogus],
) -> int = b;
entry() -> int = helper(1.0, 3, "ok", "x", 1, 2, 1.0, 1.0);
"#;
    let (_, h_loc_a) = resolve_src(scc_tpl, SyntaxMode::Legacy);
    let (_, h_loc_b) = resolve_src(
        &scc_tpl.replace("local LIM = 10;", "local LIM = 20;"),
        SyntaxMode::Legacy,
    );
    assert_ne!(h_loc_a, h_loc_b);
    Ok(())
}
