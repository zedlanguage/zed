//! `R6-01b` facet wiring through `check_unit`: unit-body lowering
//! (`facet_wire::units_lower`), call-site tensor shapes (`facet_wire::shapes`),
//! taint, and `@cryptosafe` secret index / loop rejection, including every
//! fail-open path of the partial unit lowering.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::effects::{E_CRYPTOSAFE_SECRET_INDEX, E_CRYPTOSAFE_SECRET_LOOP};
use zed_check::facet_wire::{FacetUse, check_unit_bodies, scan_facet_use};
use zed_check::tensor::E_TENSOR_SHAPE_MISMATCH;
use zed_check::unit_check::UnitCheckEnv;
use zed_check::{
    CheckConfig, check_module_source_with_config, check_unit, standard_prelude_with_collections,
};
use zed_domains::units::{UnitDef, UnitSpelling};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

const MS: &str = "d: f64 with units(\"m\"), t: f64 with units(\"s\")";

fn codes_in(src: &str, dot_assign: bool) -> Vec<String> {
    let mut interner = Interner::new();
    let config = CheckConfig {
        dot_assign,
        ..CheckConfig::default()
    };
    let (_p, _r, typed) = check_module_source_with_config(FileId(0), src, &mut interner, config);
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str().to_owned())
        .collect()
}

fn codes(src: &str) -> Vec<String> {
    codes_in(src, false)
}

fn has(codes: &[String], code: &str) -> bool {
    codes.iter().any(|c| c == code)
}

fn unit_codes(codes: &[String]) -> Vec<&String> {
    codes.iter().filter(|c| c.starts_with("E_UNIT_")).collect()
}

#[test]
fn r6_facet_wire_unit_bodies_reject_each_supported_node() {
    let cases: [(String, &str); 14] = [
        (format!("f({MS}) -> f64 = {{ local a = d; a + t }};"), "E_UNIT_MISMATCH"),
        (format!("f({MS}) -> f64 = -d + t;"), "E_UNIT_MISMATCH"),
        (format!("f({MS}) -> bool = d < t;"), "E_UNIT_COMPARISON_REJECTED"),
        (format!("f({MS}) -> bool = d == t;"), "E_UNIT_COMPARISON_REJECTED"),
        (format!("f({MS}) -> bool = d != t;"), "E_UNIT_COMPARISON_REJECTED"),
        (format!("f({MS}) -> bool = d <= t;"), "E_UNIT_COMPARISON_REJECTED"),
        (format!("f({MS}) -> bool = d >= t;"), "E_UNIT_COMPARISON_REJECTED"),
        (
            format!("f({MS}) -> f64 = if d > 0.0 {{ d }} else {{ t }};"),
            "E_UNIT_COMPARISON_REJECTED",
        ),
        (format!("f({MS}) -> f64 = (d with taint(#x)) - t;"), "E_UNIT_MISMATCH"),
        (format!("f({MS}) -> f64 = (d without order) - t;"), "E_UNIT_MISMATCH"),
        (
            "f(d: f64 with units(\"m\")) -> f64 with units(\"s\") = d without units(\"m\");".into(),
            "E_UNIT_MISMATCH",
        ),
        (
            "g(z: f64 with units(\"m\")) -> f64 with units(\"m\") = z;\nf(t: f64 with units(\"s\")) -> f64 = g(t);".into(),
            "E_UNIT_RESCALE_REJECTED",
        ),
        (
            "@units(\"s\")\nf(d: f64 with units(\"m\")) -> f64 = d * 1.0 / 2.0;".into(),
            "E_UNIT_MISMATCH",
        ),
        (
            "f(d: f64 with units(\"m\")) -> f64 with units(\"km\") = { local a: f64 with units(\"s\") = d; a };".into(),
            "E_UNIT_MISMATCH",
        ),
    ];
    for (src, code) in &cases {
        let got = codes(src);
        assert!(has(&got, code), "{src}\nexpected {code}, got {got:?}");
    }
    // `.to(...)` lowers to a unit conversion; the mismatch is still found.
    let got = codes(&format!("f({MS}) -> f64 = d.to(\"km\") + t;"));
    assert!(has(&got, "E_UNIT_MISMATCH"), "{got:?}");
    // The same body passes once the units agree.
    let ok = "speed(d: f64 with units(\"m\"), t: f64 with units(\"s\")) -> f64 with units(\"m/s\") = d / t;\nmain() -> f64 = speed(10.0 with units(\"m\"), 5.0 with units(\"s\"));";
    assert!(unit_codes(&codes(ok)).is_empty());
    assert!(unit_codes(&codes_in(ok, true)).is_empty());
}

/// A sibling without a unit rule never hides an obligation elsewhere in the
/// body: each body below still reports its unit error, in both parse modes
/// (bodies using `local` are Legacy-only, since DotAssign retires it).
#[test]
fn r6_facet_wire_unit_bodies_keep_obligations_past_unsupported_nodes() {
    let g_m = "g(z: f64 with units(\"m\")) -> f64 with units(\"m\") = z;";
    let ms = "(1.0 with units(\"m\")) + (2.0 with units(\"s\"))";
    let cases: [(String, &str); 16] = [
        (format!("K: f64 = 1.0;\nf({MS}) -> f64 = d + t + K;"), "E_UNIT_MISMATCH"),
        (
            "f(d: f64 with units(\"m\"), x: f64, t: f64 with units(\"s\")) -> f64 = d + t + x;".into(),
            "E_UNIT_MISMATCH",
        ),
        (format!("f({MS}) -> f64 = d + t + (if d > 0.0 {{ 1.0 }});"), "E_UNIT_MISMATCH"),
        (format!("{g_m}\nf({MS}) -> f64 = g(z: t) + d;"), "E_UNIT_RESCALE_REJECTED"),
        (format!("{g_m}\nf({MS}) -> f64 = g(t, t) + d;"), "E_UNIT_RESCALE_REJECTED"),
        (
            format!("g(x: f64, e: f64 with units(\"m\")) -> f64 with units(\"m\") = e;\nf({MS}) -> f64 = g(t, t) + d;"),
            "E_UNIT_RESCALE_REJECTED",
        ),
        (format!("f({MS}) -> f64 = {{ local (a, b) = (d, t); a + b }};"), "E_UNIT_MISMATCH"),
        (format!("f({MS}) -> f64 = {{ emit d; d + t }};"), "E_UNIT_MISMATCH"),
        (format!("f({MS}) = {{ local a = d + t; }};"), "E_UNIT_MISMATCH"),
        (format!("f({MS}) -> bool = (d + t > 0.0) && true;"), "E_UNIT_MISMATCH"),
        (format!("main() -> f64 = if true {{ {ms} }} else {{ 0.0 }};"), "E_UNIT_MISMATCH"),
        (
            "f(a: f64 with units(\"m\"), b: f64 with units(\"s\")) -> f64 with units(\"m\") = a;\nmain() -> f64 = f(b: 1.0 with units(\"m\"), a: 2.0 with units(\"s\")) without units(\"m\");".into(),
            "E_UNIT_RESCALE_REJECTED",
        ),
        (
            "struct P { v: int }\nP.bad(a: f64 with units(\"m\"), b: f64 with units(\"s\")) -> f64 = (a + b) without units(\"m\");\nmain() -> f64 = P(v: 1).bad(1.0 with units(\"m\"), 2.0 with units(\"s\"));".into(),
            "E_UNIT_MISMATCH",
        ),
        (format!("x = {ms};\nmain() -> f64 = 0.0;"), "E_UNIT_MISMATCH"),
        // `assumedUnits` keeps its unit in both directions (`design/04-04 §4.6`).
        (
            "f(x: f64 with units(\"m\")) -> f64 with assumedUnits(\"s\") = x;\nmain() -> f64 = 0.0;".into(),
            "E_UNIT_MISMATCH",
        ),
        (
            "f(d: f64 with assumedUnits(\"m\"), t: f64 with units(\"s\")) -> f64 = d + t;".into(),
            "E_UNIT_MISMATCH",
        ),
    ];
    for (src, code) in &cases {
        for dot_assign in [false, true] {
            if dot_assign && src.contains("local ") {
                continue;
            }
            let got = codes_in(src, dot_assign);
            assert!(
                has(&got, code),
                "{src} (dot_assign={dot_assign})\nexpected {code}, got {got:?}"
            );
        }
    }
    // Valid bodies stay clean: an `assumedUnits` param meets a unitless
    // literal, and an unannotated `-> f64` result is unit-polymorphic.
    for src in [
        "f(x: f64 with assumedUnits(\"B\")) -> f64 = x + 1.0;\nmain() -> f64 = f(2.0);".to_owned(),
        format!("type T = int;\n@inline\nf({MS}) -> f64 = d / t;"),
    ] {
        for dot_assign in [false, true] {
            let got = codes_in(&src, dot_assign);
            assert!(
                unit_codes(&got).is_empty(),
                "{src}\nunexpected unit diagnostics: {got:?}"
            );
        }
    }
}

/// Calls [`check_unit_bodies`] directly, bypassing the annotation pre-check.
fn direct_body_codes(src: &str) -> Result<Vec<String>, Box<dyn Error>> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
    );
    let mut env = UnitCheckEnv::with_prelude(&mut interner)?;
    let diags = check_unit_bodies(
        &mut env,
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut typed,
        &mut interner,
    );
    Ok(diags.iter().map(|d| d.code.as_str().to_owned()).collect())
}

#[test]
fn r6_facet_wire_unit_bodies_direct_api_skips_invalid_facets() -> TestRes {
    for src in [
        format!("f({MS}) -> f64 = (d with assumedUnits(\"m\")) + t;"),
        format!("f({MS}) -> f64 = {{ local a: f64 with assumedUnits(\"m\") = d; a + t }};"),
        format!("f({MS}) -> f64 = (d without units) + t;"),
        // Unit texts that are not string literals have no unit rule.
        format!("f({MS}) -> f64 = (d with units(t)) + t;"),
        format!("f({MS}) -> f64 = (d without units(t)) + t;"),
        format!("f({MS}) -> f64 = d.to(t) + t;"),
        format!("f({MS}) -> f64 = (d without assumedUnits) + t;"),
        format!("f({MS}) -> f64 with units(\"not a unit!\") = d / t;"),
        format!(
            "g(z: f64 with units(\"zz!\")) -> f64 with units(\"m\") = 1.0 with units(\"m\");\nf({MS}) -> f64 with units(\"m/s\") = g(d) / t;"
        ),
    ] {
        let got = direct_body_codes(&src)?;
        assert!(got.is_empty(), "{src}\n{got:?}");
    }
    // An invalid unit on a function's own signature leaves only that obligation
    // unknown: the body's `m + s` mismatch is still reported. (A call to such a
    // function yields an unknown value, as in the list above.)
    for src in [
        format!("f({MS}) -> f64 = d + t;"),
        format!("f({MS}) -> f64 with units(\"not a unit!\") = d + t;"),
    ] {
        assert_eq!(
            direct_body_codes(&src)?,
            vec!["E_UNIT_MISMATCH".to_owned()],
            "{src}"
        );
    }
    Ok(())
}

#[test]
fn r6_facet_wire_prescan_reports_each_family() {
    let scan = |src: &str| {
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        scan_facet_use(&parsed.arena, &interner)
    };
    assert_eq!(scan("main() -> int = 1;"), FacetUse::default());
    let u = scan("f(x: f64 with units(\"m\")) -> f64 = x;");
    assert!(u.units && !u.taint && !u.shapes);
    assert!(scan("main() -> f64 = 1.0 with assumedUnits(\"m\");").units);
    assert!(scan("main() -> f64 = (1.0 with units(\"m\")) without units(\"m\");").units);
    assert!(scan("@units(\"m\")\nf() -> f64 = 1.0;").units);
    assert!(scan("f(x: int with taint(#a)) -> int = x;").taint);
    assert!(scan("@secret\nk: int = 1;").taint);
    assert!(scan("f(a: [f64; 2]) -> [f64; 2] = a;").shapes);
}

#[test]
fn r6_facet_wire_call_shapes_report_both_shapes_and_skip_unknowns() {
    let bad = codes(
        "first(a: [f64; 2, 3]) -> [f64; 2, 3] = a;\nswap(b: [f64; 3, 2]) -> [f64; 2, 3] = first(b);",
    );
    assert!(has(&bad, E_TENSOR_SHAPE_MISMATCH), "{bad:?}");
    let sym = codes("sq(a: [f64; n, n]) -> f64 = 1.0;\nf(b: [f64; 2, 3]) -> f64 = sq(b);");
    assert!(has(&sym, E_TENSOR_SHAPE_MISMATCH), "{sym:?}");
    let mm = "mm(a: [f64; n, m], b: [f64; m, k]) -> f64 = 1.0;\n";
    for src in [
        // Named, punned, and mixed arguments bind to their parameters.
        "first(a: [f64; 2]) -> f64 = 1.0;\nf(b: [f64; 3]) -> f64 = first(a: b);".to_owned(),
        "first(a: [f64; 2]) -> f64 = 1.0;\nf(a: [f64; 3]) -> f64 = first(a:);".to_owned(),
        "g(k: int, a: [f64; 2]) -> f64 = 1.0;\nf(b: [f64; 3]) -> f64 = g(1, a: b);".to_owned(),
        // `m` is shared across arguments: 3 != 4.
        format!("{mm}f(x: [f64; 2, 3], y: [f64; 4, 5]) -> f64 = mm(x, y);"),
        format!("{mm}f(x: [f64; 2, 3], y: [f64; 4, 5]) -> f64 = mm(b: y, a: x);"),
        // The caller's own `n` is shared across its parameters: 2 != 3.
        "h(a: [f64; 2], b: [f64; 3]) -> f64 = 1.0;\nf(x: [f64; n], y: [f64; n]) -> f64 = h(x, y);"
            .to_owned(),
    ] {
        let got = codes(&src);
        let n = got.iter().filter(|c| *c == E_TENSOR_SHAPE_MISMATCH).count();
        assert_eq!(n, 1, "{src}\n{got:?}");
    }
    // A repeated call reuses the cached verdict and still reports at each call.
    let rep = codes(&format!(
        "{mm}f(x: [f64; 2, 3], y: [f64; 4, 5]) -> f64 = mm(x, y) + mm(x, y);"
    ));
    let n = rep.iter().filter(|c| *c == E_TENSOR_SHAPE_MISMATCH).count();
    assert_eq!(n, 2, "{rep:?}");
    for src in [
        "first(a: [f64; 2, 3]) -> [f64; 2, 3] = a;\nsame(b: [f64; 2, 3]) -> [f64; 2, 3] = first(b);",
        "len3(a: [f64; n]) -> f64 = 1.0;\nf(b: [f64; 3]) -> f64 = len3(b);",
        "first(a: [f64; 2]) -> f64 = 1.0;\nf(b: [f64; 2]) -> f64 = first(a: b);",
        "mm(a: [f64; n, m], b: [f64; m, k]) -> f64 = 1.0;\nf(x: [f64; 2, 3], y: [f64; 3, 5]) -> f64 = mm(x, y) + mm(b: y, a: x);",
        "id(a) = a;\nf(b: [f64; 3]) -> [f64; 3] = id(b);",
        "first(a: [f64; 2]) -> f64 = 1.0;\nf(b: [f64]) -> f64 = first(b);",
        "first(a: [f64; 2]) -> f64 = 1.0;\nf(b: f64) -> f64 = first(3.0) + b;",
        "first(a: [f64; 2]) -> f64 = 1.0;\nfirst(a: [f64; 4], k: int) -> f64 = 2.0;\nf(b: [f64; 3]) -> f64 = first(b);",
        "f(b: [f64; 3]) -> f64 = { inner(y: [f64; 2]) -> f64 = 1.0; inner(b) };",
        "bad(a: [f64; -2]) -> f64 = 1.0;\nf(b: [f64; 3]) -> f64 = bad(b);",
        "type M = [f64; 2, 2];\nmain() -> int = 0;",
    ] {
        let got = codes(src);
        assert!(!has(&got, E_TENSOR_SHAPE_MISMATCH), "{src}\n{got:?}");
    }
}

#[test]
fn r6_facet_wire_taint_and_cryptosafe_leaks() {
    let t_bad =
        "render(q: Utf8String with taint(#untrusted)) -> Utf8String with taint(#clean) = q;";
    assert!(has(&codes(t_bad), "E_TAINT_RETURN_VIOLATION"));
    let t_ok = "@sanitizer\nescape(x: Utf8String) -> Utf8String with taint(#clean) = x;\nrender(q: Utf8String with taint(#untrusted)) -> Utf8String with taint(#clean) = escape(q);";
    assert!(!codes(t_ok).iter().any(|c| c.starts_with("E_TAINT")));

    let idx = "@cryptosafe\nlookup(tbl: [int], k: int with taint(#secret)) -> int = tbl[k] else #outOfBounds -> 0;";
    for dot in [false, true] {
        assert!(has(&codes_in(idx, dot), E_CRYPTOSAFE_SECRET_INDEX));
    }
    let pub_idx = "@cryptosafe\nlookup(tbl: [int], k: int, s: int with taint(#secret)) -> int = tbl[k] else #outOfBounds -> 0;";
    assert!(!has(&codes(pub_idx), E_CRYPTOSAFE_SECRET_INDEX));
    let lp = "@cryptosafe\nspin(k: int[0..=15] with taint(#secret)) = loop t { initial x = 0; while t < k; x' = x + 1; };";
    assert!(has(&codes(lp), E_CRYPTOSAFE_SECRET_LOOP));
    let lp_dot = "@cryptosafe\nspin(k: int[0..=15] with taint(#secret)) -> int = loop t { initial .x = 0; while t < k; x' = x + 1; }.x;";
    assert!(has(&codes_in(lp_dot, true), E_CRYPTOSAFE_SECRET_LOOP));
    let pub_lp = "@cryptosafe\nspin(n: int[0..=15], k: int with taint(#secret)) = loop t { initial x = 0; while t < n; x' = x + 1; };";
    assert!(!has(&codes(pub_lp), E_CRYPTOSAFE_SECRET_LOOP));
    // Secret data outside `@cryptosafe` is not subject to the constant-time rules.
    let plain =
        "lookup(tbl: [int], k: int with taint(#secret)) -> int = tbl[k] else #outOfBounds -> 0;";
    assert!(!has(&codes(plain), E_CRYPTOSAFE_SECRET_INDEX));
    // A secret `if` stays legal inside `@cryptosafe` (`design/04-04 §7.2`).
    let sel = "@cryptosafe\npick(c: bool with taint(#secret), a: int[0..=9], b: int[0..=9]) -> int = if c { a } else { b };";
    let got = codes(sel);
    assert!(!has(&got, E_CRYPTOSAFE_SECRET_INDEX) && !has(&got, E_CRYPTOSAFE_SECRET_LOOP));
}

#[test]
fn r6_facet_wire_negative_const_rescale_and_annotation_isolation() {
    let neg_ok = "f(x: int with units(\"B\")) -> int with units(\"B\") = x;\nmain() -> int = f((-16) with units(\"bit\"));";
    let neg_bad = "f(x: int with units(\"B\")) -> int with units(\"B\") = x;\nmain() -> int = f((-3) with units(\"bit\"));";
    for dot in [false, true] {
        assert!(unit_codes(&codes_in(neg_ok, dot)).is_empty());
        assert!(has(&codes_in(neg_bad, dot), "E_UNIT_RESCALE_REJECTED"));
    }
    // An invalid unit annotation on `a` does not suppress body checks in `b`.
    let both = "a(x: f64 with units(\"not a unit!\")) -> f64 = x;\n\
                b(d: f64 with units(\"m\"), t: f64 with units(\"s\")) -> f64 = d + t;";
    for dot in [false, true] {
        let got = codes_in(both, dot);
        assert!(has(&got, "E_UNIT_INVALID_TEXT"), "{got:?}");
        assert!(has(&got, "E_UNIT_MISMATCH"), "{got:?}");
    }
}

#[test]
fn r6_facet_wire_cryptosafe_dead_branches_and_nested_secrets() {
    let dead_idx = "@cryptosafe\nlookup(tbl: [int], k: int with taint(#secret)) -> int = if false { tbl[k] else #outOfBounds -> 0 } else { 7 };";
    let dead_lp = "@cryptosafe\nspin(k: int with taint(#secret)) -> int = if false { { while k > 0; 1 } } else { 0 };";
    let live_idx = "@cryptosafe\nlookup(tbl: [int], k: int with taint(#secret)) -> int = if true { tbl[k] else #outOfBounds -> 0 } else { 7 };";
    for dot in [false, true] {
        assert!(!has(&codes_in(dead_idx, dot), E_CRYPTOSAFE_SECRET_INDEX));
        assert!(!has(&codes_in(dead_lp, dot), E_CRYPTOSAFE_SECRET_LOOP));
        assert!(has(&codes_in(live_idx, dot), E_CRYPTOSAFE_SECRET_INDEX));
    }
    // Nested block bindings and multi-target destructuring both propagate secrets.
    let nested = "@cryptosafe\nlookup(tbl: [int], k: int with taint(#secret)) -> int = { local a = { local b = k; b }; tbl[a] else #outOfBounds -> 0 };";
    let destruct = "@cryptosafe\nlookup(tbl: [int], k: int with taint(#secret)) -> int = { local (a, b) = (k, 1); tbl[a] else #outOfBounds -> b };";
    assert!(has(&codes(nested), E_CRYPTOSAFE_SECRET_INDEX));
    assert!(has(&codes(destruct), E_CRYPTOSAFE_SECRET_INDEX));
}

#[test]
fn r6_facet_wire_implicit_taint_publishes_table() {
    let src = "sqlQuery(x: [Utf8String]) -> [Utf8String] = x;\nf(m: MainArgs) = sqlQuery(m.stdin);";
    for dot in [false, true] {
        let mut interner = Interner::new();
        let cfg = CheckConfig {
            dot_assign: dot,
            ..CheckConfig::default()
        };
        let (_p, _r, typed) = check_module_source_with_config(FileId(0), src, &mut interner, cfg);
        let got: Vec<&str> = typed
            .diags
            .as_slice()
            .iter()
            .map(|d| d.code.as_str())
            .collect();
        assert!(got.contains(&"E_TAINT_SINK_VIOLATION"), "{got:?}");
        let has_taint_facts = typed
            .effects
            .expr_facts
            .iter()
            .any(|(_, f)| !f.taints.is_empty())
            || typed
                .effects
                .def_facts
                .iter()
                .any(|(_, f)| !f.taints.is_empty());
        assert!(
            has_taint_facts,
            "inferred taint facts must be published into TypedUnit.effects"
        );
    }
}

#[test]
fn r6_facet_wire_unit_rewrite_prelude_carriers_and_log() {
    // 1. ExactRat, F32, F64, affine `degC -> K`, log (`log10(mW) -> log10(W)`,
    //    `log(W) -> log10(W)`), same-unit `.to` identity, `ScaleLhs`/`ScaleRhs`/`ScaleBoth`,
    //    chained `Receiver` + argument rescale, and top-level unit binding.
    let ok = "\
L: f64 with units(\"m\") = 1.0 with units(\"m\");
fr(x: rat with units(\"degC\")) -> rat with units(\"K\") = x.to(\"K\");
fr2(x: rat with units(\"m\")) -> rat with units(\"m\") = x;
ff32(x: f32 with units(\"degC\")) -> f32 with units(\"K\") = x.to(\"K\");
ff32_2(x: f32 with units(\"m\")) -> f32 with units(\"m\") = x;
log_i(x: int with units(\"log10(mW)\")) -> int with units(\"log10(W)\") = x.to(\"log10(W)\");
log_r(x: rat with units(\"log10(mW)\")) -> rat with units(\"log10(W)\") = x.to(\"log10(W)\");
log_f64(x: f64 with units(\"log10(mW)\")) -> f64 with units(\"log10(W)\") = x.to(\"log10(W)\");
log_f32(x: f32 with units(\"log10(mW)\")) -> f32 with units(\"log10(W)\") = x.to(\"log10(W)\");
log_ln(x: f64 with units(\"log(W)\")) -> f64 with units(\"log10(W)\") = x.to(\"log10(W)\");
same_to(x: f64 with units(\"m\")) -> f64 with units(\"m\") = x.to(\"m\");
pt_c(a: f64 with units(\"degC\"), b: f64 with units(\"degC\")) -> f64 with units(\"K\") = a - b;
bits_fn(x: int with units(\"bit\")) -> int with units(\"bit\") = x;
chain_recv(y: int with units(\"bit\")) -> int with units(\"bit\") = bits_fn(y.to(\"B\"));
cmps(a: int with units(\"km\"), b: int with units(\"m\"), c: int with units(\"KiB\"), d: int with units(\"kB\")) -> bool =
  a < b && b <= a && c == d && c != d && c > d && c >= d;
use_lits() -> (rat, f32, f64) = (fr2(0.5r with units(\"km\")), ff32_2(1.5f32 with units(\"km\")), L);
";
    assert!(unit_codes(&codes(ok)).is_empty(), "{:?}", codes(ok));

    // 2. Rejected plans: float cross-unit cmp, unknown `.to` receiver,
    //    early `return` mismatch, and unknown `without units`.
    let bads: [(&str, &str); 4] = [
        (
            "f(a: f64 with units(\"m\"), b: f64 with units(\"km\")) -> bool = a < b;",
            "E_UNIT_COMPARISON_REJECTED",
        ),
        (
            "f(x: f64) -> f64 = x.to(\"m\");",
            "E_UNIT_CONVERSION_REJECTED",
        ),
        (
            "f(d: f64 with units(\"m\"), t: f64 with units(\"s\")) -> f64 with units(\"m\") = { if true { return t; }; d };",
            "E_UNIT_MISMATCH",
        ),
        (
            "f(x: f64, d: f64 with units(\"m\"), t: f64 with units(\"s\")) -> f64 = (x without units(\"m\")) + (d + t);",
            "E_UNIT_MISMATCH",
        ),
    ];
    for (src, exp) in bads {
        let got = codes(src);
        assert!(has(&got, exp), "{src}\nexpected {exp}, got {got:?}");
    }
    // Non-unit `.to` receivers/args, `@inline`, rank-10 shapes, and opaque call arg.
    let non_unit_to = "f(x: f64, s: Utf8String) = (s.to(\"m\"), x.to(1), x.to(\"m\", \"s\"));";
    let _ = codes(non_unit_to);
    let rank10 = "@inline\np(a: [f64; 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]) -> f64 = 1.0;\n\
                  q(b: [f64; 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]) -> f64 = p(b);";
    assert!(has(&codes(rank10), E_TENSOR_SHAPE_MISMATCH));
    let opaque_arg = "g(a: f64 with units(\"m\"), b: f64 with units(\"s\")) -> f64 = 1.0;\n\
                      f(x: f64) -> f64 = g(x, 1.0 with units(\"s\")) + g(a: 1.0 with units(\"m\"));";
    let _ = codes(opaque_arg);
}

fn check_unit_bodies_with_deg_f(src: &str) -> Result<Vec<String>, Box<dyn Error>> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    let mut env = UnitCheckEnv::with_prelude(&mut interner)?;
    let mut def_f = UnitDef::derived("°F", "K");
    def_f.factor = Rat::new(Int::from(5_i64), Int::from(9_i64))?;
    def_f.offset = Rat::new(Int::from(45_967_i64), Int::from(180_i64))?;
    let _ = env.register_unit_def(def_f, &mut interner)?;
    let _ = env.register_unit_spelling(
        UnitSpelling {
            spelling: "degF".into(),
            means: "°F".into(),
        },
        &mut interner,
    )?;
    let diags = check_unit_bodies(
        &mut env,
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut typed,
        &mut interner,
    );
    Ok(diags.iter().map(|d| d.code.as_str().to_owned()).collect())
}

#[test]
fn r6_facet_wire_unit_rewrite_custom_affine_deg_f() -> TestRes {
    // Custom °F exercises non-unit `point_scale_prog` (5/9) on f64/f32/rat,
    // `compose` on `UnitRewrite::Value` (`a - b` rescaled to `mK`),
    // `CmpStrategy::AffinePointExact` (`degC` vs `degF`), and `degC -> degF`.
    let ok = "\
f64c(x: f64 with units(\"degC\")) -> f64 with units(\"degF\") = x.to(\"degF\");
pt_f64(a: f64 with units(\"degF\"), b: f64 with units(\"degF\")) -> f64 with units(\"K\") = a - b;
pt_f32(a: f32 with units(\"degF\"), b: f32 with units(\"degF\")) -> f32 with units(\"K\") = a - b;
pt_rat(a: rat with units(\"degF\"), b: rat with units(\"degF\")) -> rat with units(\"K\") = a - b;
mk_fn(x: f64 with units(\"mK\")) -> f64 with units(\"mK\") = x;
chain_val(a: f64 with units(\"degF\"), b: f64 with units(\"degF\")) -> f64 with units(\"mK\") = mk_fn(a - b);
cmp_pt(tc: int with units(\"degC\"), tf: int with units(\"degF\")) -> bool = tc > tf && tc >= tf;
";
    let ok_codes = check_unit_bodies_with_deg_f(ok)?;
    assert!(ok_codes.is_empty(), "{ok_codes:?}");

    // Non-integer affine point scale (5/9 on `int`) must fail closed.
    let bad = "f(a: int with units(\"degF\"), b: int with units(\"degF\")) -> int with units(\"K\") = a - b;";
    let bad_codes = check_unit_bodies_with_deg_f(bad)?;
    assert!(
        has(&bad_codes, "E_UNIT_LOSSY_INT_SCALE"),
        "expected E_UNIT_LOSSY_INT_SCALE, got {bad_codes:?}"
    );
    Ok(())
}

#[test]
fn r6_facet_wire_elab_refuses_unchecked_unit_to() {
    // Unknown receiver unit records no rewrite; both ZIR and kernel elaborators refuse `.to`.
    let src = "main(x: f64) -> f64 = x.to(\"m\");";
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
    assert!(
        zed_check::elab::lower_unit_to_zir(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
        )
        .is_err()
    );
    assert!(
        zed_check::elab::lower_unit_to_kernel(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
        )
        .is_err()
    );
}

#[test]
fn r6_facet_wire_taint_demorgan_with_branch_intersection_and_prescan() {
    // Exact De Morgan intersection (`E1 ∩ E2`) across `with { ... }` branches:
    // `.a` overwritten only in branch 1 -> still flows from `h`;
    // `.b` overwritten only in branch 2 -> still flows from `h`;
    // `.c` overwritten in BOTH branches -> excluded;
    // `.sub` overwritten wholly in branch 1 (`[sub]`) and `.sub.y` in branch 2 (`[sub, y]`)
    // -> `[sub, y]` excluded while `[sub, z]` still flows!
    let base = "\
struct Inner { y: (Utf8String) -> Utf8String, z: (Utf8String) -> Utf8String }
struct H {
    a: (Utf8String) -> Utf8String,
    b: (Utf8String) -> Utf8String,
    c: (Utf8String) -> Utf8String,
    sub: Inner,
}
pure_id(x: Utf8String) -> Utf8String = x;
sqlQuery(s: Utf8String) -> Utf8String = s;
pick(h: H, flag: bool) -> H = if flag {
    h with { a = pure_id, c = pure_id, sub = Inner(y: pure_id, z: pure_id) }
} else {
    h with { b = pure_id, c = pure_id, sub.y = pure_id }
};
mk() -> H = H(a: sqlQuery, b: sqlQuery, c: sqlQuery, sub: Inner(y: sqlQuery, z: sqlQuery));
";
    let bad_a = format!(
        "{base}f(u: Utf8String with taint(#untrusted), g: bool) -> Utf8String = (pick(mk(), g).a)(u);"
    );
    assert!(has(&codes(&bad_a), "E_TAINT_SINK_VIOLATION"));
    let bad_b = format!(
        "{base}f(u: Utf8String with taint(#untrusted), g: bool) -> Utf8String = (pick(mk(), g).b)(u);"
    );
    assert!(has(&codes(&bad_b), "E_TAINT_SINK_VIOLATION"));
    let ok_c = format!(
        "{base}f(u: Utf8String with taint(#untrusted), g: bool) -> Utf8String = (pick(mk(), g).c)(u);"
    );
    assert!(!has(&codes(&ok_c), "E_TAINT_SINK_VIOLATION"));
    let ok_sub_y = format!(
        "{base}f(u: Utf8String with taint(#untrusted), g: bool) -> Utf8String = (pick(mk(), g).sub.y)(u);"
    );
    assert!(!has(&codes(&ok_sub_y), "E_TAINT_SINK_VIOLATION"));
    let bad_sub_z = format!(
        "{base}f(u: Utf8String with taint(#untrusted), g: bool) -> Utf8String = (pick(mk(), g).sub.z)(u);"
    );
    assert!(has(&codes(&bad_sub_z), "E_TAINT_SINK_VIOLATION"));

    // Prescan triggers on `@foreign`, `with inStream`, and `readFile`, and stays clean on pure units.
    let foreign = "sqlQuery(s: Utf8String) -> Utf8String = s;\n@foreign\next: (int) -> Utf8String;\nmain() -> Utf8String = sqlQuery(ext(1));\n";
    assert!(has(&codes(foreign), "E_TAINT_SINK_VIOLATION"));
    let read_f = "sqlQuery(s: Utf8String) -> Utf8String = s;\nmain() -> Utf8String = sqlQuery(readFile(\"a.txt\"));\n";
    assert!(has(&codes(read_f), "E_TAINT_SINK_VIOLATION"));
    let instream = "sqlQuery(s: Utf8String) -> Utf8String = s;\nmain() -> Utf8String = { local p = \"x\" with inStream(); sqlQuery(p) };\n";
    assert!(has(&codes(instream), "E_TAINT_SINK_VIOLATION"));
    let pure_ok = "add(x: int, y: int) -> int = x + y;\n";
    assert!(codes(pure_ok).is_empty());
}

#[test]
fn r6_facet_wire_bare_complex_var_does_not_trigger_algebras() {
    // A local/param variable named `complex` (or `quat`/`oct`) must NOT trigger
    // division-algebra checking or falsely emit `E_ALG_INVALID_OP` on plain `int / int`.
    let benign = "f(complex: bool, a: int, b: int) -> int = if complex { a / 2 } else { b / 2 };\n";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), benign, &mut interner);
    assert!(parsed.errors.is_empty());
    let used = scan_facet_use(&parsed.arena, &interner);
    assert!(!used.algebras, "bare variable named `complex` set algebras");
    assert!(
        codes(benign).is_empty(),
        "unexpected diags: {:?}",
        codes(benign)
    );

    // An actual `complex(...)` constructor call STILL triggers the division-algebra checker.
    let real_alg = "f(v: f64 with units(\"V\"), i: f64 with units(\"A\")) = complex(v, i);\n";
    let mut interner2 = Interner::new();
    let parsed2 = parse_module(FileId(0), real_alg, &mut interner2);
    assert!(parsed2.errors.is_empty());
    assert!(scan_facet_use(&parsed2.arena, &interner2).algebras);
    assert!(has(&codes(real_alg), "E_ALG_UNIT_MISMATCH"));

    // Accessing `.args` / `.env` / `.files` on a pure data-atom payload or user struct
    // must stay pure and must NOT falsely classify as an external port taint source.
    let pure_args = "\
struct Step { args: [int], env: int }
type Node = #use(Step) | #done;
sqlQuery(s: Utf8String) -> Utf8String = s;
pick(n: Node) -> int = match n {
    #use(u) -> u.args.len + u.env,
    #done -> 0,
};
main() -> Utf8String = {
    local _n = pick(#use(Step(args: [1, 2], env: 3)));
    sqlQuery(\"ok\")
};
";
    assert!(
        codes(pure_args).is_empty(),
        "unexpected diags on pure `.args`/`.env`: {:?}",
        codes(pure_args)
    );
}
