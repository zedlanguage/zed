//! Semantic checking, facet/unit `without` validation, `interface`/`law`/`proof`
//! obligation verification, `emit` block-form/effect/unused-value checking, and
//! resolver alpha-hash & capability-scan tests (`design/02-02`, `03-02`, `03-03`,
//! `04-04 §2.3.5`, `04-06 §1–§4`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::diag::{E_CONTRACT_NOT_BOOL, E_DUPLICATE_FIELD};
use zed_check::obligations::{
    CheckBuildPolicy, E_OBLIGATION_REFUTED, E_OBLIGATION_UNHANDLED_ATOM, check_unit_obligations,
};
use zed_check::{
    CheckConfig, E_DEAD_EFFECTLESS_BLOCK, E_EMPTY_BLOCK_VALUE, E_FACET_INVALID_WITHOUT,
    E_UNIT_INVALID_TEXT, E_UNIT_INVALID_WITHOUT, UnitCheckEnv, check_ast_unit_annotations,
    check_module_source, check_module_source_with_config,
};
use zed_diag::{DiagDoc, Severity, W_UNUSED_VALUE};
use zed_intern::Interner;
use zed_resolve::{
    compute_unit_export_address, extract_all_imports_from_ast, scan_unit_direct_capabilities,
};
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

fn error_codes(diags: &[DiagDoc]) -> Vec<String> {
    diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code.as_str().to_owned())
        .collect()
}

fn check_dot(
    src: &str,
) -> (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
) {
    let mut interner = Interner::new();
    check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN)
}

#[test]
fn without_accepts_removable_facets_and_rejects_non_removable() -> TestRes {
    let ok_src = r#"
strip_all(x: f64) -> f64 {
    a = (x with units("m")) without units("m");
    b = (a with names()) without names;
    c = (b with order()) without order;
    c
}
"#;
    let (parsed_dot, resolved, typed) = check_dot(ok_src);
    assert!(parsed_dot.errors.is_empty(), "{:?}", parsed_dot.errors);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(
        error_codes(typed.diags.as_slice()).is_empty(),
        "unexpected errors: {:?}",
        typed.diags
    );

    let mut int = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut int)?;
    let parsed = parse_module_with_mode(FileId(0), ok_src, &mut int, SyntaxMode::DotAssign);
    let rep = check_ast_unit_annotations(&mut env, &parsed.arena, &parsed.top_decls, &mut int);
    assert!(rep.diagnostics.is_empty(), "{:?}", rep.diagnostics);
    assert!(rep.checked_facets >= 1);

    for bad_facet in [
        "taint",
        "layout",
        "inexact",
        "assumedUnits(\"m\")",
        "unknownFacet",
    ] {
        let src = format!("f(x: f64) -> f64 = x without {bad_facet};\n");
        let mut i = Interner::new();
        let (p, r, t) = check_module_source(FileId(0), &src, &mut i);
        assert!(p.errors.is_empty(), "{:?}", p.errors);
        assert!(r.errors.is_empty(), "{:?}", r.errors);
        let codes = error_codes(t.diags.as_slice());
        assert!(
            codes.iter().any(|c| c == E_FACET_INVALID_WITHOUT),
            "expected {E_FACET_INVALID_WITHOUT} for `{bad_facet}`, got {codes:?}"
        );
    }
    Ok(())
}

#[test]
fn without_unit_check_rejects_mismatched_and_invalid_units() -> TestRes {
    let unit_cases = [
        (
            r#"f(x: f64) -> f64 = (x with units("m")) without units("s");"#,
            E_UNIT_INVALID_WITHOUT,
        ),
        (
            r#"f(x: f64) -> f64 = x without units("not_a_real_unit_xyz");"#,
            E_UNIT_INVALID_TEXT,
        ),
        (
            r#"f(x: f64) -> f64 = x without units(123);"#,
            E_UNIT_INVALID_TEXT,
        ),
        (
            r#"f(x: f64) -> f64 = x without units;"#,
            E_UNIT_INVALID_TEXT,
        ),
        (
            r#"f(x: f64) -> f64 = x without taint;"#,
            E_FACET_INVALID_WITHOUT,
        ),
    ];
    for (src, expected_code) in unit_cases {
        let mut i = Interner::new();
        let mut env = UnitCheckEnv::with_prelude(&mut i)?;
        let p = parse_module(FileId(0), src, &mut i);
        assert!(p.errors.is_empty(), "{:?}", p.errors);
        let rep = check_ast_unit_annotations(&mut env, &p.arena, &p.top_decls, &mut i);
        let codes = error_codes(&rep.diagnostics);
        assert!(
            codes.iter().any(|c| c == expected_code),
            "expected {expected_code} on `{src}`, got {codes:?}"
        );
    }
    Ok(())
}

#[test]
fn unit_check_walks_all_spec_a2_and_surface_forms() -> TestRes {
    let walk_all_src = r#"
top_sig: f64;
top_bind: f64 = 1.0;
top_idx[k in 0..<2] = k with top_idx[0] = 0;
top_push[0] <- 1.0;
1.0;
interface I {
    import Base(f64),
    x: f64,
    law ok(a: f64 = 1.0) = a == a,
}
struct S {
    import Base(f64),
    x: f64 = 1.0,
    law pos() = x >= 0.0,
}
law top_l(a: f64) = a == a proof { a == a }
proof top_p(a: f64) { a == a }
walk(r: { x: f64 }, n: int) -> f64 {
    local type LocalT = f64;
    local struct LocalS { v: LocalT = 1.0 }
    local d0 = {};
    local d1 = {1.0, 2.0};
    local d2 = { 1 -> 2.0 };
    local s = "v=${n}";
    local t = (1.0, [2.0]);
    local rg = 0..=n;
    local l = (k: f64 = 0.0) -> k + r?.x;
    local w = r with { x = 3.0 };
    local e = (n div 1) else #divByZero -> 0;
    local m = match n { k where k > 0 -> k, _ -> 0 };
    local fs = for i in 0..<n where i > 0 { i };
    local lp = loop t {
        initial acc: int = 0;
        initial p, q = (0, 1);
        initial a[0] = 2;
        initial w::frames[0].pos = 3;
        dp[k in 0..<2] = k with dp[0] = 0;
        hist[0] <- acc;
        while t < 1;
        until t > 2;
        break;
    };
    local b = (n > 0) &&& (n < 10);
    local is_f = n is int;
    emit (1.0 with units("m")) without units("m");
    emit out[0] <- (1.0 with names()) without names;
    if b && is_f { return l(w.x) + d0.len() + d1.len() + d2.len() + s.len() + t[0] + rg.len() + e + m + fs.len() + lp; } else { 0.0 }
}
"#;
    let mut iw = Interner::new();
    let mut env_w = UnitCheckEnv::with_prelude(&mut iw)?;
    let pw = parse_module(FileId(1), walk_all_src, &mut iw);
    assert!(pw.errors.is_empty(), "{:?}", pw.errors);
    let rw = check_ast_unit_annotations(&mut env_w, &pw.arena, &pw.top_decls, &mut iw);
    assert!(rw.diagnostics.is_empty(), "{:?}", rw.diagnostics);
    Ok(())
}

#[test]
fn interface_law_proof_struct_law_and_callable_proof_check_cleanly_forward_and_local() -> TestRes {
    let src = r#"
read_metric(m: Metric) -> f64 = m.x + m.y;

local interface HiddenI {
    z: int,
}

interface Base {
    y: f64,
}

interface Metric {
    import Base,
    x: f64,
    law nonneg(k: u8 = 0) = k >= 0,
}

struct Gauge {
    x: f64 = 1.0,
    y: f64 = 2.0,
    law positive(k: u8 = 0) = k + 1 > 0,
}

law add_comm(a: int, b: int) = a + b == b + a;

law refl_with_proof(a: int) = a == a proof {
    a == a
}

proof {
    1 == 1
}

proof lemma(a: int) {
    a + 0 == a
}

helper(x: int) -> int {
    interface LocalI {
        v: int,
        law v_ok(k: int = 0) = k == k,
    }
    law local_ok(k: int) = k == k;
    proof local_pr(k: int) {
        k == k
    }
    use_local(u: LocalI) -> int = u.v;
    use_hidden(h: HiddenI) -> int = h.z;
    g = Gauge(x: 3.0, y: 4.0);
    _ = read_metric(g);
    _ = use_local({ v: x });
    _ = use_hidden({ z: x });
    x + 1
} proof {
    x == x
}
"#;
    let (parsed, resolved, typed) = check_dot(src);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(
        error_codes(typed.diags.as_slice()).is_empty(),
        "unexpected errors: {:?}",
        typed.diags
    );
    Ok(())
}

#[test]
fn rejects_duplicate_interface_members_non_bool_laws_and_unhandled_law_atoms() -> TestRes {
    let dup_field = "interface Bad { x: int, x: f64 }\n";
    let mut i1 = Interner::new();
    let (_, _, t1) = check_module_source(FileId(0), dup_field, &mut i1);
    assert!(
        error_codes(t1.diags.as_slice())
            .iter()
            .any(|c| c == E_DUPLICATE_FIELD),
        "got {:?}",
        t1.diags
    );

    let dup_law = "interface Bad { x: int, law p() = x == x, law p() = true }\n";
    let mut i2 = Interner::new();
    let (_, _, t2) = check_module_source(FileId(0), dup_law, &mut i2);
    assert!(
        error_codes(t2.diags.as_slice())
            .iter()
            .any(|c| c == E_DUPLICATE_FIELD),
        "got {:?}",
        t2.diags
    );

    for bad_law in [
        "law not_bool(x: int) = x + 1;\n",
        "interface Bad { x: int, law not_bool() = x + 1 }\n",
        "struct Bad { x: int, law not_bool() = x + 1 }\n",
    ] {
        let mut i = Interner::new();
        let (_, _, t) = check_module_source(FileId(0), bad_law, &mut i);
        assert!(
            error_codes(t.diags.as_slice())
                .iter()
                .any(|c| c == E_CONTRACT_NOT_BOOL),
            "expected {E_CONTRACT_NOT_BOOL} on `{bad_law}`, got {:?}",
            t.diags
        );
    }

    let atom_law = "law fails(b: bool) = if b { true } else { #bad };\n";
    let mut i3 = Interner::new();
    let (_, _, t3) = check_module_source(FileId(0), atom_law, &mut i3);
    assert!(
        error_codes(t3.diags.as_slice())
            .iter()
            .any(|c| c == E_OBLIGATION_UNHANDLED_ATOM),
        "expected {E_OBLIGATION_UNHANDLED_ATOM}, got {:?}",
        t3.diags
    );

    let unresolved = "law bad() = nope == 1;\n";
    let mut i4 = Interner::new();
    let (_, r4, _) = check_module_source(FileId(0), unresolved, &mut i4);
    assert!(!r4.errors.is_empty(), "expected unresolved name error");
    Ok(())
}

#[test]
fn obligations_verify_and_refute_surface_law_interface_law_and_struct_law() -> TestRes {
    let ok_src = r#"
interface I {
    law add_comm(a: int, b: int) = a + b == b + a,
}
struct S {
    x: int = 0,
    law id_ok(a: int) = a + 0 == a,
}
law sub_self(a: int) = a - a == 0;
law refl_pr(a: int) = a == a proof {
    a == a
}
proof named_pr(a: int) {
    a + 0 == a
}
proof {
    1 == 1
}
"#;
    let mut i_ok = Interner::new();
    let p_ok = parse_module(FileId(0), ok_src, &mut i_ok);
    assert!(p_ok.errors.is_empty(), "{:?}", p_ok.errors);
    let rep_ok = check_unit_obligations(
        &p_ok.arena,
        &p_ok.top_decls,
        &i_ok,
        Some(ok_src),
        CheckBuildPolicy::DEFAULT,
    );
    assert!(rep_ok.is_ok(), "{:?}", rep_ok.diagnostics);
    assert!(rep_ok.obligations.len() >= 3);

    let bad_src = "law impossible(a: int) = a + 1 == a;\n";
    let mut i_bad = Interner::new();
    let p_bad = parse_module(FileId(1), bad_src, &mut i_bad);
    let rep_bad = check_unit_obligations(
        &p_bad.arena,
        &p_bad.top_decls,
        &i_bad,
        Some(bad_src),
        CheckBuildPolicy::DEFAULT,
    );
    assert!(
        error_codes(&rep_bad.diagnostics)
            .iter()
            .any(|c| c == E_OBLIGATION_REFUTED),
        "expected {E_OBLIGATION_REFUTED}, got {:?}",
        rep_bad.diagnostics
    );
    Ok(())
}

#[test]
fn callable_proof_trailers_check_method_this_local_fns_and_obligations() -> TestRes {
    let ok_method = r#"
struct Counter { n: int }
Counter.val() -> int = this.n proof { this.n == this.n }
main() -> int = Counter(n: 7).val();
"#;
    let (p_m, r_m, t_m) = check_dot(ok_method);
    assert!(p_m.errors.is_empty(), "{:?}", p_m.errors);
    assert!(r_m.errors.is_empty(), "{:?}", r_m.errors);
    assert!(
        error_codes(t_m.diags.as_slice()).is_empty(),
        "method proof using `this.n` must check cleanly: {:?}",
        t_m.diags
    );

    let bad_method = r#"
struct Counter { n: int }
Counter.val() -> int = this.n proof { this.missing == 0 }
"#;
    let (_, _, t_bm) = check_dot(bad_method);
    assert!(
        !error_codes(t_bm.diags.as_slice()).is_empty(),
        "unknown field on `this` inside method proof trailer must error"
    );

    let bad_local = r#"
main() -> int = {
    local f(x: int) -> int = x proof { x + "bad" == 0 }
    f(1)
};
"#;
    let mut i_bl = Interner::new();
    let (p_bl, r_bl, t_bl) = check_module_source(FileId(0), bad_local, &mut i_bl);
    assert!(p_bl.errors.is_empty(), "{:?}", p_bl.errors);
    assert!(r_bl.errors.is_empty(), "{:?}", r_bl.errors);
    assert!(
        !error_codes(t_bl.diags.as_slice()).is_empty(),
        "ill-typed block-local callable proof trailer must error"
    );

    let bad_trailer_ob = r#"
f(a: int) -> int = a proof {
    law impossible_in_trailer(k: int) = k + 1 == k;
    a == a
}
"#;
    let mut i_ob = Interner::new();
    let p_ob = parse_module(FileId(1), bad_trailer_ob, &mut i_ob);
    assert!(p_ob.errors.is_empty(), "{:?}", p_ob.errors);
    let rep = check_unit_obligations(
        &p_ob.arena,
        &p_ob.top_decls,
        &i_ob,
        Some(bad_trailer_ob),
        CheckBuildPolicy::DEFAULT,
    );
    assert!(
        error_codes(&rep.diagnostics)
            .iter()
            .any(|c| c == E_OBLIGATION_REFUTED),
        "refuted law inside callable proof trailer must fail obligations: {:?}",
        rep.diagnostics
    );
    Ok(())
}

#[test]
fn emit_counts_as_observable_effect_consumes_locals_and_rejects_empty_block_value() -> TestRes {
    let ok_src = r#"
sink(x: int) {
    v = x + 1;
    emit v;
}

sink_port(x: int) {
    emit log <- x;
}

caller(x: int) -> int {
    sink(x);
    x + 2
}

caller_port(x: int) -> int {
    sink_port(x);
    x + 3
}
"#;
    let (p, r, t) = check_dot(ok_src);
    assert!(p.errors.is_empty(), "{:?}", p.errors);
    assert!(r.errors.is_empty(), "{:?}", r.errors);
    assert!(
        error_codes(t.diags.as_slice()).is_empty(),
        "unexpected errors (must not trigger E_DEAD_EFFECTLESS_BLOCK): {:?}",
        t.diags
    );
    assert!(
        !t.diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_DEAD_EFFECTLESS_BLOCK),
        "emit block must not trigger E_DEAD_EFFECTLESS_BLOCK"
    );
    assert!(
        !t.diags.as_slice().iter().any(|d| d.code == W_UNUSED_VALUE),
        "emit v must consume v without W_UNUSED_VALUE: {:?}",
        t.diags
    );

    let bad_empty = r#"
bad() {
    emit {
        a = 1;
        emit a;
    };
}
"#;
    let mut i = Interner::new();
    let (_, _, t_bad) =
        check_module_source_with_config(FileId(0), bad_empty, &mut i, CheckConfig::DOT_ASSIGN);
    assert!(
        error_codes(t_bad.diags.as_slice())
            .iter()
            .any(|c| c == E_EMPTY_BLOCK_VALUE),
        "expected {E_EMPTY_BLOCK_VALUE}, got {:?}",
        t_bad.diags
    );
    Ok(())
}

fn alpha_hash_module(tp: &str, lp: &str, v: &str) -> String {
    format!(
        r#"
interface Metric({tp}) {{
    import Base({tp}),
    x: {tp},
    law nonneg({lp}: int) = {lp} == {lp},
}}
struct S {{
    x: int = 0,
    law pos({lp}: int) = {lp} == {lp},
}}
law refl({lp}: int = 0) = {lp} == {lp} proof {{ {lp} == {lp} }}
proof lem({lp}: int) {{ {lp} == {lp} }}
proof {{ 1 == 1 }}
f(x: f64) -> f64 {{
    local {v} = x;
    emit {v};
    emit stdout <- {v};
    ({v} with units("m")) without units("m")
}} proof {{
    x == x
}}
"#
    )
}

#[test]
fn resolve_export_hash_is_alpha_invariant_and_grants_scan_handles_emit() -> TestRes {
    let a = alpha_hash_module("T", "k", "v");
    let b = alpha_hash_module("T", "k", "v");
    let b_pub_rename = alpha_hash_module("U", "m", "w");
    let c = r#"
interface Metric(U) {
    import Base(U),
    x: U,
    law nonneg(m: int) = m + 1 == m,
}
struct S {
    x: int = 0,
    law pos(p: int) = p == p,
}
law refl(z: int) = z == z;
proof lem(z: int) { z == z }
f(x: f64) -> f64 {
    emit x;
    (x with names()) without names
}
"#;
    let mut ia = Interner::new();
    let pa = parse_module(FileId(0), &a, &mut ia);
    let mut ib = Interner::new();
    let pb = parse_module(FileId(1), &b, &mut ib);
    let mut ir = Interner::new();
    let pr = parse_module(FileId(3), &b_pub_rename, &mut ir);
    let mut ic = Interner::new();
    let pc = parse_module(FileId(2), c, &mut ic);
    assert!(
        pa.errors.is_empty()
            && pb.errors.is_empty()
            && pr.errors.is_empty()
            && pc.errors.is_empty()
    );

    let ha = compute_unit_export_address(&pa.arena, &pa.top_decls, &ia);
    let hb = compute_unit_export_address(&pb.arena, &pb.top_decls, &ib);
    let hr = compute_unit_export_address(&pr.arena, &pr.top_decls, &ir);
    let hc = compute_unit_export_address(&pc.arena, &pc.top_decls, &ic);
    assert_eq!(ha, hb, "export hash must be deterministic");
    assert_ne!(
        ha, hr,
        "public param/type-param renames change export hash (A7)"
    );
    assert_ne!(ha, hc, "export hash must reflect semantic changes");

    let caps = scan_unit_direct_capabilities(&pa.arena, &pa.top_decls, &ia);
    assert!(
        !caps.is_empty(),
        "expected stdout push capability from `emit stdout <- v;`"
    );
    Ok(())
}

#[test]
fn extract_imports_and_grants_scan_walk_spec_decls_and_control_exprs() -> TestRes {
    let imp_src = r#"
interface I {
    x: int,
    law ok() = { import foo; x == x },
}
law l(a: int) = a == a proof {
    import bar;
    a == a
}
proof p(a: int) {
    import baz;
    a == a
}
ctrl(r: { x: int }, n: int) -> int {
    local g = (k: int = 0) -> k + n;
    local r2 = r with { x = n };
    local e = (n div 1) else #divByZero -> 0;
    local m = match n { 0 -> 1, k where k > 0 -> k, _ -> 2 };
    local xs = for i in 0..<n where i > 0 { i };
    local lp = loop t { initial s = 0; while t < 1; break; };
    emit (e without names);
    emit stdout <- g(m) + r2.x + xs.len() + lp;
    if n > 0 { 1 } else { 0 }
}
"#;
    let mut ii = Interner::new();
    let pi = parse_module(FileId(3), imp_src, &mut ii);
    assert!(pi.errors.is_empty(), "{:?}", pi.errors);
    let imps = extract_all_imports_from_ast(&pi.arena, &pi.top_decls);
    assert_eq!(imps.len(), 3, "expected 3 nested imports");
    let ctrl_caps = scan_unit_direct_capabilities(&pi.arena, &pi.top_decls, &ii);
    assert!(!ctrl_caps.is_empty());
    Ok(())
}

#[test]
fn elab_closure_emit_without_and_kernel_with_paths() -> TestRes {
    let ok_src = r#"
apply(f: (int) -> int, x: int) -> int = f(x);

upd_opt(b: bool) -> { x: int } | #none = {
    local r = if b { { x: 1 } } else { #none };
    r with { x = 2 }
};

main() -> int = {
    local base = 40;
    local a = apply((d: int) -> {
        emit base;
        ((base with names()) without names) + d
    }, 1);
    local b = apply((d: int) -> {
        emit out[0] <- base;
        ((d with units("m")) without units("m"))
    }, a);
    local opt = upd_opt(true);
    local v = match opt {
        { x: rx } -> rx,
        #none -> 0,
    };
    local local_chk() -> int = {
        emit v;
        if v == 2 { return b + 1; } else { 0 }
    };
    local_chk()
};
"#;
    let mut i_ok = Interner::new();
    let (p_ok, r_ok, t_ok) = check_module_source(FileId(0), ok_src, &mut i_ok);
    assert!(p_ok.errors.is_empty(), "{:?}", p_ok.errors);
    assert!(r_ok.errors.is_empty(), "{:?}", r_ok.errors);
    assert!(
        error_codes(t_ok.diags.as_slice()).is_empty(),
        "{:?}",
        t_ok.diags
    );
    let elab = zed_check::elaborate_checked(&p_ok.arena, &r_ok, &t_ok, &i_ok)?;
    assert!(elab.kernel.eval_entry(&mut i_ok)?.is_some());

    let bad_facet = "main() -> int = 1 with bogusFacet();\n";
    let mut i_bad = Interner::new();
    let (p_bad, r_bad, t_bad) = check_module_source(FileId(1), bad_facet, &mut i_bad);
    assert!(p_bad.errors.is_empty() && r_bad.errors.is_empty());
    assert!(zed_check::elaborate_checked(&p_bad.arena, &r_bad, &t_bad, &i_bad).is_err());
    Ok(())
}

#[test]
fn forward_interface_import_unused_without_and_block_order() -> TestRes {
    let fwd_src = r#"
use_child(c: Child) -> f64 = c.x + c.y;
use_from_s(f: FromStruct) -> f64 = f.x + f.z;

interface Child { import Parent, y: f64 }
interface Parent { x: f64 }
struct BaseS { x: f64 = 1.0 }
interface FromStruct { import BaseS, z: f64 }
interface CycA { import CycB, a: int }
interface CycB { import CycA, b: int }

unused_ok(x: f64) -> f64 {
    a = x with names();
    b = (a without names) with units("m");
    b without units("m")
}

emit_order_and_for(n: int) -> int {
    v = n + 1;
    emit get_v();
    get_v() -> int = v;
    xs = for i in 0..<2 {
        emit i;
        i + v
    };
    r = (n div 1) else #divByZero -> {
        emit n;
        0
    };
    xs.len() + r
}

main() -> f64 {
    s = BaseS(x: 2.0);
    c = { x: s.x, y: 3.0 };
    f = { x: s.x, z: 4.0 };
    _ = emit_order_and_for(1);
    use_child(c) + use_from_s(f) + unused_ok(1.0)
}
"#;
    let mut i_fwd = Interner::new();
    let (p_fwd, r_fwd, t_fwd) =
        check_module_source_with_config(FileId(0), fwd_src, &mut i_fwd, CheckConfig::DOT_ASSIGN);
    assert!(p_fwd.errors.is_empty(), "{:?}", p_fwd.errors);
    assert!(r_fwd.errors.is_empty(), "{:?}", r_fwd.errors);
    assert!(
        error_codes(t_fwd.diags.as_slice()).is_empty(),
        "unexpected errors: {:?}",
        t_fwd.diags
    );
    assert!(
        !t_fwd
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == W_UNUSED_VALUE),
        "`a without names` must mark `a` used: {:?}",
        t_fwd.diags
    );
    let elab = zed_check::elaborate_checked(&p_fwd.arena, &r_fwd, &t_fwd, &i_fwd)?;
    assert!(elab.kernel.eval_entry(&mut i_fwd)?.is_some());
    Ok(())
}

#[test]
fn export_hash_captures_local_helpers_inside_spec_decls_and_emit() -> TestRes {
    let mk_ref_mod = |k: i32| {
        format!(
            r#"
local helper(x: int) -> int = x + {k};
local type HelperTy = int;
local interface BaseI(T) {{ b: T }}
local interface LocalI {{
    import BaseI(HelperTy),
    v: HelperTy,
    law ok(a: int = 0) = helper(a) == helper(a),
}}
local struct LocalS {{
    import BaseI(HelperTy),
    x: int = 0,
    law pos(a: int = 0) = helper(a) >= 0,
}}
local LocalS.tag_m(x: int) -> int = helper(x) proof {{ helper(x) == helper(x) }}
local law local_l(a: int = 0) = helper(a) == helper(a) proof {{ helper(a) == helper(a) }}
local proof local_p(a: int) {{ helper(a) == helper(a) }}
local local_emit(x: f64) -> f64 {{
    local dp[j in 0..<2] = helper(j) with dp[0] = 0;
    local c = (x > 0.0) &&& (x < 9.0);
    local m = match dp[0] {{
        #ok(v) -> v,
        [hd, ..rest] -> hd + rest.len(),
        (n is int) -> n,
        (1..=5) -> 1,
        _ -> 0,
    }};
    emit helper(m);
    emit stdout <- helper(m);
    local a = (x with units("m")) without units("m");
    if c {{ a without names }} else {{ a }}
}} proof {{
    helper(1) == helper(1)
}}
pub_entry(x: f64, u: LocalI, s: LocalS) -> f64 {{
    _ = local_l;
    _ = local_p;
    _ = s.tag_m(u.v);
    local_emit(x)
}}
"#
        )
    };
    let mut i_a = Interner::new();
    let p_a = parse_module(FileId(1), &mk_ref_mod(1), &mut i_a);
    let mut i_b = Interner::new();
    let p_b = parse_module(FileId(2), &mk_ref_mod(2), &mut i_b);
    assert!(p_a.errors.is_empty(), "{:?}", p_a.errors);
    assert!(p_b.errors.is_empty(), "{:?}", p_b.errors);
    assert_ne!(
        compute_unit_export_address(&p_a.arena, &p_a.top_decls, &i_a),
        compute_unit_export_address(&p_b.arena, &p_b.top_decls, &i_b),
        "export hash must capture local helper referenced inside local emit/law/proof/interface"
    );
    Ok(())
}

#[test]
fn par_bool_rejects_concurrent_emit_and_block_order_tracks_defaults() -> TestRes {
    let par_emit_src = r#"
a() -> bool { emit 1; true }
b() -> bool { emit 2; true }
bad_call() -> bool = a() &&& b();
bad_inline() -> bool = { emit 1; true } &&& { emit 2; true };
bad_after() -> bool {
    pre = { emit 1; true };
    @after(pre) ({ emit 2; pre } &&& { true })
}
"#;
    let mut i_par = Interner::new();
    let (p_par, r_par, t_par) = check_module_source_with_config(
        FileId(3),
        par_emit_src,
        &mut i_par,
        CheckConfig::DOT_ASSIGN,
    );
    assert!(p_par.errors.is_empty() && r_par.errors.is_empty());
    assert!(
        error_codes(t_par.diags.as_slice()).len() >= 3,
        "concurrent `emit` across call, inline, and `@after` `&&&` must be rejected: {:?}",
        t_par.diags
    );

    let def_refs_src = r#"
struct Box { v: int }
default_tag() -> Utf8String = "ok";
default_k() -> int = 10;
Utf8String(b: Box, pfx: Utf8String = default_tag()) -> Utf8String = if b.v >= 0 { pfx } else { pfx };
inc(x: int, d: int = default_k()) -> int = x + d;
add_k(a: int, b: int, c: int = default_k()) -> int = a + b + c;
take_rec(r: { base: int }) -> int = r.base;
sink_ok(x: int) { emit x; }
main() -> int {
    type LocalT = int;
    base: LocalT = 10;
    s = "${Box(v: 1)}";
    sink_ok(base);
    emit base;
    r0 = inc(1) + 1.inc() + 1.inc + (1 ~add_k~ 2) + take_rec({ base: });
    read_r0() -> int = r0;
    if s == "ok" { read_r0() + 1 } else { read_r0() }
}
"#;
    let mut i_dr = Interner::new();
    let (p_dr, r_dr, t_dr) = check_module_source_with_config(
        FileId(4),
        def_refs_src,
        &mut i_dr,
        CheckConfig::DOT_ASSIGN,
    );
    assert!(p_dr.errors.is_empty(), "{:?}", p_dr.errors);
    assert!(r_dr.errors.is_empty(), "{:?}", r_dr.errors);
    assert!(
        error_codes(t_dr.diags.as_slice()).is_empty(),
        "unexpected errors in def_refs_src: {:?}",
        t_dr.diags
    );
    let elab_dr = zed_check::elaborate_checked(&p_dr.arena, &r_dr, &t_dr, &i_dr)?;
    assert!(elab_dr.kernel.eval_entry(&mut i_dr)?.is_some());
    Ok(())
}
