//! Round-7 cross-review remediation regressions (`R6-R7-W1`) for `taint/*`:
//! - `R6-R7-U2`: canonical `DeclId` struct isolation & shadowing,
//! - `R6-R7-U5`: `Expr::This` non-leaf fix, `finish_flow_with` `param_refs`
//!   preservation with `excluded_paths`, `OuterParamFnCall` & `ClosureEnvMap`
//!   (eta-expanded closures, `.map((y) -> f(y))`, returned wrappers `wrap(g)`,
//!   `konst(a)`, mixed `if`/`match` param+known-fn branches), and sibling-field
//!   capture in lambda-valued struct defaults (`struct P { a, g = () -> a }`),
//! - `R6-R7-U6`: positional lambda binding (`TL1..TL7`),
//! - `R6-R7-U7`: `#1077` survivor kills (`M18`, `M20`, `M21`, `M26`, `M28`,
//!   `M32`, `M33`, `M34`), `IndexedPathMap` (`>= 8` paths), and `flow_worklist`.

#![forbid(unsafe_code)]

mod common_taint;

use std::error::Error;
use std::fmt::Write as _;

use zed_check::taint::{
    E_TAINT_PARAM_VIOLATION, E_TAINT_SINK_VIOLATION, TaintConfig, TaintSinkKind, TaintSinkRule,
    TaintTable, analyze_unit_taint_with_config,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::Interner;
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

const BASE: &str = r#"
get_u() -> Utf8String = "evil" with taint(#untrusted);
pure_id(x: Utf8String) -> Utf8String = x;
const_clean(_x: Utf8String) -> Utf8String = "clean";
need_clean(x: Utf8String with taint(#clean)) -> Utf8String = x;
mysink(target: Utf8String) -> Utf8String = target;
"#;

fn sink_cfg() -> TaintConfig {
    TaintConfig::standard().with_sink(TaintSinkRule {
        name: "mysink".to_owned(),
        kind: TaintSinkKind::Custom,
        clean_arg_slots: vec![0],
        clean_arg_labels: vec!["target".to_owned()],
        check_first_array_elem: false,
        allow_method_call: true,
    })
}

fn run_taint(label: &str, src: &str, require_typed: bool) -> TaintTable {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        parsed.errors.is_empty(),
        "`{label}` parse errors: {:?}",
        parsed.errors
    );
    if require_typed {
        assert!(
            resolved.errors.is_empty(),
            "`{label}` resolve errors: {:?}",
            resolved.errors
        );
    }
    let cfg = sink_cfg();
    let table = analyze_unit_taint_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        Some(&typed.selected_calls),
        &typed.effects,
        &interner,
        &cfg,
    );
    if require_typed {
        common_taint::assert_typed_diags_exact(
            label,
            (&parsed.arena, &parsed.top_decls),
            &resolved,
            &typed,
            &interner,
            &table,
        );
    }
    table
}

fn count_code(t: &TaintTable, code: &str) -> usize {
    t.diags
        .as_slice()
        .iter()
        .filter(|d| d.code.as_str() == code)
        .count()
}

#[test]
fn r6_r7_u2_taint_decl_id_struct_isolation_and_shadowing() -> TestRes {
    // 1. Cross-function same-named `struct Inner`: clean in f1, tainted in f2.
    let cross = format!(
        "{BASE}
f1() -> Utf8String {{
    struct Inner {{ s: Utf8String = \"clean\" }}
    mysink(Inner().s)
}}
f2() -> Utf8String {{
    struct Inner {{ s: Utf8String = get_u() }}
    mysink(Inner().s)
}}
"
    );
    let t = run_taint("u2_taint_cross", &cross, true);
    assert_eq!(
        count_code(&t, E_TAINT_SINK_VIOLATION),
        1,
        "only f2's Inner().s must report E_TAINT_SINK_VIOLATION: {:?}",
        t.diags
    );

    // 2. Block-local `struct Inner` shadowing top-level tainted `struct Inner` with clean default.
    let shadow_clean = format!(
        "{BASE}
struct Inner {{ s: Utf8String = get_u() }}
ok_shadow() -> Utf8String {{
    struct Inner {{ s: Utf8String = \"clean\" }}
    mysink(Inner().s)
}}
"
    );
    let t_clean = run_taint("u2_taint_shadow_clean", &shadow_clean, true);
    assert_eq!(
        count_code(&t_clean, E_TAINT_SINK_VIOLATION),
        0,
        "clean inner struct shadowing tainted top-level struct must have 0 FP: {:?}",
        t_clean.diags
    );

    // 3. Block-local `struct Inner` shadowing top-level clean `struct Inner` with tainted default.
    let shadow_bad = format!(
        "{BASE}
struct Inner {{ s: Utf8String = \"clean\" }}
bad_shadow() -> Utf8String {{
    struct Inner {{ s: Utf8String = get_u() }}
    mysink(Inner().s)
}}
"
    );
    let t_bad = run_taint("u2_taint_shadow_bad", &shadow_bad, true);
    assert_eq!(
        count_code(&t_bad, E_TAINT_SINK_VIOLATION),
        1,
        "tainted inner struct shadowing clean top-level struct must report violation: {:?}",
        t_bad.diags
    );
    Ok(())
}

#[test]
fn r6_r7_u5_this_leaf_and_with_param_refs_preservation() -> TestRes {
    // 1. `Expr::This` method identity returning `this` (`taint/hof_carry.rs`).
    let this_bad = format!(
        "{BASE}
struct H {{ f: (Utf8String) -> Utf8String, k: int }}
H.id() -> H = this;
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = (H(f: mysink, k: 0).id().f)(u);
"
    );
    let t_this_bad = run_taint("u5_this_bad", &this_bad, true);
    assert_eq!(
        count_code(&t_this_bad, E_TAINT_SINK_VIOLATION),
        1,
        "`H.id() = this` must preserve sink field flow: {:?}",
        t_this_bad.diags
    );

    let this_ok = format!(
        "{BASE}
struct H {{ f: (Utf8String) -> Utf8String, k: int }}
H.id() -> H = this;
ok(u: Utf8String with taint(#untrusted)) -> Utf8String = (H(f: pure_id, k: 0).id().f)(u);
"
    );
    assert_eq!(
        count_code(
            &run_taint("u5_this_ok", &this_ok, true),
            E_TAINT_SINK_VIOLATION
        ),
        0
    );

    // 2. `finish_flow_with` preserving `base.param_refs` except overwritten fields!
    let with_hdr = format!(
        "{BASE}
struct H {{ f: (Utf8String) -> Utf8String, k: int }}
struct Outer {{ inner: H }}
pass_holder(h: H) -> H = h with {{ k = 1 }};
overwrite_holder(h: H) -> H = h with {{ f = pure_id }};
pass_outer(o: Outer) -> Outer = o with {{ inner.k = 1 }};
overwrite_outer(o: Outer) -> Outer = o with {{ inner.f = pure_id }};
"
    );
    for (label, fn_def, expect) in [
        (
            "pass_holder_bad",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = (pass_holder(H(f: mysink, k: 0)).f)(u);",
            1,
        ),
        (
            "overwrite_holder_ok",
            "ok(u: Utf8String with taint(#untrusted)) -> Utf8String = (overwrite_holder(H(f: mysink, k: 0)).f)(u);",
            0,
        ),
        (
            "pass_outer_bad",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = (pass_outer(Outer(inner: H(f: mysink, k: 0))).inner.f)(u);",
            1,
        ),
        (
            "overwrite_outer_ok",
            "ok(u: Utf8String with taint(#untrusted)) -> Utf8String = (overwrite_outer(Outer(inner: H(f: mysink, k: 0))).inner.f)(u);",
            0,
        ),
    ] {
        let src = format!("{with_hdr}\n{fn_def}\n");
        let t = run_taint(label, &src, true);
        assert_eq!(
            count_code(&t, E_TAINT_SINK_VIOLATION),
            expect,
            "`{label}` expected {expect} sink violations, got: {:?}",
            t.diags
        );
    }
    Ok(())
}

#[test]
fn r6_r7_u5_outer_closures_wrappers_konst_and_mixed_branches() -> TestRes {
    // 1. Closure-captured / eta-expanded `apply_via_lam(f, x)` and `run_map_eta(f, u)`.
    let eta_hdr = format!(
        "{BASE}
apply_via_lam(f: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = {{
    local run = (y: Utf8String) -> f(y);
    run(x)
}};
run_map_eta(f: (Utf8String) -> Utf8String, u: Utf8String) -> Utf8String | #notFound =
    ([u].map((y: Utf8String) -> f(y)))[0];
wrap(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = (x: Utf8String) -> g(x);
wrap2(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = wrap(g);
konst(a: Utf8String) -> (() -> Utf8String) = () -> a;
branch_call(c: bool, f: (Utf8String) -> Utf8String, u: Utf8String) -> Utf8String =
    (if c {{ f }} else {{ const_clean }})(u);
branch_map(c: bool, f: (Utf8String) -> Utf8String, u: Utf8String) -> Utf8String | #notFound =
    ([u].map(if c {{ f }} else {{ const_clean }}))[0];
"
    );
    for (label, fn_def, expect_sink, expect_param) in [
        (
            "apply_via_lam_sink",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = apply_via_lam(mysink, u);",
            1,
            0,
        ),
        (
            "apply_via_lam_clean_cb",
            "ok(u: Utf8String with taint(#untrusted)) -> Utf8String = apply_via_lam(pure_id, u);",
            0,
            0,
        ),
        (
            "apply_via_lam_clean_arg",
            "ok() -> Utf8String = apply_via_lam(mysink, \"clean\");",
            0,
            0,
        ),
        (
            "apply_via_lam_ret_taint",
            "bad() -> Utf8String = mysink(apply_via_lam((_x: Utf8String) -> get_u(), \"ok\"));",
            1,
            0,
        ),
        (
            "run_map_eta_param",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String | #notFound = run_map_eta(need_clean, u);",
            0,
            1,
        ),
        (
            "run_map_eta_sink",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String | #notFound = run_map_eta(mysink, u);",
            1,
            0,
        ),
        (
            "run_map_eta_clean",
            "ok(u: Utf8String with taint(#untrusted)) -> Utf8String | #notFound = run_map_eta(pure_id, u);",
            0,
            0,
        ),
        (
            "wrap_local_sink",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local w = wrap(mysink); w(u) };",
            1,
            0,
        ),
        (
            "wrap_hof_map_sink",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String | #notFound = ([u].map(wrap(mysink)))[0];",
            1,
            0,
        ),
        (
            "wrap2_multi_hop_sink",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local w = wrap2(mysink); w(u) };",
            1,
            0,
        ),
        (
            "wrap_clean_zero_fp",
            "ok(u: Utf8String with taint(#untrusted)) -> Utf8String = { local w = wrap(pure_id); w(u) };",
            0,
            0,
        ),
        (
            "konst_local_tainted",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local k = konst(u); mysink(k()) };",
            1,
            0,
        ),
        (
            "konst_clean_zero_fp",
            "ok() -> Utf8String = { local k = konst(\"clean\"); mysink(k()) };",
            0,
            0,
        ),
        (
            "branch_call_mixed_sink",
            "bad(c: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = branch_call(c, mysink, u);",
            1,
            0,
        ),
        (
            "branch_call_mixed_clean",
            "ok(c: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = branch_call(c, const_clean, u);",
            0,
            0,
        ),
        (
            "branch_map_mixed_sink",
            "bad(c: bool, u: Utf8String with taint(#untrusted)) -> Utf8String | #notFound = branch_map(c, mysink, u);",
            1,
            0,
        ),
        (
            "branch_map_mixed_clean",
            "ok(c: bool, u: Utf8String with taint(#untrusted)) -> Utf8String | #notFound = branch_map(c, const_clean, u);",
            0,
            0,
        ),
    ] {
        let src = format!("{eta_hdr}\n{fn_def}\n");
        let t = run_taint(label, &src, true);
        assert_eq!(
            count_code(&t, E_TAINT_SINK_VIOLATION),
            expect_sink,
            "`{label}` sink count mismatch: {:?}",
            t.diags
        );
        assert_eq!(
            count_code(&t, E_TAINT_PARAM_VIOLATION),
            expect_param,
            "`{label}` param count mismatch: {:?}",
            t.diags
        );
    }
    Ok(())
}

#[test]
fn r6_r7_u5_struct_default_sibling_lambda_capture() -> TestRes {
    let hdr = format!(
        "{BASE}
struct P {{ a: Utf8String, b: Utf8String, g: () -> Utf8String = () -> a }}
struct R {{ f: (Utf8String) -> Utf8String, g: (Utf8String) -> Utf8String = (x: Utf8String) -> f(x) }}
struct S {{ a: Utf8String, b: Utf8String = mysink(a) }}
"
    );
    for (label, fn_def, expect_sink, expect_param) in [
        (
            "struct_p_tainted_a",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local p = P(a: u, b: \"ok\"); mysink((p.g)()) };",
            1,
            0,
        ),
        (
            "struct_p_direct_tainted_a",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = mysink((P(a: u, b: \"ok\").g)());",
            1,
            0,
        ),
        (
            "struct_p_clean_a_tainted_b_zero_fp",
            "ok(u: Utf8String with taint(#untrusted)) -> Utf8String = { local p = P(a: \"ok\", b: u); mysink((p.g)()) };",
            0,
            0,
        ),
        (
            "struct_p_explicit_safe_g_zero_fp",
            "ok(u: Utf8String with taint(#untrusted)) -> Utf8String = { local p = P(a: u, b: \"ok\", g: () -> \"safe\"); mysink((p.g)()) };",
            0,
            0,
        ),
        (
            "struct_r_cb_capture_sink",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = (R(f: mysink).g)(u);",
            1,
            0,
        ),
        (
            "struct_r_cb_capture_clean",
            "ok(u: Utf8String with taint(#untrusted)) -> Utf8String = (R(f: pure_id).g)(u);",
            0,
            0,
        ),
        (
            "struct_s_sibling_sink_default_omitted",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = S(a: u).b;",
            0,
            1,
        ),
        (
            "struct_s_sibling_sink_default_supplied",
            "ok(u: Utf8String with taint(#untrusted)) -> Utf8String = S(a: u, b: \"ok\").b;",
            0,
            0,
        ),
    ] {
        let src = format!("{hdr}\n{fn_def}\n");
        let t = run_taint(label, &src, true);
        assert_eq!(
            count_code(&t, E_TAINT_SINK_VIOLATION),
            expect_sink,
            "`{label}` sink mismatch: {:?}",
            t.diags
        );
        assert_eq!(
            count_code(&t, E_TAINT_PARAM_VIOLATION),
            expect_param,
            "`{label}` param mismatch: {:?}",
            t.diags
        );
    }
    Ok(())
}

#[test]
fn r6_r7_u6_taint_positional_lambda_binding_tl1_to_tl7() -> TestRes {
    for (label, body, expect_sink, expect_param) in [
        (
            "TL1",
            "((a: Utf8String, b: Utf8String) -> mysink(a))(b: u, a: \"c\")",
            1,
            0,
        ),
        (
            "TL2_control",
            "((a: Utf8String, b: Utf8String) -> mysink(a))(u, \"c\")",
            1,
            0,
        ),
        (
            "TL3_zero_fp",
            "((a: Utf8String, b: Utf8String) -> mysink(a))(b: \"c\", a: u)",
            0,
            0,
        ),
        (
            "TL4",
            "((a: Utf8String, b: Utf8String) -> need_clean(a))(b: u, a: \"c\")",
            0,
            1,
        ),
        (
            "TL5",
            "((a: Utf8String, b: Utf8String) -> mysink(a))(u, b: \"c\")",
            1,
            0,
        ),
        (
            "TL7",
            "{ local w = (a: Utf8String, b: Utf8String) -> mysink(a); w(b: u, a: \"c\") }",
            1,
            0,
        ),
    ] {
        let src = format!(
            "{BASE}\nprobe(u: Utf8String with taint(#untrusted)) -> Utf8String = {body};\n"
        );
        let t = run_taint(label, &src, true);
        assert_eq!(
            count_code(&t, E_TAINT_SINK_VIOLATION),
            expect_sink,
            "`{label}` sink mismatch: {:?}",
            t.diags
        );
        assert_eq!(
            count_code(&t, E_TAINT_PARAM_VIOLATION),
            expect_param,
            "`{label}` param mismatch: {:?}",
            t.diags
        );
    }
    Ok(())
}

#[test]
fn r6_r7_u7_taint_survivor_kills_and_wide_path_map() -> TestRes {
    // M18: 4-owner nested closure with sibling ParamDefault must NOT saturate `OuterCaptures`.
    let m18 = format!(
        "{BASE}
four_owners(x1: Utf8String, clean_p: Utf8String, opt: Utf8String = x1) -> Utf8String = {{
    local c1 = (a: Utf8String) -> {{
        local c2 = (b: Utf8String) -> {{
            local c3 = (c: Utf8String) -> {{
                local c4 = () -> x1 ++ a ++ b ++ c;
                c4()
            }};
            c3(\"ok\")
        }};
        c2(\"ok\")
    }};
    c1(\"ok\")
}};
ok(u: Utf8String with taint(#untrusted)) -> Utf8String = mysink(four_owners(\"clean\", u));
"
    );
    assert_eq!(
        count_code(
            &run_taint("m18_four_owners", &m18, true),
            E_TAINT_SINK_VIOLATION
        ),
        0,
        "M18: ParamDefault must not consume an OuterCaptures owner slot"
    );

    // M20: omitted sibling param default flowing into sink inside callee.
    let m20 = format!(
        "{BASE}
snk_sib(a: Utf8String, b: Utf8String = a) -> Utf8String = mysink(b);
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = snk_sib(u);
"
    );
    assert!(
        count_code(
            &run_taint("m20_sib_sink", &m20, true),
            E_TAINT_PARAM_VIOLATION
        ) >= 1,
        "M20: omitted sibling default reaching sink must trigger E_TAINT_PARAM_VIOLATION"
    );

    // M21: HOF callback with omitted default parameter returning tainted value.
    let m21 = format!(
        "{BASE}
apply1(f: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = f(x);
cb_def(a: Utf8String, b: Utf8String = get_u()) -> Utf8String = b;
bad() -> Utf8String = mysink(apply1(cb_def, \"ok\"));
"
    );
    assert!(
        count_code(
            &run_taint("m21_hof_cb_default", &m21, false),
            E_TAINT_SINK_VIOLATION
        ) >= 1,
        "M21: HOF callback omitted default must propagate taint to return"
    );

    // M26: sibling default returning earlier callable parameter.
    let m26 = format!(
        "{BASE}
pick(f: (Utf8String) -> Utf8String, g: (Utf8String) -> Utf8String = f) -> ((Utf8String) -> Utf8String) = g;
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = {{ local k = pick(mysink); k(u) }};
"
    );
    assert!(
        count_code(
            &run_taint("m26_pick_sib", &m26, true),
            E_TAINT_SINK_VIOLATION
        ) >= 1,
        "M26: pick(mysink)(u) must propagate sink through sibling default"
    );

    // M28: `with` update prefix match replacing field with parameter callback.
    let m28_bad = format!(
        "{BASE}
struct Inner {{ f: (Utf8String) -> Utf8String, k: int }}
hw2(h: Inner, g: (Utf8String) -> Utf8String, u: Utf8String) -> Utf8String = ((h with {{ f = g }}).f)(u);
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = hw2(Inner(f: pure_id, k: 0), mysink, u);
"
    );
    let m28_ok = format!(
        "{BASE}
struct Inner {{ f: (Utf8String) -> Utf8String, k: int }}
hw2(h: Inner, g: (Utf8String) -> Utf8String, u: Utf8String) -> Utf8String = ((h with {{ f = g }}).f)(u);
ok(u: Utf8String with taint(#untrusted)) -> Utf8String = hw2(Inner(f: mysink, k: 0), pure_id, u);
"
    );
    assert_eq!(
        count_code(
            &run_taint("m28_bad", &m28_bad, true),
            E_TAINT_SINK_VIOLATION
        ),
        1
    );
    assert_eq!(
        count_code(&run_taint("m28_ok", &m28_ok, true), E_TAINT_SINK_VIOLATION),
        0
    );

    // M32: repacked struct parameter field swap (`swap_h(h).f` -> `h.g`).
    let m32_hdr = format!(
        "{BASE}
struct TwoFn {{ f: (Utf8String) -> Utf8String, g: (Utf8String) -> Utf8String }}
swap_h(h: TwoFn) -> TwoFn = TwoFn(f: h.g, g: h.f);
call_swapped(h: TwoFn, u: Utf8String) -> Utf8String = (swap_h(h).f)(u);
"
    );
    let m32_bad = format!(
        "{m32_hdr}\nbad(u: Utf8String with taint(#untrusted)) -> Utf8String = call_swapped(TwoFn(f: pure_id, g: mysink), u);\n"
    );
    let m32_ok = format!(
        "{m32_hdr}\nok(u: Utf8String with taint(#untrusted)) -> Utf8String = call_swapped(TwoFn(f: mysink, g: pure_id), u);\n"
    );
    assert_eq!(
        count_code(
            &run_taint("m32_bad", &m32_bad, true),
            E_TAINT_SINK_VIOLATION
        ),
        1
    );
    assert_eq!(
        count_code(&run_taint("m32_ok", &m32_ok, true), E_TAINT_SINK_VIOLATION),
        0
    );

    // M33: reverse-order infix call with `selected_calls: None` (`fn_defs` call-graph edge).
    let m33_src = format!(
        "{BASE}
bad_infix() -> Utf8String = mysink(\"a\" ~late_op~ \"b\");
late_op(x: Utf8String, y: Utf8String) -> Utf8String = get_u();
"
    );
    let mut m33_int = Interner::new();
    let (m33_p, m33_r, m33_t) = check_module_source_with_config(
        FileId(0),
        &m33_src,
        &mut m33_int,
        CheckConfig::UNIFORM_BLOCKS,
    );
    assert!(m33_p.errors.is_empty());
    let m33_cfg = sink_cfg();
    let m33_tbl = analyze_unit_taint_with_config(
        &m33_p.arena,
        &m33_p.top_decls,
        &m33_r,
        None,
        &m33_t.effects,
        &m33_int,
        &m33_cfg,
    );
    assert!(
        count_code(&m33_tbl, E_TAINT_SINK_VIOLATION) >= 1,
        "M33: reverse-order infix call must propagate late_op taint: {:?}",
        m33_tbl.diags
    );

    // M34: indexed-local boundary taint joining (`a[0] = u`).
    let m34 = format!(
        "{BASE}
bad(u: Utf8String with taint(#untrusted)) -> Utf8String | #notFound = {{
    local a[i in 1..<3] = \"ok\" with a[0] = u;
    need_clean(a[0])
}};
"
    );
    assert!(
        count_code(
            &run_taint("m34_indexed_boundary", &m34, true),
            E_TAINT_PARAM_VIOLATION
        ) >= 1,
        "M34: indexed-local boundary taint must reach need_clean(a[0])"
    );

    // Wide struct (`>= 10` fields) exercising `IndexedPathMap` hash-index transition + `flow_worklist`.
    let mut wide = format!("{BASE}\nstruct Wide {{\n");
    for i in 0..10 {
        let _ = writeln!(wide, "    f{i}: (Utf8String) -> Utf8String = pure_id,");
    }
    wide.push_str("    f10: (Utf8String) -> Utf8String = mysink\n}\n");
    wide.push_str(
        "w0(w: Wide) -> Wide = w1(w);\nw1(w: Wide) -> Wide = w2(w);\nw2(w: Wide) -> Wide = w;\n",
    );
    wide.push_str(
        "bad_wide(u: Utf8String with taint(#untrusted)) -> Utf8String = (w0(Wide()).f10)(u);\n",
    );
    assert_eq!(
        count_code(
            &run_taint("u7_wide_path_map", &wide, true),
            E_TAINT_SINK_VIOLATION
        ),
        1,
        "wide struct with 11 fields and top-down chain must preserve f10 sink"
    );
    Ok(())
}

#[test]
fn r6_r7_cov_closure_env_propagate_and_nested_captures() -> TestRes {
    // Exercise `closure_env.rs` (`propagate_compound`: With, If, Match, Else, Block/Return,
    // Tuple, Array, Record explicit+punned; `instantiate_outer_arg` outer env lookup +
    // unresolved outer carry; `synth_hof_slots` fold/foldr; `same_outer_call_shape`)
    // and `outer_calls.rs` (`is_direct_node_param` false, `av.effective()`, shape merge).
    let src = format!(
        "{BASE}
struct BoxW {{ f: (Utf8String) -> Utf8String }}
wrap(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = (x: Utf8String) -> {{
    local _a = g(x);
    g(x + \"!\")
}};
wrap_val(g: (Utf8String) -> Utf8String, a: Utf8String) -> (() -> Utf8String) = () -> g(a);
wrap_nested(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> (() -> Utf8String)) =
    (a: Utf8String) -> () -> g(a);
wrap_fixed(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) =
    (_x: Utf8String) -> g(get_u());
fold_eta(f: (Utf8String) -> Utf8String, xs: [Utf8String]) -> Utf8String =
    xs.fold(\"ok\", (_acc: Utf8String, x: Utf8String) -> f(x));
foldr_eta(f: (Utf8String) -> Utf8String, xs: [Utf8String]) -> Utf8String =
    xs.foldr(\"ok\", (x: Utf8String, _acc: Utf8String) -> f(x));
fallible(c: bool, w: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) | #err =
    if c {{ w }} else {{ #err }};
bad_all(c: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local w = wrap(mysink);
    local w2 = wrap(pure_id);
    local b0 = BoxW(f: pure_id) with {{ f = w }};
    local w_if = if c {{ w }} else {{ w2 }};
    local w_same = if c {{ w }} else {{ w }};
    local _ = w_same(u);
    local w_m = match c {{ true -> w, false -> w2 }};
    local w_two = (if c {{ wrap }} else {{ wrap_nested }})(mysink);
    local w_el = fallible(c, w) else #err -> w;
    local w_ret = {{ if c {{ return w; }}; pure_id }};
    local tup = (w, 0);
    local arr = [w];
    local rec1 = {{ f: w }};
    local rec2 = {{ w: }};
    local _ = (b0.f)(u);
    local _ = w_if(u);
    local _ = w_m(u);
    local _ = w_two(u);
    local _ = w_el(u);
    local _ = w_ret(u);
    local _ = tup;
    local _ = arr;
    local _ = (rec1.f)(u);
    local _ = (rec2.w)(u);
    local wv = wrap_val(mysink, u);
    local _ = wv();
    local wn = wrap_nested(mysink);
    local _ = wn(u);
    local wf = wrap_fixed(mysink);
    local _ = wf(\"ok\");
    local wm = wrap_map(mysink);
    local _ = wm([u]);
    local wmp = wrap_map_pun(mysink);
    local _ = wmp([u]);
    local wfd = wrap_fold(mysink2);
    local _ = wfd([u], \"ok\");
    local _ = map_pun(mysink, [u]);
    local _ = map_pun_box(BoxW(f: mysink), [u]);
    local _ = map_match_box(BoxW(f: mysink), [u]);
    local wi = wrap_idx_call(mysink);
    local _ = wi(u);
    local wmc = wrap_match_call(mysink);
    local _ = wmc(u);
    local wp = wrap_pun(mysink);
    local _ = wp(u);
    local wo = wrap_outer_arg(u);
    local _ = wo();
    local _ = fold_eta(mysink, [u]);
    foldr_eta(mysink, [u])
}};
mysink2(a: Utf8String, b: Utf8String) -> Utf8String = mysink(a);
wrap_map(f: (Utf8String) -> Utf8String) = (xs: [Utf8String]) -> xs.map(f);
wrap_map_pun(f: (Utf8String) -> Utf8String) = (xs: [Utf8String]) -> xs.map(f:);
wrap_fold(f: (Utf8String, Utf8String) -> Utf8String) = (xs: [Utf8String], init: Utf8String) -> xs.fold(init, f);
map_pun(f: (Utf8String) -> Utf8String, xs: [Utf8String]) = xs.map(f:);
map_pun_box(b: BoxW, xs: [Utf8String]) = {{ local f = b.f; xs.map(f:) }};
map_match_box(b: BoxW, xs: [Utf8String]) = match b {{ BoxW(f: cb) -> xs.map(cb) }};
wrap_idx_call(f: (Utf8String) -> Utf8String) = (x: Utf8String) -> {{ local a = [f]; (a[0])(x) }};
wrap_match_call(f: (Utf8String) -> Utf8String) = (x: Utf8String) -> match f {{ g -> g(x) }};
wrap_pun(f: (Utf8String) -> Utf8String) = wrap(f:);
wrap_outer_arg(a: Utf8String) -> () -> Utf8String = {{
    local w = (f: (Utf8String) -> Utf8String) -> () -> f(a);
    local k = w(mysink);
    () -> k()
}};
"
    );
    let t = run_taint("cov_closure_env", &src, false);
    assert!(
        count_code(&t, E_TAINT_SINK_VIOLATION) >= 10,
        "closure_env compound propagation + fold/foldr + outer HOF must detect sinks: {:?}",
        t.diags
    );
    Ok(())
}

#[test]
fn r6_r7_cov_path_map_and_field_flow() -> TestRes {
    // 1. Wide 10-field struct with ALL 10 fields populated -> exercises `IndexedPathMap`
    //    `from_entries` (>= 8), indexed `get`, indexed `insert_or_merge`, `merge_entries`.
    let mut wide = format!("{BASE}\nstruct W10 {{\n");
    for i in 0..10 {
        let _ = writeln!(wide, "    f{i}: (Utf8String) -> Utf8String,");
    }
    wide.push_str("}\n");
    wide.push_str(
        "bad_w10(c: bool, c2: bool, cb: (Utf8String) -> Utf8String, u: Utf8String with taint(#untrusted)) -> Utf8String = {\n",
    );
    wide.push_str("    local a = W10(");
    for i in 0..10 {
        let _ = write!(wide, "f{i}: mysink, ");
    }
    wide.push_str(");\n    local b = W10(");
    for i in 0..10 {
        let _ = write!(wide, "f{i}: pure_id, ");
    }
    wide.push_str(");\n    local p = W10(");
    for i in 0..10 {
        let _ = write!(wide, "f{i}: cb, ");
    }
    wide.push_str(");\n    local m = if c { a } else { if c2 { b } else { p } };\n");
    wide.push_str("    local m2 = m with { f0 = pure_id };\n");
    wide.push_str("    (m2.f9)(u)\n};\n");
    wide.push_str(
        "call_w10(c: bool, c2: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = bad_w10(c, c2, pure_id, u);\n",
    );
    assert!(
        count_code(&run_taint("cov_w10", &wide, true), E_TAINT_SINK_VIOLATION) >= 1,
        "wide 10-field indexed path map merge + with must preserve f9 sink"
    );

    // 2. `field_flow.rs` overwritten & chained `param_paths` + `path_map.rs` nested `excluded_paths`
    //    + `project_flow_by_path` + defaulted-param return flow + tail-less block return flow.
    let ff_src = format!(
        "{BASE}
struct Inner {{ f: (Utf8String) -> Utf8String }}
struct Outer {{ inner: Inner }}
nested_ow(o: Outer, u: Utf8String) -> Utf8String = {{
    local o2 = o with {{ inner = o.inner with {{ f = pure_id }} }};
    (o2.inner.f)(u)
}};
nested_ow_path(o: Outer, u: Utf8String) -> Utf8String = {{
    local o2 = o with {{ inner.f = pure_id }};
    local inn = o2.inner;
    local _a = ((o with {{ inner.f = pure_id }}).inner.f)(u);
    local _b = (inn.f)(u);
    local _m1 = match o2.inner {{ Inner(f: cb) -> cb(u) }};
    local _m2 = match o2.inner.f {{ cb -> cb(u) }};
    (o2.inner.f)(u)
}};
sub_ex(inn: Inner, u: Utf8String) -> Utf8String = {{
    local r = {{ inner: inn }} with {{ inner.f = pure_id }};
    local _k = r.inner;
    (r.inner.f)(u)
}};
id_inner(o: Outer) -> Inner = o.inner;
ret_def2(f: (Utf8String) -> Utf8String, g: (Utf8String) -> Utf8String = f) -> (Utf8String) -> Utf8String = g;
ret_blk() -> (Utf8String) -> Utf8String = {{ return mysink; }};
chained_keep(o: Outer, u: Utf8String) -> Utf8String = {{
    local inn = o.inner;
    (inn.f)(u)
}};
local_ow(o: Outer, u: Utf8String) -> Utf8String = {{
    local o2 = o with {{ inner = Inner(f: pure_id) }};
    (o2.inner.f)(u)
}};
test_calls(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local _a = nested_ow(Outer(inner: Inner(f: mysink)), u);
    local _b = local_ow(Outer(inner: Inner(f: mysink)), u);
    local _c = nested_ow_path(Outer(inner: Inner(f: mysink)), u);
    local _d = sub_ex(Inner(f: mysink), u);
    local _e = (id_inner(Outer(inner: Inner(f: mysink))).f)(u);
    local _f = (id_inner(Outer(inner: Inner(f: pure_id))).f)(u);
    local h = ret_def2(f: mysink);
    local _g = h(u);
    local rb = ret_blk();
    local _h = rb(u);
    chained_keep(Outer(inner: Inner(f: mysink)), u)
}};
"
    );
    assert_eq!(
        count_code(
            &run_taint("cov_field_flow", &ff_src, true),
            E_TAINT_SINK_VIOLATION
        ),
        4,
        "chained_keep, id_inner(mysink), ret_def2(mysink), and ret_blk should each hit mysink"
    );

    // 3. Raw taint mixed named + positional + excess positional ctor & unresolved punned field.
    let raw_ctor_src = format!(
        "{BASE}
struct PairF {{ a: (Utf8String) -> Utf8String, b: (Utf8String) -> Utf8String }}
raw_mix(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local p = PairF(a: pure_id, mysink, pure_id);
    local _q = PairF(a: pure_id, missing_pun:);
    (p.b)(u)
}};
"
    );
    assert!(
        count_code(
            &run_taint("cov_raw_ctor", &raw_ctor_src, false),
            E_TAINT_SINK_VIOLATION
        ) >= 1,
        "mixed named + positional ctor must map positional mysink to field b"
    );
    Ok(())
}

#[test]
fn r6_r7_cov_struct_defaults_and_nested_closure() -> TestRes {
    // 3. `struct_defaults.rs`: sibling callable default `Q.y = f(get_u())`, annotated `@pure struct`,
    //    and record-nested capturing closure default `struct Q { ..., box_g = { cb: () -> y } }`.
    let sd_src = format!(
        "{BASE}
struct BaseF {{ k: int }}
@pure
struct Q {{
    import BaseF,
    f: (Utf8String) -> Utf8String,
    y: Utf8String = f(get_u()),
    box_g: {{ cb: () -> Utf8String }} = {{ cb: () -> y }},
}}
bad_q() -> Utf8String = Q(k: 1, f: mysink).y;
bad_q_cb() -> Utf8String = mysink((Q(k: 1, f: pure_id).box_g.cb)());
"
    );
    let t_q = run_taint("cov_struct_defaults", &sd_src, true);
    assert!(
        count_code(&t_q, E_TAINT_SINK_VIOLATION) >= 2,
        "Q defaults must catch sibling param fn call and nested box_g.cb capture: diags={:?}",
        t_q.diags
    );
    Ok(())
}

#[test]
fn r6_r7_u5_r2_multi_env_foldr_and_konst2() -> TestRes {
    // Round-2 P0 fixes: multi-instantiation ClosureEnvMap, foldr outer init/acc, konst2 + zero-FP.
    let src = format!(
        "{BASE}
wrap(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = (x: Utf8String) -> g(x);
konst(a: Utf8String) -> (() -> Utf8String) = () -> a;
konst2(a: Utf8String) -> (() -> Utf8String) = konst(a);
bad_all(c: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local w = if c {{ wrap(pure_id) }} else {{ wrap(mysink) }}; local _a = w(u);
    local k = if c {{ konst(\"clean\") }} else {{ konst(u) }}; local _b = mysink(k());
    local k2 = konst2(u); mysink(k2())
}};
ok_clean(c: bool) -> Utf8String = {{
    local w = if c {{ wrap(pure_id) }} else {{ wrap(pure_id) }}; local _a = w(\"clean\");
    local k = if c {{ konst(\"clean\") }} else {{ konst(\"clean\") }}; local _b = mysink(k());
    local k1 = konst(\"clean\"); local k2 = konst2(\"clean\"); local _d = mysink(k1()); mysink(k2())
}};
"
    );
    let t = run_taint("u5_r2_p0_fixes", &src, true);
    assert_eq!(count_code(&t, E_TAINT_SINK_VIOLATION), 3, "{:?}", t.diags);
    let foldr_src = format!(
        "{BASE}
run_foldr(f: (Utf8String, Utf8String) -> Utf8String, init: Utf8String) -> Utf8String = {{
    local go = (xs: [Utf8String]) -> xs.foldr(init, f); go([\"ok\"])
}};
wrap_foldr(f: (Utf8String, Utf8String) -> Utf8String, init: Utf8String) = (xs: [Utf8String]) -> xs.foldr(init, f);
bad_foldr(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local _a = run_foldr((_e: Utf8String, acc: Utf8String) -> mysink(acc), u);
    local wf = wrap_foldr((_e: Utf8String, acc: Utf8String) -> mysink(acc), u); wf([\"ok\"])
}};
ok_foldr() -> Utf8String = run_foldr((_e: Utf8String, acc: Utf8String) -> mysink(acc), \"clean\");
"
    );
    let tf = run_taint("u5_r2_foldr", &foldr_src, false);
    assert_eq!(count_code(&tf, E_TAINT_SINK_VIOLATION), 2, "{:?}", tf.diags);
    Ok(())
}
