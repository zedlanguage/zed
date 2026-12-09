//! Round-5 cross-review remediation regressions (`R6-R5-W1`) for `taint/*`:
//! - `R6-R5-U1`: `StructField::Import` default taint & default sink/callable inheritance,
//! - `R6-R5-U4`: multi-param `(k, v)` / 3-arg fold collection HOFs + 2-callback
//!   `rekey`/`reindex` + `group`; parameter & struct default arguments; nested
//!   struct/record/`with`/pattern/comprehension/lambda/method/curried/struct-param
//!   sink & callable value-flow (`O-B2..O-B7`, `C-B4..C-B6`),
//! - `R6-R5-U5`: declared custom-sink non-clean labels (zero false positives) and
//!   deterministic `M8` / `M12` `#1077` survivor kills (`C-B7`).

#![forbid(unsafe_code)]

mod common_taint;

use std::error::Error;

use zed_check::taint::{
    E_TAINT_PARAM_VIOLATION, E_TAINT_SINK_VIOLATION, TaintConfig, TaintSinkKind, TaintSinkRule,
    TaintTable, analyze_unit_taint_with_config, check_typed_unit_taint,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::Interner;
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

fn run_taint(label: &str, src: &str, cfg: Option<&TaintConfig>, require_typed: bool) -> TaintTable {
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
    let table = match cfg {
        Some(c) => analyze_unit_taint_with_config(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            Some(&typed.selected_calls),
            &typed.effects,
            &interner,
            c,
        ),
        None => check_typed_unit_taint(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
        ),
    };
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

fn diag_codes(table: &TaintTable) -> Vec<&str> {
    table
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect()
}

fn r5_sink_config() -> TaintConfig {
    TaintConfig::standard()
        .with_sink(TaintSinkRule {
            name: "mysink".to_owned(),
            kind: TaintSinkKind::Custom,
            clean_arg_slots: vec![0],
            clean_arg_labels: vec!["target".to_owned()],
            check_first_array_elem: false,
            allow_method_call: true,
        })
        .with_sink(TaintSinkRule {
            name: "slot2sink".to_owned(),
            kind: TaintSinkKind::Custom,
            clean_arg_slots: vec![2],
            clean_arg_labels: vec!["cmd".to_owned()],
            check_first_array_elem: false,
            allow_method_call: true,
        })
        .with_sink(TaintSinkRule {
            name: "slot3sink".to_owned(),
            kind: TaintSinkKind::Custom,
            clean_arg_slots: vec![3],
            clean_arg_labels: vec!["cmd".to_owned()],
            check_first_array_elem: false,
            allow_method_call: true,
        })
}

#[test]
fn r6_r5_u1_taint_struct_import_defaults_and_sinks() -> TestRes {
    let cfg = r5_sink_config();
    let hdr = r#"
@taint(#untrusted)
u_src() -> Utf8String = "raw";
mysink(target: Utf8String) -> Utf8String = target;
safe_id(x: Utf8String) -> Utf8String = x;
struct BaseT { s: Utf8String = u_src(), ok: Utf8String = "clean" }
struct SubT { import BaseT, extra: Utf8String = "clean" }
struct BaseH { f: (Utf8String) -> Utf8String = mysink }
struct SubH { import BaseH, k: int = 0 }
"#;

    for (label, body) in [
        (
            "import_default_taint_all_omitted",
            "bad() -> Utf8String = mysink(SubT().s);",
        ),
        (
            "import_default_taint_partial",
            "bad() -> Utf8String = mysink(SubT(extra: \"ok\").s);",
        ),
        (
            "import_default_sink_field",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local h = SubH(); (h.f)(u) };",
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        let table = run_taint(label, &src, Some(&cfg), true);
        assert!(
            diag_codes(&table).contains(&E_TAINT_SINK_VIOLATION),
            "`{label}` MUST emit {E_TAINT_SINK_VIOLATION}, got {:?}",
            table.diags
        );
    }

    let ok_src = format!(
        r#"{hdr}
ok(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local a = mysink(SubT(s: "clean").s);
    local h = SubH(f: safe_id);
    local _b = (h.f)(u);
    a
}};
"#
    );
    let ok_tab = run_taint("import_overrides_ok", &ok_src, Some(&cfg), true);
    assert!(
        ok_tab.diags.as_slice().is_empty(),
        "overridden imported defaults must have 0 violations, got {:?}",
        ok_tab.diags
    );
    Ok(())
}

const HOF_CASES: &[(&str, &str, &str)] = &[
    (
        "map_2arg_kv_return",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local xs = [u].map((_k, v) -> v); mysink(xs[0]) };",
        E_TAINT_SINK_VIOLATION,
    ),
    (
        "map_2arg_kv_sink_inside",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local _xs = [u].map((_k, v) -> mysink(v)); \"ok\" };",
        E_TAINT_SINK_VIOLATION,
    ),
    (
        "map_2arg_named_fn_param1",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local _xs = [u].map(need_clean_v); \"ok\" };",
        E_TAINT_PARAM_VIOLATION,
    ),
    (
        "fold_3arg_v_param",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local r = [u].fold(\"ok\", (_acc, _k, v) -> v); mysink(r) };",
        E_TAINT_SINK_VIOLATION,
    ),
    (
        "foldr_3arg_acc_param",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local r = [\"ok\"].foldr(u, (_k, _v, acc) -> acc); mysink(r) };",
        E_TAINT_SINK_VIOLATION,
    ),
    (
        "rekey_cb2_val_taint",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local m = [\"clean\"].rekey((k) -> k, (_v) -> u); mysink(m[0]) };",
        E_TAINT_SINK_VIOLATION,
    ),
    (
        "reindex_cb2_val_taint",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local m = [\"clean\"].reindex((k) -> k, (_v) -> u); mysink(m[0]) };",
        E_TAINT_SINK_VIOLATION,
    ),
    (
        "rekey_cb2_named_swapped",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local m = [\"clean\"].rekey(val: (_v) -> u, key: (k) -> k); mysink(m[0]) };",
        E_TAINT_SINK_VIOLATION,
    ),
    (
        "rekey_cb2_sink_lambda",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local _m = [u].rekey((k) -> k, (v) -> mysink(v)); \"ok\" };",
        E_TAINT_SINK_VIOLATION,
    ),
    (
        "rekey_cb2_direct_sink",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local _m = [u].rekey((k) -> k, mysink); \"ok\" };",
        E_TAINT_SINK_VIOLATION,
    ),
    (
        "group_domain_taint_len",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local g = [\"clean\"].group((_v) -> u); local n = g.len(); mysink(n) };",
        E_TAINT_SINK_VIOLATION,
    ),
];

#[test]
fn r6_r5_u4_collection_hofs_multi_param_and_rekey_reindex_group() -> TestRes {
    let cfg = r5_sink_config();
    let hdr = r#"
mysink(target: Utf8String) -> Utf8String = target;
need_clean_v(_k: int, v: Utf8String) -> Utf8String = mysink(v);
"#;
    for &(label, body, expected) in HOF_CASES {
        let src = format!("{hdr}\n{body}\n");
        let table = run_taint(label, &src, Some(&cfg), false);
        assert!(
            diag_codes(&table).contains(&expected),
            "`{label}` MUST emit {expected}, got {:?}",
            table.diags
        );
    }

    let ok_src = format!(
        r#"{hdr}
ok() -> Utf8String = {{
    local m = ["clean"].rekey((k) -> k, (v) -> v);
    local r = ["clean"].reindex((k) -> k, (v) -> v);
    local g = ["clean"].group((v) -> v);
    local _a = mysink(m[0]);
    local _b = mysink(r[0]);
    mysink(g.len())
}};
"#
    );
    let ok_tab = run_taint("hof_clean_controls", &ok_src, Some(&cfg), false);
    assert!(
        ok_tab.diags.as_slice().is_empty(),
        "clean rekey/reindex/group controls must have 0 violations, got {:?}",
        ok_tab.diags
    );
    Ok(())
}

const DEFAULT_ARG_CASES: &[(&str, &str, &str, bool)] = &[
    (
        "direct_sink_in_param_default",
        "bad_fn(x: Utf8String = mysink(u_src())) -> Utf8String = x;",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "direct_sink_in_struct_default",
        "struct BadS { x: Utf8String = mysink(u_src()) }\nmain() -> Utf8String = \"ok\";",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "direct_sink_in_lambda_default",
        "main() -> Utf8String = { local g = (x: Utf8String = mysink(u_src())) -> x; g(\"ok\") };",
        E_TAINT_SINK_VIOLATION,
        false,
    ),
    (
        "declared_clean_param_bound_violated_by_default",
        "bad_bound(x: Utf8String with taint(#clean) = u_src()) -> Utf8String = x;",
        E_TAINT_PARAM_VIOLATION,
        true,
    ),
    (
        "omitted_tainted_param_default_returns_taint",
        "bad() -> Utf8String = mysink(ret_def());",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "omitted_tainted_param_default_hits_sink_demand",
        "bad() -> Utf8String = sink_def();",
        E_TAINT_PARAM_VIOLATION,
        true,
    ),
    (
        "omitted_named_param_default",
        "bad() -> Utf8String = mysink(two_def(b: \"clean\"));",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "omitted_sink_cb_default_param",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = run_def(x: u);",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "lambda_omitted_default_captures_outer_tainted_param",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local g = (x: Utf8String = u) -> x; mysink(g()) };",
        E_TAINT_SINK_VIOLATION,
        false,
    ),
    (
        "struct_ctor_omitted_tainted_default",
        "bad() -> Utf8String = mysink(SDef().a);",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "struct_ctor_partial_omitted_tainted_default",
        "bad() -> Utf8String = mysink(SDef(b: \"clean\").a);",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
];

#[test]
fn r6_r5_u4_default_arguments_param_lambda_and_struct() -> TestRes {
    let cfg = r5_sink_config();
    let hdr = r#"
@taint(#untrusted)
u_src() -> Utf8String = "raw";
mysink(target: Utf8String) -> Utf8String = target;
safe_id(x: Utf8String) -> Utf8String = x;
ret_def(x: Utf8String = u_src()) -> Utf8String = x;
sink_def(x: Utf8String = u_src()) -> Utf8String = mysink(x);
two_def(a: Utf8String = u_src(), b: Utf8String = "ok") -> Utf8String = a;
run_def(cb: (Utf8String) -> Utf8String = mysink, x: Utf8String = "ok") -> Utf8String = cb(x);
struct SDef { a: Utf8String = u_src(), b: Utf8String = "ok" }
"#;
    for &(label, body, expected, require_typed) in DEFAULT_ARG_CASES {
        let src = format!("{hdr}\n{body}\n");
        let table = run_taint(label, &src, Some(&cfg), require_typed);
        assert!(
            diag_codes(&table).contains(&expected),
            "`{label}` MUST emit {expected}, got {:?}",
            table.diags
        );
    }

    let ok_src = format!(
        r#"{hdr}
ok(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local _a = mysink(ret_def("clean"));
    local _b = sink_def("clean");
    local _c = mysink(two_def(a: "clean"));
    local _d = run_def(cb: safe_id, x: u);
    mysink(SDef(a: "clean").a)
}};
"#
    );
    let ok_tab = run_taint("defaults_supplied_ok", &ok_src, Some(&cfg), true);
    assert!(
        ok_tab.diags.as_slice().is_empty(),
        "supplied args overriding defaults must have 0 violations, got {:?}",
        ok_tab.diags
    );
    Ok(())
}

const NESTED_FLOW_HDR: &str = r#"
mysink(target: Utf8String) -> Utf8String = target;
safe_id(x: Utf8String) -> Utf8String = x;
struct H { f: (Utf8String) -> Utf8String = mysink, k: int = 0 }
struct PairH { f: (Utf8String) -> Utf8String = mysink, g: (Utf8String) -> Utf8String = safe_id }
struct Outer { inner: H = H() }
struct Factory { tag: int = 0 }
Factory.getSink() -> ((Utf8String) -> Utf8String) = mysink;
Factory.getHolder() -> H = H(f: mysink);
Factory.getCleanHolder() -> H = H(f: safe_id);
mk_sink(_k: int) = mysink;
mk_mk(_n: int) = mk_sink;
mk_safe(_k: int) = safe_id;
mk_mk_clean(_n: int) = mk_safe;
run_h(h: H, x: Utf8String) -> Utf8String = (h.f)(x);
run_h_local(h: H, x: Utf8String) -> Utf8String = { local cb = h.f; cb(x) };
run_h_match(h: H, x: Utf8String) -> Utf8String = match h { H(f: cb) -> cb(x) };
wrap_o(o: Outer, x: Utf8String) -> Utf8String = run_h(o.inner, x);
"#;

const NESTED_FLOW_CASES: &[(&str, &str, &str, bool)] = &[
    (
        "ob2_nested_ctor_chain",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local o = Outer(inner: H(f: mysink)); (o.inner.f)(u) };",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "ob2_nested_local_sub_bind",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local o = Outer(inner: H(f: mysink)); local h = o.inner; (h.f)(u) };",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "ob2_nested_default_ctor",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local o = Outer(); (o.inner.f)(u) };",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "ob2_nested_record_literal",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local r = { inner: { f: mysink } }; (r.inner.f)(u) };",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "ob3_iife_returning_sink",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = ((() -> mysink)())(u);",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "ob3_local_lambda_returning_holder",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local mk = () -> H(f: mysink); (mk().f)(u) };",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "ob4_method_returning_sink",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = (Factory().getSink())(u);",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "ob4_method_returning_holder",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = (Factory().getHolder().f)(u);",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "ob5_curried_direct",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = (mk_mk(0)(0))(u);",
        E_TAINT_SINK_VIOLATION,
        false,
    ),
    (
        "ob5_curried_local_chain",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local f1 = mk_mk(0); local g = f1(0); g(u) };",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "ob5_curried_local_direct",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local g = mk_mk(0)(0); g(u) };",
        E_TAINT_SINK_VIOLATION,
        false,
    ),
    (
        "cb6_with_sets_sink",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local h = H(f: safe_id) with { f = mysink }; (h.f)(u) };",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "cb6_with_preserves_other_field",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local h = H(f: mysink, k: 0) with { k = 1 }; (h.f)(u) };",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "cb6_with_nested_path_sets_sink",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local o = Outer(inner: H(f: safe_id)) with { inner.f = mysink }; (o.inner.f)(u) };",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "cb6_match_ctor_destruct",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = match H(f: mysink) { H(f: cb) -> cb(u) };",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "cb6_match_nested_ctor_destruct",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = match Outer(inner: H(f: mysink)) { Outer(inner: H(f: cb)) -> cb(u) };",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "cb6_for_sink_elem",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local _r = for cb in [mysink] { cb(u) }; \"ok\" };",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "cb6_for_holder_elem",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local _r = for h in [H(f: mysink)] { (h.f)(u) }; \"ok\" };",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "ob6_param_struct_sink",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = run_h(H(f: mysink), u);",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "ob6_param_struct_forward_need_clean",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = run_h(H(f: later_need_clean), u);\nlater_need_clean(s: Utf8String) -> Utf8String = mysink(s);",
        E_TAINT_PARAM_VIOLATION,
        true,
    ),
    (
        "ob6_param_struct_lambda",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = run_h(H(f: (z) -> mysink(z)), u);",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "ob6_param_struct_local_alias",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = run_h_local(H(f: mysink), u);",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "ob6_param_struct_match_destruct",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = run_h_match(H(f: mysink), u);",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
    (
        "ob6_param_nested_forwarded",
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = wrap_o(Outer(inner: H(f: mysink)), u);",
        E_TAINT_SINK_VIOLATION,
        true,
    ),
];

#[test]
fn r6_r5_u4_nested_structs_with_pat_lambdas_methods_curried_and_param_structs() -> TestRes {
    let cfg = r5_sink_config();
    for &(label, body, expected, require_typed) in NESTED_FLOW_CASES {
        let src = format!("{NESTED_FLOW_HDR}\n{body}\n");
        let table = run_taint(label, &src, Some(&cfg), require_typed);
        assert!(
            diag_codes(&table).contains(&expected),
            "`{label}` MUST emit {expected}, got {:?}",
            table.diags
        );
    }

    let ok_src = format!(
        r#"{NESTED_FLOW_HDR}
ok(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local h_over = H(f: mysink) with {{ f = safe_id }};
    local _a = (h_over.f)(u);
    local o_over = Outer(inner: H(f: mysink)) with {{ inner.f = safe_id }};
    local _b = (o_over.inner.f)(u);
    local _c = (Factory().getCleanHolder().f)(u);
    local f1_clean = mk_mk_clean(0);
    local g_clean = f1_clean(0);
    local _d = g_clean(u);
    local _e = match PairH(f: mysink, g: safe_id) {{ PairH(g: cb) -> cb(u) }};
    local _f = run_h(H(f: mysink), "clean");
    local _g = run_h(H(f: safe_id), u);
    wrap_o(Outer(inner: H(f: safe_id)), u)
}};
"#
    );
    let ok_tab = run_taint("nested_and_param_zero_fp", &ok_src, Some(&cfg), true);
    assert!(
        ok_tab.diags.as_slice().is_empty(),
        "overwritten/clean/context-sensitive controls must have 0 violations, got {:?}",
        ok_tab.diags
    );
    Ok(())
}

#[test]
fn r6_r5_u5_declared_custom_sink_non_clean_labels_and_m8_m12_kills() -> TestRes {
    let cfg = r5_sink_config();
    let hdr = r#"
slot2sink(tag: Utf8String, extra: Utf8String, cmd: Utf8String) -> Utf8String = cmd;
slot3sink(tag: Utf8String, extra: Utf8String, mid: Utf8String, cmd: Utf8String) -> Utf8String = cmd;
app_extra(f: (tag: Utf8String, extra: Utf8String, cmd: Utf8String) -> Utf8String, u: Utf8String) -> Utf8String =
    f("t", extra: u, cmd: "clean");
"#;

    // 1. Declared non-clean labels MUST NOT false-positive (kills M8 & M12!).
    let ok_src = format!(
        r#"{hdr}
ok(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local _a = slot2sink("t", extra: u, cmd: "clean");
    local _b = "t".slot2sink(extra: u, cmd: "clean");
    local _c = "t".slot2sink(cmd: "clean", extra: u);
    local _d = "t".slot3sink(extra: "x", mid: u, cmd: "clean");
    slot3sink("t", extra: "x", mid: u, cmd: "clean")
}};
"#
    );
    let ok_tab = run_taint("u5_declared_non_clean_ok", &ok_src, Some(&cfg), true);
    assert!(
        ok_tab.diags.as_slice().is_empty(),
        "declared non-clean labels must have 0 violations (kills M8/M12), got {:?}",
        ok_tab.diags
    );

    let ok_hof = format!(
        "{hdr}\nok_hof(u: Utf8String with taint(#untrusted)) -> Utf8String = app_extra(slot2sink, u);\n"
    );
    let ok_hof_tab = run_taint("u5_hof_declared_non_clean_ok", &ok_hof, Some(&cfg), false);
    assert!(
        ok_hof_tab.diags.as_slice().is_empty(),
        "HOF declared non-clean label must have 0 violations, got {:?}",
        ok_hof_tab.diags
    );

    // 2. Clean-slot tainted args and undeclared labels MUST still fail closed!
    for (label, body, require_typed) in [
        (
            "u5_ufcs_slot2_clean_hit",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = \"t\".slot2sink(extra: \"x\", u);",
            false,
        ),
        (
            "u5_ufcs_slot3_clean_hit",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = \"t\".slot3sink(extra: \"x\", \"ok\", u);",
            false,
        ),
        (
            "u5_free_slot2_clean_hit",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = slot2sink(\"t\", extra: \"x\", u);",
            false,
        ),
        (
            "u5_undeclared_bogus_label_fail_closed",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = slot2sink(\"t\", bogus: u, \"clean\");",
            false,
        ),
        (
            "eval_display_set_and_map_taint",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local s = { u }; local m = { \"k\" -> u }; slot2sink(\"t\", extra: s, m) };",
            false,
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        let table = run_taint(label, &src, Some(&cfg), require_typed);
        assert!(
            diag_codes(&table).contains(&E_TAINT_SINK_VIOLATION),
            "`{label}` MUST emit {E_TAINT_SINK_VIOLATION}, got {:?}",
            table.diags
        );
    }
    Ok(())
}
