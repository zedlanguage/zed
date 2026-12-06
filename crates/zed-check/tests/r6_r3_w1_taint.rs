//! Adversarial regressions for taint analysis (`taint/*`):
//! - Canonical named-before-positional argument slot mapping across standard
//!   free/method sinks, array-elem command sinks, and user-defined callables.
//! - User-defined custom sink aliases (local, multi-hop, top-level) and builtin
//!   or custom sinks passed as function values to user HOFs (`apply(sink, u)`,
//!   `sink.apply(u)`, forwarding HOFs, collection HOFs, unresolved HOFs).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::taint::{
    E_TAINT_PARAM_VIOLATION, E_TAINT_SINK_VIOLATION, TaintConfig, TaintSinkKind, TaintSinkRule,
    analyze_unit_taint_with_config, check_typed_unit_taint,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::Interner;
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

struct CheckedBundle {
    parsed: zed_syntax::ParseOutput,
    resolved: zed_resolve::ResolvedUnit,
    typed: zed_check::TypedUnit,
    interner: Interner,
}

fn check_src(src: &str) -> CheckedBundle {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    CheckedBundle {
        parsed,
        resolved,
        typed,
        interner,
    }
}

fn diag_codes(bag: &zed_diag::DiagBag) -> Vec<&str> {
    bag.as_slice().iter().map(|d| d.code.as_str()).collect()
}

fn run_taint_with(src: &str, cfg: &TaintConfig) -> zed_check::taint::TaintTable {
    let bundle = check_src(src);
    analyze_unit_taint_with_config(
        &bundle.parsed.arena,
        &bundle.parsed.top_decls,
        &bundle.resolved,
        Some(&bundle.typed.selected_calls),
        &bundle.typed.effects,
        &bundle.interner,
        cfg,
    )
}

#[test]
fn taint_named_before_positional_sinks_methods_and_user_callables() -> TestRes {
    let hdr = r#"
struct Db { id: int = 0 }
Db.run_sql_m(sql: Utf8String with taint(#clean), params: Utf8String) -> Utf8String = sql;
run_sql(sql: Utf8String with taint(#clean), params: Utf8String) -> Utf8String = sql;
wrap_sql(sql: Utf8String, params: Utf8String) -> Utf8String = sqlQuery(sql, params);
"#;

    let bad_sink_cases = [
        (
            "sqlQuery_params_before_positional_u",
            "f(p: Utf8String, u: Utf8String with taint(#untrusted)) -> Utf8String = sqlQuery(params: p, u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "db_query_params_before_positional_u",
            "f(db: Db, p: Utf8String, u: Utf8String with taint(#untrusted)) -> Utf8String = db.query(params: p, u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "host_spawn_env_before_positional_argv",
            "f(host: Db, e: Utf8String, u: Utf8String with taint(#untrusted)) -> int = host.spawn(env: e, [u, \"--flag\"]);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "renderHtml_data_before_positional_u",
            "f(d: Utf8String, u: Utf8String with taint(#untrusted)) -> Utf8String = renderHtml(data: d, u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "compileRegex_subject_before_positional_u",
            "f(s: Utf8String, u: Utf8String with taint(#untrusted)) -> int = compileRegex(subject: s, u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "user_run_sql_params_before_positional_u",
            "f(p: Utf8String, u: Utf8String with taint(#untrusted)) -> Utf8String = run_sql(params: p, u);",
            E_TAINT_PARAM_VIOLATION,
        ),
        (
            "user_wrap_sql_params_before_positional_u",
            "f(p: Utf8String, u: Utf8String with taint(#untrusted)) -> Utf8String = wrap_sql(params: p, u);",
            E_TAINT_PARAM_VIOLATION,
        ),
        (
            "user_method_params_before_positional_u",
            "f(db: Db, p: Utf8String, u: Utf8String with taint(#untrusted)) -> Utf8String = db.run_sql_m(params: p, u);",
            E_TAINT_PARAM_VIOLATION,
        ),
    ];

    for (label, case_src, expected_code) in bad_sink_cases {
        let bundle = check_src(&format!("{hdr}\n{case_src}\n"));
        let table = check_typed_unit_taint(
            &bundle.parsed.arena,
            &bundle.parsed.top_decls,
            &bundle.resolved,
            &bundle.typed,
            &bundle.interner,
        );
        let codes = diag_codes(&table.diags);
        assert!(
            codes.contains(&expected_code),
            "taint case `{label}` MUST emit {expected_code}, got {:?}",
            table.diags
        );
    }

    // Positive clean controls: ALL MUST pass with 0 violations!
    let ok_src = format!(
        r#"{hdr}
ok_all(db: Db, u: Utf8String with taint(#untrusted)) -> Utf8String {{
    local _a = sqlQuery(params: u, "SELECT $1");
    local _b = sqlQuery(sql: "SELECT $1", u);
    local _c = db.query(params: u, "SELECT $1");
    local _d = db.query(sql: "SELECT $1", u);
    local _e = db.spawn(env: u, ["/bin/ls", u]);
    local _f = run_sql(params: u, "SELECT $1");
    local _g = wrap_sql(params: u, "SELECT $1");
    local _h = db.run_sql_m(params: u, "SELECT $1");
    "ok"
}}
"#
    );
    let ok_bundle = check_src(&ok_src);
    let ok_table = check_typed_unit_taint(
        &ok_bundle.parsed.arena,
        &ok_bundle.parsed.top_decls,
        &ok_bundle.resolved,
        &ok_bundle.typed,
        &ok_bundle.interner,
    );
    assert!(
        !ok_table.has_errors() && ok_table.violations.is_empty(),
        "named-before-positional positive controls MUST have 0 violations, got {:?}",
        ok_table.diags
    );
    Ok(())
}

#[test]
fn taint_custom_and_builtin_sink_aliases_and_hof_function_values() -> TestRes {
    let custom_cfg = TaintConfig::standard()
        .with_sink(TaintSinkRule {
            name: "mysink".to_owned(),
            kind: TaintSinkKind::Custom,
            clean_arg_slots: vec![0],
            clean_arg_labels: vec!["target".to_owned()],
            check_first_array_elem: false,
            allow_method_call: true,
        })
        .with_sink(TaintSinkRule {
            name: "slot1sink".to_owned(),
            kind: TaintSinkKind::Custom,
            clean_arg_slots: vec![1],
            clean_arg_labels: vec!["cmd".to_owned()],
            check_first_array_elem: false,
            allow_method_call: true,
        });

    let hdr = r#"
mysink(x: Utf8String) -> Utf8String = x;
slot1sink(tag: Utf8String, cmd: Utf8String) -> Utf8String = cmd;
top_q = mysink;
top_q2 = top_q;
need_clean(s: Utf8String with taint(#clean)) -> Utf8String = s;
wrap_sql(sql: Utf8String) -> Utf8String = sqlQuery(sql);
apply(f: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = f(x);
apply2(g: (Utf8String) -> Utf8String, y: Utf8String) -> Utf8String = apply(g, y);
apply_ufcs(f: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = x.f();
apply_ufcs2(f: (Utf8String, Utf8String) -> Utf8String, x: Utf8String, y: Utf8String) -> Utf8String = x.f(y, extra: "ok");
apply_labeled(f: (Utf8String, Utf8String) -> Utf8String, x: Utf8String, y: Utf8String) -> Utf8String = f(sql: x, params: y);
apply_second(f: (Utf8String) -> Utf8String, a: Utf8String, b: Utf8String) -> Utf8String = f(b);
wrap_apply(x: Utf8String) -> Utf8String = apply(mysink, x);
"#;

    let bad_cases = [
        (
            "custom_sink_local_alias",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String { local q = mysink; q(u) }",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "custom_sink_2hop_local_alias",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String { local q = mysink; local q2 = q; q2(u) }",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "custom_sink_top_alias",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = top_q(u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "custom_sink_2hop_top_alias",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = top_q2(u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "hof_apply_custom_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = apply(mysink, u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "hof_apply_builtin_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = apply(sqlQuery, u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "hof_ufcs_custom_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = mysink.apply(u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "hof_ufcs_builtin_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = sqlQuery.apply(u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "hof_apply_local_alias",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String { local q = mysink; apply(q, u) }",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "hof_apply_named_reordered",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = apply(x: u, f: mysink);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "hof_forwarding_apply2",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = apply2(mysink, u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "hof_ufcs_param_callee",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = apply_ufcs(mysink, u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "hof_ufcs2_extra_args_slot1_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = apply_ufcs2(slot1sink, \"ok\", u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "hof_labeled_sql_param_callee",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = apply_labeled(sqlQuery, u, \"p\");",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "hof_apply_second_tainted_b",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = apply_second(mysink, \"ok\", u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "hof_collection_map_custom_sink",
            "f(xs: [Utf8String] with taint(#untrusted)) -> [Utf8String] = xs.map(mysink);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "hof_collection_map_custom_alias",
            "f(xs: [Utf8String] with taint(#untrusted)) -> [Utf8String] { local q = mysink; xs.map(q) }",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "hof_unresolved_ext_apply",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = ext_apply(mysink, u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "hof_unresolved_ufcs_sink_recv",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = mysink.ext_apply(u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "hof_unresolved_ufcs_tainted_recv",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = u.ext_apply(mysink);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "hof_unresolved_ufcs_builtin_recv",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = sqlQuery.ext_apply(u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "interproc_wrap_apply_demand",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = wrap_apply(u);",
            E_TAINT_PARAM_VIOLATION,
        ),
        (
            "hof_apply_need_clean_param_bound",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = apply(need_clean, u);",
            E_TAINT_PARAM_VIOLATION,
        ),
        (
            "hof_apply_wrap_sql_param_demand",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = apply(wrap_sql, u);",
            E_TAINT_PARAM_VIOLATION,
        ),
    ];

    for (label, case_src, expected_code) in bad_cases {
        let table = run_taint_with(&format!("{hdr}\n{case_src}\n"), &custom_cfg);
        let codes = diag_codes(&table.diags);
        assert!(
            codes.contains(&expected_code),
            "taint case `{label}` MUST emit {expected_code}, got {:?}",
            table.diags
        );
    }

    // Positive clean controls: ALL MUST pass with 0 violations!
    let ok_src = format!(
        r#"{hdr}
ok_controls(u: Utf8String with taint(#untrusted)) -> Utf8String {{
    local q = mysink;
    local _a = q("SELECT 1");
    local _b = top_q("SELECT 1");
    local _c = apply(mysink, "SELECT 1");
    local _d = apply(sqlQuery, "SELECT 1");
    local _e = mysink.apply("SELECT 1");
    local _f = sqlQuery.apply("SELECT 1");
    local _g = apply(q, "SELECT 1");
    local _h = apply2(mysink, "SELECT 1");
    local _i = apply_ufcs(mysink, "SELECT 1");
    local _j = apply_second(mysink, u, "SELECT 1");
    local _k = ext_apply(mysink, "SELECT 1");
    local _l = wrap_apply("SELECT 1");
    local _m = apply_labeled(sqlQuery, "SELECT $1", u);
    local _n = ext_apply(slot1sink, u);
    local _o = mysink.ext_apply("SELECT 1");
    local _p = "SELECT 1".ext_apply(mysink);
    "ok"
}}
"#
    );
    let ok_table = run_taint_with(&ok_src, &custom_cfg);
    assert!(
        !ok_table.has_errors() && ok_table.violations.is_empty(),
        "sink-alias/HOF positive controls MUST have 0 violations, got {:?}",
        ok_table.diags
    );
    Ok(())
}
