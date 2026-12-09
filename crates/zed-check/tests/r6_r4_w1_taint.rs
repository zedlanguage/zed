//! Round-4 remediation regressions (`R6-R4-W1`) for `taint/*` (`R6-R4-U3a`,
//! `R6-R4-U3b`, `R6-R4-U3c`, and `#1077` `U3a`/`U3b`/`K13` survivor kills),
//! verified on `parse=0, resolve=0, typed=[]` programs under `CheckConfig::UNIFORM_BLOCKS`.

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

fn custom_sink_config() -> TaintConfig {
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
            name: "slot1sink".to_owned(),
            kind: TaintSinkKind::Custom,
            clean_arg_slots: vec![1],
            clean_arg_labels: vec!["cmd".to_owned()],
            check_first_array_elem: false,
            allow_method_call: true,
        })
        .with_sink(TaintSinkRule {
            name: "u_slot1sink".to_owned(),
            kind: TaintSinkKind::Custom,
            clean_arg_slots: vec![1],
            clean_arg_labels: vec!["cmd".to_owned()],
            check_first_array_elem: false,
            allow_method_call: true,
        })
}

#[test]
fn r6_r4_u3a_canonical_assign_arg_slots_and_k13_u3b_kills() -> TestRes {
    let cfg = custom_sink_config();
    let hdr = r#"
slot1sink(tag: Utf8String, cmd: Utf8String) -> Utf8String = cmd;
slot1_clean(tag: Utf8String, cmd: Utf8String with taint(#clean)) -> Utf8String = cmd;
run_sql(sql: Utf8String with taint(#clean), params: Utf8String) -> Utf8String = sql;
app_lp(f: (tag: Utf8String, cmd: Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = f("t", cmd: x);
app_lp_clean(f: (tag: Utf8String, cmd: Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = f(cmd: "c", tag: x);
app_lp_pos_clean(f: (Utf8String, Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = f(x, "c");
"#;

    // Type-valid bad cases (ALL `parse=0 resolve=0 typed=[]`!).
    let bad_typed = [
        (
            "t19_slot1sink_tag_then_pos_u",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = slot1sink(\"t\", cmd: u);",
            E_TAINT_SINK_VIOLATION,
            true,
        ),
        (
            "t19b_slot1sink_local_tag_then_pos_u",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local r = slot1sink(\"t\", cmd: u); r };",
            E_TAINT_SINK_VIOLATION,
            true,
        ),
        (
            "h01_app_lp_slot1sink_param_fn_path",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = app_lp(slot1sink, u);",
            E_TAINT_SINK_VIOLATION,
            false,
        ),
        (
            "k13_user_slot1_clean_tag_then_pos_u",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = slot1_clean(\"ok\", cmd: u);",
            E_TAINT_PARAM_VIOLATION,
            true,
        ),
    ];
    for (label, body, expected, require_typed) in bad_typed {
        let src = format!("{hdr}\n{body}\n");
        let table = run_taint(label, &src, Some(&cfg), require_typed);
        assert!(
            diag_codes(&table).contains(&expected),
            "`{label}` MUST emit {expected}, got {:?}",
            table.diags
        );
    }

    // Undeclared slot-1 custom sink fallback: fails closed on non-clean label + positional `u`,
    // accepts clean-labeled `"c"` + positional `u` with 0 violations!
    let undecl_bad =
        "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = u_slot1sink(tag: \"t\", u);";
    let t_ub = run_taint("u3a_undecl_slot1_bad", undecl_bad, Some(&cfg), false);
    assert!(
        diag_codes(&t_ub).contains(&E_TAINT_SINK_VIOLATION),
        "undeclared slot1sink(tag: \"t\", u) MUST fail closed, got {:?}",
        t_ub.diags
    );
    let undecl_ok =
        "ok(u: Utf8String with taint(#untrusted)) -> Utf8String = u_slot1sink(cmd: \"c\", u);";
    let t_uo = run_taint("u3a_undecl_slot1_ok", undecl_ok, Some(&cfg), false);
    assert!(
        t_uo.violations.is_empty(),
        "undeclared slot1sink(cmd: \"c\", u) MUST have 0 violations, got {:?}",
        t_uo.diags
    );

    // Type-valid clean controls (kills `U3a`/`K13` false-positive regressions!).
    let ok_src = format!(
        r#"{hdr}
ok_controls(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local _a = slot1sink(cmd: "c", tag: u);
    local _b = run_sql(sql: "SELECT $1", params: u);
    local _c = slot1_clean(cmd: "ok", tag: u);
    "ok"
}};
"#
    );
    let t_ok = run_taint("u3a_clean_controls", &ok_src, Some(&cfg), true);
    assert!(
        t_ok.violations.is_empty(),
        "U3a clean controls MUST have 0 violations, got {:?}",
        t_ok.diags
    );

    // Indirect `Ty::Fn` calls bind positionally across all 4 runtime backends (`R6-R8-U5`),
    // so `app_lp_clean(slot1sink, u)` passes `"c"` to slot 0 (`tag`) and `u` to slot 1 (`cmd`, clean-only).
    let bad_hof = format!(
        "{hdr}\nbad_hof(u: Utf8String with taint(#untrusted)) -> Utf8String = app_lp_clean(slot1sink, u);\n"
    );
    let t_bh = run_taint("u3a_pos_indirect_app_lp_clean", &bad_hof, Some(&cfg), false);
    assert!(
        diag_codes(&t_bh).contains(&E_TAINT_SINK_VIOLATION),
        "indirect `f(cmd: \"c\", x)` binds positionally (`slot 1 = u`) and MUST emit {E_TAINT_SINK_VIOLATION}, got {:?}",
        t_bh.diags
    );

    let ok_hof = format!(
        "{hdr}\nok_hof(u: Utf8String with taint(#untrusted)) -> Utf8String = app_lp_pos_clean(slot1sink, u);\n"
    );
    let t_oh = run_taint("u3a_clean_app_lp_pos_clean", &ok_hof, Some(&cfg), true);
    assert!(
        t_oh.violations.is_empty(),
        "app_lp_pos_clean(slot1sink, u) passes `u` to slot 0 (`tag`) and `\"c\"` to slot 1 (`cmd`) -> 0 violations, got {:?}",
        t_oh.diags
    );
    Ok(())
}

#[test]
fn r6_r4_u3b_hof_lambdas_punned_args_and_unresolved_wrappers() -> TestRes {
    let std_hdr = r#"
need_clean(s: Utf8String with taint(#clean)) -> Utf8String = s;
apply(f: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = f(x);
"#;

    // 1. Standard `check_typed_unit_taint` (ZERO custom config, ALL `parse=0 resolve=0 typed=[]`!).
    let std_bad = [
        (
            "u3b_apply_inline_lambda_need_clean",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = apply((x: Utf8String) -> need_clean(x), u);",
        ),
        (
            "u3b_apply_inline_lambda_declared_clean_param",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = apply((x: Utf8String with taint(#clean)) -> x, u);",
        ),
        (
            "u3b_apply_local_lambda_need_clean",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local w = (x: Utf8String) -> need_clean(x); apply(w, u) };",
        ),
        (
            "u3b_ufcs_apply_inline_lambda_need_clean",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = ((x: Utf8String) -> need_clean(x)).apply(u);",
        ),
        (
            "u3b_punned_arg_hof_need_clean",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local f = need_clean; apply(f:, x: u) };",
        ),
    ];
    for (label, body) in std_bad {
        let src = format!("{std_hdr}\n{body}\n");
        let table = run_taint(label, &src, None, true);
        assert!(
            diag_codes(&table).contains(&E_TAINT_PARAM_VIOLATION),
            "`{label}` MUST emit E_TAINT_PARAM_VIOLATION, got {:?}",
            table.diags
        );
    }

    // Collection HOF with declared-clean lambda param.
    let map_clean_lam = "bad(u: Utf8String with taint(#untrusted)) -> [Utf8String] = [u].map((x: Utf8String with taint(#clean)) -> x);";
    let t_ml = run_taint("u3b_map_declared_clean_lam", map_clean_lam, None, false);
    assert!(
        diag_codes(&t_ml).contains(&E_TAINT_PARAM_VIOLATION),
        "[u].map((x with taint(#clean)) -> x) MUST emit E_TAINT_PARAM_VIOLATION, got {:?}",
        t_ml.diags
    );

    // Clean controls under standard config (`parse=0 resolve=0 typed=[]`, 0 violations).
    let std_ok = format!(
        r#"{std_hdr}
ok() -> Utf8String = {{
    local w = (x: Utf8String) -> need_clean(x);
    local f = need_clean;
    local _a = apply((x: Utf8String) -> need_clean(x), "clean");
    local _b = apply(w, "clean");
    local _c = apply(f:, x: "clean");
    "ok"
}};
"#
    );
    let t_sok = run_taint("u3b_std_clean_controls", &std_ok, None, true);
    assert!(
        t_sok.violations.is_empty(),
        "U3b std clean controls MUST have 0 violations, got {:?}",
        t_sok.diags
    );

    // 2. Custom `mysink` + builtin `sqlQuery` + unresolved `ext_apply` HOFs.
    let cfg = custom_sink_config();
    let cust_hdr = r#"
mysink(x: Utf8String) -> Utf8String = x;
need_clean(s: Utf8String with taint(#clean)) -> Utf8String = s;
apply(f: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = f(x);
"#;
    for (label, body) in [
        (
            "u3b_custom_apply_inline_lambda_mysink",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = apply((x: Utf8String) -> mysink(x), u);",
        ),
        (
            "u3b_custom_apply_local_lambda_mysink",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local w = (x: Utf8String) -> mysink(x); apply(w, u) };",
        ),
        (
            "u3b_custom_punned_arg_hof_mysink",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local f = mysink; apply(f:, x: u) };",
        ),
    ] {
        let src = format!("{cust_hdr}\n{body}\n");
        let table = run_taint(label, &src, Some(&cfg), true);
        assert!(
            diag_codes(&table).contains(&E_TAINT_SINK_VIOLATION),
            "`{label}` MUST emit E_TAINT_SINK_VIOLATION, got {:?}",
            table.diags
        );
    }

    // Builtin `sqlQuery` lambda + unresolved `ext_apply` wrappers/lambdas/punned args.
    let ext_hdr = format!("{cust_hdr}\nwrap_sql(sql: Utf8String) -> Utf8String = sqlQuery(sql);\n");
    for (label, body, expected) in [
        (
            "u3b_apply_lambda_sqlQuery",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = apply((x: Utf8String) -> sqlQuery(x), u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "u3b_ext_apply_need_clean",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = ext_apply(need_clean, u);",
            E_TAINT_PARAM_VIOLATION,
        ),
        (
            "u3b_ext_apply_wrap_sql",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = ext_apply(wrap_sql, u);",
            E_TAINT_PARAM_VIOLATION,
        ),
        (
            "u3b_ext_apply_inline_lambda_mysink",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = ext_apply((x: Utf8String) -> mysink(x), u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "u3b_ext_apply_punned_mysink",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local f = mysink; ext_apply(f:, u) };",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "u3b_ext_apply_punned_need_clean",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local f = need_clean; ext_apply(f:, u) };",
            E_TAINT_PARAM_VIOLATION,
        ),
    ] {
        let src = format!("{ext_hdr}\n{body}\n");
        let table = run_taint(label, &src, Some(&cfg), false);
        assert!(
            diag_codes(&table).contains(&expected),
            "`{label}` MUST emit {expected}, got {:?}",
            table.diags
        );
    }

    let ext_ok = format!("{ext_hdr}\nok() -> Utf8String = ext_apply(need_clean, \"clean\");\n");
    let t_eok = run_taint("u3b_ext_ok", &ext_ok, Some(&cfg), false);
    assert!(
        t_eok.violations.is_empty(),
        "ext_apply(need_clean, \"clean\") MUST have 0 violations, got {:?}",
        t_eok.diags
    );
    Ok(())
}

#[test]
fn r6_r4_u3c_non_plain_sink_and_callable_value_flows() -> TestRes {
    let cfg = custom_sink_config();
    let hdr = r#"
mysink(x: Utf8String) -> Utf8String = x;
pure_id(x: Utf8String) -> Utf8String = x;
need_clean(s: Utf8String with taint(#clean)) -> Utf8String = s;
apply(f: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = f(x);
struct H { f: (Utf8String) -> Utf8String }
struct HDef { f: (Utf8String) -> Utf8String = mysink }
struct Pair { good: (Utf8String) -> Utf8String, bad: (Utf8String) -> Utf8String }
get_sink() -> ((Utf8String) -> Utf8String) = mysink;
get_pure() -> ((Utf8String) -> Utf8String) = pure_id;
get_clean_fn() -> ((Utf8String) -> Utf8String) = need_clean;
mk_h() -> H = H(f: mysink);
mk_h_clean() -> H = H(f: need_clean);
top_q3 = if true { mysink } else { mysink };
"#;

    // 1. Custom `mysink` non-plain flow shapes (`parse=0 resolve=0 typed=[]`).
    let bad_sink_cases = [
        (
            "t01_if_local_mysink_call",
            "bad(b: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = { local q = if b { mysink } else { mysink }; q(u) };",
        ),
        (
            "t01b_if_mixed_pure_mysink_call",
            "bad(b: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = { local q = if b { mysink } else { pure_id }; q(u) };",
        ),
        (
            "t02_if_local_mysink_apply",
            "bad(b: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = { local q = if b { mysink } else { mysink }; apply(q, u) };",
        ),
        (
            "t14_top_if_mysink",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = top_q3(u);",
        ),
        (
            "t17_match_local_mysink",
            "bad(n: int, u: Utf8String with taint(#untrusted)) -> Utf8String = { local q = match n { _ -> mysink }; q(u) };",
        ),
        (
            "t_block_local_mysink",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local q = { local t = mysink; t }; q(u) };",
        ),
        (
            "t03_struct_field_call",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local h = H(f: mysink); (h.f)(u) };",
        ),
        (
            "t15_struct_field_apply",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local h = H(f: mysink); apply(h.f, u) };",
        ),
        (
            "t_struct_alias_field_call",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local h = H(f: mysink); local h2 = h; (h2.f)(u) };",
        ),
        (
            "t_struct_default_field_call",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local h = HDef(); (h.f)(u) };",
        ),
        (
            "t_fn_returning_struct_field_call",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local h = mk_h(); (h.f)(u) };",
        ),
        (
            "t_inline_fn_returning_struct_field_call",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = (mk_h().f)(u);",
        ),
        (
            "t05_array_elem_call",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = [mysink][0](u);",
        ),
        (
            "t05b_array_local_elem_apply",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local arr = [mysink]; apply(arr[0], u) };",
        ),
        (
            "t16_apply_get_sink",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = apply(get_sink(), u);",
        ),
        (
            "t16b_local_get_sink_call",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local gs = get_sink(); gs(u) };",
        ),
        (
            "t_pair_named_struct_ctor_field_call",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local p = Pair(good: pure_id, bad: mysink); (p.bad)(u) };",
        ),
    ];
    for (label, body) in bad_sink_cases {
        let src = format!("{hdr}\n{body}\n");
        let table = run_taint(label, &src, Some(&cfg), true);
        assert!(
            diag_codes(&table).contains(&E_TAINT_SINK_VIOLATION),
            "`{label}` MUST emit E_TAINT_SINK_VIOLATION, got {:?}",
            table.diags
        );
    }

    // 2. Same shapes for user clean-param callable `need_clean` (`parse=0 resolve=0 typed=[]`!).
    for (label, body) in [
        (
            "u3c_fn_if_need_clean",
            "bad(b: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = { local q = if b { need_clean } else { pure_id }; q(u) };",
        ),
        (
            "u3c_fn_struct_field_need_clean",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local h = mk_h_clean(); (h.f)(u) };",
        ),
        (
            "u3c_fn_array_need_clean",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = [need_clean][0](u);",
        ),
        (
            "u3c_fn_get_clean_fn_apply",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = apply(get_clean_fn(), u);",
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        let table = run_taint(label, &src, None, true);
        assert!(
            diag_codes(&table).contains(&E_TAINT_PARAM_VIOLATION),
            "`{label}` MUST emit E_TAINT_PARAM_VIOLATION, got {:?}",
            table.diags
        );
    }

    // 3. Builtin `sqlQuery` non-plain flow shapes (Q01..Q04) and direct/positional forms.
    for (label, body, use_cfg) in [
        (
            "q01_sql_if",
            "bad(b: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = { local q = if b { sqlQuery } else { sqlQuery }; q(u) };",
            false,
        ),
        (
            "q02_sql_match",
            "bad(n: int, u: Utf8String with taint(#untrusted)) -> Utf8String = { local q = match n { _ -> sqlQuery }; q(u) };",
            false,
        ),
        (
            "q03_sql_struct_field_apply",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local h = H(f: sqlQuery); apply(h.f, u) };",
            false,
        ),
        (
            "q04_sql_array_elem",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = [sqlQuery][0](u);",
            false,
        ),
        (
            "q05_direct_get_sink_call",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = (get_sink())(u);",
            true,
        ),
        (
            "q06_positional_struct_ctor_field_call",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local p = Pair(pure_id, mysink); (p.bad)(u) };",
            true,
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        let table = run_taint(label, &src, use_cfg.then_some(&cfg), false);
        assert!(
            diag_codes(&table).contains(&E_TAINT_SINK_VIOLATION),
            "`{label}` MUST emit E_TAINT_SINK_VIOLATION, got {:?}",
            table.diags
        );
    }

    // 4. Clean positive controls (ALL `parse=0 resolve=0 typed=[]`, ZERO false positives!).
    let ok_src = format!(
        r#"{hdr}
ok_controls(b: bool, n: int, u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local q_pure = if b {{ pure_id }} else {{ pure_id }};
    local q_m = match n {{ _ -> pure_id }};
    local q_sink = if b {{ mysink }} else {{ mysink }};
    local p = Pair(good: pure_id, bad: mysink);
    local h_ok = HDef(f: pure_id);
    local _a = q_pure(u);
    local _b = q_m(u);
    local _c = q_sink("clean");
    local _d = (p.good)(u);
    local _e = (h_ok.f)(u);
    local _f = [pure_id][0](u);
    local _g = apply(get_pure(), u);
    "ok"
}};
"#
    );
    let t_ok = run_taint("u3c_clean_controls", &ok_src, Some(&cfg), true);
    assert!(
        t_ok.violations.is_empty(),
        "U3c clean controls MUST have 0 violations, got {:?}",
        t_ok.diags
    );
    Ok(())
}

#[test]
fn r6_r4_p0_2_and_p0_3_mixed_union_and_struct_expr_flows() -> TestRes {
    let cfg = custom_sink_config();
    let hdr = r#"
mysink(x: Utf8String) -> Utf8String = x;
slot1sink(x: Utf8String) -> Utf8String = x;
pure_id(x: Utf8String) -> Utf8String = x;
need_clean(s: Utf8String with taint(#clean)) -> Utf8String = s;
@sanitizer
clean_sanitizer(x: Utf8String) -> Utf8String with taint(#clean) = x;
struct H { f: (Utf8String) -> Utf8String }
"#;

    // P0-2(a): Multi-target collection HOF callbacks (mixed branches, sanitizer join, punned).
    for (label, body, expected, require_typed) in [
        (
            "p02a_map_if_need_clean_or_pure",
            "bad(b: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = { local _r = [u].map(if b { need_clean } else { pure_id }); \"ok\" };",
            E_TAINT_PARAM_VIOLATION,
            true,
        ),
        (
            "p02a_map_if_pure_or_sanitizer_keeps_taint_param",
            "bad(b: bool, u: Utf8String with taint(#untrusted)) -> Utf8String | #outOfBounds = { local xs = [u].map(if b { pure_id } else { clean_sanitizer }); need_clean(xs[0]) };",
            E_TAINT_PARAM_VIOLATION,
            true,
        ),
        (
            "p02a_map_if_pure_or_sanitizer_keeps_taint_sink",
            "bad(b: bool, u: Utf8String with taint(#untrusted)) -> Utf8String | #outOfBounds = { local xs = [u].map(if b { pure_id } else { clean_sanitizer }); mysink(xs[0]) };",
            E_TAINT_SINK_VIOLATION,
            true,
        ),
        (
            "p02a_map_if_slot1sink_or_mysink",
            "bad(b: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = { local _r = [u].map(if b { slot1sink } else { mysink }); \"ok\" };",
            E_TAINT_SINK_VIOLATION,
            true,
        ),
        (
            "p02a_map_punned_need_clean",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local f = need_clean; local _r = [u].map(f:); \"ok\" };",
            E_TAINT_PARAM_VIOLATION,
            false,
        ),
        (
            "p02a_map_punned_mysink",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local f = mysink; local _r = [u].map(f:); \"ok\" };",
            E_TAINT_SINK_VIOLATION,
            false,
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        let table = run_taint(label, &src, Some(&cfg), require_typed);
        assert!(
            diag_codes(&table).contains(&expected),
            "`{label}` MUST emit {expected}, got {:?}",
            table.diags
        );
    }

    // P0-2(b): Mixed sink + clean-param wrapper in both resolved HOF (`apply2`) and external HOF (`ext_apply`).
    let apply2_src = r#"
slot1sink(a: Utf8String, b: Utf8String) -> Utf8String = b;
need_clean2(a: Utf8String with taint(#clean), b: Utf8String) -> Utf8String = a;
apply2(f: (Utf8String, Utf8String) -> Utf8String, x: Utf8String, y: Utf8String) -> Utf8String = f(x, y);
bad(b: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = {
    local q = if b { slot1sink } else { need_clean2 };
    apply2(q, u, "c")
};
"#;
    let t_apply2 = run_taint(
        "p02b_apply2_slot1sink_or_need_clean2",
        apply2_src,
        Some(&cfg),
        true,
    );
    assert!(
        diag_codes(&t_apply2).contains(&E_TAINT_PARAM_VIOLATION),
        "`apply2(if b {{ slot1sink }} else {{ need_clean2 }}, u, \"c\")` MUST emit E_TAINT_PARAM_VIOLATION, got {:?}",
        t_apply2.diags
    );

    let ext_mixed = format!(
        "{hdr}\nbad(b: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = ext_apply(if b {{ slot1sink }} else {{ need_clean }}, u);\n"
    );
    let t_ext_mixed = run_taint(
        "p02b_ext_apply_slot1sink_or_need_clean",
        &ext_mixed,
        Some(&cfg),
        false,
    );
    assert!(
        diag_codes(&t_ext_mixed).contains(&E_TAINT_PARAM_VIOLATION),
        "`ext_apply(if b {{ slot1sink }} else {{ need_clean }}, u)` MUST emit E_TAINT_PARAM_VIOLATION, got {:?}",
        t_ext_mixed.diags
    );

    // P0-3: Struct-valued `if`, inline `if`, punned ctor, array-of-struct, and record-literal flows.
    for (label, body, require_typed) in [
        (
            "p03_local_if_struct_field",
            "bad(b: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = { local h = if b { H(f: mysink) } else { H(f: pure_id) }; (h.f)(u) };",
            true,
        ),
        (
            "p03_inline_if_struct_field",
            "bad(b: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = ((if b { H(f: mysink) } else { H(f: mysink) }).f)(u);",
            true,
        ),
        (
            "p03_punned_struct_ctor_field",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local f = mysink; local h = H(f:); (h.f)(u) };",
            true,
        ),
        (
            "p03_array_of_struct_field",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String | #outOfBounds = { local arr = [H(f: mysink)]; (arr[0].f)(u) };",
            true,
        ),
        (
            "p03_record_literal_field",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local r = { f: mysink }; (r.f)(u) };",
            true,
        ),
        (
            "p03_punned_record_literal_field",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local f = mysink; local r = { f: }; (r.f)(u) };",
            true,
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        let table = run_taint(label, &src, Some(&cfg), require_typed);
        assert!(
            diag_codes(&table).contains(&E_TAINT_SINK_VIOLATION),
            "`{label}` MUST emit E_TAINT_SINK_VIOLATION, got {:?}",
            table.diags
        );
    }

    // Clean controls (`parse=0 resolve=0 typed=[]`, 0 violations).
    let ok_src = format!(
        r#"{hdr}
ok(b: bool, u: Utf8String with taint(#untrusted)) -> Utf8String | #outOfBounds = {{
    local xs = [u].map(if b {{ clean_sanitizer }} else {{ clean_sanitizer }});
    local _a = need_clean(xs[0]);
    local h = if b {{ H(f: pure_id) }} else {{ H(f: pure_id) }};
    local _b = (h.f)(u);
    "ok"
}};
"#
    );
    let t_ok = run_taint("p02_p03_clean_controls", &ok_src, Some(&cfg), true);
    assert!(
        t_ok.violations.is_empty(),
        "P0-2/P0-3 clean controls MUST have 0 violations, got {:?}",
        t_ok.diags
    );
    Ok(())
}
