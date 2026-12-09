//! Round-6 cross-review remediation regressions (`R6-R6-W1`) for `taint/*`:
//! - `R6-R6-U1`: `struct_import` default override/order alignment and nested
//!   `Decl::Struct` taint collection,
//! - `R6-R6-U4`: sibling-parameter default evaluation (`O-B6`/`G-B3`), omitted
//!   sink default checking (`sqlQuery()`, `Db().query()`, HOF `apply0(sqlQuery)`),
//!   and custom `Decl::Method` sink `slot_offset` (`C-B4`),
//! - `R6-R6-U5`: value-flow completeness (`DisplayExpr::{Map, Set}`, `Expr::For`,
//!   `Expr::Loop`, `Expr::InfixCall`, Form-2 exposed-binding `Expr::Block`,
//!   multi-target tuple `Bind`, unmodified vs overwritten `Expr::With`),
//!   call-site-polymorphic parameter return flows (`C-B5`), interprocedural
//!   collection HOF parameter callbacks (`O-B4`/`G-B5`), and HOF callback
//!   return-taint joining (`G-B6`) with `@sanitizer`/`@cryptosafe` precision.

#![forbid(unsafe_code)]

mod common_taint;

use std::error::Error;

use zed_check::taint::{
    E_TAINT_PARAM_VIOLATION, E_TAINT_SINK_VIOLATION, TaintConfig, TaintLabelId, TaintSinkKind,
    TaintSinkRule, TaintTable, analyze_unit_taint_with_config, check_typed_unit_taint,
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

fn count_code(table: &TaintTable, code: &str) -> usize {
    table
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code.as_str() == code)
        .count()
}

fn r6_sink_config() -> TaintConfig {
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
            name: "send_cmd".to_owned(),
            kind: TaintSinkKind::Custom,
            clean_arg_slots: vec![1],
            clean_arg_labels: vec!["cmd".to_owned()],
            check_first_array_elem: false,
            allow_method_call: true,
        })
}

const TAINT_BASE: &str = r#"
get_u() -> Utf8String = "evil" with taint(#untrusted);
mysink(target: Utf8String) -> Utf8String = target;
pure_id(x: Utf8String) -> Utf8String = x;
need_clean(x: Utf8String with taint(#clean)) -> Utf8String = x;
need_clean_2(acc: Utf8String, x: Utf8String with taint(#clean)) -> Utf8String = acc;
pure_2(acc: Utf8String, _x: Utf8String) -> Utf8String = acc;
"#;

#[test]
fn r6_r6_u1_taint_struct_import_override_diamond_and_nested() -> TestRes {
    let hdr = format!(
        "{TAINT_BASE}
struct BaseT {{ s: Utf8String = get_u(), a: Utf8String = \"ok\" }}
struct RedeclNoDef {{ import BaseT, s: Utf8String }}
struct MidClean {{ import BaseT, s: Utf8String = \"clean\" }}
struct SubClean {{ import MidClean }}
struct DirectFirst {{ a: Utf8String = \"ok\", import BaseT }}
struct LeftNoDef {{ s: Utf8String }}
struct RightTainted {{ s: Utf8String = get_u() }}
struct DiamondSecond {{ import LeftNoDef, import RightTainted }}
"
    );
    for (label, body) in [
        (
            "redecl_no_def",
            "f() -> Utf8String = mysink(RedeclNoDef().s);",
        ),
        (
            "diamond_second",
            "f() -> Utf8String = mysink(DiamondSecond().s);",
        ),
        (
            "direct_first_named",
            "f() -> Utf8String = mysink(DirectFirst(a: \"safe\").s);",
        ),
        (
            "nested_struct_taint",
            "f() -> Utf8String = { struct B { s: Utf8String = get_u() } struct C { import B } mysink(C().s) };",
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        let t = run_taint(label, &src, Some(&r6_sink_config()), true);
        assert!(
            count_code(&t, E_TAINT_SINK_VIOLATION) >= 1,
            "`{label}` must catch tainted imported/nested struct default: {:?}",
            t.diags
        );
    }
    let pos_bad = format!("{hdr}\nf() -> Utf8String = mysink(DirectFirst(\"safe\").s);\n");
    assert!(
        count_code(
            &run_taint("direct_first_pos", &pos_bad, Some(&r6_sink_config()), false),
            E_TAINT_SINK_VIOLATION
        ) >= 1
    );
    let pos_ok = format!("{hdr}\nf() -> Utf8String = mysink(DirectFirst(\"a\", \"b\").s);\n");
    assert_eq!(
        count_code(
            &run_taint(
                "direct_first_pos_ok",
                &pos_ok,
                Some(&r6_sink_config()),
                false
            ),
            E_TAINT_SINK_VIOLATION
        ),
        0
    );
    Ok(())
}

#[test]
fn r6_r6_u1_taint_struct_import_clean_overrides() -> TestRes {
    let hdr = format!(
        "{TAINT_BASE}
struct BaseT {{ s: Utf8String = get_u(), a: Utf8String = \"ok\" }}
struct MidClean {{ import BaseT, s: Utf8String = \"clean\" }}
struct SubClean {{ import MidClean }}
struct DirectFirst {{ a: Utf8String = \"ok\", import BaseT }}
"
    );
    for (label, body) in [
        (
            "mid_override_clean",
            "f() -> Utf8String = mysink(SubClean().s);",
        ),
        (
            "direct_first_both",
            "f() -> Utf8String = mysink(DirectFirst(a: \"a\", s: \"b\").s);",
        ),
        (
            "nested_struct_clean",
            "f() -> Utf8String = { struct B { s: Utf8String = get_u() } struct C { import B, s: Utf8String = \"ok\" } mysink(C().s) };",
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        let t = run_taint(label, &src, Some(&r6_sink_config()), true);
        assert_eq!(
            count_code(&t, E_TAINT_SINK_VIOLATION),
            0,
            "`{label}` must have 0 FP: {:?}",
            t.diags
        );
    }
    Ok(())
}

#[test]
fn r6_r6_u4_sibling_param_defaults_and_callable_defaults() -> TestRes {
    let hdr = format!(
        "{TAINT_BASE}
struct H {{ f: (Utf8String) -> Utf8String }}
id_fn(g: (Utf8String) -> Utf8String) -> (Utf8String) -> Utf8String = g;
sib_direct(a: Utf8String, b: Utf8String = a) -> Utf8String = b;
sib_call(a: Utf8String, b: Utf8String = pure_id(a)) -> Utf8String = b;
sib_chain(a: Utf8String, b: Utf8String = a, c: Utf8String = b) -> Utf8String = c;
sib_sink_def(a: Utf8String, b: Utf8String = mysink(a)) -> Utf8String = b;
sib_clean_bound(a: Utf8String, b: Utf8String with taint(#clean) = a) -> Utf8String = b;
sib_cb_direct(f: (Utf8String) -> Utf8String, u: Utf8String, g: (Utf8String) -> Utf8String = f) -> Utf8String = g(u);
sib_cb_field(h: H, u: Utf8String, g: (Utf8String) -> Utf8String = h.f) -> Utf8String = g(u);
sib_cb_ret(f: (Utf8String) -> Utf8String, u: Utf8String, g: (Utf8String) -> Utf8String = id_fn(f)) -> Utf8String = g(u);
"
    );
    let cfg = r6_sink_config();
    for (label, body, want_code) in [
        (
            "sib_direct_bad",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = mysink(sib_direct(u));",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "sib_call_bad",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = mysink(sib_call(u));",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "sib_chain_bad",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = mysink(sib_chain(u));",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "sib_sink_def_omitted",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = sib_sink_def(u);",
            E_TAINT_PARAM_VIOLATION,
        ),
        (
            "sib_clean_bound_bad",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = sib_clean_bound(u);",
            E_TAINT_PARAM_VIOLATION,
        ),
        (
            "sib_cb_direct_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = sib_cb_direct(mysink, u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "sib_cb_field_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = sib_cb_field(H(f: mysink), u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "sib_cb_ret_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = sib_cb_ret(mysink, u);",
            E_TAINT_SINK_VIOLATION,
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        let t = run_taint(
            label,
            &src,
            Some(&cfg),
            label != "form2_clean_sibling_field",
        );
        assert!(count_code(&t, want_code) >= 1, "`{label}`: {:?}", t.diags);
    }
    Ok(())
}

#[test]
fn r6_r6_u4_sibling_param_defaults_zero_fp_controls() -> TestRes {
    let hdr = format!(
        "{TAINT_BASE}
struct H {{ f: (Utf8String) -> Utf8String }}
sib_direct(a: Utf8String, b: Utf8String = a) -> Utf8String = b;
sib_sink_def(a: Utf8String, b: Utf8String = mysink(a)) -> Utf8String = b;
sib_cb_direct(f: (Utf8String) -> Utf8String, u: Utf8String, g: (Utf8String) -> Utf8String = f) -> Utf8String = g(u);
sib_cb_field(h: H, u: Utf8String, g: (Utf8String) -> Utf8String = h.f) -> Utf8String = g(u);
"
    );
    let cfg = r6_sink_config();
    for (label, body) in [
        (
            "sib_direct_supplied_clean",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = mysink(sib_direct(u, \"ok\"));",
        ),
        (
            "sib_sink_def_supplied",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = sib_sink_def(u, \"ok\");",
        ),
        (
            "sib_cb_direct_pure",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = sib_cb_direct(pure_id, u);",
        ),
        (
            "sib_cb_field_pure",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = sib_cb_field(H(f: pure_id), u);",
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        let t = run_taint(
            label,
            &src,
            Some(&cfg),
            label != "form2_clean_sibling_field",
        );
        assert!(
            t.diags.as_slice().is_empty(),
            "`{label}` must have 0 FP: {:?}",
            t.diags
        );
    }
    Ok(())
}

#[test]
fn r6_r6_u4_omitted_sink_defaults_and_custom_method_slot_offset() -> TestRes {
    let cfg = r6_sink_config();
    let src_bad_sinks = r#"
bad_sql() -> Utf8String = "DROP" with taint(#untrusted);

sqlQuery(sql: Utf8String = bad_sql()) -> Utf8String = sql;
apply0(f: () -> Utf8String) -> Utf8String = f();

struct Db { tag: int = 0 }
Db.query(sql: Utf8String = bad_sql(), params: [int] = []) -> Utf8String = sql;

struct Client { tag: int = 0 }
Client.send_cmd(tag: Utf8String, cmd: Utf8String) -> Utf8String = cmd;

omitted_free() -> Utf8String = sqlQuery();
omitted_method_zero() -> Utf8String = Db().query();
omitted_method_labeled() -> Utf8String = Db().query(params: [1]);
omitted_hof() -> Utf8String = apply0(sqlQuery);
method_pos_bad(u: Utf8String with taint(#untrusted)) -> Utf8String = Client().send_cmd("t", u);
method_named_bad(u: Utf8String with taint(#untrusted)) -> Utf8String = Client().send_cmd(tag: "t", cmd: u);
ufcs_free_bad(u: Utf8String with taint(#untrusted)) -> Utf8String = u.sqlQuery();

method_named_clean(u: Utf8String with taint(#untrusted)) -> Utf8String = Client().send_cmd(tag: u, cmd: "ok");
method_pos_clean(u: Utf8String with taint(#untrusted)) -> Utf8String = Client().send_cmd(u, "ok");
supplied_free_clean() -> Utf8String = sqlQuery("SELECT 1");
supplied_method_clean() -> Utf8String = Db().query("SELECT 1");
"#;
    let t = run_taint(
        "omitted_sinks_and_method_slots",
        src_bad_sinks,
        Some(&cfg),
        false,
    );
    assert_eq!(
        count_code(&t, E_TAINT_SINK_VIOLATION),
        7,
        "expected exactly 7 sink violations and 0 FP on clean controls: {:?}",
        t.diags
    );

    // Typed check for custom `Decl::Method` sink (`Client.send_cmd`) and `Db.query`.
    let typed_src = r#"
bad_sql() -> Utf8String = "DROP" with taint(#untrusted);

struct Db { tag: int = 0 }
Db.query(sql: Utf8String = bad_sql(), params: [int] = []) -> Utf8String = sql;

struct Client { tag: int = 0 }
Client.send_cmd(tag: Utf8String, cmd: Utf8String) -> Utf8String = cmd;

bad_db() -> Utf8String = Db().query();
bad_db_params() -> Utf8String = Db().query(params: [1]);
bad_client_pos(u: Utf8String with taint(#untrusted)) -> Utf8String = Client().send_cmd("t", u);
good_client_tag(u: Utf8String with taint(#untrusted)) -> Utf8String = Client().send_cmd(tag: u, cmd: "ok");
"#;
    let t2 = run_taint("typed_custom_method_sink", typed_src, Some(&cfg), true);
    assert_eq!(
        count_code(&t2, E_TAINT_SINK_VIOLATION),
        3,
        "expected 3 violations (bad_db, bad_db_params, bad_client_pos) and 0 FP on good_client_tag: {:?}",
        t2.diags
    );
    Ok(())
}

#[test]
fn r6_r6_u5_value_flow_display_for_loop_infix_form2_tuple_with() -> TestRes {
    let hdr = format!(
        "{TAINT_BASE}
struct Inner {{ f: (Utf8String) -> Utf8String, k: int }}
struct Outer {{ inner: Inner }}
pick_first(a: (Utf8String) -> Utf8String, _b: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = a;
pick_second(_a: (Utf8String) -> Utf8String, b: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = b;
get_pair() -> ((Utf8String) -> Utf8String, (Utf8String) -> Utf8String) = (mysink, pure_id);
"
    );
    let cfg = r6_sink_config();
    for (label, body) in [
        (
            "display_map_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String | #notFound = { local m = { \"k\" -> mysink }; local g = m[\"k\"] else #notFound -> pure_id; g(u) };",
        ),
        (
            "display_set_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String | #notFound = { local s = { mysink }; local xs = for g in s { g(u) }; xs[0] };",
        ),
        (
            "for_expr_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local fs = for _ in [1] { mysink }; local g = fs[0] else #outOfBounds -> pure_id; g(u) };",
        ),
        (
            "loop_field_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local st = loop { initial fn_a = pure_id; initial fn_b = pure_id; fn_a' = mysink; fn_b' = pure_id; break; }; (st.fn_a)(u) };",
        ),
        (
            "infix_first_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local g = mysink ~pick_first~ pure_id; g(u) };",
        ),
        (
            "infix_second_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local g = pure_id ~pick_second~ mysink; g(u) };",
        ),
        (
            "form2_block_exposed_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local b = { f = mysink; g = pure_id; }; (b.f)(u) };",
        ),
        (
            "tuple_bind_exact_first",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local a, _b = (mysink, pure_id); a(u) };",
        ),
        (
            "tuple_bind_opaque_pair",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local a, _b = get_pair(); a(u) };",
        ),
        (
            "with_unmodified_field_local",
            "f(o: Outer, u: Utf8String with taint(#untrusted)) -> Utf8String = { local i = o.inner with { k = 1 }; (i.f)(u) };\ncall_f(u: Utf8String with taint(#untrusted)) -> Utf8String = f(Outer(inner: Inner(f: mysink, k: 0)), u);",
        ),
        (
            "with_unmodified_inline",
            "f(o: Outer, u: Utf8String with taint(#untrusted)) -> Utf8String = ((o.inner with { k = 1 }).f)(u);\ncall_f(u: Utf8String with taint(#untrusted)) -> Utf8String = f(Outer(inner: Inner(f: mysink, k: 0)), u);",
        ),
        (
            "with_replaces_inner_to_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local o = Outer(inner: Inner(f: pure_id, k: 0)); local o2 = o with { inner = Inner(f: mysink, k: 1) }; (o2.inner.f)(u) };",
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        let need_typed = !matches!(label, "display_set_sink" | "form2_block_exposed_sink");
        let t = run_taint(label, &src, Some(&cfg), need_typed);
        assert!(
            count_code(&t, E_TAINT_SINK_VIOLATION) >= 1,
            "`{label}` must catch sink violation: {:?}",
            t.diags
        );
    }
    Ok(())
}

#[test]
fn r6_r6_u5_value_flow_precision_zero_fp_controls() -> TestRes {
    let hdr = format!(
        "{TAINT_BASE}
struct Inner {{ f: (Utf8String) -> Utf8String, k: int }}
struct Outer {{ inner: Inner }}
pick_second(_a: (Utf8String) -> Utf8String, b: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = b;
"
    );
    let cfg = r6_sink_config();
    for (label, body) in [
        (
            "loop_clean_sibling_field",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local st = loop { initial fn_a = pure_id; initial fn_b = pure_id; fn_a' = mysink; fn_b' = pure_id; break; }; (st.fn_b)(u) };",
        ),
        (
            "infix_discarded_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local g = mysink ~pick_second~ pure_id; g(u) };",
        ),
        (
            "form2_clean_sibling_field",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local b = { f = mysink; g = pure_id; }; (b.g)(u) };",
        ),
        (
            "tuple_bind_clean_second",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local _a, b = (mysink, pure_id); b(u) };",
        ),
        (
            "with_overwrites_f_to_pure",
            "f(o: Outer, u: Utf8String with taint(#untrusted)) -> Utf8String = { local i = o.inner with { f = pure_id }; (i.f)(u) };\ncall_f(u: Utf8String with taint(#untrusted)) -> Utf8String = f(Outer(inner: Inner(f: mysink, k: 0)), u);",
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        let t = run_taint(
            label,
            &src,
            Some(&cfg),
            label != "form2_clean_sibling_field",
        );
        assert_eq!(
            count_code(&t, E_TAINT_SINK_VIOLATION),
            0,
            "`{label}` must have 0 FP: {:?}",
            t.diags
        );
    }
    Ok(())
}

#[test]
fn r6_r6_u5_param_return_flow_c_b5_polymorphic() -> TestRes {
    let hdr = format!(
        "{TAINT_BASE}
struct H {{ f: (Utf8String) -> Utf8String }}
H.get() -> ((Utf8String) -> Utf8String) = this.f;
id_fn(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = g;
get_f(h: H) -> ((Utf8String) -> Utf8String) = h.f;
mk_h(g: (Utf8String) -> Utf8String) -> H = H(f: g);
id_h(h: H) -> H = h;
match_f(h: H) -> ((Utf8String) -> Utf8String) = match h {{ H(f: q) -> q }};
"
    );
    let cfg = r6_sink_config();
    for (label, body) in [
        (
            "id_fn_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local cb = id_fn(mysink); cb(u) };",
        ),
        (
            "local_lambda_id_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local idl = (g: (Utf8String) -> Utf8String) -> g; local cb = idl(mysink); cb(u) };",
        ),
        (
            "get_f_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local cb = get_f(H(f: mysink)); cb(u) };",
        ),
        (
            "method_this_get_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local cb = H(f: mysink).get(); cb(u) };",
        ),
        (
            "mk_h_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = (mk_h(mysink).f)(u);",
        ),
        (
            "id_h_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = (id_h(H(f: mysink)).f)(u);",
        ),
        (
            "composed_id_fn_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local cb = id_fn(id_fn(mysink)); cb(u) };",
        ),
        (
            "match_f_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local cb = match_f(H(f: mysink)); cb(u) };",
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        let t = run_taint(
            label,
            &src,
            Some(&cfg),
            label != "form2_clean_sibling_field",
        );
        assert!(
            count_code(&t, E_TAINT_SINK_VIOLATION) >= 1,
            "`{label}` must catch returned sink: {:?}",
            t.diags
        );
    }

    // Call-site polymorphism: `mk_h(mysink)` MUST NOT pollute `mk_h(pure_id)` in the same unit!
    let poly_src = format!(
        "{hdr}
bad_call(u: Utf8String with taint(#untrusted)) -> Utf8String = (mk_h(mysink).f)(u);
good_call(u: Utf8String with taint(#untrusted)) -> Utf8String = (mk_h(pure_id).f)(u);
good_id(u: Utf8String with taint(#untrusted)) -> Utf8String = {{ local cb = id_fn(pure_id); cb(u) }};
good_method(u: Utf8String with taint(#untrusted)) -> Utf8String = {{ local cb = H(f: pure_id).get(); cb(u) }};
"
    );
    let t_poly = run_taint("c_b5_polymorphic", &poly_src, Some(&cfg), true);
    assert_eq!(
        count_code(&t_poly, E_TAINT_SINK_VIOLATION),
        1,
        "expected exactly 1 violation (bad_call) and 0 cross-call pollution: {:?}",
        t_poly.diags
    );
    Ok(())
}

#[test]
fn r6_r6_u5_interprocedural_collection_hofs_and_callback_return_taint() -> TestRes {
    let hdr = format!(
        "{TAINT_BASE}
struct H {{ f: (Utf8String) -> Utf8String }}
run_map(f: (Utf8String) -> Utf8String, u: Utf8String) -> Utf8String | #notFound = ([u].map(f))[0];
run_map_h(h: H, u: Utf8String) -> Utf8String | #notFound = ([u].map(h.f))[0];
"
    );
    let cfg = r6_sink_config();
    for (label, body, want_code) in [
        (
            "run_map_need_clean",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String | #notFound = run_map(need_clean, u);",
            E_TAINT_PARAM_VIOLATION,
        ),
        (
            "run_map_sink",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String | #notFound = run_map(mysink, u);",
            E_TAINT_SINK_VIOLATION,
        ),
        (
            "run_map_h_need_clean",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String | #notFound = run_map_h(H(f: need_clean), u);",
            E_TAINT_PARAM_VIOLATION,
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        let t = run_taint(
            label,
            &src,
            Some(&cfg),
            label != "form2_clean_sibling_field",
        );
        assert!(count_code(&t, want_code) >= 1, "`{label}`: {:?}", t.diags);
    }
    // Fold / foldr / rekey interprocedural collection HOFs.
    let ext_hdr = format!(
        "{TAINT_BASE}
need_clean_0(elem: Utf8String with taint(#clean), acc: Utf8String) -> Utf8String = acc;
run_fold(f: (Utf8String, Utf8String) -> Utf8String, init: Utf8String, xs: [Utf8String]) -> Utf8String = xs.fold(init, f);
run_foldr(f: (Utf8String, Utf8String) -> Utf8String, init: Utf8String, xs: [Utf8String]) -> Utf8String = xs.foldr(init, f);
run_rekey(kf: (Utf8String) -> Utf8String, vf: (Utf8String) -> Utf8String, xs: [Utf8String]) -> [Utf8String] = xs.rekey(kf, vf);
"
    );
    for (label, body) in [
        (
            "run_fold_need_clean",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = run_fold(need_clean_2, \"ok\", [u]);",
        ),
        (
            "run_foldr_need_clean",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = run_foldr(need_clean_0, \"ok\", [u]);",
        ),
        (
            "run_rekey_val_need_clean",
            "f(u: Utf8String with taint(#untrusted)) -> [Utf8String] = run_rekey(pure_id, need_clean, [u]);",
        ),
    ] {
        let src = format!("{ext_hdr}\n{body}\n");
        let t = run_taint(label, &src, Some(&cfg), false);
        assert!(
            count_code(&t, E_TAINT_PARAM_VIOLATION) >= 1,
            "`{label}`: {:?}",
            t.diags
        );
    }
    Ok(())
}

#[test]
fn r6_r6_u5_callback_return_taint_g_b6() -> TestRes {
    let hdr = format!(
        "{TAINT_BASE}
apply(f: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = f(x);
apply_map_first(f: (Utf8String) -> Utf8String, xs: [Utf8String]) -> Utf8String = (xs.map(f))[0] else #notFound -> \"\";
"
    );
    let cfg = r6_sink_config();
    for (label, body) in [
        (
            "g_b6_apply_lambda_capture",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = mysink(apply((_x: Utf8String) -> u, \"clean\"));",
        ),
        (
            "g_b6_apply_source_fn",
            "f() -> Utf8String = mysink(apply((_x: Utf8String) -> get_u(), \"clean\"));",
        ),
        (
            "g_b6_apply_map_first",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = mysink(apply_map_first((_x: Utf8String) -> u, [\"clean\"]));",
        ),
        (
            "g_b6_nested_outer_param",
            "outer(p: Utf8String) -> Utf8String = apply((_x: Utf8String) -> p, \"clean\");\nf(u: Utf8String with taint(#untrusted)) -> Utf8String = mysink(outer(u));",
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        let t = run_taint(
            label,
            &src,
            Some(&cfg),
            label != "form2_clean_sibling_field",
        );
        assert!(
            count_code(&t, E_TAINT_SINK_VIOLATION) >= 1,
            "`{label}` must emit E_TAINT_SINK_VIOLATION: {:?}",
            t.diags
        );
    }
    Ok(())
}

#[test]
fn r6_r6_u5_hof_zero_fp_and_cryptosafe_controls() -> TestRes {
    let hdr = format!(
        "{TAINT_BASE}
run_map(f: (Utf8String) -> Utf8String, u: Utf8String) -> Utf8String | #notFound = ([u].map(f))[0];
apply(f: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = f(x);
run_discard(f: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = {{ local _r = f(x); \"clean\" }};
@sanitizer
san_wrap(f: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String with taint(#clean) = f(x);
@sanitizer
san_id(x: Utf8String) -> Utf8String with taint(#clean) = x;
"
    );
    let cfg = r6_sink_config();
    for (label, body) in [
        (
            "run_map_pure_ok",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String | #notFound = run_map(pure_id, u);",
        ),
        (
            "g_b6_apply_pure_clean",
            "f() -> Utf8String = mysink(apply(pure_id, \"clean\"));",
        ),
        (
            "g_b6_run_discard_no_fp",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = mysink(run_discard((_x: Utf8String) -> u, \"clean\"));",
        ),
        (
            "g_b6_sanitizer_wrapper_clean",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = mysink(san_wrap((_x: Utf8String) -> u, \"clean\"));",
        ),
        (
            "g_b6_sanitizer_cb_clean",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = mysink(([u].map(san_id))[0]);",
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        let t = run_taint(
            label,
            &src,
            Some(&cfg),
            label != "form2_clean_sibling_field",
        );
        assert!(
            t.diags.as_slice().is_empty(),
            "`{label}` must have 0 FP: {:?}",
            t.diags
        );
    }

    // `@cryptosafe` secret preservation across `apply(san_id, s)` & `san_wrap((_x) -> s, "ok")`.
    let cs_src = format!(
        "{hdr}
@cryptosafe
cs_wrap(s: Utf8String with taint(#secret)) -> Utf8String = san_wrap((_x: Utf8String) -> s, \"ok\");
@cryptosafe
cs_cb(s: Utf8String with taint(#secret)) -> Utf8String = apply(san_id, s);
"
    );
    let t_cs = run_taint("g_b6_cryptosafe_secret", &cs_src, Some(&cfg), true);
    let sec_id = t_cs
        .lattice
        .lookup_name("secret")
        .ok_or("missing #secret")?;
    let sec_cnt = t_cs
        .def_summaries
        .values()
        .filter(|s| {
            t_cs.lattice
                .le(t_cs.lattice.singleton(sec_id), s.secret_taint)
        })
        .count();
    assert!(
        sec_cnt >= 2,
        "@cryptosafe HOF wrapper/callback must preserve #secret (got {sec_cnt})"
    );
    let _ = TaintLabelId::UNTRUSTED;
    Ok(())
}

#[test]
fn r6_r6_cov_taint_omitted_default_calls_and_hof_dispatch() -> TestRes {
    let hdr = format!(
        "{TAINT_BASE}
struct H {{ f: (Utf8String) -> Utf8String }}
@sanitizer
san_id(x: Utf8String) -> Utf8String with taint(#clean) = x;
with_def(x: Utf8String = get_u()) -> Utf8String = x;
apply(f: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = f(x);
apply0(f: () -> Utf8String) -> Utf8String = f();
def_calls_f(f: (Utf8String) -> Utf8String, u: Utf8String, r: Utf8String = f(u)) -> Utf8String = r;
def_calls_hf(h: H, u: Utf8String, r: Utf8String = (h.f)(u)) -> Utf8String = r;
sib_cb_field(h: H, u: Utf8String, g: (Utf8String) -> Utf8String = h.f) -> Utf8String = g(u);
run_map_pun(f: (Utf8String) -> Utf8String, u: Utf8String) -> Utf8String | #notFound = ([u].map(f:))[0];
struct Db2 {{ tag: int = 0 }}
Db2.query(tag: int, sql: Utf8String = get_u(), extra: int = 0) -> Utf8String = sql;
"
    );
    let cfg = r6_sink_config();
    let src = format!(
        "{hdr}
c1(u: Utf8String with taint(#untrusted)) -> Utf8String = def_calls_f(mysink, u);
c2(u: Utf8String with taint(#untrusted)) -> Utf8String = def_calls_f(need_clean, u);
c3(u: Utf8String with taint(#untrusted)) -> Utf8String = mysink(def_calls_f((_x: Utf8String) -> u, \"clean\"));
c4(u: Utf8String with taint(#untrusted)) -> Utf8String = def_calls_hf(H(f: mysink), u);
c5(u: Utf8String with taint(#untrusted)) -> Utf8String = def_calls_hf(H(f: need_clean), u);
c6(u: Utf8String with taint(#untrusted)) -> Utf8String = sib_cb_field(H(f: need_clean), u);
c7() -> Utf8String = mysink(apply0(with_def));
c8() -> Utf8String = mysink(apply(san_id, \"clean\"));
c9(u: Utf8String with taint(#untrusted)) -> Utf8String | #notFound = run_map_pun(need_clean, u);
c10() -> Utf8String = Db2().query(0, extra: 1);
c11(u: Utf8String with taint(#untrusted)) -> Utf8String = def_calls_f(pure_id, u);
"
    );
    let t = run_taint("cov_omitted_default_calls_hof", &src, Some(&cfg), false);
    assert!(
        count_code(&t, E_TAINT_SINK_VIOLATION) >= 5,
        "expected >= 5 sink violations (c1, c3, c4, c7, c10): {:?}",
        t.diags
    );
    assert!(
        count_code(&t, E_TAINT_PARAM_VIOLATION) >= 4,
        "expected >= 4 param violations (c2, c5, c6, c9): {:?}",
        t.diags
    );
    Ok(())
}

#[test]
fn r6_r6_cov_taint_nested_param_paths_with_loop_and_indexed() -> TestRes {
    let cfg = r6_sink_config().with_sink(TaintSinkRule {
        name: "undecl_sink".to_owned(),
        kind: TaintSinkKind::Custom,
        clean_arg_slots: vec![0],
        clean_arg_labels: vec!["target".to_owned()],
        check_first_array_elem: false,
        allow_method_call: true,
    });
    let src = format!(
        "{TAINT_BASE}
@sanitizer
san_id(x: Utf8String) -> Utf8String with taint(#clean) = x;
struct Inner {{ f: (Utf8String) -> Utf8String, k: int }}
struct Outer {{ inner: Inner }}
mk_outer(g: (Utf8String) -> Utf8String) -> Outer = Outer(inner: Inner(f: g, k: 0));
get_inner(o: Outer) -> Inner = o.inner;
proj_from_wrapped(g: (Utf8String) -> Utf8String) -> Inner = {{ local w = Outer(inner: Inner(f: g, k: 0)); w.inner }};
match_proj_fn(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = match Outer(inner: Inner(f: g, k: 0)) {{ Outer(inner: Inner(f: h, k: _)) -> h }};
match_proj_mid(g: (Utf8String) -> Utf8String) -> Inner = match Outer(inner: Inner(f: g, k: 0)) {{ Outer(inner: i) -> i }};
match_id_fn(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = match g {{ h -> h }};
def_ret_fn(g: (Utf8String) -> Utf8String, h: (Utf8String) -> Utf8String = g) -> ((Utf8String) -> Utf8String) = h;
form2_ret(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = {{ a, _ = (g, pure_id); @tag c = g; return g; }};
with_over_param(g: (Utf8String) -> Utf8String) -> Outer = {{ local w = Outer(inner: Inner(f: g, k: 0)); w with {{ inner = Inner(f: pure_id, k: 0) }} }};
pass_outer_with(o: Outer) -> Outer = o with {{ inner = o.inner with {{ k = 1 }} }};
chain_with_ok(o: Outer, o2: Outer, u: Utf8String) -> Utf8String = {{ local i = o.inner with {{ f = pure_id }}; local j = i with {{ k = 1 }}; local _g = i.f; local g2 = (o with {{ inner = o2.inner }}).inner.f; local _ = g2(u); (j.f)(u) }};
chain_with_bad(o: Outer, u: Utf8String) -> Utf8String = {{ local i = o.inner with {{ k = 1 }}; local j = i with {{ k = 2 }}; (j.f)(u) }};
chain_with_replace(o: Outer, u: Utf8String) -> Utf8String = ((o with {{ inner = Inner(f: mysink, k: 0) }}).inner.f)(u);
loop_ret_and_push(u: Utf8String with taint(#untrusted), flag: bool) -> Utf8String = {{
    local g = loop {{
        initial acc: Utf8String = u; initial p, q = u; initial xs = [pure_id]; initial cb = pure_id;
        initial arr[i in 0..<2] = mysink;
        struct LoopLocalS {{ a: int = 0 }}
        if flag {{ cb' = mysink; }};
        if flag {{ cb' = mysink; }} else {{ cb' = pure_id; }};
        match flag {{ true -> {{ @tag cb' = mysink; }}, false -> {{ cb' = pure_id; }} }};
        ({{ cb' = mysink; }} with taint(#clean));
        ({{ cb' = mysink; }} else #err -> {{ cb' = pure_id; }});
        @tag xs'[0] <- mysink; @tag out <- 1; out <- 1;
        acc' <- u; xs'[0] <- mysink; local _ = mysink(acc); local _ = mysink(p); local _ = mysink(q);
        return (cb else #err -> mysink);
    }};
    g(u)
}};
idx_and_rekey(u: Utf8String with taint(#untrusted)) -> Utf8String = {{ a[i in 0..<2] = \"ok\" with a[0] = u; local _rk = [u].rekey(pure_id, san_id); local _fd = [u].fold(init: \"ok\", f: (acc: Utf8String, x: Utf8String) -> mysink(x)); local _un = undecl_sink(other: \"ok\", u); mysink(a[0]) }};
driver(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local f = mysink;
    local _pu1 = (Inner(f:, k: 0).f)(u); local _pu2 = ({{ f:, k: 0 }}.f)(u); local _np = (Inner(k: 0, mysink).f)(u);
    local _wp = (with_over_param(mysink).inner.f)(u); local _a = (mk_outer(mysink).inner.f)(u);
    local _b = (get_inner(Outer(inner: Inner(f: mysink, k: 0))).f)(u);
    local _p = (proj_from_wrapped(mysink).f)(u); local _pm = (match_proj_mid(mysink).f)(u);
    local _dr = def_ret_fn(mysink); local _m1 = match_proj_fn(mysink); local _m2 = match_id_fn(mysink); local _f2 = form2_ret(mysink);
    local _r0 = _dr(u); local _r1 = _m1(u); local _r2 = _m2(u); local _r3 = _f2(u);
    local _c = (pass_outer_with(Outer(inner: Inner(f: mysink, k: 0))).inner.f)(u);
    local _d = chain_with_ok(Outer(inner: Inner(f: mysink, k: 0)), Outer(inner: Inner(f: mysink, k: 0)), u);
    local _e = chain_with_bad(Outer(inner: Inner(f: mysink, k: 0)), u);
    chain_with_replace(Outer(inner: Inner(f: pure_id, k: 0)), u)
}};
"
    );
    let t = run_taint("cov_nested_param_paths", &src, Some(&cfg), false);
    assert!(
        count_code(&t, E_TAINT_SINK_VIOLATION) >= 14,
        "expected >= 14 sink violations across nested paths, with, loop, indexed, undecl_sink: {:?}",
        t.diags
    );
    Ok(())
}

#[test]
fn r6_r6_cov_taint_unresolved_hof_and_punned_slots() -> TestRes {
    let cfg = r6_sink_config();
    let src = format!(
        "{TAINT_BASE}
struct H {{ f: (Utf8String) -> Utf8String }}
apply_fn(g: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = g(x);
sib_hof(h: H, u: Utf8String, g: (Utf8String) -> Utf8String = h.f) -> Utf8String = apply_fn(g, u);
pass_field_to_hof(h: H, u: Utf8String) -> Utf8String = ext_hof(h.f, u);
run_unresolved(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local s = mysink;
    local w = need_clean;
    local h = H(f: mysink);
    local h2 = H(f: need_clean);
    local _a = u.ext_method_hof(mysink);
    local _b = ext_hof(need_clean, u);
    local _c = ext_hof(s:, u);
    local _d = ext_hof(w:, u);
    local _e = pass_field_to_hof(h, u);
    local _f = pass_field_to_hof(h2, u);
    local _g = sib_hof(h:, u);
    sib_hof(h: h2, u)
}};
"
    );
    let t = run_taint("cov_unresolved_hof", &src, Some(&cfg), false);
    assert!(
        count_code(&t, E_TAINT_SINK_VIOLATION) >= 3 && count_code(&t, E_TAINT_PARAM_VIOLATION) >= 3,
        "expected >= 3 sink + >= 3 param violations in unresolved HOF and sib_hof calls: {:?}",
        t.diags
    );
    Ok(())
}
