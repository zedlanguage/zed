//! Regression and mutation-kill suite for `R6-R8-W1` taint clusters `U1`
//! (lexical struct isolation), `U4` (value-carried field-sensitive
//! `ClosureEnvMap` & saturated `fn_param == 63`), `U5` (call-site indirect
//! `Ty::Fn` positional binding), and `U6` (`#1077` kills `M21`, `M28`, `M33`).

#![forbid(unsafe_code)]

use std::error::Error;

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
mysink(target: Utf8String) -> Utf8String = target;
pure_id(x: Utf8String) -> Utf8String = x;
const_clean(_x: Utf8String) -> Utf8String = "clean";
wrap(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = (x: Utf8String) -> g(x);
apply(f: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = f(x);
call0(f: () -> Utf8String) -> Utf8String = f();
mk2(g: (Utf8String) -> Utf8String, a: Utf8String) -> (() -> Utf8String) = () -> g(a);
konst(a: Utf8String) -> (() -> Utf8String) = () -> a;
struct WBox { w: (Utf8String) -> Utf8String }
struct KBox { k: () -> Utf8String }
"#;

fn sink_cfg() -> TaintConfig {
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
            name: "sink_first".to_owned(),
            kind: TaintSinkKind::Custom,
            clean_arg_slots: vec![0],
            clean_arg_labels: vec!["a".to_owned()],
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
        "[{label}] parse: {:?}",
        parsed.errors
    );
    if require_typed {
        assert!(
            resolved.errors.is_empty(),
            "[{label}] resolve: {:?}",
            resolved.errors
        );
        assert!(
            typed.diags.as_slice().is_empty(),
            "[{label}] typecheck: {:?}",
            typed.diags
        );
    }
    let cfg = sink_cfg();
    analyze_unit_taint_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        Some(&typed.selected_calls),
        &typed.effects,
        &interner,
        &cfg,
    )
}

fn count_code(tbl: &TaintTable, code: &str) -> usize {
    tbl.diags
        .as_slice()
        .iter()
        .filter(|d| d.code.as_str() == code)
        .count()
}

#[test]
fn r6_r8_u1_taint_lexical_and_sequential_struct_scoping() -> TestRes {
    // TD2: inner block-local `struct S` MUST NOT leak into outer `Sub { import S }`.
    let td2_clean = format!(
        "{BASE}
struct S {{ cb: (Utf8String) -> Utf8String = pure_id }}
ok(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local a = {{ struct S {{ cb: (Utf8String) -> Utf8String = mysink }} \"c\" }};
    struct Sub {{ import S, k: int = 0 }}
    local _r = (Sub().cb)(u);
    a
}};
"
    );
    assert_eq!(
        count_code(
            &run_taint("u1_td2_clean", &td2_clean, true),
            E_TAINT_SINK_VIOLATION
        ),
        0
    );

    // TD2r: top-level `S` has `mysink`, inner block shadows with `pure_id` -> outer `Sub` MUST flag.
    let td2r_bad = format!(
        "{BASE}
struct S {{ cb: (Utf8String) -> Utf8String = mysink }}
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local a = {{ struct S {{ cb: (Utf8String) -> Utf8String = pure_id }} \"c\" }};
    struct Sub {{ import S, k: int = 0 }}
    local _r = (Sub().cb)(u);
    a
}};
"
    );
    assert!(
        count_code(
            &run_taint("u1_td2r_bad", &td2r_bad, true),
            E_TAINT_SINK_VIOLATION
        ) >= 1
    );

    // TD3: sequential block-struct scoping — `Sub { import S }` before local shadow inherits top-level `mysink`.
    let td3_bad = format!(
        "{BASE}
struct S {{ cb: (Utf8String) -> Utf8String = mysink }}
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    struct Sub {{ import S, k: int = 0 }}
    struct S {{ cb: (Utf8String) -> Utf8String = pure_id }}
    (Sub().cb)(u)
}};
"
    );
    assert!(
        count_code(
            &run_taint("u1_td3_bad", &td3_bad, true),
            E_TAINT_SINK_VIOLATION
        ) >= 1
    );
    Ok(())
}

#[test]
fn r6_r8_u4_k18_to_k48_and_p8_value_carried_closures() -> TestRes {
    let cases = [
        (
            "k18_wbox_field",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local b = WBox(w: wrap(mysink)); (b.w)(u) };",
        ),
        (
            "k24_apply_wrap",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = apply(wrap(mysink), u);",
        ),
        (
            "k25e_call0_mk2",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = call0(mk2(mysink, u));",
        ),
        (
            "k25f_kbox_mk2",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local b = KBox(k: mk2(mysink, u)); (b.k)() };",
        ),
        (
            "k40_mkw_ret",
            "mkw() -> ((Utf8String) -> Utf8String) = wrap(mysink);
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local w = mkw(); w(u) };",
        ),
        (
            "k41_wrap_wrap",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local w = wrap(wrap(mysink)); w(u) };",
        ),
        (
            "k41b_apply_wrap_wrap",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = apply(wrap(wrap(mysink)), u);",
        ),
        (
            "k46_fn_default_wrap",
            "viad(u: Utf8String, w: (Utf8String) -> Utf8String = wrap(mysink)) -> Utf8String = w(u);
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = viad(u);",
        ),
        (
            "k47_struct_default_wrap",
            "struct WD { w: (Utf8String) -> Utf8String = wrap(mysink) }
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = (WD().w)(u);",
        ),
        (
            "k48_mkw2_two_hops",
            "mkw() -> ((Utf8String) -> Utf8String) = wrap(mysink);
mkw2() -> ((Utf8String) -> Utf8String) = mkw();
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local w = mkw2(); w(u) };",
        ),
        (
            "p8a_apply_struct_default_closure",
            "struct R { f: (Utf8String) -> Utf8String, g: (Utf8String) -> Utf8String = (x: Utf8String) -> f(x) }
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = apply(R(f: mysink).g, u);",
        ),
        (
            "kbox_konst_value_capture",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local b = KBox(k: konst(u)); mysink((b.k)()) };",
        ),
        (
            "call0_konst_value_capture",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = mysink(call0(konst(u)));",
        ),
    ];

    for (label, body) in cases {
        let src = format!("{BASE}\n{body}\n");
        let tbl = run_taint(label, &src, true);
        assert!(
            count_code(&tbl, E_TAINT_SINK_VIOLATION) >= 1,
            "[{label}] MUST emit E_TAINT_SINK_VIOLATION, got {:?}",
            tbl.diags
        );
    }
    Ok(())
}

const PAIR_HDR: &str = r#"
struct Pair { safe: (Utf8String) -> Utf8String, danger: (Utf8String) -> Utf8String }
struct KPair { safe: () -> Utf8String, danger: () -> Utf8String }
id_fn(f: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = f;
box_it(f: (Utf8String) -> Utf8String) -> Pair = Pair(safe: wrap(pure_id), danger: f);
"#;

#[test]
fn r6_r8_u4_field_sensitive_records_match_with_positive() -> TestRes {
    let hdr = format!("{BASE}{PAIR_HDR}");

    // Positive detections across record, struct, `with`, `id_fn`, `box_it`, and `match`.
    for (label, body) in [
        (
            "b7_rec_danger",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local r = { safe: wrap(pure_id), danger: wrap(mysink) }; (r.danger)(u) };",
        ),
        (
            "b7_pair_danger",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local p = Pair(safe: wrap(pure_id), danger: wrap(mysink)); (p.danger)(u) };",
        ),
        (
            "b7_with_preserves_danger",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local p = Pair(safe: wrap(pure_id), danger: wrap(mysink)); local p2 = p with { safe = wrap(const_clean) }; (p2.danger)(u) };",
        ),
        (
            "b7_id_fn_wrap",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local f = id_fn(wrap(mysink)); f(u) };",
        ),
        (
            "b7_box_it_danger",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = (box_it(wrap(mysink)).danger)(u);",
        ),
        (
            "b7_match_ctor_wbox",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = match WBox(w: wrap(mysink)) { WBox(w: cb) -> cb(u) };",
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        let tbl = run_taint(label, &src, true);
        assert!(
            count_code(&tbl, E_TAINT_SINK_VIOLATION) >= 1,
            "[{label}] MUST emit E_TAINT_SINK_VIOLATION, got {:?}",
            tbl.diags
        );
    }
    Ok(())
}

#[test]
fn r6_r8_u4_field_sensitive_records_match_with_zero_fp() -> TestRes {
    let hdr = format!("{BASE}{PAIR_HDR}");
    // Strict 0-FP field-sensitivity controls: sibling `safe` field MUST NOT trigger!
    for (label, body) in [
        (
            "b7_rec_safe_zero_fp",
            "ok(u: Utf8String with taint(#untrusted)) -> Utf8String = { local r = { safe: wrap(pure_id), danger: wrap(mysink) }; (r.safe)(u) };",
        ),
        (
            "b7_pair_safe_zero_fp",
            "ok(u: Utf8String with taint(#untrusted)) -> Utf8String = { local p = Pair(safe: wrap(pure_id), danger: wrap(mysink)); (p.safe)(u) };",
        ),
        (
            "b7_with_clears_danger_zero_fp",
            "ok(u: Utf8String with taint(#untrusted)) -> Utf8String = { local p = Pair(safe: wrap(pure_id), danger: wrap(mysink)); local p2 = p with { danger = wrap(pure_id) }; (p2.danger)(u) };",
        ),
        (
            "b7_box_it_safe_zero_fp",
            "ok(u: Utf8String with taint(#untrusted)) -> Utf8String = (box_it(wrap(mysink)).safe)(u);",
        ),
        (
            "b7_match_safe_zero_fp",
            "ok(u: Utf8String with taint(#untrusted)) -> Utf8String = match Pair(safe: wrap(pure_id), danger: wrap(mysink)) { Pair(safe: s, danger: _d) -> s(u) };",
        ),
        (
            "b7_kpair_safe_konst_zero_fp",
            "ok(u: Utf8String with taint(#untrusted)) -> Utf8String = { local p = KPair(safe: konst(\"clean\"), danger: konst(u)); mysink((p.safe)()) };",
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        let tbl = run_taint(label, &src, true);
        assert_eq!(
            count_code(&tbl, E_TAINT_SINK_VIOLATION),
            0,
            "[{label}] MUST have 0 false positives, got {:?}",
            tbl.diags
        );
    }
    Ok(())
}

#[test]
fn r6_r8_u4_orch_b9_saturated_param_64_outer_closure_scan() -> TestRes {
    let params: String = (0..64)
        .map(|i| format!("p{i}: int"))
        .collect::<Vec<_>>()
        .join(", ");
    let zeros: String = (0..64).map(|_| "0").collect::<Vec<_>>().join(", ");
    let src_bad = format!(
        "{BASE}
wrap65({params}, f: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = (x: Utf8String) -> f(x);
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = {{ local w = wrap65({zeros}, mysink); w(u) }};
"
    );
    let src_ok = format!(
        "{BASE}
wrap65({params}, f: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = (x: Utf8String) -> f(x);
ok(u: Utf8String with taint(#untrusted)) -> Utf8String = {{ local w = wrap65({zeros}, pure_id); w(u) }};
"
    );
    assert!(
        count_code(
            &run_taint("u4_b9_wrap65_bad", &src_bad, true),
            E_TAINT_SINK_VIOLATION
        ) >= 1,
        "wrap65 capturing param 64 = mysink must report E_TAINT_SINK_VIOLATION"
    );
    assert_eq!(
        count_code(
            &run_taint("u4_b9_wrap65_ok", &src_ok, true),
            E_TAINT_SINK_VIOLATION
        ),
        0,
        "wrap65 capturing param 64 = pure_id must have 0 violations"
    );
    Ok(())
}

const U5_HDR: &str = r#"
sink_first(a: Utf8String, b: Utf8String) -> Utf8String = a;
need_first(a: Utf8String with taint(#clean), b: Utf8String) -> Utf8String = a;
call_hof_str(f: (a: Utf8String, b: Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = f(b: x, a: "clean");
call_hof_ok(f: (a: Utf8String, b: Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = f(b: "clean", a: x);
"#;

#[test]
fn r6_r8_u5_indirect_fn_positional_binding_violations() -> TestRes {
    let hdr = U5_HDR;

    // 1. Indirect local alias `w = sink_first` / `need_first`: binds positionally (`slot 0 = u`)!
    let bad_local_sink = format!(
        "{hdr}
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = {{ local w = sink_first; w(b: u, a: \"clean\") }};
"
    );
    assert!(
        count_code(
            &run_taint("u5_bad_local_sink", &bad_local_sink, false),
            E_TAINT_SINK_VIOLATION
        ) >= 1
    );

    let bad_local_param = format!(
        "{hdr}
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = {{ local w = need_first; w(b: u, a: \"clean\") }};
"
    );
    assert!(
        count_code(
            &run_taint("u5_bad_local_param", &bad_local_param, false),
            E_TAINT_PARAM_VIOLATION
        ) >= 1
    );

    // 2. Indirect HOF parameter `f(b: x, a: "clean")` binds positionally (`slot 0 = x = u`)!
    let bad_hof_sink = format!(
        "{hdr}
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = call_hof_str(sink_first, u);
"
    );
    assert!(
        count_code(
            &run_taint("u5_bad_hof_sink", &bad_hof_sink, false),
            E_TAINT_SINK_VIOLATION
        ) >= 1
    );

    let bad_hof_param = format!(
        "{hdr}
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = call_hof_str(need_first, u);
"
    );
    assert!(
        count_code(
            &run_taint("u5_bad_hof_param", &bad_hof_param, false),
            E_TAINT_PARAM_VIOLATION
        ) >= 1
    );
    Ok(())
}

#[test]
fn r6_r8_u5_indirect_fn_positional_binding_controls() -> TestRes {
    let hdr = U5_HDR;
    // 3. Direct named call `sink_first(b: u, a: "clean")` binds by label (`a = "clean"`) -> 0 violations!
    let ok_direct = format!(
        "{hdr}
ok(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local _a = sink_first(b: u, a: \"clean\");
    need_first(b: u, a: \"clean\")
}};
"
    );
    let t_dir = run_taint("u5_ok_direct", &ok_direct, true);
    assert_eq!(count_code(&t_dir, E_TAINT_SINK_VIOLATION), 0);
    assert_eq!(count_code(&t_dir, E_TAINT_PARAM_VIOLATION), 0);

    // 4. Indirect clean positional controls (`slot 0 = "clean"` -> 0 violations).
    let ok_indirect = format!(
        "{hdr}
ok(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local w = sink_first;
    local _a = w(b: \"clean\", a: u);
    call_hof_ok(need_first, u)
}};
"
    );
    let t_ind = run_taint("u5_ok_indirect", &ok_indirect, false);
    assert_eq!(count_code(&t_ind, E_TAINT_SINK_VIOLATION), 0);
    assert_eq!(count_code(&t_ind, E_TAINT_PARAM_VIOLATION), 0);
    Ok(())
}

#[test]
fn r6_r8_u6_1077_kills_m21_m28_and_m33_lexical_infix() -> TestRes {
    // M21: mixed-branch HOF calling 2-arg callback with sibling default `b = a`.
    // `mixed`'s summary drops `x` on the `const_clean` branch, so ONLY `eval_hof_callback_ret_val`
    // passing `&slot_vals[..pidx]` propagates `u` through `b = a` to `mysink`!
    let m21 = format!(
        "{BASE}
cb_def(a: Utf8String, b: Utf8String = a) -> Utf8String = b;
mixed(c: bool, f: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = (if c {{ f }} else {{ const_clean }})(x);
bad(c: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = mysink(mixed(c, cb_def, u));
"
    );
    assert!(
        count_code(
            &run_taint("m21_sib_hof_ret", &m21, false),
            E_TAINT_SINK_VIOLATION
        ) >= 1,
        "M21: mixed(c, cb_def, u) must propagate `a` into omitted sibling default `b = a`"
    );

    // M28: HOF forwarding through `maybe_forward_slot_call` -> `extract_param_field_access` -> `peel_field_chain_full`
    // on `(h with { f = g }).f`!
    let m28_hdr = format!(
        "{BASE}
struct Inner {{ f: (Utf8String) -> Utf8String, k: int }}
apply_with(h: Inner, g: (Utf8String) -> Utf8String, u: Utf8String) -> Utf8String = apply((h with {{ f = g }}).f, u);
"
    );
    let m28_bad = format!(
        "{m28_hdr}\nbad(u: Utf8String with taint(#untrusted)) -> Utf8String = apply_with(Inner(f: pure_id, k: 0), mysink, u);\n"
    );
    let m28_ok = format!(
        "{m28_hdr}\nok(u: Utf8String with taint(#untrusted)) -> Utf8String = apply_with(Inner(f: mysink, k: 0), pure_id, u);\n"
    );
    assert_eq!(
        count_code(
            &run_taint("m28_fwd_bad", &m28_bad, true),
            E_TAINT_SINK_VIOLATION
        ),
        1,
        "M28: apply((h with {{ f = g }}).f, u) must forward `g = mysink`"
    );
    assert_eq!(
        count_code(
            &run_taint("m28_fwd_ok", &m28_ok, true),
            E_TAINT_SINK_VIOLATION
        ),
        0,
        "M28: apply((h with {{ f = g }}).f, u) must NOT leak overwritten `h.f = mysink`"
    );

    // M33 (dead fallback removed): lexically visible forward-declared 3-fn infix chain still propagates,
    // while shadowed non-fn local does NOT wrongly pull in top-level `late_op`.
    let m33_lex = format!(
        "{BASE}
caller() -> Utf8String = mysink(mid());
mid() -> Utf8String = \"a\" ~late_op~ \"b\";
late_op(x: Utf8String, y: Utf8String) -> Utf8String = get_u();
"
    );
    assert!(
        count_code(
            &run_taint("m33_lex_chain", &m33_lex, true),
            E_TAINT_SINK_VIOLATION
        ) >= 1,
        "lexically resolved 3-fn reverse-order infix chain must propagate taint"
    );
    Ok(())
}

#[test]
fn r6_r8_cov_taint_closure_env_prop_ret_and_outer_calls() -> TestRes {
    // 1. Nested record `attach_under_path` + 2nd-order HOF `has_inner` + branch binding join + depth cap.
    let nested_and_hof = format!(
        "{BASE}
apply2(g: ((Utf8String) -> Utf8String, Utf8String) -> Utf8String, h: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = g(h, x);
bad_nested(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local r = {{ outer: {{ inner: wrap(mysink) }} }};
    ((r.outer).inner)(u)
}};
bad_hof2(u: Utf8String with taint(#untrusted)) -> Utf8String = apply2(apply, mysink, u);
bad_hof2_ret(u: Utf8String with taint(#untrusted)) -> Utf8String = mysink(apply2(apply, pure_id, u));
bad_branch_k(c: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local k = if c {{ konst(\"clean\") }} else {{ konst(u) }};
    mysink(k())
}};
deep5(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local w = wrap(wrap(wrap(wrap(wrap(mysink)))));
    w(u)
}};
"
    );
    let t1 = run_taint("cov_nested_and_hof", &nested_and_hof, true);
    assert_eq!(count_code(&t1, E_TAINT_SINK_VIOLATION), 5);

    // 2. Top-level value bind + block `return` + block-as-record + tuple/list/atom/punned `match` envs.
    let prop_edges = format!(
        "{BASE}
top_w: (Utf8String) -> Utf8String = wrap(mysink);
bad_top(u: Utf8String with taint(#untrusted)) -> Utf8String = top_w(u);
mk_ret_blk(c: bool) -> ((Utf8String) -> Utf8String) = {{ if c {{ return wrap(mysink); }}; return wrap(mysink); wrap(pure_id) }};
bad_ret_blk(c: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = {{ local w = mk_ret_blk(c); w(u) }};
bad_blk_rec(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local b = {{ w = wrap(mysink); n = 1; }};
    local r = {{ w: wrap(mysink), tag: \"ok\" }};
    local _t = r.tag;
    local r2 = r with {{ tag = \"new\" }};
    local _t2 = r2.tag;
    local _n = b.n;
    (b.w)(u)
}};
struct WPair {{ w: (Utf8String) -> Utf8String, tag: Utf8String }}
bad_matches(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local _a = match (wrap(mysink), 1) {{ (cb, _) -> cb(u) }};
    local _b = match [wrap(mysink)] {{ [cb] -> cb(u), _ -> \"ok\" }};
    local _c = match #ok(wrap(mysink)) {{ #ok(cb) -> cb(u), _ -> \"ok\" }};
    local w = wrap(mysink);
    local _d = match #ok(w:) {{ #ok(w:) -> w(u), _ -> \"ok\" }};
    local _e = match #ok(w: wrap(mysink)) {{ #ok(w: cb) -> cb(u), _ -> \"ok\" }};
    local _f = match WPair(w: wrap(mysink), tag: \"ok\") {{ WPair(w:, tag:) -> {{ local _k = tag; w(u) }} }};
    match WPair(w: wrap(mysink), tag: \"ok\") {{ WPair(w: cb, tag: t) -> {{ local _k = t; cb(u) }} }}
}};
"
    );
    let t2 = run_taint("cov_prop_edges", &prop_edges, false);
    assert!(count_code(&t2, E_TAINT_SINK_VIOLATION) >= 6);
    Ok(())
}

#[test]
fn r6_r8_cov_taint_closure_env_ret_and_outer_calls() -> TestRes {
    // 3. `fn_ret_field_fns` direct closure record + `instantiate_slot` param/carried_env + method receiver & default forwarding + multi-param mix & outer-slot fallback.
    let ret_and_inst = format!(
        "{BASE}
mk_rec(f: (Utf8String) -> Utf8String) -> {{ run: (Utf8String) -> Utf8String }} = {{ run: (x: Utf8String) -> f(x) }};
mkw_double_p(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = wrap(wrap(g));
mkw_carry_p(cb: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = wrap(wrap(cb));
WBox.run_w(x: Utf8String) -> Utf8String = (this.w)(x);
pick_w(g: (Utf8String) -> Utf8String, h: (Utf8String) -> Utf8String = g) -> ((Utf8String) -> Utf8String) = h;
pick2_box(c: bool, g: (Utf8String) -> Utf8String, h: (Utf8String) -> Utf8String) -> WBox = WBox(w: wrap(if c {{ g }} else {{ h }}));
outer_via_arr(f: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = {{
    local fs = [f];
    (x: Utf8String) -> (fs[0])(x)
}};
bad_rec(u: Utf8String with taint(#untrusted)) -> Utf8String = (mk_rec(mysink).run)(u);
bad_dp(u: Utf8String with taint(#untrusted)) -> Utf8String = {{ local w = mkw_double_p(mysink); w(u) }};
bad_cp(u: Utf8String with taint(#untrusted)) -> Utf8String = {{ local w = mkw_carry_p(wrap(mysink)); w(u) }};
bad_meth(u: Utf8String with taint(#untrusted)) -> Utf8String = WBox(w: wrap(mysink)).run_w(u);
bad_pick(u: Utf8String with taint(#untrusted)) -> Utf8String = {{ local w = pick_w(wrap(mysink)); w(u) }};
bad_pick2(c: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = {{ local b = pick2_box(c, mysink, pure_id); (b.w)(u) }};
bad_oarr(u: Utf8String with taint(#untrusted)) -> Utf8String = {{ local w = outer_via_arr(mysink); w(u) }};
"
    );
    let t3 = run_taint("cov_ret_and_inst", &ret_and_inst, true);
    assert!(count_code(&t3, E_TAINT_SINK_VIOLATION) >= 6);
    Ok(())
}

#[test]
fn r6_r8_u4_punned_top_level_value_bind_closures() -> TestRes {
    let bad = format!(
        "{BASE}
global_w: (Utf8String) -> Utf8String = wrap(mysink);
struct Holder {{ global_w: (Utf8String) -> Utf8String }}
apply_gw(global_w: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = global_w(x);
bad_rec(u: Utf8String with taint(#untrusted)) -> Utf8String = {{ local r = {{ global_w: }}; (r.global_w)(u) }};
bad_ctor(u: Utf8String with taint(#untrusted)) -> Utf8String = {{ local h = Holder(global_w:); (h.global_w)(u) }};
bad_hof(u: Utf8String with taint(#untrusted)) -> Utf8String = apply_gw(global_w:, u);
bad_atom(u: Utf8String with taint(#untrusted)) -> Utf8String = match #tag(global_w:) {{ #tag(global_w: cb) -> cb(u), _ -> \"ok\" }};
"
    );
    let tb = run_taint("u4_pun_top_bad", &bad, false);
    assert!(
        count_code(&tb, E_TAINT_SINK_VIOLATION) >= 3,
        "punned top-level global_w must fire on record, struct ctor, and HOF call: {:?}",
        tb.diags
    );

    let ok = format!(
        "{BASE}
global_ok: (Utf8String) -> Utf8String = wrap(pure_id);
struct HolderOk {{ global_ok: (Utf8String) -> Utf8String }}
apply_ok(global_ok: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = global_ok(x);
ok_rec(u: Utf8String with taint(#untrusted)) -> Utf8String = {{ local r = {{ global_ok: }}; (r.global_ok)(u) }};
ok_ctor(u: Utf8String with taint(#untrusted)) -> Utf8String = {{ local h = HolderOk(global_ok:); (h.global_ok)(u) }};
ok_hof(u: Utf8String with taint(#untrusted)) -> Utf8String = apply_ok(global_ok:, x: u);
"
    );
    let to = run_taint("u4_pun_top_ok", &ok, true);
    assert_eq!(count_code(&to, E_TAINT_SINK_VIOLATION), 0);
    Ok(())
}
