//! Regression tests for `R6-R9-U1` (`Expr::Without` taint soundness) and
//! `R6-R9-U4` (exact growable `ParamMask` / `OuterCaptures`, zero arbitrary
//! closure-env / field-depth / dispatch cutoffs, arena-shared lazy `ClosureEnv`,
//! chained struct defaults, punned HOF forwarding, and chained thunk/curried
//! callable tracking).

#![forbid(unsafe_code)]

mod common_taint;

use std::error::Error;
use std::fmt::Write as _;

use zed_check::effects::FactSummary;
use zed_check::taint::{
    E_TAINT_SINK_VIOLATION, TaintConfig, TaintLabelId, TaintSet, TaintSinkKind, TaintSinkRule,
    TaintSummary, TaintTable, analyze_unit_taint, analyze_unit_taint_with_config,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::Interner;
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

const BASE: &str = r#"
mysink(target: Utf8String) -> Utf8String = target;
pure_id(x: Utf8String) -> Utf8String = x;
wrap(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = (x: Utf8String) -> g(x);
apply(f: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = f(x);
apply2(
    g: ((Utf8String) -> Utf8String, Utf8String) -> Utf8String,
    h: (Utf8String) -> Utf8String,
    x: Utf8String,
) -> Utf8String = g(h, x);
"#;

fn run_taint(label: &str, src: &str, expect_typed_ok: bool) -> TaintTable {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        parsed.errors.is_empty(),
        "[{label}] parse: {:?}",
        parsed.errors
    );
    if expect_typed_ok {
        assert!(
            resolved.errors.is_empty(),
            "[{label}] resolve: {:?}",
            resolved.errors
        );
    }
    let cfg = TaintConfig::standard().with_sink(TaintSinkRule {
        name: "mysink".to_owned(),
        kind: TaintSinkKind::Custom,
        clean_arg_slots: vec![0],
        clean_arg_labels: vec!["target".to_owned()],
        check_first_array_elem: false,
        allow_method_call: true,
    });
    let table = analyze_unit_taint_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        Some(&typed.selected_calls),
        &typed.effects,
        &interner,
        &cfg,
    );
    if expect_typed_ok {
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

fn count_sink(t: &TaintTable) -> usize {
    t.diags
        .as_slice()
        .iter()
        .filter(|d| d.code == E_TAINT_SINK_VIOLATION)
        .count()
}

fn gen_big64_decl() -> String {
    let mut params = String::from("a0: Utf8String");
    for i in 1..63 {
        let _ = write!(params, ", a{i}: int");
    }
    params.push_str(", cb: (Utf8String) -> Utf8String");
    format!("big64({params}) -> Utf8String = cb(a0);\n")
}

fn gen_k_param_probe(k: usize, call_sink: bool) -> String {
    let mut params = String::new();
    let mut args = String::new();
    for i in 0..k {
        let _ = write!(params, "p{i}: int, ");
        let _ = write!(args, "{i}, ");
    }
    let callee = if call_sink { "f_bad" } else { "f_ok" };
    format!(
        "{BASE}
pick({params}f_bad: (Utf8String) -> Utf8String, f_ok: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = {{
    local w = wrap({callee});
    w(x)
}};
driver(u: Utf8String with taint(#untrusted)) -> Utf8String = pick({args}mysink, pure_id, u);
"
    )
}

#[test]
fn r6_r9_u4_no_panic_64_param_and_exact_high_param_masks() -> TestRes {
    let big64 = gen_big64_decl();
    let well_typed = format!(
        "{BASE}{big64}
bad(c: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local g = if c {{ pure_id }} else {{ big64 }};
    if g is ((Utf8String) -> Utf8String) {{ apply(g, u) }} else {{ u }}
}};
"
    );
    let _ = run_taint("well_typed_union_big64", &well_typed, true);

    let arity_err = format!(
        "{BASE}{big64}
err_call(u: Utf8String with taint(#untrusted)) -> Utf8String = apply(big64, u);
"
    );
    let _ = run_taint("arity_err_big64", &arity_err, false);

    // Exact ParamMask beyond bit 63: zero false positives at k = 62, 63, 64, 70,
    // and exact true positives when calling the sink parameter at every index.
    for k in [62usize, 63, 64, 70] {
        let clean = run_taint(&format!("clean_k{k}"), &gen_k_param_probe(k, false), true);
        assert_eq!(count_sink(&clean), 0, "k={k} pure_id must be clean");
        let bad = run_taint(&format!("bad_k{k}"), &gen_k_param_probe(k, true), true);
        assert_eq!(count_sink(&bad), 1, "k={k} mysink must report 1 violation");
    }
    Ok(())
}

#[test]
fn r6_r9_u1_taint_expr_without_soundness_and_controls() -> TestRes {
    let bad_direct = format!(
        "{BASE}
sqlQuery(q: Utf8String) -> Utf8String = q;
bad1(u: Utf8String with taint(#untrusted)) -> Utf8String = mysink(u without names);
bad2(u: Utf8String with taint(#untrusted)) -> Utf8String = sqlQuery(u without names);
bad3(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local w = wrap(mysink) without names;
    w(u)
}};
bad4(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local f = mysink without names;
    f(u)
}};
"
    );
    assert_eq!(
        count_sink(&run_taint("without_bad", &bad_direct, true)),
        4,
        "Expr::Without must preserve value taint, closure env, and sink aliases"
    );

    let clean_ctrl = format!(
        "{BASE}
ok1() -> Utf8String = mysink(\"clean\" without names);
ok2() -> Utf8String = {{
    local w = wrap(pure_id) without names;
    w(\"clean\")
}};
"
    );
    assert_eq!(
        count_sink(&run_taint("without_clean", &clean_ctrl, true)),
        0,
        "Expr::Without on clean values must stay clean"
    );
    Ok(())
}

#[test]
fn r6_r9_u4_zero_depth_and_wrap_chain_cutoffs() -> TestRes {
    // Wrap nesting depth 5, 8, 20 + clean control at depth 20.
    for depth in [5usize, 8, 20] {
        let build = |leaf: &str| {
            let mut expr = leaf.to_owned();
            for _ in 0..depth {
                expr = format!("wrap({expr})");
            }
            format!(
                "{BASE}
driver(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local w = {expr};
    w(u)
}};
"
            )
        };
        assert_eq!(
            count_sink(&run_taint(
                &format!("wrap_bad_{depth}"),
                &build("mysink"),
                true
            )),
            1,
            "wrap^{depth}(mysink)(u) must report 1 violation"
        );
        assert_eq!(
            count_sink(&run_taint(
                &format!("wrap_ok_{depth}"),
                &build("pure_id"),
                true
            )),
            0,
            "wrap^{depth}(pure_id)(u) must stay clean"
        );
    }

    // 12 chained locals: local w1 = wrap(mysink); ...; w12(u).
    let mut locals_bad = String::from(BASE);
    locals_bad.push_str("driver(u: Utf8String with taint(#untrusted)) -> Utf8String = {\n    local w0 = wrap(mysink);\n");
    for i in 1..12 {
        let _ = writeln!(locals_bad, "    local w{i} = wrap(w{});", i - 1);
    }
    locals_bad.push_str("    w11(u)\n};\n");
    assert_eq!(
        count_sink(&run_taint("local_wrap_12", &locals_bad, true)),
        1
    );

    // Interprocedural 12-hop return chain mkw0()..mkw11().
    let mut mkw = String::from(BASE);
    mkw.push_str("mkw0() -> ((Utf8String) -> Utf8String) = wrap(mysink);\n");
    for i in 1..12 {
        let _ = writeln!(
            mkw,
            "mkw{i}() -> ((Utf8String) -> Utf8String) = wrap(mkw{}());",
            i - 1
        );
    }
    mkw.push_str(
        "driver(u: Utf8String with taint(#untrusted)) -> Utf8String = { local w = mkw11(); w(u) };\n",
    );
    assert_eq!(count_sink(&run_taint("mkw_12", &mkw, true)), 1);
    Ok(())
}

#[test]
fn r6_r9_u4_zero_branch_cardinality_and_field_depth_cutoffs() -> TestRes {
    // 17-arm match with 16 distinct wrapper fns + final `_ -> wrap(mysink)`.
    let mut match17 = String::from(BASE);
    for i in 0..16 {
        let _ = writeln!(
            match17,
            "w_{i}(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = (x: Utf8String) -> g(x);"
        );
    }
    match17.push_str("bad(tag: int, u: Utf8String with taint(#untrusted)) -> Utf8String = {\n    local cb = match tag {\n");
    for i in 0..16 {
        let _ = writeln!(match17, "        {i} -> w_{i}(pure_id),");
    }
    match17.push_str("        _ -> wrap(mysink),\n    };\n    cb(u)\n};\n");
    assert_eq!(count_sink(&run_taint("match17", &match17, true)), 1);

    // 17-branch if/else chain.
    let mut if17 = String::from(BASE);
    if17.push_str(
        "bad(n: int, u: Utf8String with taint(#untrusted)) -> Utf8String = {\n    local w = ",
    );
    for i in 0..16 {
        let _ = write!(if17, "if n == {i} {{ wrap(pure_id) }} else {{ ");
    }
    if17.push_str("wrap(mysink)");
    for _ in 0..16 {
        if17.push_str(" }");
    }
    if17.push_str(";\n    w(u)\n};\n");
    assert_eq!(count_sink(&run_taint("if17", &if17, true)), 1);

    // Depth-18 nested structs + clean control.
    let gen_struct_depth = |leaf: &str| {
        let mut s = String::from(BASE);
        s.push_str("struct N0 { w: (Utf8String) -> Utf8String }\n");
        for i in 1..=17 {
            let _ = writeln!(s, "struct N{i} {{ c: N{} }}", i - 1);
        }
        let mut init = format!("N0(w: wrap({leaf}))");
        for i in 1..=17 {
            init = format!("N{i}(c: {init})");
        }
        let mut access = String::from("b");
        for _ in 0..17 {
            access.push_str(".c");
        }
        let _ = writeln!(
            s,
            "driver(u: Utf8String with taint(#untrusted)) -> Utf8String = {{\n    local b = {init};\n    ({access}.w)(u)\n}};"
        );
        s
    };
    assert_eq!(
        count_sink(&run_taint(
            "struct_depth_18_bad",
            &gen_struct_depth("mysink"),
            true
        )),
        1
    );
    assert_eq!(
        count_sink(&run_taint(
            "struct_depth_18_ok",
            &gen_struct_depth("pure_id"),
            true
        )),
        0
    );
    Ok(())
}

#[test]
fn r6_r9_u4_chained_struct_defaults_and_punned_hof_forwarding() -> TestRes {
    // Chained struct defaults g = (x)->f(x); h = (y)->g(y).
    let chain_src = format!(
        "{BASE}
struct Chain {{
    f: (Utf8String) -> Utf8String,
    g: (Utf8String) -> Utf8String = (x: Utf8String) -> f(x),
    h: (Utf8String) -> Utf8String = (y: Utf8String) -> g(y),
}}
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = (Chain(f: mysink).h)(u);
clean(u: Utf8String with taint(#untrusted)) -> Utf8String = (Chain(f: pure_id).h)(u);
"
    );
    assert_eq!(
        count_sink(&run_taint("chained_struct_defaults", &chain_src, true)),
        1
    );

    // Top-level punned value bind in collection HOF.
    let top_pun_hof = format!(
        "{BASE}
f: (Utf8String) -> Utf8String = wrap(mysink);
okf: (Utf8String) -> Utf8String = wrap(pure_id);
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = ([u].map(f:))[0];
clean(u: Utf8String with taint(#untrusted)) -> Utf8String = ([u].map(f: okf))[0];
"
    );
    assert_eq!(count_sink(&run_taint("top_pun_hof", &top_pun_hof, true)), 1);

    // 2nd-order HOF with punned local & punned top-level closure.
    let hof2_pun = format!(
        "{BASE}
top_h: (Utf8String) -> Utf8String = wrap(mysink);
bad_local(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local h = wrap(mysink);
    apply2(g: apply, h:, x: u)
}};
bad_top(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local h = top_h;
    apply2(g: apply, h:, x: u)
}};
clean_local(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local h = wrap(pure_id);
    apply2(g: apply, h:, x: u)
}};
"
    );
    assert_eq!(count_sink(&run_taint("hof2_pun", &hof2_pun, true)), 2);
    Ok(())
}

#[test]
fn r6_r9_u4_thunk_and_curried_returned_callables() -> TestRes {
    let cases = [
        (
            "force_thunk_bad",
            "force(t: () -> ((Utf8String) -> Utf8String), x: Utf8String) -> Utf8String = { local d = t(); d(x) };
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = force(() -> mysink, u);",
            1,
        ),
        (
            "force_thunk_clean",
            "force(t: () -> ((Utf8String) -> Utf8String), x: Utf8String) -> Utf8String = { local d = t(); d(x) };
ok(u: Utf8String with taint(#untrusted)) -> Utf8String = force(() -> pure_id, u);",
            0,
        ),
        (
            "force_named_thunk_bad",
            "force(t: () -> ((Utf8String) -> Utf8String), x: Utf8String) -> Utf8String = { local d = t(); d(x) };
thunk() -> ((Utf8String) -> Utf8String) = wrap(mysink);
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = force(thunk, u);",
            1,
        ),
        (
            "curry_bad",
            "curry(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> ((Utf8String) -> Utf8String)) = (a: Utf8String) -> (b: Utf8String) -> g(b);
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local c = curry(mysink); local d = c(\"x\"); d(u) };",
            1,
        ),
        (
            "curry_clean",
            "curry(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> ((Utf8String) -> Utf8String)) = (a: Utf8String) -> (b: Utf8String) -> g(b);
ok(u: Utf8String with taint(#untrusted)) -> Utf8String = { local c = curry(pure_id); local d = c(\"x\"); d(u) };",
            0,
        ),
        (
            "curry_apply_bad",
            "curry(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> ((Utf8String) -> Utf8String)) = (a: Utf8String) -> (b: Utf8String) -> g(b);
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local c = curry(mysink); apply(c(\"x\"), u) };",
            1,
        ),
        (
            "curry_apply_clean",
            "curry(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> ((Utf8String) -> Utf8String)) = (a: Utf8String) -> (b: Utf8String) -> g(b);
ok(u: Utf8String with taint(#untrusted)) -> Utf8String = { local c = curry(pure_id); apply(c(\"x\"), u) };",
            0,
        ),
        (
            "nested_fn_ret_bad",
            "outer(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = { inner(x: Utf8String) -> Utf8String = g(x); inner };
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local h = outer(mysink); h(u) };",
            1,
        ),
        (
            "inline_curried_lam_bad",
            "bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local f = (a: Utf8String) -> (b: Utf8String) -> mysink(b); local g = f(\"x\"); g(u) };",
            1,
        ),
        (
            "force_via_apply_bad",
            "force_apply(t: () -> ((Utf8String) -> Utf8String), x: Utf8String) -> Utf8String = { local d = t(); apply(d, x) };
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = force_apply(() -> mysink, u);",
            1,
        ),
        (
            "force_nested_lambda_bad",
            "make_forcer(t: () -> ((Utf8String) -> Utf8String)) -> ((Utf8String) -> Utf8String) = (x: Utf8String) -> { local d = t(); d(x) };
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = { local f = make_forcer(() -> mysink); f(u) };",
            1,
        ),
    ];
    for (name, body, expected) in cases {
        let src = format!("{BASE}\n{body}\n");
        let got = count_sink(&run_taint(name, &src, true));
        assert_eq!(got, expected, "case {name} expected {expected}, got {got}");
    }
    Ok(())
}

#[test]
fn r6_r9_u4_summary_api_and_omitted_default_outer_capture() -> TestRes {
    let api_src = r#"
struct Db { tag: Utf8String }
Db.query(a: Utf8String, q: Utf8String = a) -> Utf8String = q;
id_f(x: Utf8String) -> Utf8String = x;
@sanitizer
clean_f(x: Utf8String) -> Utf8String with taint(#clean) = x;
run_db(u: Utf8String with taint(#untrusted)) -> Utf8String = Db(tag: "t").query(u);
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source_with_config(
        FileId(0),
        api_src,
        &mut interner,
        CheckConfig::UNIFORM_BLOCKS,
    );
    assert!(parsed.errors.is_empty() && resolved.errors.is_empty());
    let tbl = analyze_unit_taint(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        None,
        &typed.effects,
        &interner,
    );
    let untrusted = tbl.lattice.singleton(TaintLabelId::UNTRUSTED);
    let id_def = resolved.decl_def(parsed.top_decls[2]).ok_or("id_f def")?;
    let mut cl_decl = parsed.top_decls[3];
    while let Some(zed_syntax::ast::Decl::Annotated { decl, .. }) = parsed.arena.decl(cl_decl) {
        cl_decl = *decl;
    }
    let cl_def = resolved.decl_def(cl_decl).ok_or("clean_f def")?;
    let id_sum = tbl.def_summary(id_def);
    let cl_sum = tbl.def_summary(cl_def);
    assert!(id_sum.param_flows_to_return(0) && !id_sum.param_flows_to_return(1));
    assert_eq!(id_sum.apply_to_args(&[untrusted]), untrusted);
    assert_eq!(cl_sum.apply_to_args(&[untrusted]), TaintSet::CLEAN);
    let mut lat = tbl.lattice.clone();
    let mut fs = FactSummary::empty();
    fs.taints.push(interner.intern("#untrusted"));
    assert_eq!(
        TaintSummary::from_fact_summary(&fs, &mut lat, &interner).value_taint,
        untrusted
    );

    // Outer-captured values flowing through omitted param default, HOF callback, and struct default.
    let outer_def_src = format!(
        "{BASE}
struct Sd {{ a: Utf8String, b: Utf8String = a }}
struct S3 {{ a: Utf8String, b: (Utf8String) -> Utf8String, c: (Utf8String) -> Utf8String = (x: Utf8String) -> b(x) }}
with_def(a: Utf8String, b: Utf8String = a) -> Utf8String = b;
mk_outer(u: Utf8String) -> (() -> Utf8String) = () -> with_def(u);
mk_hof(u: Utf8String) -> (() -> Utf8String) = () -> apply(pure_id, u);
mk_sd(u: Utf8String) -> (() -> Utf8String) = () -> Sd(a: u).b;
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local f1 = mk_outer(u);
    local f2 = mk_hof(u);
    local f3 = mk_sd(u);
    local r1 = mysink(f1());
    local r2 = mysink(f2());
    local r3 = mysink(f3());
    local r4 = (S3(b: mysink).c)(u);
    r1
}};
"
    );
    assert_eq!(
        count_sink(&run_taint("outer_defaults", &outer_def_src, false)),
        4
    );
    Ok(())
}

#[test]
fn r6_r9_u4_subst_env_record_with_if_match_and_curried_rec() -> TestRes {
    let hdr = format!(
        "{BASE}
wrap2(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = wrap(wrap(g));
curry_rec(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> {{ f: (Utf8String) -> Utf8String }}) =
    (a: Utf8String) -> ({{ f: (b: Utf8String) -> g(b) }});
struct SRec {{
    a: (Utf8String) -> Utf8String,
    b: {{ f: (Utf8String) -> Utf8String }} = {{ f: (x: Utf8String) -> a(x) }},
}}
konst(v: Utf8String) -> (() -> Utf8String) = () -> v;
"
    );
    let cases = [
        (
            "subst_rec_with_bad_a",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local w = wrap2(mysink); local r = { a: w, b: w }; local r2 = r with { b = pure_id }; (r2.a)(u) };",
            1,
        ),
        (
            "subst_rec_with_clean_b",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local w = wrap2(mysink); local r = { a: w, b: w }; local r2 = r with { b = pure_id }; (r2.b)(u) };",
            0,
        ),
        (
            "subst_if_merge",
            "f(c: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = { local m = if c { wrap(mysink) } else { wrap2(mysink) }; m(u) };",
            2,
        ),
        (
            "curry_rec_bad",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local cr0 = curry_rec(mysink); local cr = cr0(\"x\"); (cr.f)(u) };",
            1,
        ),
        (
            "srec_default_field_fn_bad",
            "f(u: Utf8String with taint(#untrusted)) -> Utf8String = { local sr = SRec(a: mysink); (sr.b.f)(u) };",
            1,
        ),
        (
            "konst_if_merge_bad",
            "f(c: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = { local k = konst(\"ok\"); local k2 = if c { k } else { konst(u) }; mysink(k2()) };",
            1,
        ),
        (
            "subst_match_merge",
            "f(c: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = { local w = wrap2(mysink); local chosen = match c { true -> w, false -> wrap(mysink) }; chosen(u) };",
            2,
        ),
    ];
    for (name, body, expected) in cases {
        let src = format!("{hdr}\n{body}\n");
        let tbl = run_taint(name, &src, true);
        let got = count_sink(&tbl);
        assert_eq!(
            got, expected,
            "case {name} expected {expected}, got {got}: {:?}",
            tbl.violations
        );
    }
    let merge_src = format!(
        "{BASE}
struct WBox {{ w: (Utf8String) -> Utf8String }}
konst(v: Utf8String) -> (() -> Utf8String) = () -> v;
test_merge(c: bool, u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local bx = if c {{ WBox(w: wrap(pure_id)) }} else {{ WBox(w: wrap(mysink)) }};
    local _bad1 = match bx {{ WBox(w: cb) -> cb(u) }};
    local k1 = konst(\"ok\");
    local k2 = if c {{ k1 }} else {{ konst(u) }};
    mysink(k2())
}};
"
    );
    assert_eq!(count_sink(&run_taint("merge_or_bind", &merge_src, true)), 2);
    Ok(())
}

#[test]
fn r6_r9_u4_chained_return_pflow_curry_and_three_hop_forwarding() -> TestRes {
    let src = format!(
        "{BASE}
id_fn(f: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = f;
get_f(r: {{ f: (Utf8String) -> Utf8String }}) -> ((Utf8String) -> Utf8String) = r.f;
curry(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> ((Utf8String) -> Utf8String)) =
    (a: Utf8String) -> (b: Utf8String) -> g(b);
force_arg(
    t: (Utf8String) -> ((Utf8String) -> Utf8String),
    a: Utf8String,
    x: Utf8String,
) -> Utf8String = {{ local d = t(a); d(x) }};
force_fn(
    t: ((Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String),
    f: (Utf8String) -> Utf8String,
    x: Utf8String,
) -> Utf8String = {{ local d = t(f); d(x) }};
force_rec(
    t: ({{ f: (Utf8String) -> Utf8String }}) -> ((Utf8String) -> Utf8String),
    r: {{ f: (Utf8String) -> Utf8String }},
    x: Utf8String,
) -> Utf8String = {{ local d = t(r); d(x) }};
force3(t: () -> (() -> ((Utf8String) -> Utf8String)), x: Utf8String) -> Utf8String = {{
    local a = t();
    local b = a();
    b(x)
}};
fwd_force3(t: () -> (() -> ((Utf8String) -> Utf8String)), x: Utf8String) -> Utf8String =
    force3(t, x);
driver(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local _b1 = force_arg(curry(mysink), \"x\", u);
    local _b2 = force_fn(wrap, mysink, u);
    local _b3 = force_fn(id_fn, wrap(mysink), u);
    local _b4 = force_rec(get_f, {{ f: wrap(mysink) }}, u);
    local _b5 = fwd_force3(() -> () -> mysink, u);
    _b5
}};
"
    );
    assert_eq!(count_sink(&run_taint("chain_pflow_3hop", &src, true)), 5);
    Ok(())
}

#[test]
fn r6_r9_u4_outer_slot_forwarding_fallback_and_three_level_closures() -> TestRes {
    let src = format!(
        "{BASE}
id_fn(f: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = f;
force(t: () -> ((Utf8String) -> Utf8String), x: Utf8String) -> Utf8String = {{ local d = t(); d(x) }};
make_applier(cb: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) =
    (x: Utf8String) -> apply(cb, x);
make_hof_forcer(t: () -> ((Utf8String) -> Utf8String)) -> ((Utf8String) -> Utf8String) =
    (x: Utf8String) -> force(t, x);
pun_wrap(f: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = apply(f:, x:);
pun_rec_wrap(r: {{ f: (Utf8String) -> Utf8String }}, x: Utf8String) -> Utf8String = {{
    local f = r.f;
    apply(f:, x:)
}};
run_map_pun(cb: (Utf8String) -> Utf8String, u: Utf8String) -> Utf8String = ([u].map(cb:))[0];
call_id(f: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = {{
    local d = id_fn(f);
    d(x)
}};
make_outer_id(f: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) =
    (x: Utf8String) -> {{
        local d = id_fn(f);
        d(x)
    }};
l3_curry(t: () -> ((Utf8String) -> Utf8String)) -> ((Utf8String) -> ((Utf8String) -> Utf8String)) =
    (a: Utf8String) -> (b: Utf8String) -> {{ local d = t(); d(b) }};
l3_lift(t: () -> ((Utf8String) -> Utf8String), u: Utf8String) -> Utf8String = {{
    local inner = (x: Utf8String) -> {{ local d = t(); d(x) }};
    inner(u)
}};
l3_mid(t: () -> ((Utf8String) -> Utf8String)) -> ((Utf8String) -> Utf8String) = (a: Utf8String) -> {{
    local inner = (x: Utf8String) -> {{ local d = t(); d(x) }};
    inner(a)
}};
driver(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local f1 = make_applier(mysink);
    local _b1 = f1(u);
    local f2 = make_hof_forcer(() -> mysink);
    local _b2 = f2(u);
    local _b3 = pun_wrap(mysink, u);
    local _b4 = pun_rec_wrap({{ f: mysink }}, u);
    local _b5 = run_map_pun(mysink, u);
    local _b6 = call_id(mysink, u);
    local f7 = make_outer_id(mysink);
    local _b7 = f7(u);
    local f8a = l3_curry(() -> mysink);
    local f8b = f8a(\"a\");
    local _b8 = f8b(u);
    local _b9 = l3_lift(() -> mysink, u);
    local f10 = l3_mid(() -> mysink);
    local _b10 = f10(u);
    _b10
}};
"
    );
    assert_eq!(
        count_sink(&run_taint("outer_fwd_fallback_l3", &src, true)),
        10
    );
    Ok(())
}

#[test]
fn r6_r9_u4_array_dispatch_or_pattern_merge_and_nested_outer_val() -> TestRes {
    let arr_src = format!(
        "{BASE}
wrap2(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = wrap(wrap(g));
struct PairFn {{ tag: int, a: (Utf8String) -> Utf8String, b: (Utf8String) -> Utf8String }}
call_arr(f: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String =
    (([f].map((h: (Utf8String) -> Utf8String) -> h))[0])(x);
make_outer_arr(f: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) =
    (x: Utf8String) -> {{
        local a = [f].map((h: (Utf8String) -> Utf8String) -> h);
        (a[0])(x)
    }};
l1_val(v: Utf8String) -> ((Utf8String) -> Utf8String) = {{
    f(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = (x: Utf8String) -> g(v);
    (a: Utf8String) -> {{ local h = f(mysink); h(a) }}
}};
pass_branch(
    c: bool,
    f: (Utf8String) -> Utf8String,
    g: (Utf8String) -> Utf8String,
    x: Utf8String,
) -> Utf8String = apply(if c {{ f }} else {{ g }}, x);
driver(c: bool, c2: bool, tag: int, u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local _b1 = call_arr(mysink, u);
    local fa = make_outer_arr(mysink);
    local _b2 = fa(u);
    local fv = l1_val(u);
    local _b3 = fv(\"ok\");
    local _b4 = pass_branch(c, pure_id, mysink, u);
    local w = wrap(mysink);
    local m = if c {{ w }} else {{ wrap2(mysink) }};
    local m2 = if c2 {{ m }} else {{ w }};
    local _b5 = m2(u);
    local pf = PairFn(tag:, a: wrap(pure_id), b: wrap(mysink));
    local _b6 = match pf {{ (PairFn(tag: 0, a: cb) | PairFn(tag: 1, b: cb)) -> cb(u), _ -> \"\" }};
    local _ok = match pf {{ (PairFn(tag: 0, a: cb) | PairFn(tag: 1, a: cb)) -> cb(u), _ -> \"\" }};
    _b6
}};
"
    );
    let tbl = run_taint("arr_or_l1_merge", &arr_src, true);
    assert_eq!(
        count_sink(&tbl),
        5,
        "expected 5 sink violations, got {:?}",
        tbl.violations
    );
    assert_eq!(
        tbl.violations.len(),
        6,
        "expected 6 total violations (5 sink + 1 l1_val param sink), got {:?}",
        tbl.violations
    );
    Ok(())
}

#[test]
fn r6_r9_u4_dispatch_visit_key_flows_ret() -> TestRes {
    let flows_ret_src = format!(
        "{BASE}
pass_taint(x: Utf8String) -> Utf8String = x;
two_cbs_order(
    f: (Utf8String) -> Utf8String,
    g: (Utf8String) -> Utf8String,
    x: Utf8String,
) -> Utf8String = {{
    local r = g(x);
    local _discard = f(x);
    r
}};
fwd_same_cb(cb: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String =
    two_cbs_order(cb, cb, x);
driver_bad_target(u: Utf8String with taint(#untrusted)) -> Utf8String =
    mysink(fwd_same_cb(pass_taint, u));
driver_bad_outer(u: Utf8String with taint(#untrusted)) -> Utf8String =
    mysink(fwd_same_cb(wrap(pass_taint), u));
driver_clean() -> Utf8String =
    mysink(fwd_same_cb(pass_taint, \"ok\"));
"
    );
    let tbl_fr = run_taint("dispatch_flows_ret", &flows_ret_src, true);
    assert_eq!(
        count_sink(&tbl_fr),
        2,
        "expected 2 sink violations (Target + OuterCalls flows_ret), got {:?}",
        tbl_fr.violations
    );
    Ok(())
}

#[test]
fn r6_r9_u4_dispatch_visit_key_src_path() -> TestRes {
    let src_path_src = format!(
        "{BASE}
struct FnBox {{
    clean_f: (Utf8String) -> Utf8String,
    sink_f: (Utf8String) -> Utf8String,
}}
run_two_ap(
    ap: ((Utf8String) -> Utf8String, Utf8String) -> Utf8String,
    f: (Utf8String) -> Utf8String,
    g: (Utf8String) -> Utf8String,
    x: Utf8String,
) -> Utf8String = {{
    local _1 = ap(g, x);
    ap(f, x)
}};
invoke_runner(
    runner: (
        ((Utf8String) -> Utf8String, Utf8String) -> Utf8String,
        (Utf8String) -> Utf8String,
        (Utf8String) -> Utf8String,
        Utf8String,
    ) -> Utf8String,
    ap: ((Utf8String) -> Utf8String, Utf8String) -> Utf8String,
    f: (Utf8String) -> Utf8String,
    g: (Utf8String) -> Utf8String,
    x: Utf8String,
) -> Utf8String = runner(ap, f, g, x);
dispatch_box(h: FnBox, x: Utf8String) -> Utf8String =
    invoke_runner(run_two_ap, apply, h.clean_f, h.sink_f, x);
driver_bad(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local b = FnBox(clean_f: pure_id, sink_f: mysink);
    dispatch_box(b, u)
}};
driver_clean(u: Utf8String with taint(#untrusted)) -> Utf8String = {{
    local b = FnBox(clean_f: pure_id, sink_f: pure_id);
    dispatch_box(b, u)
}};
"
    );
    let tbl_sp = run_taint("dispatch_src_path", &src_path_src, true);
    assert_eq!(
        count_sink(&tbl_sp),
        1,
        "expected 1 sink violation on h.sink_f, got {:?}",
        tbl_sp.violations
    );
    Ok(())
}

#[test]
fn r6_r9_u4_dispatch_visit_key_high_param_mask_exact() -> TestRes {
    let mut params = Vec::new();
    let mut args_bad = Vec::new();
    let mut args_clean = Vec::new();
    params.push("ap: ((Utf8String) -> Utf8String, Utf8String) -> Utf8String".to_string());
    args_bad.push("apply".to_string());
    args_clean.push("apply".to_string());
    for i in 1..=63 {
        params.push(format!("p{i}: int"));
        args_bad.push("0".to_string());
        args_clean.push("0".to_string());
    }
    params.push("f64: (Utf8String) -> Utf8String".to_string());
    params.push("f65: (Utf8String) -> Utf8String".to_string());
    params.push("x: Utf8String".to_string());
    args_bad.push("pure_id".to_string());
    args_bad.push("mysink".to_string());
    args_bad.push("u".to_string());
    args_clean.push("pure_id".to_string());
    args_clean.push("pure_id".to_string());
    args_clean.push("u".to_string());
    let hi_src = format!(
        "{BASE}
hi_hof({params}) -> Utf8String = {{
    local _1 = ap(f64, x);
    ap(f65, x)
}};
fwd_hi({params}) -> Utf8String = hi_hof(ap, {fwd_nums}, f64, f65, x);
driver_bad(u: Utf8String with taint(#untrusted)) -> Utf8String = fwd_hi({bad});
driver_clean(u: Utf8String with taint(#untrusted)) -> Utf8String = fwd_hi({clean});
",
        params = params.join(", "),
        fwd_nums = (1..=63)
            .map(|i| format!("p{i}"))
            .collect::<Vec<_>>()
            .join(", "),
        bad = args_bad.join(", "),
        clean = args_clean.join(", "),
    );
    let tbl_hi = run_taint("dispatch_high_param_mask", &hi_src, true);
    assert_eq!(
        count_sink(&tbl_hi),
        1,
        "expected 1 sink violation on f65 (bit 65 != bit 64), got {:?}",
        tbl_hi.violations
    );
    Ok(())
}
