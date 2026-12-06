//! Adversarial regressions for `@erased` purity/visibility (`erased/*`) and
//! `@diagnostic`/`callLocation` erasure (`obligations/call_loc*`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::erased::{E_ERASED_IMPURE_EXPR, E_ERASED_RUNTIME_READ, check_unit_erased};
use zed_check::obligations::{
    CheckBuildPolicy, E_CALL_LOCATION_ESCAPE, check_unit_obligations,
    semantic_ast_digest_erasing_call_location,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

fn parse_erased(src: &str) -> zed_check::erased::ErasedUnitReport {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}\nsrc:\n{src}",
        parsed.errors
    );
    check_unit_erased(&parsed.arena, &parsed.top_decls, &interner)
}

fn parse_obligations(src: &str) -> zed_check::obligations::ObligationsReport {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}\nsrc:\n{src}",
        parsed.errors
    );
    check_unit_obligations(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        Some(src),
        CheckBuildPolicy::DEFAULT,
    )
}

fn digest_of(src: &str) -> zed_hash::Digest {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}\nsrc:\n{src}",
        parsed.errors
    );
    semantic_ast_digest_erasing_call_location(&parsed.arena, &parsed.top_decls, &interner)
}

#[test]
fn erased_ufcs_capture_arrow_structs_defaults_builtins_and_sibling_erased() -> TestRes {
    let hdr = r#"
impure_helper() -> int = { out <- 1; 0 };
impure_io(x: int) -> int = { out <- x; x };
pure_helper() -> int = 1;
pure_id(x: int) -> int = x;
call_it(f: () -> int) -> int = f();

struct FnBox { cb: () -> int, val: int = 0 }
struct TwoCb { a: () -> int, b: () -> int }
struct DiamondBox { x: FnBox, y: FnBox }
struct OuterBox { inner: FnBox }
type BoxAlias = FnBox;
type BoxArrAlias = [FnBox];
type BoxTupAlias = (int, FnBox);
type BoxRecAlias = { b: FnBox };
type BoxWrapAlias = Wrap(FnBox);
type BoxDiffAlias = int \ FnBox;
type BoxAtomAlias = #tag(FnBox);
struct PureData { x: int = 1 }

FnBox.read_pure_val() -> int = { @erased local g = pure_id(this.val); this.val };

struct Cfg { v: int = print(1) }
struct Cfg2 { v: int = print(1), k: int = 0 }
type CfgAlias = Cfg2;
struct CfgHelper { v: int = impure_helper() }
struct OuterCfg { c: Cfg = Cfg() }
struct OuterCfgEmpty { c: Cfg = {} }

run_box(b: FnBox) -> int = (b.cb)();
run_outer(o: OuterBox) -> int = (o.inner.cb)();
make_cfg() -> Cfg = Cfg();
make_cfg_ok() -> Cfg = Cfg(v: 1);
make_cfg_rec() -> Cfg2 = { local c: Cfg2 = { k: 5 }; c };
make_cfg_ret() -> Cfg2 = { k: 5 };
make_cfg_ret_blk() -> Cfg2 = { local a = 1; { k: 5 } };
make_cfg_alias_ret() -> CfgAlias = { k: 5 };
make_cfg_empty() -> Cfg = { local c: Cfg = {}; c };
make_cfg_if(b: bool) -> Cfg = if b { {} } else { Cfg(v: 1) };
make_cfg_match(n: int) -> Cfg = match n { 0 -> {}, _ -> Cfg(v: 1) };
make_cfg_else(x: int) -> Cfg = Cfg(v: 1) else #err -> {};
make_cfg_annot() -> Cfg = (@pure {});
make_cfg_early(b: bool) -> Cfg = { if b { return {}; }; Cfg(v: 1) };
make_cfg_rec_ok() -> Cfg2 = { v: 1, k: 5 };
make_cfg_if_ok(b: bool) -> Cfg2 = if b { { v: 1, k: 5 } } else { { v: 2, k: 6 } };
make_cfg_early_ok(b: bool) -> Cfg2 = { if b { return { v: 1, k: 5 }; }; { v: 2, k: 6 } };
top_cfg_empty: Cfg = {};
opaque_box() -> FnBox = FnBox(cb: pure_helper, val: 0);
"#;

    let impure_cases = [
        (
            "ufcs_local_impure_closure",
            "f() -> int = { local cb = impure_io; local w = () -> 1.cb(); @erased local g = w(); 0 };",
        ),
        (
            "ufcs_param_fn_closure",
            "f(cb: int -> int) -> int = { local w = () -> 1.cb(); @erased local g = w(); 0 };",
        ),
        (
            "ufcs_param_fn_nested",
            "f(cb: int -> int) -> int = { w() -> int = 1.cb(); @erased local g = w(); 0 };",
        ),
        (
            "ufcs_local_impure_nested",
            "f() -> int = { local cb = impure_io; w() -> int = 1.cb(); @erased local g = w(); 0 };",
        ),
        (
            "arrow_struct_param_to_hof",
            "f(b: FnBox) -> int = { @erased local g = run_box(b); 0 };",
        ),
        (
            "arrow_struct_nested_param_to_hof",
            "f(o: OuterBox) -> int = { @erased local g = run_outer(o); 0 };",
        ),
        (
            "arrow_struct_alias_param_to_hof",
            "f(b: BoxAlias) -> int = { @erased local g = run_box(b); 0 };",
        ),
        (
            "arrow_struct_compound_aliases_to_hof",
            "f(a: BoxArrAlias, t: BoxTupAlias, r: BoxRecAlias, w: BoxWrapAlias, d: BoxDiffAlias, m: BoxAtomAlias, tc: TwoCb, dm: DiamondBox) -> int = { @erased local g = pure_id(a) + pure_id(t) + pure_id(r) + pure_id(w) + pure_id(d) + pure_id(m) + pure_id(tc) + pure_id(dm); 0 };",
        ),
        (
            "arrow_inline_atom_diff_apply_params_to_hof",
            "f(a: #tag(() -> int), d: int \\ (() -> int), b: BoxAlias(int)) -> int = { @erased local g = pure_id(a) + pure_id(d) + pure_id(b); 0 };",
        ),
        (
            "arrow_struct_field_direct_call",
            "f(b: FnBox) -> int = { @erased local g = (b.cb)(); 0 };",
        ),
        (
            "arrow_struct_field_to_hof",
            "f(b: FnBox) -> int = { @erased local g = call_it(b.cb); 0 };",
        ),
        (
            "arrow_struct_typed_opaque_local",
            "f() -> int = { local b: FnBox = opaque_box(); @erased local g = run_box(b); 0 };",
        ),
        (
            "struct_default_direct_ctor",
            "f() -> int = { @erased local g = Cfg(); 0 };",
        ),
        (
            "struct_default_partial_override_still_impure",
            "f() -> int = { @erased local g = Cfg2(k: 5); 0 };",
        ),
        (
            "struct_default_indirect_helper",
            "f() -> int = { @erased local g = make_cfg(); 0 };",
        ),
        (
            "struct_default_impure_helper",
            "f() -> int = { @erased local g = CfgHelper(); 0 };",
        ),
        (
            "struct_default_transitive_nested_struct",
            "f() -> int = { @erased local g = OuterCfg(); 0 };",
        ),
        (
            "struct_default_lambda_ctor",
            "f() -> int = { local mk = () -> Cfg(); @erased local g = mk(); 0 };",
        ),
        (
            "struct_default_record_omitted",
            "f() -> int = { @erased local g: Cfg2 = { k: 5 }; 0 };",
        ),
        (
            "struct_default_empty_braces_omitted",
            "f() -> int = { @erased local g: Cfg = {}; 0 };",
        ),
        (
            "struct_default_helper_typed_record",
            "f() -> int = { @erased local g = make_cfg_rec(); 0 };",
        ),
        (
            "struct_default_helper_return_record",
            "f() -> int = { @erased local g = make_cfg_ret(); 0 };",
        ),
        (
            "struct_default_helper_return_block_record",
            "f() -> int = { @erased local g = make_cfg_ret_blk(); 0 };",
        ),
        (
            "struct_default_helper_alias_return_record",
            "f() -> int = { @erased local g = make_cfg_alias_ret(); 0 };",
        ),
        (
            "struct_default_helper_empty_braces",
            "f() -> int = { @erased local g = make_cfg_empty(); 0 };",
        ),
        (
            "struct_default_erased_fn_empty_braces",
            "@erased mk_empty() -> Cfg = {};",
        ),
        (
            "struct_default_nested_erased_fn_empty_braces",
            "f() -> int = { @erased mk() -> Cfg = {}; 0 };",
        ),
        (
            "struct_default_outer_struct_empty_braces",
            "f() -> int = { @erased local g = OuterCfgEmpty(); 0 };",
        ),
        (
            "struct_default_top_bind_empty_braces",
            "f() -> int = { @erased local g = top_cfg_empty; 0 };",
        ),
        (
            "struct_default_erased_field_empty_braces",
            "@erased(g) struct BadErasedField { g: Cfg = {} }",
        ),
        (
            "struct_default_param_default_empty_braces",
            "with_def(c: Cfg = {}) -> int = 0; f() -> int = { @erased local g = with_def(); 0 };",
        ),
        (
            "struct_default_nested_helper_record",
            "f() -> int = { helper() -> Cfg2 = { k: 5 }; @erased local g = helper(); 0 };",
        ),
        (
            "struct_default_initial_typed_empty_braces",
            "mk_loop() -> int = loop { initial c: Cfg = {}; break; }; f() -> int = { @erased local g = mk_loop(); 0 };",
        ),
        (
            "struct_default_erased_block_tail_empty",
            "@erased mk_blk() -> Cfg = { local x = 1; {} };",
        ),
        (
            "struct_default_erased_block_tail_record",
            "@erased mk_blk2() -> Cfg2 = { local x = 1; { k: 5 } };",
        ),
        (
            "struct_default_erased_local_block_record",
            "f() -> int = { @erased local c: Cfg2 = { local x = 1; { k: 5 } }; 0 };",
        ),
        (
            "struct_default_erased_if_empty",
            "@erased mk_if(b: bool) -> Cfg = if b { {} } else { Cfg(v: 1) };",
        ),
        (
            "struct_default_erased_match_empty",
            "@erased mk_m(n: int) -> Cfg = match n { 0 -> {}, _ -> Cfg(v: 1) };",
        ),
        (
            "struct_default_erased_else_empty",
            "@erased mk_e() -> Cfg = Cfg(v: 1) else #err -> {};",
        ),
        (
            "struct_default_helper_if_empty",
            "f(b: bool) -> int = { @erased local g = make_cfg_if(b); 0 };",
        ),
        (
            "struct_default_helper_match_empty",
            "f(n: int) -> int = { @erased local g = make_cfg_match(n); 0 };",
        ),
        (
            "struct_default_helper_else_empty",
            "f(x: int) -> int = { @erased local g = make_cfg_else(x); 0 };",
        ),
        (
            "struct_default_helper_annot_empty",
            "f() -> int = { @erased local g = make_cfg_annot(); 0 };",
        ),
        (
            "struct_default_erased_param_default_empty",
            "@erased with_def_e(c: Cfg = {}) -> int = 0;",
        ),
        (
            "struct_default_nested_erased_param_default_empty",
            "f() -> int = { @erased with_def_n(c: Cfg = {}) -> int = 0; 0 };",
        ),
        (
            "struct_default_erased_loop_initial_empty",
            "@erased f() -> int = loop { initial c: Cfg = {}; break; };",
        ),
        (
            "struct_default_erased_early_return_empty",
            "@erased f(b: bool) -> Cfg = { if b { return {}; }; Cfg(v: 1) };",
        ),
        (
            "struct_default_nested_erased_early_return_empty",
            "f(b: bool) -> int = { @erased g() -> Cfg = { if b { return {}; }; Cfg(v: 1) }; 0 };",
        ),
        (
            "struct_default_helper_early_return_empty",
            "f(b: bool) -> int = { @erased local g = make_cfg_early(b); 0 };",
        ),
        (
            "builtin_readLine",
            "f() -> int = { @erased local g = readLine(); 0 };",
        ),
        (
            "builtin_sleep",
            "f() -> int = { @erased local g = sleep(1); 0 };",
        ),
        (
            "builtin_osSpawn",
            "f() -> int = { @erased local g = osSpawn([\"ls\"]); 0 };",
        ),
        (
            "builtin_osWrite",
            "f() -> int = { @erased local g = osWrite(\"x\"); 0 };",
        ),
        (
            "builtin_osEntropy",
            "f() -> int = { @erased local g = osEntropy(); 0 };",
        ),
        (
            "builtin_osMonotonicTime",
            "f() -> int = { @erased local g = osMonotonicTime(); 0 };",
        ),
    ];

    for (label, case_src) in impure_cases {
        let rep = parse_erased(&format!("{hdr}\n{case_src}\n"));
        assert!(
            rep.refusals
                .iter()
                .any(|r| r.code() == E_ERASED_IMPURE_EXPR),
            "erased purity case `{label}` MUST emit E_ERASED_IMPURE_EXPR, got {:?}",
            rep.refusals
        );
    }

    // Non-erased sibling field default reading `@erased` sibling field MUST fail closed.
    let bad_sibling = r#"
@erased(ghost)
struct BadSibling {
    ghost: int = 1,
    val: int = ghost + 1,
}
"#;
    let rep_sib = parse_erased(bad_sibling);
    assert_eq!(
        rep_sib
            .refusals
            .iter()
            .filter(|r| r.code() == E_ERASED_RUNTIME_READ)
            .count(),
        1,
        "non-erased sibling default reading @erased field MUST emit E_ERASED_RUNTIME_READ, got {:?}",
        rep_sib.refusals
    );

    // Positive controls (ZERO false positives!).
    let ok_src = format!(
        r#"{hdr}
@erased(g1, g2)
struct GoodSibling {{
    g1: int = 1,
    g2: int = g1 + 1,
    val: int = 0,
}}

@erased ok_erased_blk_if_ret_def(b: bool, c: Cfg2 = {{ v: 1, k: 2 }}) -> Cfg2 = {{
    local x = loop {{ initial y: Cfg2 = {{ v: 1, k: 3 }}; break; }};
    if b {{ return {{ v: 1, k: 4 }}; }};
    if b {{ {{ v: 1, k: 5 }} }} else {{ {{ v: 2, k: 6 }} }}
}};

ok_controls(d: PureData, b: FnBox, len: int) -> int = {{
    local c = Cfg();
    local pb = FnBox(cb: pure_helper, val: 1);
    local w_len = () -> [1, 2].len();
    @erased local e1 = Cfg(v: 1);
    @erased local e2 = Cfg(1);
    @erased local e3 = make_cfg_ok();
    @erased local e4 = pure_id(c);
    @erased local e5 = pure_id(d);
    @erased local e6 = pure_id(b.val);
    @erased local e7 = run_box(pb);
    @erased local e8 = w_len();
    @erased local e9 = make_cfg_rec_ok();
    @erased local e10: Cfg2 = {{ v: 1, k: 5 }};
    @erased local e11 = make_cfg_if_ok(true);
    @erased local e12 = make_cfg_early_ok(false);
    @erased local e13 = ok_erased_blk_if_ret_def(false);
    @erased local e14 = Cfg2(1);
    @erased local e15 = Cfg2(k: 5, 1);
    len
}};
"#
    );
    let rep_ok = parse_erased(&ok_src);
    assert!(
        rep_ok.is_ok(),
        "erased purity positive controls MUST pass with 0 refusals, got {:?}",
        rep_ok.refusals
    );
    Ok(())
}

#[test]
fn call_loc_nested_capture_control_flow_and_indirect_diag_effects() -> TestRes {
    // 1. Multi-level nested `@diagnostic` capture (`outer` -> `inner` -> `loc`, 3 & 4 levels).
    let nested_bad_cases = [
        (
            "nested_3_level_plain_inner",
            r#"
f(loc: int = callLocation) -> int = {
    @diagnostic
    outer() -> int = {
        inner() -> int = loc;
        inner()
    };
    outer()
};
"#,
        ),
        (
            "nested_4_level_plain_chain",
            r#"
f(loc: int = callLocation) -> int = {
    @diagnostic
    outer() -> int = {
        mid() -> int = {
            inner() -> int = loc;
            inner()
        };
        mid()
    };
    outer()
};
"#,
        ),
        (
            "nested_inner_diag_call_loc",
            r#"
f() -> int = {
    @diagnostic
    outer() -> int = {
        @diagnostic
        inner() -> int = callLocation;
        inner()
    };
    outer()
};
"#,
        ),
    ];
    for (label, src) in nested_bad_cases {
        let rep = parse_obligations(src);
        assert!(
            rep.diagnostics
                .iter()
                .any(|d| d.code.0 == E_CALL_LOCATION_ESCAPE),
            "nested capture case `{label}` MUST emit E_CALL_LOCATION_ESCAPE, got {:?}",
            rep.call_location_violations
        );
    }

    // 2. Control flow (`return`/`break`) + ALL indirect effect vectors in `@diagnostic`/`@log`/diag args.
    let hdr = r#"
write_out(p: int) -> int = { out <- p; p };
wo = write_out;
p_alias = println;
lam_top = (v: int) -> { out <- v; v };
call_it(g: () -> int) -> int = g();
@diagnostic
my_diag(pos: int) -> int = pos;
"#;
    let effect_cases = [
        (
            "log_early_return",
            "f() -> int = { @log { return 1; }; 0 };",
        ),
        (
            "trace_early_return",
            "f() -> int = { trace({ return 1; 0 }); 0 };",
        ),
        (
            "diag_arg_early_return",
            "f() -> int = { my_diag({ return 1; 0 }); 0 };",
        ),
        (
            "log_escaping_break",
            "f() -> int = loop { @log { break; }; break; };",
        ),
        (
            "diag_fn_println",
            "@diagnostic bad_p(x: int) -> int = { println(x); x };",
        ),
        (
            "diag_fn_readLine",
            "@diagnostic bad_r() -> int = { readLine(); 0 };",
        ),
        (
            "diag_fn_sleep",
            "@diagnostic bad_s() -> int = { sleep(1); 0 };",
        ),
        ("log_println", "f() -> int = { @log println(1); 0 };"),
        (
            "diag_arg_println",
            "f() -> int = { my_diag(println(1)); 0 };",
        ),
        (
            "diag_arg_ufcs_println",
            "f() -> int = { my_diag(1.println()); 0 };",
        ),
        (
            "diag_arg_infix_println",
            "f() -> int = { my_diag(1 ~println~ 2); 0 };",
        ),
        (
            "top_alias_in_diag_fn",
            "@diagnostic bad_wo(x: int) -> int = wo(x);",
        ),
        (
            "top_alias_in_diag_arg",
            "f() -> int = { my_diag(wo(1)); 0 };",
        ),
        (
            "top_builtin_alias_in_log",
            "f() -> int = { @log p_alias(1); 0 };",
        ),
        (
            "top_lambda_in_diag_arg",
            "f() -> int = { my_diag(lam_top(1)); 0 };",
        ),
        (
            "local_alias_in_diag_arg",
            "f() -> int = { local h = write_out; my_diag(h(1)); 0 };",
        ),
        (
            "local_alias_in_log",
            "f() -> int = { local h = write_out; @log h(1); 0 };",
        ),
        (
            "local_alias_in_nested_diag",
            "f() -> int = { local h = write_out; @diagnostic w() -> int = h(1); w(); 0 };",
        ),
        (
            "param_cb_in_diag_fn",
            "@diagnostic bad_cb(cb: int -> int, x: int) -> int = cb(x);",
        ),
        (
            "param_cb_in_diag_arg",
            "f(cb: int -> int) -> int = { my_diag(cb(1)); 0 };",
        ),
        (
            "param_cb_in_log",
            "f(cb: int -> int) -> int = { @log cb(1); 0 };",
        ),
        (
            "iife_effect_in_diag_arg",
            "f() -> int = { my_diag((() -> { out <- 1; 0 })()); 0 };",
        ),
        (
            "indirect_callee_in_diag_arg",
            "f(get_fn: () -> (int -> int)) -> int = { my_diag((get_fn())(1)); 0 };",
        ),
        (
            "local_impure_lambda_in_diag_arg",
            "f() -> int = { local l = (v: int) -> { out <- v; v }; my_diag(l(1)); 0 };",
        ),
        (
            "hof_call_it_write_out",
            "f() -> int = { my_diag(call_it(write_out)); 0 };",
        ),
        (
            "hof_map_write_out",
            "f() -> int = { my_diag([1].map(write_out)); 0 };",
        ),
        (
            "hof_map_param_cb",
            "f(cb: int -> int) -> int = { my_diag([1].map(cb)); 0 };",
        ),
        (
            "hof_map_impure_lambda",
            "f() -> int = { my_diag([1].map((v: int) -> { out <- v; v })); 0 };",
        ),
        (
            "hof_free_map_write_out_and_punned",
            "f() -> int = { my_diag(map([1], write_out)); my_diag(map([1], write_out:)); 0 };",
        ),
        (
            "diag_fn_free_map_param_cb",
            "@diagnostic bad_map(xs: [int], cb: (int) -> int) -> int = { map(xs, cb); 0 };",
        ),
    ];
    for (label, case_src) in effect_cases {
        let rep = parse_obligations(&format!("{hdr}\n{case_src}\n"));
        assert!(
            rep.diagnostics
                .iter()
                .any(|d| d.code.0 == E_CALL_LOCATION_ESCAPE),
            "diagnostic effect case `{label}` MUST emit E_CALL_LOCATION_ESCAPE, got {:?}",
            rep.call_location_violations
        );
    }

    // 3. Semantic AST digest MUST NOT erase control-flow, indirect-effect, direct-effect arg, or top-level decl pairs!
    let digest_distinct_pairs = [
        (
            "log_return_not_erased",
            format!("{hdr}f(x: int) -> int = {{ @log {{ return 1; }}; x }};\n"),
            format!("{hdr}f(x: int) -> int = {{ @log {{ return 2; }}; x }};\n"),
        ),
        (
            "trace_return_not_erased",
            format!("{hdr}f(x: int) -> int = {{ trace({{ return 1; 0 }}); x }};\n"),
            format!("{hdr}f(x: int) -> int = {{ trace({{ return 2; 0 }}); x }};\n"),
        ),
        (
            "log_break_not_erased",
            format!("{hdr}f(x: int) -> int = loop {{ @log {{ break; }}; x }};\n"),
            format!("{hdr}f(x: int) -> int = loop {{ x }};\n"),
        ),
        (
            "stmt_direct_effect_arg",
            format!("{hdr}f(x: int) -> int = {{ my_diag({{ out <- 1; 0 }}); x }};\n"),
            format!("{hdr}f(x: int) -> int = {{ my_diag({{ out <- 2; 0 }}); x }};\n"),
        ),
        (
            "println_not_erased",
            format!("{hdr}f(x: int) -> int = {{ my_diag(println(1)); x }};\n"),
            format!("{hdr}f(x: int) -> int = {{ my_diag(println(2)); x }};\n"),
        ),
        (
            "top_alias_not_erased",
            format!("{hdr}f(x: int) -> int = {{ my_diag(wo(1)); x }};\n"),
            format!("{hdr}f(x: int) -> int = {{ my_diag(wo(2)); x }};\n"),
        ),
        (
            "local_alias_not_erased",
            format!("{hdr}f(x: int) -> int = {{ local h = write_out; my_diag(h(1)); x }};\n"),
            format!("{hdr}f(x: int) -> int = {{ local h = write_out; my_diag(h(2)); x }};\n"),
        ),
        (
            "param_cb_not_erased",
            format!("{hdr}f(cb: int -> int, x: int) -> int = {{ my_diag(cb(1)); x }};\n"),
            format!("{hdr}f(cb: int -> int, x: int) -> int = {{ my_diag(cb(2)); x }};\n"),
        ),
        (
            "iife_not_erased",
            format!("{hdr}f(x: int) -> int = {{ my_diag((() -> {{ out <- 1; 0 }})()); x }};\n"),
            format!("{hdr}f(x: int) -> int = {{ my_diag((() -> {{ out <- 2; 0 }})()); x }};\n"),
        ),
        (
            "local_impure_lambda_not_erased",
            format!(
                "{hdr}f(x: int) -> int = {{ local l = (v: int) -> {{ out <- v; v }}; my_diag(l(1)); x }};\n"
            ),
            format!(
                "{hdr}f(x: int) -> int = {{ local l = (v: int) -> {{ out <- v; v }}; my_diag(l(2)); x }};\n"
            ),
        ),
        (
            "hof_call_it_not_erased",
            format!("{hdr}f(x: int) -> int = {{ my_diag(call_it(write_out)); x }};\n"),
            format!("{hdr}f(x: int) -> int = {{ x }};\n"),
        ),
        (
            "hof_map_write_out_not_erased",
            format!("{hdr}f(x: int) -> int = {{ my_diag([1].map(write_out)); x }};\n"),
            format!("{hdr}f(x: int) -> int = {{ my_diag([2].map(write_out)); x }};\n"),
        ),
        (
            "hof_map_impure_lambda_not_erased",
            format!(
                "{hdr}f(x: int) -> int = {{ my_diag([1].map((v: int) -> {{ out <- v; v }})); x }};\n"
            ),
            format!(
                "{hdr}f(x: int) -> int = {{ my_diag([2].map((v: int) -> {{ out <- v; v }})); x }};\n"
            ),
        ),
        (
            "indirect_callee_not_erased",
            format!(
                "{hdr}f(get_fn: () -> (int -> int), x: int) -> int = {{ my_diag((get_fn())(1)); x }};\n"
            ),
            format!(
                "{hdr}f(get_fn: () -> (int -> int), x: int) -> int = {{ my_diag((get_fn())(2)); x }};\n"
            ),
        ),
        (
            "hof_free_map_and_punned_not_erased",
            format!(
                "{hdr}f(x: int) -> int = {{ my_diag(map([1], write_out)); my_diag(map([1], write_out:)); x }};\n"
            ),
            format!(
                "{hdr}f(x: int) -> int = {{ my_diag(map([2], write_out)); my_diag(map([2], write_out:)); x }};\n"
            ),
        ),
        (
            "diag_fn_free_map_param_cb_not_erased",
            format!(
                "{hdr}@diagnostic bad_diag(xs: [int], cb: (int) -> int) -> int = {{ map(xs, cb); 0 }};\nf(xs: [int]) -> int = {{ bad_diag(xs, println); 1 }};\n"
            ),
            format!("{hdr}f(xs: [int]) -> int = {{ 1 }};\n"),
        ),
        (
            "log_loop_effect_not_erased",
            format!("{hdr}f(x: int) -> int = {{ @log {{ loop {{ out <- 1; break; }} }}; x }};\n"),
            format!("{hdr}f(x: int) -> int = {{ @log {{ loop {{ out <- 2; break; }} }}; x }};\n"),
        ),
        (
            "log_block_local_alias_not_erased",
            format!("{hdr}f(x: int) -> int = {{ @log {{ local h = write_out; h(1) }}; x }};\n"),
            format!("{hdr}f(x: int) -> int = {{ @log {{ local h = write_out; h(2) }}; x }};\n"),
        ),
        (
            "top_struct_default_change",
            "struct Cfg { v: int = 1 }\n".to_owned(),
            "struct Cfg { v: int = 2 }\n".to_owned(),
        ),
        (
            "top_indexed_def_change",
            "dp[i in 0..<2] = i + 1 with dp[0] = 0;\n".to_owned(),
            "dp[i in 0..<2] = i + 2 with dp[0] = 0;\n".to_owned(),
        ),
        (
            "top_expr_change",
            "1 + 2;\n".to_owned(),
            "1 + 3;\n".to_owned(),
        ),
        (
            "top_push_change",
            "out[0] <- 1;\n".to_owned(),
            "out[0] <- 2;\n".to_owned(),
        ),
    ];
    for (label, a, b) in digest_distinct_pairs {
        assert_ne!(
            digest_of(&a),
            digest_of(&b),
            "call-location digest pair `{label}` MUST be distinct"
        );
    }

    // 4. Positive clean controls (ZERO violations AND pure diagnostic statements still erase identically!).
    let ok_src = format!(
        r#"{hdr}
pure_add(a: int) -> int = a + 1;

ok_nested_shadow(loc: int = callLocation) -> int = {{
    @diagnostic
    outer() -> int = {{
        local loc = 0;
        inner() -> int = loc;
        inner()
    }};
    outer()
}};

ok_pure_diag(x: int, xs: [int], loc: int = callLocation) -> int = {{
    local plam = (z: int) -> z + 1;
    local pfn = pure_add;
    my_diag(pure_add(x));
    my_diag(xs.len());
    my_diag(xs.map(v -> v + 1));
    my_diag(plam(x));
    my_diag(pfn(x));
    @log {{ loop {{ break; }} }};
    log(loc);
    x + 1
}};
"#
    );
    let rep_ok = parse_obligations(&ok_src);
    assert!(
        rep_ok.call_location_violations.is_empty(),
        "call-location positive controls MUST have 0 violations, got {:?}",
        rep_ok.call_location_violations
    );

    let pure_erased_a = format!(
        "{hdr}pure_add(a: int) -> int = a + 1;\nf(x: int, xs: [int]) -> int = {{ local plam = (z: int) -> z + 1; my_diag(pure_add(x)); my_diag(xs.len()); my_diag(xs.map(v -> v + 1)); my_diag(plam(x)); @log {{ loop {{ break; }} }}; x }};\n"
    );
    let pure_erased_b = format!(
        "{hdr}pure_add(a: int) -> int = a + 1;\nf(x: int, xs: [int]) -> int = {{ local plam = (z: int) -> z + 1; x }};\n"
    );
    assert_eq!(digest_of(&pure_erased_a), digest_of(&pure_erased_b));
    Ok(())
}
