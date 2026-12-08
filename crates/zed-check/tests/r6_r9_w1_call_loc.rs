//! Soundness and completeness regression suite for `callLocation` escape
//! checking and semantic AST digest erasure across `without`, `emit`,
//! local struct defaults, sibling arrow fields, supplied defaults, and
//! punned/labeled call arguments.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::obligations::{
    CheckBuildPolicy, E_CALL_LOCATION_ESCAPE, ObligationsReport, check_unit_obligations,
    semantic_ast_digest_erasing_call_location,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

const HDR: &str = r#"
impure_helper() -> int = { out <- 1; 7 };
pure_helper() -> int = 1;
"#;

fn assert_type_valid(label: &str, src: &str) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        parsed.errors.is_empty(),
        "[{label}] parse: {:?}",
        parsed.errors
    );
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

fn check_oblig(src: &str) -> ObligationsReport {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    check_unit_obligations(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        Some(src),
        CheckBuildPolicy::DEFAULT,
    )
}

fn digest_src(src: &str) -> Digest {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    semantic_ast_digest_erasing_call_location(&parsed.arena, &parsed.top_decls, &interner)
}

fn count_escapes(src: &str) -> usize {
    check_oblig(src)
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == E_CALL_LOCATION_ESCAPE)
        .count()
}

#[test]
fn r6_r9_u1_expr_without_escape_and_digest_soundness() -> TestRes {
    // 1. `loc without names` MUST emit `E_CALL_LOCATION_ESCAPE`.
    let loc_escape =
        "callLocation: int = 0;\nf(loc: int = callLocation) -> int = loc without names;\n";
    assert_type_valid("u1_without_loc_escape", loc_escape);
    assert!(count_escapes(loc_escape) >= 1);

    // 2. `Expr::Without` carrying an impure call / callable / HOF callback inside `@diagnostic` / `@log`.
    let diag_without = format!(
        "{HDR}
@diagnostic
d1() -> int = impure_helper() without names;
@diagnostic
d2() -> int = {{
    local cb = impure_helper without names;
    cb()
}};
@diagnostic
d3() -> int = {{
    local xs = [1].map(((_x: int) -> impure_helper()) without names);
    xs[0]
}};
log_without() -> int = {{
    @log(impure_helper() without names) 0;
    0
}};
"
    );
    assert_type_valid("u1_diag_without", &diag_without);
    assert!(count_escapes(&diag_without) >= 4);

    // 3. Semantic digest MUST hash `base`, `facet`, and optional `args` on `Expr::Without`.
    let w_a = "f(x: int) -> int = x without names;\n";
    let w_b = "f(x: int) -> int = (x + 999999) without order;\n";
    let w_c = "f(x: int) -> int = x without order;\n";
    let w_with = "f(x: int) -> int = x with names();\n";
    for (lbl, s) in [("w_a", w_a), ("w_b", w_b), ("w_c", w_c)] {
        assert_type_valid(lbl, s);
    }
    assert_ne!(digest_src(w_a), digest_src(w_b));
    assert_ne!(digest_src(w_a), digest_src(w_c));
    assert_ne!(digest_src(w_a), digest_src(w_with));

    // 4. `Expr::Without` with explicit and punned arguments (plus `callLocation` arg erasure).
    let wa1 = "f(x: int, a: int, b: int) -> int = x without units(a:);\n";
    let wa2 = "f(x: int, a: int, b: int) -> int = x without units(b:);\n";
    let wa3 = "f(x: int, a: int, b: int) -> int = x without units;\n";
    let wa_loc =
        "f(x: int, a: int, b: int, loc: int = callLocation) -> int = x without units(a:, loc:);\n";
    assert_ne!(digest_src(wa1), digest_src(wa2));
    assert_ne!(digest_src(wa1), digest_src(wa3));
    assert_eq!(digest_src(wa1), digest_src(wa_loc));

    // 5. `callLocation` inside `Expr::Without` args MUST escape.
    let wa_esc = "f(x: int, loc: int = callLocation) -> int = x without units(loc);\n";
    assert!(count_escapes(wa_esc) >= 1);
    Ok(())
}

#[test]
fn r6_r9_u1_stmt_emit_refused_in_diag_log_and_preserved_in_digest() -> TestRes {
    let emit_diag = "@diagnostic\nd() -> int = { emit 1; 0 };\n";
    assert_type_valid("u1_emit_diag", emit_diag);
    assert!(count_escapes(emit_diag) >= 1);

    let emit_helper = "em() -> int = { emit 1; 0 };\n@diagnostic\nd() -> int = em();\n";
    assert_type_valid("u1_emit_helper", emit_helper);
    assert!(count_escapes(emit_helper) >= 1);

    let emit_log_a = "f() -> int = { @log({ emit 1; 0 }) 0; 0 };\n";
    let emit_log_b = "f() -> int = 0;\n";
    assert_type_valid("u1_emit_log_a", emit_log_a);
    assert!(count_escapes(emit_log_a) >= 1);
    assert_ne!(
        digest_src(emit_log_a),
        digest_src(emit_log_b),
        "effectful `@log({{ emit 1; 0 }})` MUST NOT be erased from semantic digest"
    );

    let emit_val_1 = "f() -> int = { emit 1; 0 };\n";
    let emit_val_2 = "f() -> int = { emit 2; 0 };\n";
    assert_type_valid("u1_emit_val_1", emit_val_1);
    assert_type_valid("u1_emit_val_2", emit_val_2);
    assert_ne!(digest_src(emit_val_1), digest_src(emit_val_2));

    let emit_port_1 = "@diagnostic\nd() -> int = { emit out[0] <- 1; 0 };\n";
    let emit_port_2 = "f() -> int = { emit out <- 1; 0 };\n";
    let emit_port_3 = "f() -> int = { emit out <- 2; 0 };\n";
    assert!(count_escapes(emit_port_1) >= 1);
    assert_ne!(digest_src(emit_port_2), digest_src(emit_port_3));
    Ok(())
}

#[test]
fn r6_r9_u3_block_local_struct_default_outer_captures_and_shadowing() -> TestRes {
    let diag_cap = format!(
        "{HDR}
@diagnostic
diag_escape() -> int = {{
    local cb = impure_helper;
    struct Local {{ x: int = cb() }}
    Local().x
}};
log_escape() -> int = {{
    local cb = impure_helper;
    struct Local {{ x: int = cb() }}
    @log(Local().x) 0;
    0
}};
"
    );
    assert_type_valid("u3_local_struct_cap", &diag_cap);
    assert_eq!(count_escapes(&diag_cap), 2);

    let dig_with = format!(
        "{HDR}
f() -> int = {{
    local cb = impure_helper;
    struct Local {{ x: int = cb() }}
    @log(Local().x) 0;
    0
}};
"
    );
    let dig_without = format!(
        "{HDR}
f() -> int = {{
    local cb = impure_helper;
    struct Local {{ x: int = cb() }}
    0
}};
"
    );
    assert_type_valid("u3_local_struct_dig", &dig_with);
    assert_ne!(digest_src(&dig_with), digest_src(&dig_without));

    Ok(())
}

#[test]
fn r6_r9_u3_block_local_struct_shadowing_and_pure_controls() -> TestRes {
    // Inner shadowing `local cb = () -> 1;` after `struct Local` MUST NOT bypass capture snapshot.
    let shadow_src = format!(
        "{HDR}
@diagnostic
diag_shadow() -> int = {{
    local cb = impure_helper;
    struct Local {{ x: int = cb() }}
    {{
        local cb = () -> 1;
        Local().x + cb()
    }}
}};
@diagnostic
diag_param_shadow(cb: () -> int) -> int = {{
    struct Local {{ x: int = cb() }}
    {{
        local cb = () -> 1;
        Local().x + cb()
    }}
}};
@diagnostic
diag_inherit_shadow() -> int = {{
    local cb = impure_helper;
    struct Base {{ x: int = cb() }}
    {{
        local cb = () -> 1;
        struct Sub {{ import Base, y: int = 0 }}
        Sub().x + cb()
    }}
}};
"
    );
    assert_type_valid("u3_local_struct_shadow", &shadow_src);
    assert_eq!(count_escapes(&shadow_src), 3);

    // 0-FP pure local capture & pre-computed scalar controls MUST pass and erase cleanly.
    let pure_with = format!(
        "{HDR}
f() -> int = {{
    local cb = pure_helper;
    local v = impure_helper();
    struct Local {{ x: int = cb(), y: int = v + 1 }}
    @log(Local().x + Local().y) 0;
    v
}};
"
    );
    let pure_without = format!(
        "{HDR}
f() -> int = {{
    local cb = pure_helper;
    local v = impure_helper();
    struct Local {{ x: int = cb(), y: int = v + 1 }}
    v
}};
"
    );
    assert_type_valid("u3_local_struct_pure", &pure_with);
    assert_eq!(count_escapes(&pure_with), 0);
    assert_eq!(digest_src(&pure_with), digest_src(&pure_without));
    Ok(())
}

#[test]
fn r6_r9_u3_chained_local_struct_and_nested_fn_default_snapshots() -> TestRes {
    let chained = format!(
        "{HDR}
@diagnostic
d_chained() -> int = {{
    local cb = impure_helper;
    struct Inner {{ x: int = cb() }}
    struct Outer {{ y: int = Inner().x }}
    {{
        local cb = () -> 1;
        Outer().y + cb()
    }}
}};
@diagnostic
d_nested_uses_struct() -> int = {{
    local cb = impure_helper;
    struct Inner {{ x: int = cb() }}
    g() -> int = Inner().x;
    {{
        local cb = () -> 1;
        g() + cb()
    }}
}};
@diagnostic
d_nested_param_cap() -> int = {{
    local cb = impure_helper;
    sneaky(res: int = cb()) -> int = res;
    g_bad() -> int = sneaky();
    {{
        local cb = () -> 1;
        sneaky() + g_bad() + cb()
    }}
}};
@diagnostic
d_nested_param_struct() -> int = {{
    local cb = impure_helper;
    struct Inner {{ x: int = cb() }}
    h(y: int = Inner().x) -> int = y;
    {{
        local cb = () -> 1;
        h() + cb()
    }}
}};
"
    );
    assert_type_valid("u3_chained_snapshots", &chained);
    assert_eq!(count_escapes(&chained), 5);

    // Supplied defaults on all of the above MUST emit 0 escapes.
    let supplied_ok = format!(
        "{HDR}
@diagnostic
d_ok() -> int = {{
    local cb = impure_helper;
    struct Inner {{ x: int = cb() }}
    struct Outer {{ y: int = Inner().x }}
    sneaky(res: int = cb()) -> int = res;
    g_ok() -> int = sneaky(3);
    h(y: int = Inner().x) -> int = y;
    Outer(y: 9).y + sneaky(3) + g_ok() + h(5)
}};
"
    );
    assert_type_valid("u3_chained_supplied_ok", &supplied_ok);
    assert_eq!(count_escapes(&supplied_ok), 0);

    Ok(())
}

#[test]
fn r6_r9_u3_log_block_local_struct_and_diag_param_loc() -> TestRes {
    // Block-local struct capturing outer `cb` INSIDE a `@log({ ... })` block argument.
    let log_blk_a = format!(
        "{HDR}
f() -> int = {{
    @log({{
        local cb = impure_helper;
        struct Local {{ x: int = cb() }}
        Local().x
    }}) 0;
    0
}};
"
    );
    let log_blk_b = format!("{HDR}\nf() -> int = 0;\n");
    assert_type_valid("u3_log_blk_struct", &log_blk_a);
    assert!(count_escapes(&log_blk_a) >= 1);
    assert_ne!(digest_src(&log_blk_a), digest_src(&log_blk_b));

    // `@diagnostic` fn observing `callLocation` in a parameter default MUST still be flagged as leaking.
    let diag_loc_leak = "callLocation: int = 0;\n@diagnostic\nd(loc: int = callLocation) -> int = loc;\nmain() -> int = d();\n";
    assert_type_valid("u3_diag_loc_leak", diag_loc_leak);
    assert!(count_escapes(diag_loc_leak) >= 1);
    Ok(())
}

#[test]
fn r6_r9_u3_sibling_arrow_fields_top_and_block_local() -> TestRes {
    let top_sd = format!(
        "{HDR}
struct Sd {{ a: () -> int, b: int = a() }}
@diagnostic
d() -> int = {{
    local v = Sd(a: impure_helper).b;
    v
}};
"
    );
    assert_type_valid("u3_b5_top_sd", &top_sd);
    assert_eq!(count_escapes(&top_sd), 1);

    let log_sd_a = format!(
        "{HDR}
struct Sd {{ a: () -> int, b: int = a() }}
f() -> int = {{ @log(Sd(a: impure_helper).b) 0; 0 }};
"
    );
    let log_sd_z = format!(
        "{HDR}
struct Sd {{ a: () -> int, b: int = a() }}
f() -> int = {{ @log(0) 0; 0 }};
"
    );
    assert_type_valid("u3_b5_log_sd", &log_sd_a);
    assert_eq!(count_escapes(&log_sd_a), 1);
    assert_ne!(digest_src(&log_sd_a), digest_src(&log_sd_z));

    // Imported earlier sibling arrow field + block-local sibling arrow field.
    let imp_and_local = format!(
        "{HDR}
struct BaseA {{ a: () -> int, b: int = a() }}
struct SubB {{ import BaseA }}
@diagnostic
d_imp() -> int = SubB(a: impure_helper).b;
@diagnostic
d_local() -> int = {{
    struct LocalSd {{ a: () -> int, b: int = a() }}
    LocalSd(a: impure_helper).b
}};
"
    );
    assert_type_valid("u3_b5_imp_and_local", &imp_and_local);
    assert_eq!(count_escapes(&imp_and_local), 2);

    // 0-FP scalar sibling field controls (including shadowing outer arrow param).
    let scalar_ok = format!(
        "{HDR}
struct PureSd {{ a: int = 1, b: int = a + 1 }}
f(a: () -> int) -> int = {{
    struct LocalPure {{ a: int = 1, b: int = a + 1 }}
    @log(PureSd(a: 4).b + LocalPure().b) 0;
    0
}};
"
    );
    let scalar_plain = format!(
        "{HDR}
struct PureSd {{ a: int = 1, b: int = a + 1 }}
f(a: () -> int) -> int = {{
    struct LocalPure {{ a: int = 1, b: int = a + 1 }}
    0
}};
"
    );
    assert_type_valid("u3_b5_scalar_ok", &scalar_ok);
    assert_eq!(count_escapes(&scalar_ok), 0);
    assert_eq!(digest_src(&scalar_ok), digest_src(&scalar_plain));
    Ok(())
}

#[test]
fn r6_r9_u3_skip_supplied_defaults_fn_method_and_struct() -> TestRes {
    let supplied_clean = format!(
        "{HDR}
sneaky(cb: () -> int, res: int = cb()) -> int = res;
struct Sd {{ a: () -> int, b: int = a() }}
struct Box {{ v: int }}
Box.m(res: int = impure_helper()) -> int = res;
wrap_supplied() -> int = sneaky(pure_helper, 3);
@diagnostic
d_ok() -> int = {{
    local a = sneaky(pure_helper, 3);
    local b = sneaky(res: 3, pure_helper);
    local c = Sd(a: pure_helper, b: 3).b;
    local d = Box(v: 1).m(3);
    local e = pure_helper.sneaky(3);
    a + b + c + d + e + wrap_supplied()
}};
log_ok() -> int = {{
    @log(sneaky(pure_helper, 3)) 0;
    @log(Sd(a: pure_helper, b: 3).b) 0;
    @log(Box(v: 1).m(3)) 0;
    @log(pure_helper.sneaky(3)) 0;
    0
}};
"
    );
    assert_type_valid("u3_n2_supplied_clean", &supplied_clean);
    assert_eq!(count_escapes(&supplied_clean), 0);

    // Digest erases `@log(sneaky(pure_helper, 3))` and `@log(Sd(a: pure_helper, b: 3).b)`.
    let log_sup = format!(
        "{HDR}
sneaky(cb: () -> int, res: int = cb()) -> int = res;
struct Sd {{ a: () -> int, b: int = a() }}
f() -> int = {{ @log(sneaky(pure_helper, 3) + Sd(a: pure_helper, b: 3).b) 0; 0 }};
"
    );
    let log_none = format!(
        "{HDR}
sneaky(cb: () -> int, res: int = cb()) -> int = res;
struct Sd {{ a: () -> int, b: int = a() }}
f() -> int = 0;
"
    );
    assert_eq!(digest_src(&log_sup), digest_src(&log_none));

    Ok(())
}

#[test]
fn r6_r9_u3_omitted_defaults_and_diag_decl_preserved() -> TestRes {
    // Omitting the default OR passing `sneaky` as a first-class value MUST still escape.
    let omitted_bad = format!(
        "{HDR}
sneaky(cb: () -> int, res: int = cb()) -> int = res;
struct Box {{ v: int }}
Box.m(res: int = impure_helper()) -> int = res;
wrap_omitted() -> int = sneaky(impure_helper);
@diagnostic
d_bad() -> int = {{
    local a = sneaky(impure_helper);
    local b = Box(v: 1).m();
    local c = impure_helper.sneaky();
    local h = sneaky;
    a + b + c + wrap_omitted() + h(impure_helper, 0)
}};
"
    );
    assert_type_valid("u3_n2_omitted_bad", &omitted_bad);
    assert_eq!(count_escapes(&omitted_bad), 5);

    // `@diagnostic` top/nested fn with impure default keeps its decl in digest, while supplied call erases.
    let diag_def_1 = format!(
        "{HDR}
@diagnostic
df(x: int = impure_helper()) -> int = x;
f() -> int = {{ @log(df(1)) 0; 0 }};
"
    );
    let diag_def_2 = format!(
        "{HDR}
@diagnostic
df(x: int = impure_helper() + 1) -> int = x;
f() -> int = {{ @log(df(1)) 0; 0 }};
"
    );
    assert_type_valid("u3_n2_diag_def", &diag_def_1);
    assert_ne!(digest_src(&diag_def_1), digest_src(&diag_def_2));
    Ok(())
}

#[test]
fn r6_r9_u3_punned_args_and_labels_in_semantic_digest() -> TestRes {
    // 1. Punned call args: `sub_ab(a:)` vs `sub_ab(b:)` MUST NOT collide.
    let pun_a = "sub_ab(a: int = 0, b: int = 0) -> int = a - b;\nrun_pun(a: int, b: int) -> int = a + b + sub_ab(a:);\n";
    let pun_b = "sub_ab(a: int = 0, b: int = 0) -> int = a - b;\nrun_pun(a: int, b: int) -> int = a + b + sub_ab(b:);\n";
    let pun_exp = "sub_ab(a: int = 0, b: int = 0) -> int = a - b;\nrun_pun(a: int, b: int) -> int = a + b + sub_ab(a: a);\n";
    for (lbl, s) in [("pun_a", pun_a), ("pun_b", pun_b), ("pun_exp", pun_exp)] {
        assert_type_valid(lbl, s);
    }
    assert_ne!(digest_src(pun_a), digest_src(pun_b));
    assert_ne!(digest_src(pun_a), digest_src(pun_exp));

    // 2. Named argument labels: `sub_ab(a: 10, b: 3)` vs `sub_ab(b: 10, a: 3)` vs positional.
    let lbl_ab = "sub_ab(a: int, b: int) -> int = a - b;\nmain() -> int = sub_ab(a: 10, b: 3);\n";
    let lbl_ba = "sub_ab(a: int, b: int) -> int = a - b;\nmain() -> int = sub_ab(b: 10, a: 3);\n";
    let pos_ab = "sub_ab(a: int, b: int) -> int = a - b;\nmain() -> int = sub_ab(10, 3);\n";
    for (lbl, s) in [("lbl_ab", lbl_ab), ("lbl_ba", lbl_ba), ("pos_ab", pos_ab)] {
        assert_type_valid(lbl, s);
    }
    assert_ne!(digest_src(lbl_ab), digest_src(lbl_ba));
    assert_ne!(digest_src(lbl_ab), digest_src(pos_ab));

    // 3. MethodCall, MutMethodCall, and WithFacet punned & labeled args.
    let mc_a = "struct S { v: int }\nS.m(a: int = 0, b: int = 0) -> int = a - b;\nf(s: S, a: int, b: int) -> int = s.m(a:);\n";
    let mc_b = "struct S { v: int }\nS.m(a: int = 0, b: int = 0) -> int = a - b;\nf(s: S, a: int, b: int) -> int = s.m(b:);\n";
    assert_type_valid("mc_a", mc_a);
    assert_type_valid("mc_b", mc_b);
    assert_ne!(digest_src(mc_a), digest_src(mc_b));

    let mut_a = "f(x: int) -> int = x*.push(a: 1);\n";
    let mut_b = "f(x: int) -> int = x*.push(b: 1);\n";
    let im_a = "f(x: int) -> int = x.push(a: 1);\n";
    assert_ne!(digest_src(mut_a), digest_src(mut_b));
    assert_ne!(digest_src(mut_a), digest_src(im_a));

    let wf_a = "f(x: int, a: int, b: int) -> int = x with bound(a:);\n";
    let wf_b = "f(x: int, a: int, b: int) -> int = x with bound(b:);\n";
    assert_ne!(digest_src(wf_a), digest_src(wf_b));

    // 4. `callLocation`-tainted punned & explicit call arguments STILL erase identically.
    let cl_base = "g(x: int) -> int = x;\nf(x: int) -> int = g(x);\n";
    let cl_pun = "g(x: int, loc: int = callLocation) -> int = x;\nf(x: int, loc: int = callLocation) -> int = g(x, loc:);\n";
    let cl_exp = "g(x: int, loc: int = callLocation) -> int = x;\nf(x: int, loc: int = callLocation) -> int = g(x, loc: loc);\n";
    assert_eq!(digest_src(cl_base), digest_src(cl_pun));
    assert_eq!(digest_src(cl_base), digest_src(cl_exp));
    Ok(())
}

#[test]
fn r6_r9_u6_1077_sibling_field_rev_and_scalar_param_digest_alignment() -> TestRes {
    // Regression guard for `push_struct_default_tasks` left-to-right sibling binding (`fields.iter().rev()`):
    // reverting `.rev()` scans `b = a()` BEFORE binding `a: () -> int`, causing escape count to drop to 0.
    let rev_kill_local = format!(
        "{HDR}
@diagnostic
d_local() -> int = {{
    struct LocalSd {{ a: () -> int, b: int = a() }}
    LocalSd(a: impure_helper).b
}};
log_local() -> int = {{
    struct LocalSd {{ a: () -> int, b: int = a() }}
    @log(LocalSd(a: impure_helper).b) 0;
    0
}};
"
    );
    assert_type_valid("u6_rev_kill_local", &rev_kill_local);
    assert_eq!(count_escapes(&rev_kill_local), 2);

    // Sibling field shadowing outer `callLocation` param untaints `loc` in subsequent default.
    let sib_untaint_ok = "callLocation: int = 0;\nouter(loc: int = callLocation) -> int = {\n    struct S { loc: int = 1, y: int = loc + 1 }\n    S().y\n};\n";
    let sib_untaint_bad = "callLocation: int = 0;\nouter(loc: int = callLocation) -> int = {\n    struct S { a: int = 1, y: int = loc + 1 }\n    S().y\n};\n";
    assert_type_valid("u6_sib_untaint_ok", sib_untaint_ok);
    assert_type_valid("u6_sib_untaint_bad", sib_untaint_bad);
    assert_eq!(count_escapes(sib_untaint_ok), 0);
    assert!(count_escapes(sib_untaint_bad) >= 1);

    // Scalar parameter alignment (`call_loc_nested.rs`): `@log([1, 2].fold(init, ...))` with scalar `init: int`
    // passes with 0 escapes AND erases cleanly in `semantic_ast_digest_erasing_call_location`.
    let fold_with = "f(init: int) -> int = {\n    @log([1, 2].fold(init, (a: int, b: int) -> a + b)) 0;\n    init\n};\n";
    let fold_without = "f(init: int) -> int = init;\n";
    assert_type_valid("u6_scalar_fold_with", fold_with);
    assert_eq!(count_escapes(fold_with), 0);
    assert_eq!(digest_src(fold_with), digest_src(fold_without));

    let fold_diag_def = "d(init: int = 0) -> int = {\n    @log([1, 2].fold(init, (a: int, b: int) -> a + b)) 0;\n    init\n};\n";
    let fold_diag_plain = "d(init: int = 0) -> int = init;\n";
    assert_type_valid("u6_scalar_fold_diag_def", fold_diag_def);
    assert_eq!(count_escapes(fold_diag_def), 0);
    assert_eq!(digest_src(fold_diag_def), digest_src(fold_diag_plain));

    // Non-scalar callback param control MUST still emit escape & refuse erasure.
    let fold_bad = "f(cb: () -> int) -> int = {\n    @log([1, 2].fold(0, (_a: int, _b: int) -> cb())) 0;\n    0\n};\n";
    let fold_bad_none = "f(cb: () -> int) -> int = 0;\n";
    assert_type_valid("u6_fold_bad", fold_bad);
    assert!(count_escapes(fold_bad) >= 1);
    assert_ne!(digest_src(fold_bad), digest_src(fold_bad_none));
    Ok(())
}

#[test]
fn r6_r9_u3_scoped_env_shadowing_and_local_impure_default_capture() -> TestRes {
    // 1. Local struct shadowing a `callLocation`-tainted var and a local `@diagnostic` fn,
    //    plus a discarded call to a pure local `@diagnostic` fn that erases cleanly.
    let shadow_src = format!(
        "{HDR}
callLocation: int = 0;
f(S: int = callLocation) -> int = {{
    local a = {{ struct S {{ v: int = 1 }} 1 }};
    local _u = {{ @diagnostic ld() -> () = (); ld(); }};
    local b = {{
        @diagnostic ld() -> () = ();
        {{ struct ld {{ v: int = 2 }} 2 }}
    }};
    a + b
}};
"
    );
    assert_type_valid("u3_shadow_env", &shadow_src);
    assert_eq!(count_escapes(&shadow_src), 0);

    let local_diag_with = "f() -> () = { @diagnostic ld() -> () = (); ld(); };\n";
    let local_diag_without = "f() -> () = { @diagnostic ld() -> () = (); };\n";
    assert_type_valid("u3_local_diag_with", local_diag_with);
    assert_eq!(digest_src(local_diag_with), digest_src(local_diag_without));

    // 2. Local nested fn with an impure parameter default captured in a sibling nested fn
    //    and passed as a first-class callback, plus nested fn calling top-level impure fn.
    let nested_impure_def = format!(
        "{HDR}
@diagnostic
d_bad() -> int = {{
    loc_imp(x: int = impure_helper()) -> int = x;
    use_cap() -> int = {{ local h = loc_imp; h(1) }};
    call_top() -> int = impure_helper();
    local mapped = [1].map(loc_imp);
    use_cap() + call_top() + mapped[0]
}};
"
    );
    assert_type_valid("u3_nested_impure_def", &nested_impure_def);
    assert!(
        count_escapes(&nested_impure_def) >= 3,
        "expected escapes for captured/HOF local fn with impure default and top-level impure call, got {}",
        count_escapes(&nested_impure_def)
    );
    Ok(())
}
