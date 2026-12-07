//! Round-5 cross-review remediation regressions (`R6-R5-W1`) for:
//! - `R6-R5-U1`: `StructField::Import` flattening across `erased/*` (fields,
//!   layout plans, `@erased struct`, purity defaults, shadowing, diamonds, cycles)
//!   and `obligations/call_loc*` (imported struct default effects),
//! - `R6-R5-U2`: exhaustive `step_expr_origin` (`InfixCall`, `Display`, `For`,
//!   `Loop`, `This`) and punned `CallArg` origin propagation across all call sites,
//! - `R6-R5-U3`: `obligations/call_loc*` parameter-alias unknown-callable
//!   propagation (`O-B1`), lexically scoped block/IIFE/match/for/loop effect
//!   evaluation (`C-B2`), `@log(...)`/`@diagnostic(...)` annotation arguments
//!   (`C-B3`), and 2-callback `rekey`/`reindex` + `group`/`discard`/`discardTopDown`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::erased::{
    E_ERASED_IMPURE_EXPR, E_ERASED_RUNTIME_READ, ErasedUnitReport, check_unit_erased,
};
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

fn assert_type_valid(label: &str, src: &str) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        parsed.errors.is_empty(),
        "`{label}` must have 0 parse errors, got {:?}",
        parsed.errors
    );
    assert!(
        resolved.errors.is_empty(),
        "`{label}` must have 0 resolve errors, got {:?}",
        resolved.errors
    );
    assert!(
        typed.diags.as_slice().is_empty(),
        "`{label}` must have 0 type diagnostics, got {:?}",
        typed.diags
    );
}

fn check_erased_with_interner(src: &str) -> (ErasedUnitReport, Interner) {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    let rep = check_unit_erased(&parsed.arena, &parsed.top_decls, &interner);
    (rep, interner)
}

fn check_erased_src(src: &str) -> ErasedUnitReport {
    check_erased_with_interner(src).0
}

fn check_oblig_src(src: &str) -> ObligationsReport {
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

const IMPORT_ERASED_HDR: &str = r#"
@erased(secret)
struct Base { secret: int = 1, pub_x: int = 2 }
struct Sub { import Base, y: int = 3 }
struct Sub2 { import Sub, z: int = 4 }
struct Left { import Base, l: int = 5 }
struct Right { import Base, r: int = 6 }
struct Diamond { import Left, import Right, d: int = 7 }
struct Shadow { import Base, secret: int = 9 }
@erased
struct ErasedBase { a: int = 1 }
struct SubFromErased { import ErasedBase, b: int = 2 }
"#;

#[test]
fn r6_r5_u1_struct_import_erased_refusals_and_cycles() -> TestRes {
    for (label, body) in [
        (
            "direct_import_erased_read",
            "bad(s: Sub) -> int = s.secret;",
        ),
        (
            "transitive_import_erased_read",
            "bad(s: Sub2) -> int = s.secret;",
        ),
        (
            "diamond_import_erased_read",
            "bad(s: Diamond) -> int = s.secret;",
        ),
        (
            "erased_struct_import_read",
            "bad(s: SubFromErased) -> int = s.a;",
        ),
    ] {
        let src = format!("{IMPORT_ERASED_HDR}\n{body}\n");
        let rep = check_erased_src(&src);
        assert!(
            rep.refusals
                .iter()
                .any(|r| r.code() == E_ERASED_RUNTIME_READ),
            "`{label}` MUST emit {E_ERASED_RUNTIME_READ}, got {:?}",
            rep.refusals
        );
    }

    let cyc_src = r#"
@erased(a)
struct CycA { import CycB, a: int = 1, x: int = 2 }
struct CycB { import CycA, y: int = 3 }
bad_cyc(b: CycB) -> int = b.a;
"#;
    let cyc_rep = check_erased_src(cyc_src);
    assert!(
        cyc_rep
            .refusals
            .iter()
            .any(|r| r.code() == E_ERASED_RUNTIME_READ),
        "cyclic import must still propagate `@erased a` to CycB, got {:?}",
        cyc_rep.refusals
    );
    Ok(())
}

#[test]
fn r6_r5_u1_struct_import_erased_layouts_and_shadowing() -> TestRes {
    let ok_src = format!(
        r#"{IMPORT_ERASED_HDR}
ok_sub(s: Sub) -> int = s.pub_x + s.y;
ok_sub2(s: Sub2) -> int = s.pub_x + s.z;
ok_diamond(s: Diamond) -> int = s.pub_x + s.l + s.r + s.d;
ok_shadow(s: Shadow) -> int = s.secret + s.pub_x;
ok_sub_from_erased(s: SubFromErased) -> int = s.b;
@erased
spec_sub(s: Sub) -> int = s.secret + s.pub_x;
"#
    );
    let (rep, interner) = check_erased_with_interner(&ok_src);
    assert!(
        rep.refusals.is_empty(),
        "valid imported/shadowed struct reads must succeed, got {:?}",
        rep.refusals
    );
    let sub_layout = rep
        .layouts
        .iter()
        .find(|l| interner.resolve(l.struct_name) == Some("Sub"))
        .ok_or("missing layout for Sub")?;
    assert!(
        sub_layout
            .erased_fields
            .iter()
            .any(|&f| interner.resolve(f) == Some("secret"))
    );
    assert!(
        !sub_layout
            .runtime_fields
            .iter()
            .any(|&f| interner.resolve(f) == Some("secret"))
    );
    let shadow_layout = rep
        .layouts
        .iter()
        .find(|l| interner.resolve(l.struct_name) == Some("Shadow"))
        .ok_or("missing layout for Shadow")?;
    assert!(
        !shadow_layout
            .erased_fields
            .iter()
            .any(|&f| interner.resolve(f) == Some("secret"))
    );
    assert!(
        shadow_layout
            .runtime_fields
            .iter()
            .any(|&f| interner.resolve(f) == Some("secret"))
    );
    Ok(())
}

const IMPORT_DEFAULTS_HDR: &str = r#"
impure_helper() -> int = { out <- 1; 0 };
pure_helper() -> int = 1;
struct ImpureBase { v: int = impure_helper() }
struct ImpureSub { import ImpureBase, k: int = 0 }
struct ImpureSub2 { import ImpureSub, m: int = 1 }
struct FnBase { f: () -> int = impure_helper }
struct FnSub { import FnBase, k: int = 0 }
"#;

#[test]
fn r6_r5_u1_struct_import_defaults_in_erased() -> TestRes {
    for (label, body) in [
        (
            "erased_import_default_omitted_all",
            "main() -> int = { @erased local _g = ImpureSub(); 0 };",
        ),
        (
            "erased_import_default_omitted_named",
            "main() -> int = { @erased local _g = ImpureSub(k: 5); 0 };",
        ),
        (
            "erased_import_2hop_default_omitted",
            "main() -> int = { @erased local _g = ImpureSub2(m: 2); 0 };",
        ),
        (
            "erased_import_fn_default_omitted",
            "main() -> int = { local s = FnSub(k: 5); @erased local _g = (s.f)(); 0 };",
        ),
    ] {
        let src = format!("{IMPORT_DEFAULTS_HDR}\n{body}\n");
        assert_type_valid(label, &src);
        let rep = check_erased_src(&src);
        assert!(
            rep.refusals
                .iter()
                .any(|r| r.code() == E_ERASED_IMPURE_EXPR),
            "`{label}` MUST emit {E_ERASED_IMPURE_EXPR}, got {:?}",
            rep.refusals
        );
    }

    let ok_erased = format!(
        r#"{IMPORT_DEFAULTS_HDR}
ok_override() -> int = {{
    @erased local _a = ImpureSub(v: 1, k: 5);
    @erased local _b = ImpureSub(v: 1);
    @erased local _c = ImpureSub2(v: 1);
    local s = FnSub(f: pure_helper, k: 5);
    @erased local _d = (s.f)();
    0
}};
"#
    );
    assert_type_valid("ok_import_override", &ok_erased);
    let ok_rep = check_erased_src(&ok_erased);
    assert!(
        ok_rep.refusals.is_empty(),
        "overriding imported impure defaults must pass, got {:?}",
        ok_rep.refusals
    );
    Ok(())
}

#[test]
fn r6_r5_u1_struct_import_defaults_in_call_loc() -> TestRes {
    let bad_diag = format!(
        "{IMPORT_DEFAULTS_HDR}\n@diagnostic\ndiag_bad() -> int = {{ local _x = ImpureSub(k: 5); 0 }};\nmain() -> int = {{ local _d = diag_bad(); 1 }};\n"
    );
    let base_no_diag = format!("{IMPORT_DEFAULTS_HDR}\nmain() -> int = 1;\n");
    let ok_diag = format!(
        "{IMPORT_DEFAULTS_HDR}\n@diagnostic\ndiag_ok() -> int = {{ local _x = ImpureSub(v: 1, k: 5); 0 }};\nmain() -> int = {{ local _d = diag_ok(); 1 }};\n"
    );
    assert_type_valid("call_loc_import_bad", &bad_diag);
    assert_type_valid("call_loc_import_ok", &ok_diag);

    let bad_stmt = format!(
        "{IMPORT_DEFAULTS_HDR}\n@diagnostic\ndiag_bad() -> int = {{ local _x = ImpureSub(k: 5); 0 }};\nmain() -> int = {{ diag_bad(); 1 }};\n"
    );
    let ok_stmt = format!(
        "{IMPORT_DEFAULTS_HDR}\n@diagnostic\ndiag_ok() -> int = {{ local _x = ImpureSub(v: 1, k: 5); 0 }};\nmain() -> int = {{ diag_ok(); 1 }};\n"
    );
    let ob_bad = check_oblig_src(&bad_stmt);
    assert!(
        ob_bad
            .diagnostics
            .iter()
            .any(|d| d.code == E_CALL_LOCATION_ESCAPE),
        "imported impure struct default in @diagnostic must fail, got {:?}",
        ob_bad.diagnostics
    );
    assert_ne!(digest_src(&bad_stmt), digest_src(&base_no_diag));
    let ob_ok = check_oblig_src(&ok_stmt);
    assert!(
        ob_ok.diagnostics.is_empty(),
        "overridden imported struct default in @diagnostic must pass, got {:?}",
        ob_ok.diagnostics
    );
    assert_eq!(digest_src(&ok_stmt), digest_src(&base_no_diag));
    Ok(())
}

const U2_ORIGIN_CASES: &[(&str, &str, bool)] = &[
    (
        "origin_infix_impure_callable",
        "main() -> int = { local f = 1 ~pick_impure~ 0; @erased local _g = f(1); 0 };",
        true,
    ),
    (
        "origin_display_set_impure_callable",
        "main() -> int = { local s = { impure_helper }; @erased local _g = s[0](1); 0 };",
        false,
    ),
    (
        "origin_display_map_impure_callable",
        "main() -> int = { local m = { 1 -> impure_helper }; @erased local _g = m[1](1); 0 };",
        false,
    ),
    (
        "origin_for_impure_callable",
        "main() -> int = { local fs = for x in [1] { impure_helper }; @erased local _g = fs[0](1); 0 };",
        true,
    ),
    (
        "origin_loop_impure_callable",
        "main() -> int = { local f = loop { return impure_helper; }; @erased local _g = f(1); 0 };",
        false,
    ),
    (
        "origin_loop_initial_and_tail",
        "main() -> int = { local f = loop { initial cur = pure_helper; cur' = impure_helper; while false; cur }; @erased local _g = f(1); 0 };",
        false,
    ),
    (
        "origin_loop_nested_fn_decl",
        "main() -> int = { local f = loop { @tag inner(x: int) -> int = impure_helper(x); local h = inner; while false; h }; @erased local _g = f(1); 0 };",
        false,
    ),
    (
        "origin_punned_call_arg",
        "main() -> int = { local f = impure_helper; @erased local _g = run_cb(f:); 0 };",
        true,
    ),
    (
        "origin_punned_method_arg",
        "main() -> int = { local r = Runner(k: 0); local f = impure_helper; @erased local _g = r.apply_cb(f:); 0 };",
        true,
    ),
    (
        "origin_punned_iife_arg",
        "main() -> int = { local f = impure_helper; @erased local _g = ((f: int -> int) -> f(1))(f:); 0 };",
        true,
    ),
];

#[test]
fn r6_r5_u2_erased_origin_exhaustive_and_punned_call_args() -> TestRes {
    let hdr = r#"
impure_helper(x: int) -> int = { out <- x; 0 };
pure_helper(x: int) -> int = x + 1;
add_pure(a: int, b: int) -> int = a + b;
pick_impure(a: int, b: int) -> (int -> int) = if a > b { impure_helper } else { pure_helper };
run_cb(f: int -> int) -> int = f(1);
struct Runner { k: int }
Runner.apply_cb(f: int -> int) -> int = f(this.k);
"#;
    for &(label, body, require_typed) in U2_ORIGIN_CASES {
        let src = format!("{hdr}\n{body}\n");
        if require_typed {
            assert_type_valid(label, &src);
        }
        let rep = check_erased_src(&src);
        assert!(
            rep.refusals
                .iter()
                .any(|r| r.code() == E_ERASED_IMPURE_EXPR),
            "`{label}` MUST emit {E_ERASED_IMPURE_EXPR}, got {:?}",
            rep.refusals
        );
    }

    let ok_src = format!(
        r#"{hdr}
ok_controls() -> int = {{
    @erased local _a = 1 ~add_pure~ 2;
    local fs = for x in [1] {{ pure_helper }};
    @erased local _b = fs[0](1);
    local f = pure_helper;
    @erased local _c = run_cb(f:);
    local r = Runner(k: 0);
    @erased local _d = r.apply_cb(f:);
    @erased local _e = ((f: int -> int) -> f(1))(f:);
    0
}};
"#
    );
    assert_type_valid("u2_pure_controls", &ok_src);
    let ok_rep = check_erased_src(&ok_src);
    assert!(
        ok_rep.refusals.is_empty(),
        "pure infix/for/punned controls must pass, got {:?}",
        ok_rep.refusals
    );
    Ok(())
}

const U3_HDR: &str = r#"
impure_helper() -> int = { out <- 1; 0 };
impure_helper2() -> int = { out <- 2; 0 };
pure_helper() -> int = 1;
"#;

#[test]
fn r6_r5_u3_ob1_param_alias_and_cb2_scoped_effects() -> TestRes {
    let base_plain = format!("{U3_HDR}\nmain() -> int = 42;\n");
    let ob1_direct = format!(
        "{U3_HDR}\n@diagnostic\ndiag_alias(cb: () -> int) -> int = {{ local alias = cb; alias() }};\nmain() -> int = 42;\n"
    );
    let ob1_wrapped = format!(
        "{U3_HDR}\n@diagnostic\ndiag_wrap(cb: () -> int) -> int = {{ local a1 = @tag cb; local a2 = a1; a2() }};\nmain() -> int = 42;\n"
    );
    let ob1_pure = format!(
        "{U3_HDR}\n@diagnostic\ndiag_pure() -> int = {{ local alias = pure_helper; alias() }};\nmain() -> int = 42;\n"
    );
    assert_type_valid("ob1_direct", &ob1_direct);
    assert_type_valid("ob1_wrapped", &ob1_wrapped);
    assert_type_valid("ob1_pure", &ob1_pure);
    assert_ne!(digest_src(&ob1_direct), digest_src(&base_plain));
    assert_ne!(digest_src(&ob1_wrapped), digest_src(&base_plain));
    assert_eq!(digest_src(&ob1_pure), digest_src(&base_plain));

    let base_main = format!("{U3_HDR}\nmain(x: int) -> int = x + 1;\n");
    for (label, stmt) in [
        (
            "cb2_block_local_alias",
            "log({ local g = impure_helper; g() });",
        ),
        (
            "cb2_block_shadow_pure",
            "log({ local pure_helper = impure_helper; pure_helper() });",
        ),
        (
            "cb2_iife_impure_arg",
            "log(((cb: () -> int) -> cb())(impure_helper));",
        ),
        ("cb2_match_binder", "log(match impure_helper { g -> g() });"),
        ("cb2_for_binder", "log(for g in [impure_helper] { g() });"),
        (
            "cb2_loop_scoped",
            "log(loop { local g = impure_helper; local _r = g(); break; });",
        ),
    ] {
        let src = format!("{U3_HDR}\nmain(x: int) -> int = {{ {stmt} x + 1 }};\n");
        assert_ne!(digest_src(&src), digest_src(&base_main), "`{label}`");
        let ob = check_oblig_src(&src);
        assert!(
            ob.diagnostics
                .iter()
                .any(|d| d.code == E_CALL_LOCATION_ESCAPE),
            "C-B2 `{label}` must emit {E_CALL_LOCATION_ESCAPE}, got {:?}",
            ob.diagnostics
        );
    }

    for (label, stmt) in [
        ("cb2_pure_block", "log({ local g = pure_helper; g() });"),
        ("cb2_pure_iife", "log(((n: int) -> n + 1)(5));"),
    ] {
        let src = format!("{U3_HDR}\nmain(x: int) -> int = {{ {stmt} x + 1 }};\n");
        assert_eq!(digest_src(&src), digest_src(&base_main), "`{label}`");
        assert!(check_oblig_src(&src).diagnostics.is_empty(), "`{label}`");
    }
    Ok(())
}

#[test]
fn r6_r5_u3_cb3_annot_args_and_hof_combinators() -> TestRes {
    let base_main = format!("{U3_HDR}\nmain(x: int) -> int = x + 1;\n");
    let annot_imp1 =
        format!("{U3_HDR}\nmain(x: int) -> int = {{ @log(impure_helper()) 0; x + 1 }};\n");
    let annot_imp2 =
        format!("{U3_HDR}\nmain(x: int) -> int = {{ @log(impure_helper2()) 0; x + 1 }};\n");
    let annot_pure = format!("{U3_HDR}\nmain(x: int) -> int = {{ @log(\"ok\") 0; x + 1 }};\n");
    let annot_top_imp = format!("{U3_HDR}\n@log(impure_helper())\nmain(x: int) -> int = x + 1;\n");
    let annot_nested_decl = format!(
        "{U3_HDR}\nmain(x: int) -> int = {{ @log(impure_helper()) local _y = 1; x + 1 }};\n"
    );
    assert_ne!(digest_src(&annot_imp1), digest_src(&base_main));
    assert_ne!(digest_src(&annot_imp1), digest_src(&annot_imp2));
    assert_ne!(digest_src(&annot_top_imp), digest_src(&base_main));
    assert_ne!(digest_src(&annot_nested_decl), digest_src(&base_main));
    assert_eq!(digest_src(&annot_pure), digest_src(&base_main));
    for (label, src) in [
        ("cb3_expr_annot_impure", &annot_imp1),
        ("cb3_top_annot_impure", &annot_top_imp),
        ("cb3_nested_decl_annot_impure", &annot_nested_decl),
    ] {
        let ob = check_oblig_src(src);
        assert!(
            ob.diagnostics
                .iter()
                .any(|d| d.code == E_CALL_LOCATION_ESCAPE),
            "C-B3 `{label}` must emit {E_CALL_LOCATION_ESCAPE}, got {:?}",
            ob.diagnostics
        );
    }
    assert!(check_oblig_src(&annot_pure).diagnostics.is_empty());

    for (label, stmt) in [
        (
            "hof_rekey_cb2",
            "log([1].rekey((k) -> k, (_v) -> impure_helper()));",
        ),
        (
            "hof_rekey_cb1",
            "log([1].rekey((_k) -> impure_helper(), (v) -> v));",
        ),
        (
            "hof_reindex_cb2",
            "log([1].reindex((k) -> k, (_v) -> impure_helper()));",
        ),
        ("hof_group", "log([1].group((_v) -> impure_helper()));"),
        ("hof_discard", "log([1].discard((_v) -> impure_helper()));"),
        (
            "hof_discard_td",
            "log([1].discardTopDown((_v) -> impure_helper()));",
        ),
    ] {
        let src = format!("{U3_HDR}\nmain(x: int) -> int = {{ {stmt} x + 1 }};\n");
        assert_ne!(digest_src(&src), digest_src(&base_main), "`{label}`");
        let ob = check_oblig_src(&src);
        assert!(
            ob.diagnostics
                .iter()
                .any(|d| d.code == E_CALL_LOCATION_ESCAPE),
            "`{label}` must emit {E_CALL_LOCATION_ESCAPE}, got {:?}",
            ob.diagnostics
        );
    }
    let hof_pure = format!(
        "{U3_HDR}\nmain(x: int) -> int = {{ log([1].rekey((k) -> k, (v) -> v)); log([1].group((v) -> v)); x + 1 }};\n"
    );
    assert_eq!(digest_src(&hof_pure), digest_src(&base_main));
    assert!(check_oblig_src(&hof_pure).diagnostics.is_empty());
    Ok(())
}

const U3_SCOPED_CASES: &[(&str, &str)] = &[
    ("sc_else_arm", "log(pure_helper() else #err(e) -> e());"),
    (
        "sc_match_guard",
        "log(match impure_helper { g where true -> g() });",
    ),
    (
        "sc_match_patterns",
        "log(match x { (a, b) -> a(), #ok(v, k: p) -> v(), [h, ..rest] -> rest(), R(f: fp, g:) -> fp(), (q is int) -> q() });",
    ),
    (
        "sc_for_guard",
        "log(for g in [impure_helper] where true { g() });",
    ),
    (
        "sc_loop_step_var",
        "log(loop step { initial f = impure_helper; initial a, b = impure_helper; f' <- 1; local _v = f(); break; });",
    ),
    (
        "sc_iife_punned",
        "local cb = impure_helper; log(((cb: () -> int) -> cb())(cb:));",
    ),
    (
        "sc_iife_default",
        "log(((cb: () -> int = impure_helper) -> cb())());",
    ),
    (
        "sc_iife_named_pure_wrapper",
        "log({ local g = @tag impure_helper; g() });",
    ),
    (
        "sc_iife_return_impure",
        "log((() -> { return impure_helper(); })());",
    ),
    ("sc_block_push_external", "log({ out <- 1; 0 });"),
    (
        "sc_block_nested_fn_decl",
        "log({ @diagnostic inner() -> int = impure_helper(); inner() });",
    ),
    (
        "sc_block_nested_bind_decl",
        "log({ @tag local g = impure_helper; g() });",
    ),
    ("sc_block_nested_push_decl", "log({ @tag out <- 1; 0 });"),
    (
        "sc_block_nested_expr_decl",
        "log({ @log(\"ok\") impure_helper(); 0 });",
    ),
    (
        "sc_hof_punned_cb",
        "local cb = impure_helper; log([1].map(cb:));",
    ),
    (
        "sc_hof_zero_param_lambda",
        "log([1].map(() -> impure_helper()));",
    ),
];

#[test]
fn r6_r5_u3_scoped_patterns_iife_and_nested_decls() -> TestRes {
    let base_main = format!("{U3_HDR}\nmain(x: int) -> int = x + 1;\n");
    for &(label, stmt) in U3_SCOPED_CASES {
        let src = format!("{U3_HDR}\nmain(x: int) -> int = {{ {stmt} x + 1 }};\n");
        assert_ne!(
            digest_src(&src),
            digest_src(&base_main),
            "`{label}` must NOT be erased from semantic digest"
        );
    }
    Ok(())
}
