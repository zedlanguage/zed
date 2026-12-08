//! Round-6 cross-review remediation regressions (`R6-R6-W1`) for:
//! - `R6-R6-U1`: `struct_import` canonical field-order & default-precedence
//!   alignment with `record.rs`, transitive `@erased` propagation across
//!   struct import edges, and nested `Decl::Struct` indexing,
//! - `R6-R6-U2`: `@erased` purity for named-before-positional IIFE calls,
//!   `Expr::Match` arm binder & result `CallableOrigin` propagation, and
//!   2-binder `for _i -> f in ...` comprehensions,
//! - `R6-R6-U3`: `obligations/call_loc*` named-before-positional IIFE frames,
//!   scoped `Match`/`Else` callback binders in HOF positions, top-level &
//!   nested `Decl::{Struct, Expr, Push, IndexedDef}` checking and `Domain::Zir`
//!   semantic hashing,
//! - `R6-R6-U6`: `#1077` single-site revert survivor kills (punned arg origin,
//!   `Expr::Annotated` in diagnostic call args, and free combinator digests).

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
        "`{label}` parse errors: {:?}",
        parsed.errors
    );
    assert!(
        resolved.errors.is_empty(),
        "`{label}` resolve errors: {:?}",
        resolved.errors
    );
    assert!(
        typed.diags.as_slice().is_empty(),
        "`{label}` type diagnostics: {:?}",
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

fn count_erased_code(rep: &ErasedUnitReport, code: &str) -> usize {
    rep.refusals.iter().filter(|r| r.code() == code).count()
}

fn count_oblig_code(rep: &ObligationsReport, code: &str) -> usize {
    rep.diagnostics
        .iter()
        .filter(|d| d.code.as_str() == code)
        .count()
}

const IMPURE_HDR: &str = r#"
impure_helper() -> int = { out <- 1; 0 };
pure_helper() -> int = 7;
pure_id(x: int) -> int = x;
impure_id(x: int) -> int = { out <- 1; x };
run(f: () -> int) -> int = f();
"#;

#[test]
fn r6_r6_u1_struct_import_defaults_order_and_transitive_erased() -> TestRes {
    let hdr = format!(
        "{IMPURE_HDR}
struct BaseImp {{ s: int = impure_helper(), a: int = 1 }}
struct RedeclNoDef {{ import BaseImp, s: int }}
struct MidOverridePure {{ import BaseImp, s: int = 0 }}
struct SubFromMidPure {{ import MidOverridePure }}
struct DirectFirst {{ x: int = 10, import BaseImp }}
struct LeftNoDef {{ s: int }}
struct RightImpDef {{ s: int = impure_helper() }}
struct DiamondSecond {{ import LeftNoDef, import RightImpDef }}
struct GrandNoDef {{ s: int }}
struct MidAddsImp {{ import GrandNoDef, s: int = impure_helper() }}
struct SubThreeHop {{ import MidAddsImp }}
struct Grand {{ g: int = 1 }}
@erased
struct MidErased {{ import Grand }}
struct SubErased {{ import MidErased, y: int = 2 }}
struct ShadowUnErased {{ import MidErased, g: int = 9 }}
"
    );
    for (label, body) in [
        (
            "redecl_no_def",
            "f() -> int = { @erased local _v = RedeclNoDef(); 0 };",
        ),
        (
            "diamond_second_def",
            "f() -> int = { @erased local _v = DiamondSecond(); 0 };",
        ),
        (
            "three_hop_mid_adds_imp",
            "f() -> int = { @erased local _v = SubThreeHop(); 0 };",
        ),
        (
            "direct_first_named_misses_s",
            "f() -> int = { @erased local _v = DirectFirst(x: 42); 0 };",
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        assert_type_valid(label, &src);
        let rep = check_erased_src(&src);
        assert!(
            count_erased_code(&rep, E_ERASED_IMPURE_EXPR) >= 1,
            "`{label}` must refuse impure imported default: {:?}",
            rep.refusals
        );
    }
    let pos_miss = format!("{hdr}\nf() -> int = {{ @erased local _v = DirectFirst(42); 0 }};\n");
    assert!(count_erased_code(&check_erased_src(&pos_miss), E_ERASED_IMPURE_EXPR) >= 1);
    let pos_both =
        format!("{hdr}\nf() -> int = {{ @erased local _v = DirectFirst(42, 99); 0 }};\n");
    assert_eq!(
        count_erased_code(&check_erased_src(&pos_both), E_ERASED_IMPURE_EXPR),
        0
    );
    for (label, body) in [
        (
            "mid_override_pure",
            "f() -> int = { @erased local _v = SubFromMidPure(); 0 };",
        ),
        (
            "direct_first_supplies_s",
            "f() -> int = { @erased local _v = DirectFirst(x: 42, s: 99); 0 };",
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        assert_type_valid(label, &src);
        let rep = check_erased_src(&src);
        assert_eq!(
            count_erased_code(&rep, E_ERASED_IMPURE_EXPR),
            0,
            "`{label}` must be pure (zero FP): {:?}",
            rep.refusals
        );
    }
    Ok(())
}

#[test]
fn r6_r6_u1_transitive_erased_struct_import_and_shadow() -> TestRes {
    let hdr = "
struct Grand { g: int = 1 }
@erased
struct MidErased { import Grand }
struct SubErased { import MidErased, y: int = 2 }
struct ShadowUnErased { import MidErased, g: int = 9 }
";
    let bad_read = format!("{hdr}\nf(s: SubErased) -> int = s.g;\n");
    assert_type_valid("transitive_erased_read", &bad_read);
    let (rep, interner) = check_erased_with_interner(&bad_read);
    assert!(
        count_erased_code(&rep, E_ERASED_RUNTIME_READ) >= 1,
        "SubErased.g must refuse runtime read: {:?}",
        rep.refusals
    );
    let plan = rep
        .layouts
        .iter()
        .find(|l| interner.resolve(l.struct_name) == Some("SubErased"))
        .ok_or("missing layout plan")?;
    let rt_names: Vec<&str> = plan
        .runtime_fields
        .iter()
        .filter_map(|s| interner.resolve(*s))
        .collect();
    assert_eq!(
        rt_names,
        vec!["y"],
        "SubErased runtime_fields must exclude erased g"
    );

    let ok_shadow = format!("{hdr}\nf(s: ShadowUnErased) -> int = s.g;\n");
    assert_type_valid("shadow_unerased", &ok_shadow);
    let rep_ok = check_erased_src(&ok_shadow);
    assert_eq!(
        count_erased_code(&rep_ok, E_ERASED_RUNTIME_READ),
        0,
        "ShadowUnErased.g must be runtime-readable: {:?}",
        rep_ok.refusals
    );
    Ok(())
}

#[test]
fn r6_r6_u1_nested_struct_decls_in_erased_and_call_loc() -> TestRes {
    let nested_erased_bad = format!(
        "{IMPURE_HDR}
outer_bad() -> int {{
    struct Inner {{ k: int = impure_helper() }}
    @erased local _x = Inner();
    0
}}
"
    );
    assert_type_valid("nested_struct_erased_bad", &nested_erased_bad);
    let rep = check_erased_src(&nested_erased_bad);
    assert!(
        count_erased_code(&rep, E_ERASED_IMPURE_EXPR) >= 1,
        "nested Decl::Struct impure default must be refused in `@erased`: {:?}",
        rep.refusals
    );

    let nested_erased_import = format!(
        "{IMPURE_HDR}
outer_imp() -> int {{
    struct B {{ k: int = impure_helper() }}
    struct C {{ import B }}
    @erased local _x = C();
    0
}}
"
    );
    assert_type_valid("nested_struct_import_erased", &nested_erased_import);
    let rep_imp = check_erased_src(&nested_erased_import);
    assert!(
        count_erased_code(&rep_imp, E_ERASED_IMPURE_EXPR) >= 1,
        "nested imported Decl::Struct impure default must be refused: {:?}",
        rep_imp.refusals
    );

    // `callLocation`: nested Decl::Struct with impure default constructed in `@diagnostic`.
    let nested_cl_bad = format!(
        "{IMPURE_HDR}
@diagnostic
diag_ctor() -> int {{
    struct B {{ k: int = impure_helper() }}
    struct C {{ import B }}
    local _c = C();
    0
}}
"
    );
    assert_type_valid("nested_struct_call_loc_bad", &nested_cl_bad);
    let ob_bad = check_oblig_src(&nested_cl_bad);
    assert!(
        count_oblig_code(&ob_bad, E_CALL_LOCATION_ESCAPE) >= 1,
        "constructing nested struct with impure default inside `@diagnostic` must fail: {:?}",
        ob_bad.diagnostics
    );

    // Declaring a struct inside `@diagnostic` without constructing it must NOT FP.
    let nested_cl_unused = format!(
        "{IMPURE_HDR}
@diagnostic
diag_decl_only() -> int {{
    struct Unused {{ k: int = impure_helper() }}
    0
}}
"
    );
    assert_type_valid("nested_struct_unused_in_diag", &nested_cl_unused);
    let ob_unused = check_oblig_src(&nested_cl_unused);
    assert_eq!(
        count_oblig_code(&ob_unused, E_CALL_LOCATION_ESCAPE),
        0,
        "declaring struct inside `@diagnostic` without calling ctor must not FP: {:?}",
        ob_unused.diagnostics
    );
    Ok(())
}

#[test]
fn r6_r6_u2_erased_iife_named_match_origins_and_for_two_binder() -> TestRes {
    let hdr = format!(
        "{IMPURE_HDR}
struct FnBox {{ cb: () -> int, val: int }}
id_int(x: int) -> int = x;
"
    );
    // Impure cases that MUST be refused.
    for (label, body) in [
        (
            "iife_named_before_pos_1",
            "f() -> int = { @erased local _x = ((a: int, g: () -> int) -> g())(0, g: impure_helper); 0 };",
        ),
        (
            "match_result_origin",
            "f() -> int = { local g = match impure_helper { q -> q }; @erased local _x = g(); 0 };",
        ),
        (
            "match_arm_hof_call",
            "f() -> int = { @erased local _x = match impure_helper { q -> run(q) }; 0 };",
        ),
        (
            "match_ctor_impure_cb",
            "f() -> int = { local b = FnBox(cb: impure_helper, val: 1); @erased local _x = match b { FnBox(cb: q, val: _) -> q() }; 0 };",
        ),
        (
            "match_ctor_param_cb",
            "f(b: FnBox) -> int = { @erased local _x = match b { FnBox(cb: q, val: _) -> q() }; 0 };",
        ),
        (
            "match_tuple_cb",
            "f() -> int = { local p = (1, impure_helper); @erased local _x = match p { (_, q) -> q() }; 0 };",
        ),
        (
            "match_list_cb",
            "f() -> int = { local xs = [impure_helper]; @erased local _x = match xs { [q] -> q(), _ -> 0 }; 0 };",
        ),
        (
            "for_two_binder_array",
            "f() -> int = { @erased local _xs = for _i -> g in [impure_helper] { g() }; 0 };",
        ),
        (
            "for_two_binder_map",
            "f() -> int = { @erased local _xs = for _k -> g in { 0 -> impure_helper } { g() }; 0 };",
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        assert_type_valid(label, &src);
        let rep = check_erased_src(&src);
        assert!(
            count_erased_code(&rep, E_ERASED_IMPURE_EXPR) >= 1,
            "`{label}` must be refused with E_ERASED_IMPURE_EXPR: {:?}",
            rep.refusals
        );
    }
    let iife_pos = format!(
        "{hdr}\nf() -> int = {{ @erased local _x = ((g: () -> int, a: () -> int) -> g())(a: impure_helper, g: pure_helper); 0 }};\n"
    );
    assert_type_valid("iife_pos_first_arg", &iife_pos);
    assert!(count_erased_code(&check_erased_src(&iife_pos), E_ERASED_IMPURE_EXPR) >= 1);
    Ok(())
}

#[test]
fn r6_r6_u2_erased_clean_zero_fp_controls() -> TestRes {
    let hdr = format!(
        "{IMPURE_HDR}
struct FnBox {{ cb: () -> int, val: int }}
id_int(x: int) -> int = x;
"
    );
    for (label, body) in [
        (
            "iife_named_pure",
            "f() -> int = { @erased local _x = ((a: int, g: () -> int) -> g())(0, g: pure_helper); 0 };",
        ),
        (
            "match_pure_binder",
            "f() -> int = { @erased local _x = match pure_helper { q -> q() }; 0 };",
        ),
        (
            "match_pure_branches",
            "f(x: int) -> int = { local g = match x { 0 -> pure_helper, _ -> pure_helper }; @erased local _x = g(); 0 };",
        ),
        (
            "match_non_arrow_field",
            "f(b: FnBox) -> int = { @erased local _x = match b { FnBox(cb: _, val: v) -> id_int(v) }; 0 };",
        ),
        (
            "match_unused_cb_binder",
            "f(b: FnBox) -> int = { @erased local _x = match b { FnBox(cb: _q, val: _) -> pure_helper() }; 0 };",
        ),
        (
            "for_two_binder_pure",
            "f() -> int = { @erased local _xs = for _i -> g in [pure_helper] { g() }; 0 };",
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        assert_type_valid(label, &src);
        let rep = check_erased_src(&src);
        assert_eq!(
            count_erased_code(&rep, E_ERASED_IMPURE_EXPR),
            0,
            "`{label}` must have 0 false positives: {:?}",
            rep.refusals
        );
    }
    Ok(())
}

#[test]
fn r6_r6_u3_call_loc_iife_match_else_hof_and_decls() -> TestRes {
    let hdr = format!(
        "{IMPURE_HDR}
struct CbBox {{ cb: (int) -> int }}
pure_inc(x: int) -> int = x + 1;
fallible_cb(flag: bool) -> ((int) -> int) | #err((int) -> int) = if flag {{ pure_id }} else {{ #err(impure_id) }};
"
    );
    // Impure / escaping cases in `callLocation`.
    for (label, body) in [
        (
            "iife_named_before_pos",
            "@diagnostic\nf() -> int = ((a: int, g: () -> int) -> g())(0, g: impure_helper);",
        ),
        (
            "match_shadows_pure_in_map",
            "@diagnostic\nf() -> int | #notFound = ([1].map(match impure_id { pure_id -> pure_id }))[0];",
        ),
        (
            "match_box_cb_in_map",
            "@diagnostic\nf(b: CbBox) -> int | #notFound = ([1].map(match b.cb { q -> q }))[0];",
        ),
        (
            "else_binder_cb_in_map",
            "@diagnostic\nf(flag: bool) -> int | #notFound = ([1].map(fallible_cb(flag) else #err(q) -> q))[0];",
        ),
    ] {
        let src = format!("{hdr}\n{body}\n");
        assert_type_valid(label, &src);
        let ob = check_oblig_src(&src);
        assert!(
            count_oblig_code(&ob, E_CALL_LOCATION_ESCAPE) >= 1,
            "`{label}` must produce E_CALL_LOCATION_ESCAPE: {:?}",
            ob.diagnostics
        );
    }
    for (label, body) in [
        (
            "top_struct_call_loc_default",
            "struct Leak { ln: int = callLocation.line }",
        ),
        (
            "nested_struct_call_loc_default",
            "f() -> int = { struct Leak { ln: int = callLocation.line } 0 };",
        ),
        (
            "nested_indexed_def_call_loc",
            "f() -> int | #notFound = { local a[i in 0..<2] = callLocation.line; a[0] };",
        ),
        ("top_expr_call_loc", "callLocation;\n"),
    ] {
        let ob = check_oblig_src(body);
        assert!(
            count_oblig_code(&ob, E_CALL_LOCATION_ESCAPE) >= 1,
            "`{label}`: {:?}",
            ob.diagnostics
        );
    }
    let clean_match = format!(
        "{hdr}\n@diagnostic\nf(x: int) -> int | #notFound = ([1].map(match x {{ 0 -> pure_id, _ -> pure_inc }}))[0];\n"
    );
    assert_type_valid("clean_binder_free_match_map", &clean_match);
    let ob_clean = check_oblig_src(&clean_match);
    assert_eq!(
        count_oblig_code(&ob_clean, E_CALL_LOCATION_ESCAPE),
        0,
        "{:?}",
        ob_clean.diagnostics
    );
    Ok(())
}

#[test]
fn r6_r6_u3_nested_decl_and_stmt_digest_non_collision_and_erasure() -> TestRes {
    // Nested `Decl::Struct` distinct defaults must produce distinct ZIR digests.
    let s1 = "f() -> int = { struct S { x: int = 1 } 0 };";
    let s2 = "f() -> int = { struct S { x: int = 2 } 0 };";
    assert_type_valid("nested_struct_d1", s1);
    assert_type_valid("nested_struct_d2", s2);
    assert_ne!(
        digest_src(s1),
        digest_src(s2),
        "nested Decl::Struct defaults must hash"
    );

    // Nested `Stmt::IndexedDef` distinct values must produce distinct ZIR digests.
    let idx1 = "f() -> int | #notFound = { local a[i in 0..<2] = i + 1; a[0] };";
    let idx2 = "f() -> int | #notFound = { local a[i in 0..<2] = i + 2; a[0] };";
    assert_type_valid("nested_idx_d1", idx1);
    assert_type_valid("nested_idx_d2", idx2);
    assert_ne!(
        digest_src(idx1),
        digest_src(idx2),
        "nested IndexedDef must hash"
    );

    // Non-diag `Stmt::Push` must hash (distinct values -> distinct digests), while
    // pure `@diagnostic` port push MUST erase cleanly!
    let p_non_diag_1 = "f(out: int) -> int = { out <- 1; 0 };";
    let p_non_diag_2 = "f(out: int) -> int = { out <- 2; 0 };";
    assert_ne!(
        digest_src(p_non_diag_1),
        digest_src(p_non_diag_2),
        "non-diag push must NOT collide in ZIR digest"
    );

    let p_diag_with = "@diagnostic\nlog_port = 0;\nf() -> int = { log_port <- 1; 0 };";
    let p_diag_without = "@diagnostic\nlog_port = 0;\nf() -> int = 0;";
    assert_eq!(
        digest_src(p_diag_with),
        digest_src(p_diag_without),
        "pure push to @diagnostic port must erase identically"
    );

    let p_diag_impure_1 = format!(
        "{IMPURE_HDR}\n@diagnostic\nlog_port = 0;\nf() -> int = {{ log_port <- impure_helper() + 1; 0 }};"
    );
    let p_diag_impure_2 = format!(
        "{IMPURE_HDR}\n@diagnostic\nlog_port = 0;\nf() -> int = {{ log_port <- impure_helper() + 2; 0 }};"
    );
    assert_ne!(
        digest_src(&p_diag_impure_1),
        digest_src(&p_diag_impure_2),
        "impure push to @diagnostic port must NOT be erased"
    );

    // Top-level `Decl::Push` with impure value vs pure value.
    let top_p1 =
        format!("{IMPURE_HDR}\n@diagnostic\nlog_port = 0;\nlog_port <- impure_helper() + 1;\n");
    let top_p2 =
        format!("{IMPURE_HDR}\n@diagnostic\nlog_port = 0;\nlog_port <- impure_helper() + 2;\n");
    assert_ne!(
        digest_src(&top_p1),
        digest_src(&top_p2),
        "impure top-level Decl::Push must NOT be erased"
    );
    Ok(())
}

#[test]
fn r6_r6_u6_survivor_kills_punned_annot_and_free_combinators() -> TestRes {
    // Survivor Kill 1 (`erased/walk/origin.rs:447-449`): runtime punned-arg binding.
    let pun_bad = format!(
        "{IMPURE_HDR}
f() -> int {{
    local f = impure_helper;
    local g = ((f: () -> int) -> f)(f:);
    @erased local _x = run(g);
    0
}}
"
    );
    assert_type_valid("survivor1_pun_bad", &pun_bad);
    let rep_pun = check_erased_src(&pun_bad);
    assert!(
        count_erased_code(&rep_pun, E_ERASED_IMPURE_EXPR) >= 1,
        "runtime punned-arg callable must preserve Impure origin: {:?}",
        rep_pun.refusals
    );

    let pun_ok = format!(
        "{IMPURE_HDR}
f() -> int {{
    local f = pure_helper;
    local g = ((f: () -> int) -> f)(f:);
    @erased local _x = run(g);
    0
}}
"
    );
    assert_type_valid("survivor1_pun_ok", &pun_ok);
    assert_eq!(
        count_erased_code(&check_erased_src(&pun_ok), E_ERASED_IMPURE_EXPR),
        0
    );

    // Survivor Kill 2 (`obligations/call_loc_hash/effect.rs:442-448`):
    // `Expr::Annotated` inside diagnostic call argument must NOT be erased when impure.
    let ann_imp_1 = format!("{IMPURE_HDR}\nf() -> int = {{ log(@tag(impure_helper()) 0); 0 }};");
    let ann_imp_2 = format!("{IMPURE_HDR}\nf() -> int = {{ log(@tag(impure_helper()) 1); 0 }};");
    assert_ne!(
        digest_src(&ann_imp_1),
        digest_src(&ann_imp_2),
        "impure Expr::Annotated arg inside log() must NOT be erased"
    );
    let ann_pure_1 = "f() -> int = { log(@tag(0) 0); 0 };";
    let ann_pure_2 = "f() -> int = 0;";
    assert_eq!(
        digest_src(ann_pure_1),
        digest_src(ann_pure_2),
        "pure Expr::Annotated arg inside log() must erase cleanly"
    );
    Ok(())
}

#[test]
fn r6_r6_u6_survivor_kill_free_combinators_discard_and_reindex() -> TestRes {
    // Survivor Kill 3 (`obligations/call_loc_hash/effect.rs:458`):
    // Free-function `discard` and `reindex` with impure callbacks in `@log(...)` must NOT erase.
    let disc_1 = format!(
        "{IMPURE_HDR}\nf() -> int = @log(discard([1], (_v: int) -> impure_helper() > 0)) 0;"
    );
    let disc_2 = format!(
        "{IMPURE_HDR}\nf() -> int = @log(discard([2], (_v: int) -> impure_helper() > 0)) 0;"
    );
    assert_ne!(
        digest_src(&disc_1),
        digest_src(&disc_2),
        "impure free-function discard in @log(...) must NOT be erased"
    );

    let reidx_1 = format!(
        "{IMPURE_HDR}\nf() -> int = @log(reindex([1], (k: int) -> k, (_v: int) -> impure_helper())) 0;"
    );
    let reidx_2 = format!(
        "{IMPURE_HDR}\nf() -> int = @log(reindex([2], (k: int) -> k, (_v: int) -> impure_helper())) 0;"
    );
    assert_ne!(
        digest_src(&reidx_1),
        digest_src(&reidx_2),
        "impure free-function reindex in @log(...) must NOT be erased"
    );

    let disc_pure = "f() -> int = @log(discard([1], (_v: int) -> false)) 0;";
    let disc_bare = "f() -> int = 0;";
    assert_eq!(
        digest_src(disc_pure),
        digest_src(disc_bare),
        "pure free-function discard in @log(...) must erase cleanly"
    );
    Ok(())
}

#[test]
fn r6_r6_cov_erased_nested_and_block_origins() -> TestRes {
    // Exercises `erased/nested_decls.rs` across loop/indexed/push/return/type/struct
    // forms, nested struct ctor destructuring (`RecvKind::Struct`), and
    // `erased/walk/block_origin.rs` (`expr_references_any_sym` & `Loop`).
    let nested_src = format!(
        "{IMPURE_HDR}
struct FnBox {{ cb: () -> int, val: int }}
struct OuterBox {{ inner: FnBox }}
out <- 1;
top_arr[i in 0..<2] = i with top_arr[0] = 0;
top_bind = 1;
1;
run_q(q: () -> int) -> int = q();
nested_forms(b: FnBox, ob: OuterBox) -> int = {{
    type MyFn = () -> int;
    struct LocalS {{ x: int = impure_helper() }}
    a[i in 0..<2] = i with a[0] = 0;
    local _st = loop {{
        initial arr[i in 0..<2] = 0;
        initial k: int = 0;
        k' <- k + 1;
        break;
    }};
    @erased local _s = LocalS();
    @erased local _m1 = match b {{ FnBox(cb: q, val: _) -> {{ local _t = 1; q() }} }};
    @erased local _m2 = match b {{ FnBox(cb: q, val: _) -> ({{ q: }}).q() }};
    @erased local _m3 = match b {{ FnBox(cb: q, val: _) -> (() -> q())() }};
    @erased local _m4 = match b {{ FnBox(cb: q, val: _) -> run_q(q:) }};
    @erased local _m5 = match ob {{ OuterBox(inner: FnBox(cb: q, val: _)) -> q() }};
    @erased local _lp = {{ local g = loop {{ break; }}; 0 }};
    return a[0];
}};
"
    );
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &nested_src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "nested_src parse errors: {:?}",
        parsed.errors
    );
    let rep = check_erased_src(&nested_src);
    assert!(
        count_erased_code(&rep, E_ERASED_IMPURE_EXPR) >= 6,
        "expected >= 6 impure refusals across nested struct + match arms: {:?}",
        rep.refusals
    );
    Ok(())
}

#[test]
fn r6_r6_cov_call_loc_hash_and_nested_scopes() -> TestRes {
    // Exercises `call_loc_hash.rs`, `effect_scope.rs`, and `nested.rs` across
    // annotated statements, top-level push keys, nested Decl::Push/IndexedDef,
    // typed/indexed loop initializers, match tuple/ctor/record/list-rest binders,
    // punned IIFE callable args, and match/block/annotated callbacks in HOF positions.
    let scope_src = format!(
        "{IMPURE_HDR}
struct FnBox {{ cb: () -> int, val: int }}
@diagnostic
log_port = 0;
log_port[impure_helper()] <- 0;
pure_zero() -> int = 0;
f(x: int, unk_fn: () -> int) -> int = {{
    @log(0) 0;
    @diagnostic log_port[0] <- 1;
    log(loop {{ initial n: int = 0; initial a[i in 0..<2] = 0; while false; n' <- 1; break; }});
    log(match (impure_helper, 1) {{ (g, _) -> g() }});
    log(match FnBox(cb: impure_helper, val: 1) {{ FnBox(cb: g, val: _) -> g() }});
    log(match {{ cb: impure_helper }} {{ {{ cb: g }} -> g() }});
    log(match [impure_helper] {{ [g, ..rest] -> g(), _ -> 0 }});
    log({{ a[i in 0..<2] = i with a[0] = impure_helper(); a[0] }});
    log({{ @tag(0) local b[0] = impure_helper() with b[j in 0..<1] = 0; b[0] }});
    log({{ ((impure_helper: () -> int) -> impure_helper())(impure_helper:) }});
    log({{ ((pure_zero: () -> int) -> pure_zero())(pure_zero:) }});
    log({{ ((unk_fn: () -> int) -> unk_fn())(unk_fn:) }});
    x
}};
@diagnostic
diag_hof(x: int) -> int = {{
    local _a = [1].map(match x {{ 0 -> @tag impure_id, _ -> {{ local g = pure_id; g }} }});
    local _b = [1].map((pure_id else #err -> pure_id));
    local _c = [1].fold(init: 0, f: (_a: int, _b: int) -> 0);
    local _d = [1].map(match (x, pure_id) {{ (0, g) -> g, _ -> pure_id }});
    0
}};
"
    );
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &scope_src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "scope_src parse errors: {:?}",
        parsed.errors
    );
    let ob = check_oblig_src(&scope_src);
    assert!(
        count_oblig_code(&ob, E_CALL_LOCATION_ESCAPE) >= 1,
        "diag_hof match annotated impure_id must report escape: {:?}",
        ob.diagnostics
    );
    let d1 = digest_src(&scope_src);
    let pure_annot_stmt = "f() -> int = { @log(0) 0; 1 };";
    let bare_stmt = "f() -> int = 1;";
    assert_eq!(digest_src(pure_annot_stmt), digest_src(bare_stmt));
    assert_ne!(d1, digest_src(bare_stmt));
    Ok(())
}
