//! Round-7 cross-review remediation regressions (`R6-R7-W1`) for:
//! - `R6-R7-U2`: canonical `DeclId` struct keying & lexical scoping across
//!   `@erased`, `callLocation`, and `UnitStructTable`,
//! - `R6-R7-U3`: `@erased` left-to-right sibling default interleaving, untyped
//!   lambda params (`UnknownFn`), and nested decl/default capture scanning in
//!   `expr_references_any_sym`,
//! - `R6-R7-U4`: `obligations/call_loc*` lambda parameter default effects,
//!   reversed LIFO sibling `callLocation` defaults, pure IIFE zero-FP in
//!   `@diagnostic`, and sequential IIFE default digest non-collision,
//! - `R6-R7-U6`: positional lambda binding (`J7`, `J2`, `J1`, `J3`),
//! - `R6-R7-U7`: `#1077` survivor kills (`M01`/`U1a`, `M04`/`U2a`, `M06`,
//!   `M07`/`U2b`, `M12`/`U3a`, `M13`/`U3b`).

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

fn check_erased_src(src: &str) -> ErasedUnitReport {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    check_unit_erased(&parsed.arena, &parsed.top_decls, &interner)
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

const HDR: &str = r#"
impure_helper() -> int = { out <- 1; 0 };
pure_helper() -> int = 7;
pure_id(x: int) -> int = x;
impure_id(x: int) -> int = { out <- 1; x };
@diagnostic
log(v: int) -> int = v;
"#;

#[test]
fn r6_r7_u2_decl_id_struct_isolation_erased_and_call_loc() -> TestRes {
    // 1. Cross-function same-named nested structs in `@erased`: pure in f1, impure in f2.
    let cross_erased = format!(
        "{HDR}
f1() -> int {{
    struct Inner {{ k: int = 1 }}
    @erased local _x = Inner();
    0
}}
f2() -> int {{
    struct Inner {{ k: int = impure_helper() }}
    @erased local _x = Inner();
    0
}}
"
    );
    assert_type_valid("u2_cross_erased", &cross_erased);
    let rep = check_erased_src(&cross_erased);
    assert_eq!(
        count_erased_code(&rep, E_ERASED_IMPURE_EXPR),
        1,
        "only f2's Inner() must be refused (f1's Inner is pure): {:?}",
        rep.refusals
    );

    // 2. Shadowing top-level struct with block-local `@erased` struct and vice versa.
    let shadow_erased = "
struct S { ghost: int = 1 }
ok_top(s: S) -> int = s.ghost;
bad_inner() -> int {
    @erased
    struct S { ghost: int = 2 }
    local s: S = S(ghost: 2);
    s.ghost
}
";
    assert_type_valid("u2_shadow_erased", shadow_erased);
    let rep_s = check_erased_src(shadow_erased);
    assert_eq!(
        count_erased_code(&rep_s, E_ERASED_RUNTIME_READ),
        1,
        "only bad_inner's shadowed S.ghost must be refused: {:?}",
        rep_s.refusals
    );

    // 3. Reverse direction: top-level `@erased` struct shadowed by plain inner struct.
    let shadow_plain = "
@erased
struct S { ghost: int = 1 }
ok_inner() -> int {
    struct S { ghost: int = 2 }
    local s: S = S(ghost: 2);
    s.ghost
}
";
    assert_type_valid("u2_shadow_plain", shadow_plain);
    let rep_p = check_erased_src(shadow_plain);
    assert_eq!(
        count_erased_code(&rep_p, E_ERASED_RUNTIME_READ),
        0,
        "plain inner S.ghost must NOT inherit top-level @erased S.ghost: {:?}",
        rep_p.refusals
    );

    // 4. Cross-function same-named nested structs in `@diagnostic` (`callLocation`).
    let cross_diag = format!(
        "{HDR}
@diagnostic
d1() -> int {{
    struct Inner {{ k: int = 1 }}
    local _x = Inner();
    0
}}
@diagnostic
d2() -> int {{
    struct Inner {{ k: int = impure_helper() }}
    local _x = Inner();
    0
}}
"
    );
    assert_type_valid("u2_cross_diag", &cross_diag);
    let ob = check_oblig_src(&cross_diag);
    assert_eq!(
        count_oblig_code(&ob, E_CALL_LOCATION_ESCAPE),
        1,
        "only d2's Inner() must trigger E_CALL_LOCATION_ESCAPE: {:?}",
        ob.diagnostics
    );

    // 5. Same-named nested struct in digest erasure: pure erases, impure does not.
    let dig_imp = format!(
        "{HDR}
f1() -> int {{ struct Inner {{ k: int = 1 }} @log(Inner().k) 0 }}
f2() -> int {{ struct Inner {{ k: int = impure_helper() }} @log(Inner().k) 0 }}
"
    );
    let dig_base = format!(
        "{HDR}
f1() -> int {{ struct Inner {{ k: int = 1 }} 0 }}
f2() -> int {{ struct Inner {{ k: int = impure_helper() }} 0 }}
"
    );
    let dig_pure_erased = format!(
        "{HDR}
f1() -> int {{ struct Inner {{ k: int = 1 }} @log(Inner().k) 0 }}
f2() -> int {{ struct Inner {{ k: int = impure_helper() }} 0 }}
"
    );
    assert_type_valid("u2_dig_imp", &dig_imp);
    assert_eq!(
        digest_src(&dig_pure_erased),
        digest_src(&dig_base),
        "pure f1 Inner() inside @log(...) must erase cleanly"
    );
    assert_ne!(
        digest_src(&dig_imp),
        digest_src(&dig_base),
        "impure f2 Inner() inside @log(...) must NOT be erased when f1 defines pure Inner"
    );
    Ok(())
}

#[test]
fn r6_r7_u3_erased_sibling_defaults_untyped_lambda_and_nested_match_captures() -> TestRes {
    // 1. Top-level `@erased` fn sibling default bypass.
    let top_sib = "@erased\nbad_spec(cb: () -> int, x: int = cb()) -> int = x;\n";
    assert_type_valid("u3_top_sib", top_sib);
    assert!(
        count_erased_code(&check_erased_src(top_sib), E_ERASED_IMPURE_EXPR) >= 1,
        "sibling default cb() inside @erased fn must be refused"
    );

    // 2. `@erased` lambda sibling default bypass.
    let lam_sib = "f() -> int = { @erased local _h = (cb: () -> int, x: int = cb()) -> x; 0 };\n";
    assert_type_valid("u3_lam_sib", lam_sib);
    assert!(
        count_erased_code(&check_erased_src(lam_sib), E_ERASED_IMPURE_EXPR) >= 1,
        "sibling default cb() inside @erased lambda must be refused"
    );

    // 3. Non-erased struct param sibling default zero-FP control.
    let ok_plain = "
@erased
struct ErasedS { ghost: int = 0 }
struct PlainS { ghost: int = 0 }
ok_plain(r: PlainS, x: int = r.ghost) -> int = x;
";
    assert_type_valid("u3_ok_plain", ok_plain);
    assert_eq!(
        count_erased_code(&check_erased_src(ok_plain), E_ERASED_RUNTIME_READ),
        0,
        "non-erased PlainS sibling default r.ghost must have 0 FP"
    );

    // 4. Untyped lambda parameter classified as UnknownFn (refused both directly and passed to HOF).
    let untyped_lam = "
apply_cb(cb: () -> int) -> int = cb();
f() -> int = {
    local h: (() -> int) -> int = (cb) -> { @erased local _x = apply_cb(cb); 0 };
    h(() -> 1)
};
";
    assert_type_valid("u3_untyped_lam", untyped_lam);
    assert!(
        count_erased_code(&check_erased_src(untyped_lam), E_ERASED_IMPURE_EXPR) >= 1,
        "untyped lambda param passed to HOF inside @erased must be refused as UnknownFn"
    );

    // 5. `Expr::Match` arm nested `Decl::Function`, `Decl::Struct`, and `Expr::Lambda` default captures.
    for (label, body) in [
        (
            "match_nested_fn",
            "f() -> int = { local g = match impure_helper { q -> { wrap() -> int = q(); wrap } }; @erased local _x = g(); 0 };",
        ),
        (
            "match_nested_struct_def",
            "f() -> int = { local g = match impure_helper { q -> { struct W { v: int = q() } () -> W().v } }; @erased local _x = g(); 0 };",
        ),
        (
            "match_lambda_param_default",
            "f() -> int = { local g = match impure_helper { q -> ((x: int = q()) -> x) }; @erased local _x = g(); 0 };",
        ),
    ] {
        let src = format!("{HDR}\n{body}\n");
        let rep = check_erased_src(&src);
        assert!(
            count_erased_code(&rep, E_ERASED_IMPURE_EXPR) >= 1,
            "`{label}` must propagate match-arm capture into @erased: {:?}",
            rep.refusals
        );
    }
    Ok(())
}

#[test]
fn r6_r7_u4_call_loc_lambda_defaults_sibling_escape_and_pure_iife_zero_fp() -> TestRes {
    // 1. Well-typed 1-arg lambda with default inside `@diagnostic` and `@log(...)` digest.
    let lam_def_diag = format!(
        "{HDR}
@diagnostic
d() -> int | #notFound = ([1].map((_d: int = impure_helper()) -> 0))[0];
"
    );
    assert_type_valid("u4_lam_def_diag", &lam_def_diag);
    assert!(
        count_oblig_code(&check_oblig_src(&lam_def_diag), E_CALL_LOCATION_ESCAPE) >= 1,
        "impure lambda parameter default inside @diagnostic must be refused"
    );
    let lam_def_log_a = format!(
        "{HDR}\nf() -> int | #notFound = {{ _ = log(([1].map((_d: int = impure_helper()) -> 0))[0]); 0 }};\n"
    );
    let lam_def_log_b = format!("{HDR}\nf() -> int | #notFound = 0;\n");
    assert_type_valid("u4_lam_def_log_a", &lam_def_log_a);
    assert_type_valid("u4_lam_def_log_b", &lam_def_log_b);
    assert_ne!(
        digest_src(&lam_def_log_a),
        digest_src(&lam_def_log_b),
        "impure lambda param default in log(...) must NOT be erased"
    );

    // 2. Sibling-parameter `callLocation` escape into runtime `==`.
    let sib_loc = "
sneaky(loc: int = callLocation, alias: int = loc) -> int = alias;
bad_eq() -> bool = sneaky() == sneaky();
";
    assert!(
        count_oblig_code(&check_oblig_src(sib_loc), E_CALL_LOCATION_ESCAPE) >= 1,
        "sibling default `alias = loc` must inherit callLocation taint"
    );
    let sib_hash_a = "f(loc: int = callLocation, alias: int = loc) -> int = 1;\n";
    let sib_hash_b = "f(loc: int = callLocation, alias: int = loc) -> int = 2;\n";
    assert_ne!(digest_src(sib_hash_a), digest_src(sib_hash_b));

    // 3. Pure IIFE zero-FP in `@diagnostic`.
    let pure_iife = format!(
        "{HDR}
@diagnostic
d() -> int = ((g: () -> int) -> g())(pure_helper);
"
    );
    assert_type_valid("u4_pure_iife", &pure_iife);
    let ob_pure = check_oblig_src(&pure_iife);
    assert_eq!(
        count_oblig_code(&ob_pure, E_CALL_LOCATION_ESCAPE),
        0,
        "pure IIFE inside @diagnostic must have 0 FP: {:?}",
        ob_pure.diagnostics
    );

    // 4. Effectful IIFE sibling default must NOT be erased in ZIR digest.
    let iife_sib_a = format!(
        "{HDR}
f() -> int = {{ log(((a: () -> int, g: () -> int = a) -> g())(impure_helper)); 0 }};
"
    );
    let iife_sib_b = format!("{HDR}\nf() -> int = 0;\n");
    assert_ne!(
        digest_src(&iife_sib_a),
        digest_src(&iife_sib_b),
        "effectful IIFE sibling default inside log(...) must NOT be erased"
    );
    Ok(())
}

#[test]
fn r6_r7_u6_and_u7_positional_lambda_and_survivor_kills() -> TestRes {
    // `J7` / `J2` / `M04` / `U2a`: positional lambda binding (`@erased` INSIDE lambda body!).
    let j7 = format!(
        "{HDR}
k(imp: () -> int) -> int = ((f: () -> int, g: () -> int) -> {{ @erased local _x = f(); 0 }})(g: imp, pure_helper);
"
    );
    assert_type_valid("j7_pos", &j7);
    assert!(
        count_erased_code(&check_erased_src(&j7), E_ERASED_IMPURE_EXPR) >= 1,
        "J7: pos 0 (`g: imp`) binds `f`, so `@erased f()` must be refused"
    );

    let j2_bad = format!(
        "{HDR}
k(imp: () -> int) -> int = ((f: () -> int, g: () -> int) -> {{ @erased local _x = f(); 0 }})(g: imp, f: pure_helper);
"
    );
    assert_type_valid("j2_bad", &j2_bad);
    assert!(
        count_erased_code(&check_erased_src(&j2_bad), E_ERASED_IMPURE_EXPR) >= 1,
        "J2: pos 0 (`g: imp`) binds `f`, so `@erased f()` must be refused"
    );

    let j2_clean = format!(
        "{HDR}
k(imp: () -> int) -> int = ((f: () -> int, g: () -> int) -> {{ @erased local _x = g(); 0 }})(g: imp, f: pure_helper);
"
    );
    assert_type_valid("j2_clean", &j2_clean);
    assert_eq!(
        count_erased_code(&check_erased_src(&j2_clean), E_ERASED_IMPURE_EXPR),
        0,
        "J2 clean control: pos 1 (`f: pure_helper`) binds `g`, so `@erased g()` must be pure"
    );

    // `M01` / `U1a`: DirectFirst field order (direct field `x` at pos 0 before imported `s` at pos 1).
    let m01_named_miss = format!(
        "{HDR}
struct BaseImp {{ s: int = impure_helper(), a: int = 1 }}
struct DirectFirst {{ x: int = 10, import BaseImp }}
f() -> int = {{ @erased local _v = DirectFirst(x: 42); 0 }};
"
    );
    let m01_named_hit = format!(
        "{HDR}
struct BaseImp {{ s: int = impure_helper(), a: int = 1 }}
struct DirectFirst {{ x: int = 10, import BaseImp }}
f() -> int = {{ @erased local _v = DirectFirst(x: 42, s: 99); 0 }};
"
    );
    assert_type_valid("m01_named_miss", &m01_named_miss);
    assert_type_valid("m01_named_hit", &m01_named_hit);
    assert!(count_erased_code(&check_erased_src(&m01_named_miss), E_ERASED_IMPURE_EXPR) >= 1);
    assert_eq!(
        count_erased_code(&check_erased_src(&m01_named_hit), E_ERASED_IMPURE_EXPR),
        0
    );
    let m01_pos_miss = format!(
        "{HDR}
struct BaseImp {{ s: int = impure_helper(), a: int = 1 }}
struct DirectFirst {{ x: int = 10, import BaseImp }}
f() -> int = {{ @erased local _v = DirectFirst(42); 0 }};
"
    );
    let m01_pos_hit = format!(
        "{HDR}
struct BaseImp {{ s: int = impure_helper(), a: int = 1 }}
struct DirectFirst {{ x: int = 10, import BaseImp }}
f() -> int = {{ @erased local _v = DirectFirst(42, 99); 0 }};
"
    );
    assert!(count_erased_code(&check_erased_src(&m01_pos_miss), E_ERASED_IMPURE_EXPR) >= 1);
    assert_eq!(
        count_erased_code(&check_erased_src(&m01_pos_hit), E_ERASED_IMPURE_EXPR),
        0
    );

    // `M06` & `M07` / `U2b`: runtime-bound list/map iterated in 2-binder `for` inside `@erased`.
    let m06_list = format!(
        "{HDR}
f() -> int = {{
    local xs = [impure_helper];
    @erased local _r = for _i -> g in xs {{ g() }};
    0
}};
"
    );
    let m07_map = format!(
        "{HDR}
f() -> int = {{
    local m = {{ 0 -> impure_helper }};
    @erased local _r = for _k -> g in m {{ g() }};
    0
}};
"
    );
    assert_type_valid("m06_list", &m06_list);
    assert_type_valid("m07_map", &m07_map);
    assert!(count_erased_code(&check_erased_src(&m06_list), E_ERASED_IMPURE_EXPR) >= 1);
    assert!(count_erased_code(&check_erased_src(&m07_map), E_ERASED_IMPURE_EXPR) >= 1);

    // `M12` / `U3a`: positional IIFE in `call_loc_hash` digest.
    let m12_a = format!(
        "{HDR}\nf() -> int = {{ log(((a: () -> int = pure_helper, b: () -> int = pure_helper) -> a())(b: impure_helper, a: pure_helper)); 0 }};\n"
    );
    let m12_b = format!("{HDR}\nf() -> int = 0;\n");
    assert_ne!(
        digest_src(&m12_a),
        digest_src(&m12_b),
        "M12: pos 0 (`b: impure_helper`) binds `a`, so `a()` inside log(...) must NOT erase"
    );
    let m12_pure = format!(
        "{HDR}\nf() -> int = {{ log(((a: () -> int = pure_helper, b: () -> int = pure_helper) -> b())(b: impure_helper, a: pure_helper)); 0 }};\n"
    );
    assert_eq!(
        digest_src(&m12_pure),
        digest_src(&m12_b),
        "M12 clean control: pos 1 (`a: pure_helper`) binds `b`, so `b()` erases"
    );

    // `M13` / `U3b`: helper fn containing `[1].map(match b.cb { q -> q })` called from `@diagnostic` & `log(...)`.
    let m13_diag = format!(
        "{HDR}
struct CbBox {{ cb: (int) -> int }}
helper(b: CbBox) -> int | #notFound = ([1].map(match b.cb {{ q -> q }}))[0];
@diagnostic
caller(b: CbBox) -> int | #notFound = helper(b);
"
    );
    assert_type_valid("m13_diag", &m13_diag);
    assert!(
        count_oblig_code(&check_oblig_src(&m13_diag), E_CALL_LOCATION_ESCAPE) >= 1,
        "M13: calling helper with match-bound unknown callback from @diagnostic must fail"
    );
    let m13_log_a = format!(
        "{HDR}
struct CbBox {{ cb: (int) -> int }}
helper(b: CbBox) -> int | #notFound = ([1].map(match b.cb {{ q -> q }}))[0];
caller(b: CbBox) -> int = {{ log(helper(b)); 0 }};
"
    );
    let m13_log_b = format!(
        "{HDR}
struct CbBox {{ cb: (int) -> int }}
helper(b: CbBox) -> int | #notFound = ([1].map(match b.cb {{ q -> q }}))[0];
caller(b: CbBox) -> int = 0;
"
    );
    assert_ne!(
        digest_src(&m13_log_a),
        digest_src(&m13_log_b),
        "M13: helper with unknown callback inside log(...) must NOT erase"
    );
    Ok(())
}

#[test]
fn r6_r7_cov_nested_decl_exprs_and_iife_call_loc_defaults() -> TestRes {
    // Exercise `erased/walk_step.rs::push_nested_decl_exprs` across all nested decl forms
    // inside `match` arms where `PurityScanner` does not pre-mark the inner decl impure.
    for (label, body) in [
        (
            "match_fn_returns_q",
            "f() -> int = { local g = match impure_helper { q -> { @pure h(x: int = 0) -> (() -> int) = q; h() } }; @erased local _r = g(); 0 };",
        ),
        (
            "match_struct_default_q",
            "f() -> int = { local g = match impure_helper { q -> { struct W { cb: () -> int = q } W().cb } }; @erased local _r = g(); 0 };",
        ),
        (
            "match_bind_push_indexed_q",
            "f() -> int = { local g = match impure_helper { q -> { local a[i in 0..<1] = 1 with a[0] = 2; local v = q; v } }; @erased local _r = g(); 0 };",
        ),
        (
            "match_push_decl_q",
            "f() -> int = { local g = match impure_helper { q -> { out[0] <- 1; q } }; @erased local _r = g(); 0 };",
        ),
    ] {
        let src = format!("{HDR}\n{body}\n");
        let rep = check_erased_src(&src);
        assert!(
            count_erased_code(&rep, E_ERASED_IMPURE_EXPR) >= 1,
            "`{label}` must catch nested decl reference to impure binder: {:?}",
            rep.refusals
        );
    }

    // Exercise `obligations/call_loc_walk.rs` omitted IIFE parameter defaults
    // (direct `callLocation` default in normal + `@memoized`, non-`callLocation` default,
    // and omitted defaultless parameter).
    let iife_call_loc = format!(
        "{HDR}
normal_leak() -> int = ((x: int = callLocation) -> x)();
@memoized
memo_leak() -> int = ((x: int = callLocation) -> x)();
non_cl_def() -> int = ((x: int = 1 + 2, y: int) -> x + y)();
"
    );
    let ob = check_oblig_src(&iife_call_loc);
    assert!(
        count_oblig_code(&ob, E_CALL_LOCATION_ESCAPE) >= 2,
        "omitted IIFE callLocation defaults in normal + @memoized must trigger E_CALL_LOCATION_ESCAPE: {:?}",
        ob.diagnostics
    );
    Ok(())
}
