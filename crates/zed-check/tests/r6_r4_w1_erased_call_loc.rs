//! Round-4 remediation regressions (`R6-R4-W1`) for `erased/*` (`R6-R4-U1`)
//! and `obligations/call_loc*` (`R6-R4-U2` + `#1077` survivor kills), verified
//! on `parse=0, resolve=0, typed=[]` programs under `CheckConfig::UNIFORM_BLOCKS`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::erased::{E_ERASED_IMPURE_EXPR, ErasedUnitReport, check_unit_erased};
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

#[test]
fn r6_r4_u1_erased_runtime_ctor_impure_fn_defaults_refused_and_overrides_accepted() -> TestRes {
    let hdr = r#"
impure_helper() -> int = { out <- 1; 0 };
pure_helper() -> int = 1;
pure_id(x: int) -> int = x;
struct Cfg { f: () -> int = impure_helper }
struct Cfg2 { f: () -> int = impure_helper, k: int = 0 }
struct OuterCfg { c: Cfg = Cfg() }
struct DataCfg { v: int = impure_helper() }
run_box(b: Cfg) -> int = (b.f)();
run_box2(b: Cfg2) -> int = (b.f)();
"#;

    let bad_cases = [
        (
            "local_ctor_impure_fn_default_direct",
            r#"
main() -> int = {
    local c = Cfg();
    @erased local _g = (c.f)();
    0
};
"#,
        ),
        (
            "local_ctor_impure_fn_default_hof",
            r#"
main() -> int = {
    local c = Cfg();
    @erased local _g = run_box(c);
    0
};
"#,
        ),
        (
            "local_partial_ctor_impure_fn_default_hof",
            r#"
main() -> int = {
    local c = Cfg2(k: 5);
    @erased local _g = run_box2(c);
    0
};
"#,
        ),
        (
            "local_nested_outer_cfg_impure_fn_default",
            r#"
main() -> int = {
    local o = OuterCfg();
    @erased local _g = (o.c.f)();
    0
};
"#,
        ),
    ];

    for (label, body) in bad_cases {
        let src = format!("{hdr}\n{body}\n");
        assert_type_valid(label, &src);
        let rep = check_erased_src(&src);
        assert!(
            rep.refusals
                .iter()
                .any(|r| r.code() == E_ERASED_IMPURE_EXPR),
            "`{label}` MUST emit E_ERASED_IMPURE_EXPR, got {:?}",
            rep.refusals
        );
    }

    // Typed record/empty-block literal fallback inside step_bind_targets.
    let rec_bad_cases = [
        (
            "typed_empty_record_impure_fn_default",
            "main() -> int = { local c: Cfg = {}; @erased local _g = (c.f)(); 0 };",
        ),
        (
            "typed_partial_record_impure_fn_default",
            "main() -> int = { local c: Cfg2 = { k: 5 }; @erased local _g = run_box2(c); 0 };",
        ),
    ];
    for (label, body) in rec_bad_cases {
        let src = format!("{hdr}\n{body}\n");
        let rep = check_erased_src(&src);
        assert!(
            rep.refusals
                .iter()
                .any(|r| r.code() == E_ERASED_IMPURE_EXPR),
            "`{label}` MUST emit E_ERASED_IMPURE_EXPR, got {:?}",
            rep.refusals
        );
    }

    // Clean positive controls (ALL `parse=0 resolve=0 typed=[]` and 0 refusals!).
    let ok_src = format!(
        r#"{hdr}
main() -> int = {{
    local c1 = Cfg(f: pure_helper);
    local c2 = Cfg2(f: pure_helper, k: 5);
    local o1 = OuterCfg(c: Cfg(f: pure_helper));
    local d1 = DataCfg();
    @erased local _e1 = (c1.f)();
    @erased local _e2 = run_box(c1);
    @erased local _e3 = run_box2(c2);
    @erased local _e4 = (o1.c.f)();
    @erased local _e5 = pure_id(d1.v);
    @erased local _e6 = pure_id(c2.k);
    0
}};
"#
    );
    assert_type_valid("u1_clean_controls", &ok_src);
    let rep_ok = check_erased_src(&ok_src);
    assert!(
        rep_ok.is_ok(),
        "R6-R4-U1 clean controls MUST have 0 refusals, got {:?}",
        rep_ok.refusals
    );
    Ok(())
}

#[test]
fn r6_r4_u2_call_loc_struct_defaults_hof_callbacks_and_survivor_kills() -> TestRes {
    let hdr = r#"
impure_helper() -> int = { out <- 1; 0 };
impure_2() -> int = { out <- 2; 0 };
impure_id(x: int) -> int = { out <- x; x };
pure_id(x: int) -> int = x;
struct Cfg { v: int = impure_helper() }
struct Cfg2 { v: int = impure_2() }
struct OuterCfg { c: Cfg = Cfg() }
struct FnBox { cb: (int) -> int }
struct DataBox { init: int = 0 }
mk() -> Cfg = Cfg();
mk_clean() -> Cfg = Cfg(v: 1);
mk_outer() -> OuterCfg = OuterCfg();
getv(c: Cfg) -> int = c.v;
get_fn() -> ((int) -> int) = impure_id;
@diagnostic
my_diag(pos: int) -> int = pos;
@diagnostic
my_diag_arr(xs: [int]) -> int = xs.len;
"#;

    // 1. U2a: Struct field defaults direct & through helpers (ALL `parse=0 resolve=0 typed=[]`!).
    let u2a_bad = [
        (
            "u2a_log_direct_ctor_default",
            "main(x: int) -> int = { local _k = 0; @log Cfg().v; x };",
        ),
        (
            "u2a_log_my_diag_ctor_default",
            "main(x: int) -> int = { local _k = 0; @log my_diag(Cfg().v); x };",
        ),
        (
            "u2a_log_my_diag_mk_helper",
            "main(x: int) -> int = { local _k = 0; @log my_diag(mk().v); x };",
        ),
        (
            "u2a_log_nested_outer_ctor_default",
            "main(x: int) -> int = { local _k = 0; @log OuterCfg().c.v; x };",
        ),
        (
            "u2a_log_my_diag_mk_outer",
            "main(x: int) -> int = { local _k = 0; @log my_diag(mk_outer().c.v); x };",
        ),
        (
            "u2a_diag_fn_local_ctor_default",
            "@diagnostic bad() -> int = { local c = Cfg(); c.v };",
        ),
        ("u2a_diag_fn_mk_v", "@diagnostic bad() -> int = mk().v;"),
        (
            "u2a_diag_fn_getv_ctor",
            "@diagnostic bad() -> int = getv(Cfg());",
        ),
        (
            "u2a_diag_fn_getv_mk",
            "@diagnostic bad() -> int = getv(mk());",
        ),
        ("u2a_diag_fn_ctor_v", "@diagnostic bad() -> int = Cfg().v;"),
    ];
    for (label, body) in u2a_bad {
        let src = format!("{hdr}\n{body}\n");
        assert_type_valid(label, &src);
        let rep = check_oblig_src(&src);
        assert!(
            rep.diagnostics
                .iter()
                .any(|d| d.code.0 == E_CALL_LOCATION_ESCAPE),
            "`{label}` MUST emit E_CALL_LOCATION_ESCAPE, got {:?}",
            rep.call_location_violations
        );
    }

    // 2. U2a digest distinctness (`@log` with effectful struct default MUST NOT be erased!).
    let base_main = format!("{hdr}\nmain(x: int) -> int = {{ local _k = 0; x }};\n");
    assert_type_valid("u2a_base_main", &base_main);
    let base_dig = digest_src(&base_main);
    for (label, stmt) in [
        ("u2a_dig_direct_cfg", "@log Cfg().v;"),
        ("u2a_dig_mk_v", "@log my_diag(mk().v);"),
        ("u2a_dig_outer_cfg", "@log OuterCfg().c.v;"),
    ] {
        let with_stmt = format!("{hdr}\nmain(x: int) -> int = {{ local _k = 0; {stmt} x }};\n");
        assert_type_valid(label, &with_stmt);
        assert_ne!(
            digest_src(&with_stmt),
            base_dig,
            "`{label}` MUST NOT be erased from semantic AST digest"
        );
    }

    // F5: `@diagnostic d2() -> int = mk().v; ... @log d2();` MUST NOT be erased!
    let f5_with = format!(
        "{hdr}\n@diagnostic d2() -> int = mk().v;\nmain(x: int) -> int = {{ local _k = 0; @log d2(); x }};\n"
    );
    let f5_without = format!(
        "{hdr}\n@diagnostic d2() -> int = mk().v;\nmain(x: int) -> int = {{ local _k = 0; x }};\n"
    );
    assert_type_valid("u2a_f5_with", &f5_with);
    assert_type_valid("u2a_f5_without", &f5_without);
    assert!(
        check_oblig_src(&f5_with)
            .diagnostics
            .iter()
            .any(|d| d.code.0 == E_CALL_LOCATION_ESCAPE),
        "F5 MUST emit E_CALL_LOCATION_ESCAPE"
    );
    assert_ne!(
        digest_src(&f5_with),
        digest_src(&f5_without),
        "F5 `@log d2()` MUST NOT be erased from digest"
    );

    // 3. U2b: HOF non-Name/non-Lambda callbacks (`if`, `match`, block, field, index, call).
    let base_flag = format!(
        "{hdr}\nmain(flag: bool, n: int, b: FnBox, fs: [(int) -> int], x: int) -> int | #outOfBounds = {{ local _k = 0; x }};\n"
    );
    assert_type_valid("u2b_base_flag", &base_flag);
    let base_flag_dig = digest_src(&base_flag);

    let u2b_stmts = [
        (
            "u2b_hof_if_impure",
            "@log [1].map(if flag { impure_id } else { pure_id });",
        ),
        (
            "u2b_hof_match_impure",
            "@log [1].map(match n { _ -> impure_id });",
        ),
        (
            "u2b_hof_block_local_impure",
            "@log [1].map({ local f = impure_id; f });",
        ),
        ("u2b_hof_field_cb", "@log [1].map(b.cb);"),
        ("u2b_hof_index_cb", "@log [1].map(fs[0]);"),
        ("u2b_hof_call_cb", "@log [1].map(get_fn());"),
    ];
    for (label, stmt) in u2b_stmts {
        let src = format!(
            "{hdr}\nmain(flag: bool, n: int, b: FnBox, fs: [(int) -> int], x: int) -> int | #outOfBounds = {{ local _k = 0; {stmt} x }};\n"
        );
        assert_type_valid(label, &src);
        let rep = check_oblig_src(&src);
        assert!(
            rep.diagnostics
                .iter()
                .any(|d| d.code.0 == E_CALL_LOCATION_ESCAPE),
            "`{label}` MUST emit E_CALL_LOCATION_ESCAPE, got {:?}",
            rep.call_location_violations
        );
        assert_ne!(
            digest_src(&src),
            base_flag_dig,
            "`{label}` MUST NOT be erased from semantic AST digest"
        );
    }

    // Specific digest collision witness from Round 4 (`if flag { impure_id }` vs `if flag { pure_id }`).
    let if_imp = format!(
        "{hdr}\nmain(flag: bool, x: int) -> int = {{ local _k = 0; @log [1].map(if flag {{ impure_id }} else {{ pure_id }}); x }};\n"
    );
    let if_pure = format!(
        "{hdr}\nmain(flag: bool, x: int) -> int = {{ local _k = 0; @log [1].map(if flag {{ pure_id }} else {{ pure_id }}); x }};\n"
    );
    assert_type_valid("u2b_if_imp", &if_imp);
    assert_type_valid("u2b_if_pure", &if_pure);
    assert_ne!(
        digest_src(&if_imp),
        digest_src(&if_pure),
        "impure-arm HOF `if` callback MUST NOT collide in digest with pure-arm HOF `if`"
    );

    // `@diagnostic` fn body with HOF `if` / `match` / `b.cb` / block callback.
    let diag_hof_if = format!(
        "{hdr}\n@diagnostic bad_hof(flag: bool, b: FnBox) -> int = {{ local _a = [1].map(if flag {{ impure_id }} else {{ pure_id }}); local _b = [1].map(b.cb); 0 }};\n"
    );
    assert_type_valid("u2b_diag_hof_if", &diag_hof_if);
    assert!(
        check_oblig_src(&diag_hof_if)
            .diagnostics
            .iter()
            .any(|d| d.code.0 == E_CALL_LOCATION_ESCAPE),
        "diag fn with HOF non-Name callbacks MUST emit E_CALL_LOCATION_ESCAPE"
    );

    // 4. #1077 survivor kills (ALL `parse=0 resolve=0 typed=[]`!).
    // 4a. Kills `U2a_frames_captured` / `K7b`: 2-level & 3-level `@diagnostic` nested wrapper capturing `h = impure_id`.
    let k7_2lvl_with = format!(
        r#"{hdr}
main(x: int) -> int = {{
    local h = impure_id;
    @diagnostic
    outer() -> int = {{
        inner() -> int = h(1);
        inner()
    }};
    @log outer();
    x
}};
"#
    );
    let k7_2lvl_without = format!(
        r#"{hdr}
main(x: int) -> int = {{
    local h = impure_id;
    @diagnostic
    outer() -> int = {{
        inner() -> int = h(1);
        inner()
    }};
    x
}};
"#
    );
    assert_type_valid("k7_2lvl_with", &k7_2lvl_with);
    assert_type_valid("k7_2lvl_without", &k7_2lvl_without);
    assert!(
        check_oblig_src(&k7_2lvl_with)
            .diagnostics
            .iter()
            .any(|d| d.code.0 == E_CALL_LOCATION_ESCAPE),
        "k7 2-level captured alias MUST emit E_CALL_LOCATION_ESCAPE"
    );
    assert_ne!(
        digest_src(&k7_2lvl_with),
        digest_src(&k7_2lvl_without),
        "k7 2-level captured alias `@log outer()` MUST NOT be erased (kills U2a_frames_captured)"
    );

    let k7_3lvl_with = format!(
        r#"{hdr}
main(x: int) -> int = {{
    local h = impure_id;
    @diagnostic
    outer() -> int = {{
        mid() -> int = {{
            inner() -> int = h(1);
            inner()
        }};
        mid()
    }};
    @log outer();
    x
}};
"#
    );
    let k7_3lvl_without = format!(
        r#"{hdr}
main(x: int) -> int = {{
    local h = impure_id;
    @diagnostic
    outer() -> int = {{
        mid() -> int = {{
            inner() -> int = h(1);
            inner()
        }};
        mid()
    }};
    x
}};
"#
    );
    assert_type_valid("k7_3lvl_with", &k7_3lvl_with);
    assert_type_valid("k7_3lvl_without", &k7_3lvl_without);
    assert!(
        check_oblig_src(&k7_3lvl_with)
            .diagnostics
            .iter()
            .any(|d| d.code.0 == E_CALL_LOCATION_ESCAPE),
        "k7 3-level captured alias MUST emit E_CALL_LOCATION_ESCAPE"
    );
    assert_ne!(
        digest_src(&k7_3lvl_with),
        digest_src(&k7_3lvl_without),
        "k7 3-level captured alias `@log outer()` MUST NOT be erased (kills U2a_frames_captured)"
    );

    // 4b. Kills `U2d_failclosed_callee` (`effect.rs:267`): field/index/`if` callee inside `@log my_diag(...)`.
    for (label, stmt) in [
        ("u2d_field_callee", "@log my_diag((b.cb)(1));"),
        ("u2d_index_callee", "@log my_diag(fs[0](1));"),
        (
            "u2d_if_callee",
            "@log my_diag((if flag { impure_id } else { impure_id })(1));",
        ),
    ] {
        let src = format!(
            "{hdr}\nmain(flag: bool, n: int, b: FnBox, fs: [(int) -> int], x: int) -> int | #outOfBounds = {{ local _k = 0; {stmt} x }};\n"
        );
        assert_type_valid(label, &src);
        assert!(
            check_oblig_src(&src)
                .diagnostics
                .iter()
                .any(|d| d.code.0 == E_CALL_LOCATION_ESCAPE),
            "`{label}` MUST emit E_CALL_LOCATION_ESCAPE"
        );
        assert_ne!(
            digest_src(&src),
            base_flag_dig,
            "`{label}` MUST NOT be erased (kills U2d_failclosed_callee)"
        );
    }

    // 4c. Kills `K11c` (`call_loc_hash.rs:168`): top-level `@diagnostic` `Decl::Expr` with observable effect.
    let k11c_a = format!("{hdr}\n@diagnostic\nimpure_id(1);\n");
    let k11c_b = format!("{hdr}\n@diagnostic\nimpure_id(2);\n");
    assert_ne!(
        digest_src(&k11c_a),
        digest_src(&k11c_b),
        "top-level effectful `@diagnostic` Decl::Expr MUST NOT be erased (kills K11c)"
    );

    // 5. Clean positive controls (ALL `parse=0 resolve=0 typed=[]`, 0 violations!).
    let clean_src = format!(
        r#"{hdr}
@diagnostic
ok_override() -> int = Cfg(v: 1).v;
@diagnostic
ok_mk_clean() -> int = mk_clean().v;
main(flag: bool, n: int, s: DataBox, x: int) -> int = {{
    local _k = 0;
    @log my_diag(Cfg(v: 1).v);
    @log my_diag(mk_clean().v);
    @log ok_override();
    @log ok_mk_clean();
    @log [1].map(if flag {{ pure_id }} else {{ pure_id }});
    @log [1].map(match n {{ _ -> pure_id }});
    @log [s.init].map(pure_id);
    x
}};
"#
    );
    assert_type_valid("u2_clean_controls", &clean_src);
    let rep_clean = check_oblig_src(&clean_src);
    assert!(
        rep_clean.call_location_violations.is_empty(),
        "R6-R4-U2 clean controls MUST have 0 violations, got {:?}",
        rep_clean.call_location_violations
    );

    // 5b. Labeled HOF callback position (`f:` non-last vs `init:` data-labeled, plus unknown label).
    let bad_labeled_fold = format!(
        "{hdr}\nmain(b: FnBox, x: int) -> int = {{ local _k = 0; @log [1].fold(f: b.cb, init: 0); x }};\n"
    );
    let base_fnbox = format!("{hdr}\nmain(b: FnBox, x: int) -> int = {{ local _k = 0; x }};\n");
    assert!(
        check_oblig_src(&bad_labeled_fold)
            .diagnostics
            .iter()
            .any(|d| d.code.0 == E_CALL_LOCATION_ESCAPE),
        "labeled callback `fold(f: b.cb, init: 0)` MUST emit E_CALL_LOCATION_ESCAPE"
    );
    assert_ne!(
        digest_src(&bad_labeled_fold),
        digest_src(&base_fnbox),
        "labeled callback `fold(f: b.cb, init: 0)` MUST NOT be erased"
    );
    let bad_custom_lbl = format!(
        "{hdr}\nmain(b: FnBox, x: int) -> int = {{ local _k = 0; @log [1].map(custom: b.cb); x }};\n"
    );
    assert!(
        check_oblig_src(&bad_custom_lbl)
            .diagnostics
            .iter()
            .any(|d| d.code.0 == E_CALL_LOCATION_ESCAPE),
        "custom-labeled tail callback `map(custom: b.cb)` MUST emit E_CALL_LOCATION_ESCAPE"
    );
    assert_ne!(
        digest_src(&bad_custom_lbl),
        digest_src(&base_fnbox),
        "custom-labeled tail callback `map(custom: b.cb)` MUST NOT be erased"
    );
    let ok_labeled_fold = format!(
        "{hdr}\npure_fold(acc: int, v: int) -> int = acc + v;\nmain(s: DataBox, x: int) -> int = {{ local _k = 0; @log [1].fold(f: pure_fold, init: s.init); x }};\n"
    );
    let ok_labeled_fold_base = format!(
        "{hdr}\npure_fold(acc: int, v: int) -> int = acc + v;\nmain(s: DataBox, x: int) -> int = {{ local _k = 0; x }};\n"
    );
    let rep_ok_fold = check_oblig_src(&ok_labeled_fold);
    assert!(
        rep_ok_fold.call_location_violations.is_empty(),
        "data-labeled `fold(f: pure_fold, init: s.init)` MUST have 0 violations, got {:?}",
        rep_ok_fold.call_location_violations
    );
    assert_eq!(
        digest_src(&ok_labeled_fold),
        digest_src(&ok_labeled_fold_base),
        "pure data-labeled `fold(f: pure_fold, init: s.init)` SHOULD erase identically"
    );

    // Pure overridden `Cfg(v: 1)` `@log` statement IS erasable from digest!
    let clean_with =
        format!("{hdr}\nmain(x: int) -> int = {{ local _k = 0; @log Cfg(v: 1).v; x }};\n");
    assert_type_valid("u2_clean_override_erased", &clean_with);
    assert_eq!(
        digest_src(&clean_with),
        base_dig,
        "explicitly overridden pure `@log Cfg(v: 1).v;` SHOULD erase identically"
    );
    Ok(())
}
