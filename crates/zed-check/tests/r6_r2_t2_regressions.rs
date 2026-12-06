//! Adversarial soundness regressions for Ring-`R6` erasure & `callLocation`
//! enforcement:
//! - `@erased` expression annotations, LIFO-scoped nested `@erased`
//!   declarations, first-class impure callables & function-typed parameters,
//!   and lexical-shadow precision controls.
//! - Position-sensitive `callLocation` diagnostic sink checking,
//!   non-diagnostic port-write rejection inside `@diagnostic`, value-position
//!   & nested-function semantic AST digest distinctness, and unified
//!   `is_effective_diagnostic_sink` behavior.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::erased::{E_ERASED_IMPURE_EXPR, E_ERASED_RUNTIME_READ, check_unit_erased};
use zed_check::obligations::{
    CallLocationEscapeKind, CheckBuildPolicy, E_CALL_LOCATION_ESCAPE, check_unit_obligations,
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
fn r6_r2_u2_vector_a_expr_annotations_never_upgrade_runtime_value_position() -> TestRes {
    let header = "@erased(ghost)\nstruct Secret { ghost: int = 1, val: int = 2 }\n";
    let bad_cases = [
        (
            "add_erased",
            "leak(s: Secret) -> int = 1 + (@erased s.ghost);",
        ),
        ("add_law", "leak(s: Secret) -> int = 1 + (@law s.ghost);"),
        (
            "add_proof",
            "leak(s: Secret) -> int = 1 + (@proof s.ghost);",
        ),
        (
            "add_law_arg",
            "leak(s: Secret) -> int = 1 + (@law(true) s.ghost);",
        ),
        (
            "decl_law_arg",
            "@law(true)\nleak(s: Secret) -> int = s.ghost;",
        ),
        (
            "decl_proof_arg",
            "@proof(true)\nleak(s: Secret) -> int = s.ghost;",
        ),
        (
            "block_tail",
            "leak(s: Secret) -> int = { @erased s.ghost };",
        ),
        (
            "bind_rhs",
            "leak(s: Secret) -> int = { local x = @erased s.ghost; x };",
        ),
    ];
    for (label, body) in bad_cases {
        let rep = parse_erased(&format!("{header}{body}\n"));
        let rt_reads = rep
            .refusals
            .iter()
            .filter(|r| r.code() == E_ERASED_RUNTIME_READ)
            .count();
        assert_eq!(
            rt_reads, 1,
            "Vector A `{label}` must emit E_ERASED_RUNTIME_READ, got {:?}",
            rep.refusals
        );
    }

    // Positive duals: discarded spec statements and genuine spec bodies remain clean.
    let ok_src = format!(
        "{header}\
         ok_stmt(s: Secret) -> int = {{ @erased s.ghost; (@erased s.ghost); s.val }};\n\
         @erased ok_nested_spec(s: Secret) -> int = (@law s.ghost) + (@proof s.ghost);\n\
         @law ok_bare_law(s: Secret) -> bool = s.ghost >= 0;\n\
         @proof ok_bare_proof(s: Secret) -> bool = s.ghost >= 0;\n"
    );
    let rep_ok = parse_erased(&ok_src);
    assert!(
        rep_ok.is_ok(),
        "Vector A positive controls must pass, got {:?}",
        rep_ok.refusals
    );
    assert!(rep_ok.spec_reads_verified >= 6);
    Ok(())
}

#[test]
fn r6_r2_u2_vector_b_nested_erased_decls_scoped_lifo() -> TestRes {
    let header = "@erased(ghost)\nstruct Secret { ghost: int = 1, val: int = 2 }\n";
    let bad_cases = [
        (
            "nested_erased_bind",
            "leak(s: Secret) -> int = { @erased local g = s.ghost; g };",
        ),
        (
            "nested_erased_fn",
            "leak(s: Secret) -> int = { @erased get_g() -> int = s.ghost; get_g() };",
        ),
        (
            "nested_law_bind",
            "leak(s: Secret) -> int = { @law local p = s.ghost >= 0; if p { 1 } else { 0 } };",
        ),
        (
            "nested_proof_bind",
            "leak(s: Secret) -> int = { @proof local pf = s.ghost; pf };",
        ),
        (
            "nested_erased_indexed",
            "leak(s: Secret) -> int = { @erased dp[i in 0..<2] = s.ghost + i; dp[0] };",
        ),
        (
            "nested_erased_restored_after_inner_shadow",
            "leak(s: Secret) -> int = { @erased local g = s.ghost; local _u = { local g = 1; g }; g };",
        ),
        (
            "nested_erased_captured_by_pure_fn",
            "leak(s: Secret) -> int = { @erased local g = s.ghost; helper() -> int = g; helper() };",
        ),
        (
            "top_level_law_called_at_runtime",
            "@law law_g(s: Secret) -> bool = s.ghost >= 0;\nleak(s: Secret) -> bool = law_g(s);",
        ),
    ];
    for (label, body) in bad_cases {
        let rep = parse_erased(&format!("{header}{body}\n"));
        assert!(
            rep.refusals
                .iter()
                .any(|r| r.code() == E_ERASED_RUNTIME_READ),
            "Vector B `{label}` must emit E_ERASED_RUNTIME_READ, got {:?}",
            rep.refusals
        );
    }

    let ok_src = format!(
        "{header}\
         ok_same_scope_shadow(s: Secret) -> int = {{\n\
             @erased local g = s.ghost;\n\
             local g = s.val;\n\
             g\n\
         }};\n\
         ok_inner_erased_pops_cleanly(s: Secret) -> int = {{\n\
             local g = s.val;\n\
             local _u = {{ @erased local g = s.ghost; @ensure(g >= 0) 0 }};\n\
             g\n\
         }};\n\
         ok_spec_reads_nested_erased(s: Secret) -> int = {{\n\
             @erased local g = s.ghost;\n\
             @erased get_g() -> int = g + s.ghost;\n\
             @ensure(g >= 0 && get_g() >= 0) s.val\n\
         }};\n"
    );
    let rep_ok = parse_erased(&ok_src);
    assert!(
        rep_ok.is_ok(),
        "Vector B positive controls must pass, got {:?}",
        rep_ok.refusals
    );
    Ok(())
}

#[test]
fn r6_r2_u2_vector_c_and_n6_first_class_impure_callables_and_fn_params() -> TestRes {
    let prelude = r#"
impure_helper() -> int = { out <- 1; 0 };
impure_io(x: int) -> int = { out <- x; x };
pure_helper() -> int = 1;
pure_id(x: int) -> int = x;
call_it(f: () -> int) -> int = f();
apply1(f: int -> int, x: int) -> int = f(x);
"#;
    let escape_cases = [
        (
            "fn_as_arg",
            "@erased(g) struct A { g: int = call_it(impure_helper), v: int = 0 }",
        ),
        (
            "map_impure_callback",
            "@erased(g) struct S { g: int = [1].map(impure_io).count(), v: int = 0 }",
        ),
        (
            "top_level_alias",
            "ih_alias = impure_helper;\n@erased(g) struct A { g: int = ih_alias(), v: int = 0 }",
        ),
        (
            "local_alias",
            "@erased(g) struct A { g: int = { local f = impure_helper; f() }, v: int = 0 }",
        ),
        (
            "collection_element",
            "@erased(g) struct A { g: int = [impure_helper][0](), v: int = 0 }",
        ),
        (
            "builtin_as_value_direct",
            "@erased(g) struct A { g: int = apply1(println, 1), v: int = 0 }",
        ),
        (
            "builtin_as_value_in_helper",
            "wrap_bi() -> int = apply1(println, 1);\n@erased(g) struct A { g: int = wrap_bi(), v: int = 0 }",
        ),
        (
            "transitive_hof_helper",
            "wrap_hof() -> int = call_it(impure_helper);\n@erased(g) struct A { g: int = wrap_hof(), v: int = 0 }",
        ),
        (
            "erased_top_binding",
            "@erased bad: int = call_it(impure_helper);",
        ),
        (
            "if_selected_impure",
            "@erased(g) struct A { g: int = (if true { impure_helper } else { pure_helper })(), v: int = 0 }",
        ),
        (
            "param_default_impure",
            "dflt(f: () -> int = impure_helper) -> int = f();\n@erased(g) struct A { g: int = dflt(), v: int = 0 }",
        ),
        (
            "lambda_returning_impure",
            "@erased(g) struct A { g: int = (() -> impure_helper)()(), v: int = 0 }",
        ),
        (
            "fn_typed_param_direct_call",
            "f(cb: () -> int) -> int = { @erased local g: int = cb(); 0 };",
        ),
        (
            "fn_typed_param_passed_to_hof",
            "f(cb: () -> int) -> int = { @erased local g: int = call_it(cb); 0 };",
        ),
        (
            "fn_typed_param_via_closure",
            "f(cb: () -> int) -> int = { local h = () -> cb(); @erased local g: int = h(); 0 };",
        ),
        (
            "fn_typed_param_via_nested_fn",
            "f(cb: () -> int) -> int = { run_cb() -> int = cb(); @erased local g: int = run_cb(); 0 };",
        ),
        (
            "fn_type_alias_param_to_hof",
            "type Cb = () -> int;\nf(cb: Cb) -> int = { @erased local g: int = call_it(cb); 0 };",
        ),
        (
            "runtime_impure_lambda_called_in_erased",
            "f(out: int) -> int = { local lam = (x: int) -> { out <- x; x }; @erased local g = lam(1); 0 };",
        ),
        (
            "runtime_impure_nested_fn_called_in_erased",
            "f(out: int) -> int = { do_io() -> int = { out <- 1; 0 }; @erased local g = do_io(); 0 };",
        ),
        (
            "untyped_param_invoked_in_erased",
            "f(cb) -> int = { @erased local g = cb(); 0 };",
        ),
        (
            "array_of_fn_param_invoked_in_erased",
            "f(fns: [() -> int]) -> int = { @erased local g = fns[0](); 0 };",
        ),
        (
            "runtime_alias_called_in_erased",
            "f() -> int = { local h = impure_helper; @erased local g = h(); 0 };",
        ),
    ];
    for (label, case_src) in escape_cases {
        let rep = parse_erased(&format!("{prelude}\n{case_src}\n"));
        assert!(
            rep.refusals
                .iter()
                .any(|r| r.code() == E_ERASED_IMPURE_EXPR),
            "Vector C escape `{label}` must emit E_ERASED_IMPURE_EXPR, got {:?}",
            rep.refusals
        );
    }

    // Positive controls + lexically shadowed pure bindings (ALL MUST PASS with 0 refusals!).
    let ok_src = format!(
        "{prelude}\n\
         shadow(impure_helper: int) -> int = impure_helper + 1;\n\
         expired(now: int) -> int = now + 1;\n\
         @erased(g1, g2, g3, g4, g5, g6, g7, g8)\n\
         struct PureControls {{\n\
             g1: int = call_it(pure_helper),\n\
             g2: int = {{ local f = pure_helper; f() }},\n\
             g3: int = {{ local now = 3; now + 1 }},\n\
             g4: int = shadow(5) + expired(6),\n\
             g5: int = ((run: () -> int) -> run())(pure_helper),\n\
             g6: int = (() -> pure_helper)()(),\n\
             g7: int = [pure_helper][0](),\n\
             g8: int = {{ local f = (x: int) -> x + 1; f(5) }},\n\
             v: int = 0,\n\
         }}\n\
         ok_rt_run() -> int = ((run: () -> int) -> run())(pure_helper);\n\
         ok_data_param(x: int) -> int = {{ @erased local g = pure_id(x); x }};\n\
         ok_untyped_data_param(x) -> int = {{ @erased local g = pure_id(x); x }};\n"
    );
    let rep_ok = parse_erased(&ok_src);
    assert!(
        rep_ok.is_ok(),
        "positive controls must pass with 0 refusals, got {:?}",
        rep_ok.refusals
    );
    Ok(())
}

#[test]
fn r6_r2_u3_vector_a_call_location_value_escapes_and_effectful_diag_rejected() -> TestRes {
    let diag_hdr = "@diagnostic\ndiag_id(x: int) -> int = x;\nhelper(v: int) -> int = v + 1;\n";
    let value_escapes: &[(&str, &str, CallLocationEscapeKind)] = &[
        (
            "diag_id_return",
            "leak(loc: int = callLocation) -> int = diag_id(loc);",
            CallLocationEscapeKind::PureValueReturn,
        ),
        (
            "diag_id_eq",
            "leak(loc: int = callLocation) -> bool = diag_id(loc) == 0;",
            CallLocationEscapeKind::EqualityOrComparison,
        ),
        (
            "diag_id_if_cond",
            "leak(loc: int = callLocation) -> int = if diag_id(loc) > 0 { 1 } else { 0 };",
            CallLocationEscapeKind::EqualityOrComparison,
        ),
        (
            "diag_id_arith",
            "leak(x: int, loc: int = callLocation) -> int = x + diag_id(loc);",
            CallLocationEscapeKind::PureComputation,
        ),
        (
            "diag_id_arg",
            "leak(loc: int = callLocation) -> int = helper(diag_id(loc));",
            CallLocationEscapeKind::PureComputation,
        ),
        (
            "diag_id_local_bind",
            "leak(loc: int = callLocation) -> int = { local r = diag_id(loc); r };",
            CallLocationEscapeKind::PureComputation,
        ),
        (
            "diag_id_method_ufcs",
            "leak(loc: int = callLocation) -> int = loc.diag_id();",
            CallLocationEscapeKind::PureValueReturn,
        ),
        (
            "diag_id_infix",
            "leak(loc: int = callLocation) -> int = loc ~diag_id~ 1;",
            CallLocationEscapeKind::PureValueReturn,
        ),
        (
            "builtin_trace_return",
            "leak(loc: int = callLocation) -> int = trace(loc);",
            CallLocationEscapeKind::PureValueReturn,
        ),
        (
            "builtin_trace_eq",
            "leak(loc: int = callLocation) -> bool = trace(loc) == 0;",
            CallLocationEscapeKind::EqualityOrComparison,
        ),
        (
            "builtin_log_return",
            "leak(loc: int = callLocation) -> int = log(loc);",
            CallLocationEscapeKind::PureValueReturn,
        ),
        (
            "builtin_assert_return",
            "leak(loc: int = callLocation) -> int = assert(loc);",
            CallLocationEscapeKind::PureValueReturn,
        ),
        (
            "annot_log_return",
            "leak(loc: int = callLocation) -> int = @log loc;",
            CallLocationEscapeKind::PureValueReturn,
        ),
        (
            "annot_log_arith",
            "leak(loc: int = callLocation) -> int = 1 + (@log loc);",
            CallLocationEscapeKind::PureComputation,
        ),
        (
            "steal_loc_zero_arg_call",
            "@diagnostic\nsteal_loc(loc: int = callLocation) -> int = loc;\nleak() -> int = steal_loc();",
            CallLocationEscapeKind::PureValueReturn,
        ),
        (
            "nested_diag_steal_call",
            "leak(loc: int = callLocation) -> int = { @diagnostic steal() -> int = loc; steal() };",
            CallLocationEscapeKind::PureValueReturn,
        ),
        (
            "nested_diag_steal_value",
            "leak(loc: int = callLocation) -> int = { @diagnostic steal() -> int = loc; steal };",
            CallLocationEscapeKind::PureValueReturn,
        ),
        (
            "diag_external_port_write",
            "@diagnostic\nbad_io(pos: int) -> int = { out <- pos; pos };",
            CallLocationEscapeKind::PureComputation,
        ),
        (
            "diag_mut_method_call",
            "@diagnostic\nbad_mut(xs: [int], pos: int) -> int = { xs*.push(pos); pos };",
            CallLocationEscapeKind::PureComputation,
        ),
    ];

    for &(label, body, expected_kind) in value_escapes {
        let rep = parse_obligations(&format!("{diag_hdr}{body}\n"));
        assert!(
            rep.diagnostics
                .iter()
                .any(|d| d.code.0 == E_CALL_LOCATION_ESCAPE),
            "U3 Vector A `{label}` must emit E_CALL_LOCATION_ESCAPE, got {:?}",
            rep.call_location_violations
        );
        assert!(
            rep.call_location_violations
                .iter()
                .any(|v| v.kind == expected_kind),
            "U3 Vector A `{label}` expected {:?}, got {:?}",
            expected_kind,
            rep.call_location_violations
        );
    }

    // Positive duals: discarded statement-position diagnostic sinks & diagnostic log port pass cleanly!
    let ok_src = format!(
        "{diag_hdr}\
         @diagnostic\n\
         steal_loc(loc: int = callLocation) -> int = loc;\n\
         @diagnostic\n\
         ok_log_port(pos: int = callLocation) -> int = {{ log[0] <- pos; 0 }};\n\
         ok_caller(x: int, loc: int = callLocation) -> int = {{\n\
             diag_id(loc);\n\
             trace(loc);\n\
             log(loc);\n\
             assert(x >= 0, loc);\n\
             loc.diag_id();\n\
             @log loc;\n\
             log(steal_loc());\n\
             if x > 0 {{ diag_id(loc); }};\n\
             x + 1\n\
         }};\n"
    );
    let rep_ok = parse_obligations(&ok_src);
    assert!(
        rep_ok.call_location_violations.is_empty(),
        "U3 positive controls must have 0 violations, got {:?}",
        rep_ok.call_location_violations
    );
    assert!(rep_ok.call_location_uses_valid >= 6);
    Ok(())
}

#[test]
fn r6_r2_u3_vector_b_and_n4_semantic_digest_distinctness_and_stmt_erasure() -> TestRes {
    let diag_hdr = "@diagnostic\nmy_diag(pos: int) -> int = pos;\n";
    let distinct_pairs = [
        (
            "value_return_diag",
            format!("{diag_hdr}f(x: int) -> int = my_diag(1);\n"),
            format!("{diag_hdr}f(x: int) -> int = my_diag(2);\n"),
        ),
        (
            "value_arith_diag",
            format!("{diag_hdr}f(x: int) -> int = x + my_diag(1);\n"),
            format!("{diag_hdr}f(x: int) -> int = x + my_diag(2);\n"),
        ),
        (
            "value_arith_trace",
            "f(x: int) -> int = x + trace(1);\n".to_owned(),
            "f(x: int) -> int = x + trace(2);\n".to_owned(),
        ),
        (
            "value_if_cond_diag",
            format!("{diag_hdr}f(x: int) -> int = if my_diag(1) > 0 {{ 1 }} else {{ 0 }};\n"),
            format!("{diag_hdr}f(x: int) -> int = if my_diag(2) > 0 {{ 1 }} else {{ 0 }};\n"),
        ),
        (
            "value_bind_rhs_diag",
            format!("{diag_hdr}f(x: int) -> int = {{ local r = my_diag(1); r }};\n"),
            format!("{diag_hdr}f(x: int) -> int = {{ local r = my_diag(2); r }};\n"),
        ),
        (
            "nested_pure_fn_body",
            "f(x: int) -> int = { h(y: int) -> int = y + 1; h(x) };\n".to_owned(),
            "f(x: int) -> int = { h(y: int) -> int = y + 999; h(x) };\n".to_owned(),
        ),
        (
            "nested_pure_fn_default",
            "f(x: int) -> int = { h(y: int = 1) -> int = y; h(x) };\n".to_owned(),
            "f(x: int) -> int = { h(y: int = 2) -> int = y; h(x) };\n".to_owned(),
        ),
        (
            "effectful_diag_stmt_not_erased",
            "@diagnostic\nbad_io(pos: int) -> int = { out <- pos; pos };\nf(x: int) -> int = { bad_io(1); x };\n".to_owned(),
            "@diagnostic\nbad_io(pos: int) -> int = { out <- pos; pos };\nf(x: int) -> int = { bad_io(2); x };\n".to_owned(),
        ),
    ];

    for (label, src_a, src_b) in distinct_pairs {
        assert_ne!(
            digest_of(&src_a),
            digest_of(&src_b),
            "U3 Vector B `{label}` MUST produce distinct semantic digests"
        );
    }

    // Statement-position pure diagnostic calls STILL erase identically!
    let stmt_1 = format!("{diag_hdr}f(x: int) -> int = {{ my_diag(1); x }};\n");
    let stmt_2 = format!("{diag_hdr}f(x: int) -> int = {{ my_diag(2); x }};\n");
    let stmt_plain = "f(x: int) -> int = x;\n";
    let stmt_loc = format!(
        "{diag_hdr}f(x: int, loc: int = callLocation) -> int = {{ my_diag(loc); @log loc; loc.my_diag(); x }};\n"
    );
    assert_eq!(digest_of(&stmt_1), digest_of(&stmt_2));
    assert_eq!(digest_of(&stmt_1), digest_of(stmt_plain));
    assert_eq!(digest_of(&stmt_loc), digest_of(stmt_plain));
    Ok(())
}

#[test]
fn r6_r2_u2_edge_matrix_origin_types_iife_punning_and_compound_forms() -> TestRes {
    // Exercises arrow-type aliases/records/diffs/atoms, impure captured closures,
    // indirect calls with args, punned call args, IIFE punning/defaults, infix
    // unknown-fn args, method/mut-method origins, loop step_var, and multi-binder for.
    let src = r#"
@erased(ghost)
struct Secret { ghost: int = 1, val: int = 2 }

type Cb = () -> int;
type WrapCb = Box(Cb);
type RecCb = { cb: () -> int };
type DiffCb = int \ (() -> int);
type AtomCb = #ok(() -> int);

impure_helper() -> int = { out <- 1; 0 };
pure_helper() -> int = 1;
pure_id(x: int) -> int = x;
pure_op(a: int, b: int) -> int = a;
call_it(f: () -> int) -> int = 0;
take_fn(impure_helper: () -> int) -> int = 0;
take_cb(cb: () -> int) -> int = 0;
take_ok(pure_helper: () -> int) -> int = 0;

helper_with_loop_and_for(xs: [int], out: int) -> int = {
    local lp = loop step {
        initial k: int = 0;
        while k < 1;
        @after(k) out[0] <- k;
        break;
    };
    local fr = for a in xs, b in xs where a > 0 { a + b };
    lp + fr.len()
};

erased_edges(
    cb: Cb,
    wcb: WrapCb,
    rcb: RecCb,
    dcb: DiffCb,
    acb: AtomCb,
    fns: [() -> int],
    xs: [int],
    s: Secret,
    out: int,
) -> int = {
    local m1 = xs.len();
    local m2 = xs.print();
    local m3 = xs*.push(1);
    local m4 = pure_id(impure_helper:);
    local m5 = ((x: int) -> { out <- x; x })(1);
    local h_imp = impure_helper;
    local cap_imp = () -> h_imp();
    local ctor_shorthand = match s { Secret(val:) -> val };
    @erased local e1 = fns[0](1);
    @erased local e2 = take_fn(impure_helper:);
    @erased local e3 = take_cb(cb:);
    @erased local e4 = take_ok(pure_helper:);
    @erased local e5 = cb ~pure_op~ 1;
    @erased local e6 = cap_imp();
    @erased local e7 = ((run: () -> int) -> run())(pure_helper:);
    @erased local e8 = ((f: () -> int = pure_helper) -> f())();
    @erased local e9 = ((f: () -> int) -> f())();
    @erased local e10 = (if true { m2 } else { m3 })();
    @erased local e11 = call_it(wcb) + call_it(rcb) + call_it(dcb) + call_it(acb);
    @erased local e12 = {
        local p = (m1, m4, m5);
        p[0]
    };
    ctor_shorthand + helper_with_loop_and_for([1, 2], out)
};
"#;
    let rep = parse_erased(src);
    let impures = rep
        .refusals
        .iter()
        .filter(|r| r.code() == E_ERASED_IMPURE_EXPR)
        .count();
    assert!(
        impures >= 10,
        "expected >= 10 edge-matrix impure refusals, got {:?}",
        rep.refusals
    );
    Ok(())
}

#[test]
fn r6_r2_u3_edge_matrix_transitive_diag_push_and_nested_hash_forms() -> TestRes {
    // Exercises transitive `@diagnostic` effect/leak propagation (call, method, infix),
    // top-level/nested `Decl::Push` & `Decl::Expr`, nested `@diagnostic` calling
    // impure/leaking `@diagnostic`, dynamic callees, primed loop pushes, lambdas,
    // indexed defs inside `@diagnostic`, and all statement-erasure digest variants.
    let src_bad = r#"
@diagnostic
top_bad_push[0] <- 1;

@diagnostic
log[0] <- callLocation;

@diagnostic
inner_bad(pos: int) -> int = {
    local a = pos;
    @after(a) out[0] <- pos;
    pos
};

@diagnostic
outer_bad(pos: int) -> int = inner_bad(pos);

@diagnostic
outer_bad_m(pos: int) -> int = pos.inner_bad();

@diagnostic
outer_bad_inf(pos: int) -> int = pos ~inner_bad~ 1;

@diagnostic
inner_steal(loc: int = callLocation) -> int = {
    return loc;
};

@diagnostic
outer_steal() -> int = inner_steal();

@diagnostic
diag_with_forms(x: int = 1) -> int = {
    local lam = (z: int = 2) -> z + x;
    nested_h(p: int = 3) -> int = p + lam(1);
    dp[i in 0..<2] = i with dp[0] = 0;
    @inline dp2[0] = 1 with dp2[0] = 0;
    local lp = loop {
        initial a[0] = 0;
        initial acc = 0;
        while acc < 1;
        acc' = acc + 1;
        break;
    };
    nested_h(1) + lp
};

@diagnostic
diag_nested_push_port(pos: int = callLocation) -> int = {
    local k = 0;
    @after(k) out[0] <- pos;
    @after(k) log[0] <- pos;
    sys::log[0] <- pos;
    sys::out[0] <- pos;
    pos
};

leak_all(get_fn: () -> (int -> int), loc: int = callLocation) -> int = {
    @diagnostic
    nested_wrap() -> int = outer_steal() + outer_bad(1);
    @inline pure_id(loc);
    @diagnostic log(loc);
    (@log loc);
    local a = 1.outer_steal();
    local b = 1 ~outer_steal~ 2;
    local c = (get_fn())(loc);
    local d = loc();
    local e = nested_wrap();
    a + b + c + d + e
};
"#;
    let rep = parse_obligations(src_bad);
    assert!(
        rep.call_location_violations.len() >= 8,
        "expected >= 8 transitive/edge callLocation violations, got {:?}",
        rep.call_location_violations
    );

    // Semantic digest edge forms: infix diag stmt, paren `@log`, tainted stmt,
    // top-level `@diagnostic` bind, non-tainted top default, nested fn with tainted param,
    // nested pure `Decl::Expr`, nested `type` decl, and transitive impure `@diagnostic`.
    let src_h1 = r#"
@diagnostic
d_bind = 1;

@diagnostic
my_diag(a: int, b: int) -> int = a + b;

@diagnostic
inner_io(p: int) -> int = { out <- p; p };

@diagnostic
wrap_io(p: int) -> int = inner_io(p);

f(x: int = 1, loc: int = callLocation) -> int = {
    loc;
    loc ~my_diag~ 1;
    (@log loc);
    @inline helper(1);
    type LocalT = int;
    @diagnostic
    nested_impure(p: int) -> int = { out <- p; p };
    nested_impure(1);
    wrap_io(1);
    h(a: int, s: int = callLocation) -> int = { log(s); a + 1 };
    h(x)
};
"#;
    let src_h2 = r#"
@diagnostic
d_bind = 1;

@diagnostic
my_diag(a: int, b: int) -> int = a + b;

@diagnostic
inner_io(p: int) -> int = { out <- p; p };

@diagnostic
wrap_io(p: int) -> int = inner_io(p);

f(x: int = 2, loc: int = callLocation) -> int = {
    loc;
    loc ~my_diag~ 1;
    (@log loc);
    @inline helper(2);
    type LocalT = int;
    @diagnostic
    nested_impure(p: int) -> int = { out <- p; p };
    nested_impure(2);
    wrap_io(2);
    h(a: int, s: int = callLocation) -> int = { log(s); a + 1 };
    h(x)
};
"#;
    assert_ne!(digest_of(src_h1), digest_of(src_h2));
    Ok(())
}

#[test]
fn r6_r2_u2_block_return_and_arrow_typed_local_callable_escapes() -> TestRes {
    let hdr = r#"
impure_helper() -> int = { out <- 1; 0 };
pure_helper() -> int = 1;
pure_id(x: int) -> int = x;
opaque() -> int = 0;
call_it(f: () -> int) -> int = f();
"#;
    let bad_cases = [
        (
            "runtime_block_tail_impure",
            "f() -> int = { local h = { local tmp = 0; impure_helper }; @erased local g = call_it(h); 0 };",
        ),
        (
            "runtime_block_local_alias_impure",
            "f() -> int = { local h = { local a = impure_helper; a }; @erased local g = call_it(h); 0 };",
        ),
        (
            "runtime_block_nested_fn_impure",
            "f() -> int = { local h = { sub() -> int = { out <- 1; 0 }; sub }; @erased local g = call_it(h); 0 };",
        ),
        (
            "runtime_block_annot_bind_and_if_impure",
            "f(flag: bool) -> int = { local h = { @inline local a = impure_helper; sub() -> int = { out <- 1; 0 }; if flag { a } else { sub } }; @erased local g = call_it(h); 0 };",
        ),
        (
            "runtime_block_return_stmt_impure",
            "f() -> int = { local h = { return impure_helper; }; @erased local g = call_it(h); 0 };",
        ),
        (
            "runtime_typed_arrow_local_from_opaque",
            "f() -> int = { local k: () -> int = opaque(); @erased local g = call_it(k); 0 };",
        ),
        (
            "runtime_typed_arrow_loop_initial_from_opaque",
            "f() -> int = loop { initial k: () -> int = opaque(); @erased local g = call_it(k); break; };",
        ),
        (
            "runtime_block_local_init_typed",
            "f() -> int = { local h = { initial k: () -> int = impure_helper; k }; @erased local g = call_it(h); 0 };",
        ),
    ];
    for (label, body) in bad_cases {
        let rep = parse_erased(&format!("{hdr}\n{body}\n"));
        assert!(
            rep.refusals
                .iter()
                .any(|r| r.code() == E_ERASED_IMPURE_EXPR),
            "block/typed escape `{label}` MUST fail with E_ERASED_IMPURE_EXPR, got {:?}",
            rep.refusals
        );
    }

    // Positive controls: scalar block with runtime setup side effect, arrow-typed
    // known-pure binding, and pure block alias MUST NOT false-positive.
    let ok_src = format!(
        r#"{hdr}
ok_controls() -> int = {{
    local n = {{ print("setup"); 42 }};
    local p: () -> int = pure_helper;
    local q = {{ local a = pure_helper; a }};
    @erased local e1 = pure_id(n);
    @erased local e2 = call_it(p);
    @erased local e3 = call_it(q);
    n
}};
"#
    );
    let ok_rep = parse_erased(&ok_src);
    assert!(
        ok_rep.is_ok(),
        "positive controls must pass with 0 refusals, got {:?}",
        ok_rep.refusals
    );
    Ok(())
}

#[test]
fn r6_r2_u3_nested_diag_chain_and_indirect_effectful_helper_calls() -> TestRes {
    let bad_nested_chain = r#"
f(loc: int = callLocation) -> int = {
    @diagnostic
    d1() -> int = loc;
    @diagnostic
    d2() -> int = d1();
    d2()
};
"#;
    let rep_chain = parse_obligations(bad_nested_chain);
    assert!(
        !rep_chain.call_location_violations.is_empty(),
        "chained nested @diagnostic returning callLocation MUST fail closed"
    );

    let bad_indirect_effect = r#"
write_out(p: int) -> int = { out <- p; p };
@diagnostic
wrap_call(p: int) -> int = write_out(p);
@diagnostic
wrap_method(p: int) -> int = p.write_out();
@diagnostic
wrap_infix(p: int) -> int = p ~write_out~ 1;

f(x: int, loc: int = callLocation) -> int = {
    local_io(p: int) -> int = { out <- p; p };
    @diagnostic
    nested_wrap(p: int) -> int = local_io(p);
    wrap_call(loc);
    nested_wrap(loc);
    x
};
"#;
    let rep_eff = parse_obligations(bad_indirect_effect);
    assert!(
        rep_eff.call_location_violations.len() >= 4,
        "expected >= 4 indirect effectful @diagnostic violations, got {:?}",
        rep_eff.call_location_violations
    );

    let digest_pairs = [
        (
            "indirect_top_effectful_diag_stmt",
            "write_out(p: int) -> int = { out <- p; p };\n@diagnostic\nwrap(p: int) -> int = write_out(p);\nf(x: int) -> int = { wrap(1); x };\n",
            "write_out(p: int) -> int = { out <- p; p };\n@diagnostic\nwrap(p: int) -> int = write_out(p);\nf(x: int) -> int = { wrap(2); x };\n",
        ),
        (
            "annot_diag_decl_effectful",
            "write_out(p: int) -> int = { out <- p; p };\nf(x: int) -> int = { @diagnostic write_out(1); x };\n",
            "write_out(p: int) -> int = { out <- p; p };\nf(x: int) -> int = { @diagnostic write_out(2); x };\n",
        ),
        (
            "annot_log_expr_effectful_method_infix_mut",
            "write_out(p: int) -> int = { out <- p; p };\nf(xs: [int]) -> int = { (@log write_out(1)); (@log 1.write_out()); (@log 1 ~write_out~ 2); (@log xs*.push(1)); 0 };\n",
            "write_out(p: int) -> int = { out <- p; p };\nf(xs: [int]) -> int = { (@log write_out(2)); (@log 2.write_out()); (@log 1 ~write_out~ 3); (@log xs*.push(2)); 0 };\n",
        ),
        (
            "nested_diag_wrapping_local_io",
            "f(x: int) -> int = { local_io(p: int) -> int = { out <- p; p }; @diagnostic w(p: int) -> int = local_io(p); w(1); x };\n",
            "f(x: int) -> int = { local_io(p: int) -> int = { out <- p; p }; @diagnostic w(p: int) -> int = local_io(p); w(2); x };\n",
        ),
    ];
    for (label, a, b) in digest_pairs {
        assert_ne!(
            digest_of(a),
            digest_of(b),
            "indirect effectful diagnostic `{label}` MUST NOT be erased in semantic digest"
        );
    }
    Ok(())
}
