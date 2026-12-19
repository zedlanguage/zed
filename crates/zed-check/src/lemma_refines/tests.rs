//! Unit tests for `S0`-erased `lemma(p)` assertions and relational `@refines(by: eps)`.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_syntax::parse_module;

use crate::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};

use super::{
    E_LEMMA_ARITY, E_LEMMA_IMPURE, E_LEMMA_NON_BOOL, E_LEMMA_REFUTED, E_LEMMA_UNPROVED,
    E_REFINES_BOUND_VIOLATED, E_REFINES_BUDGET_CONFLICT, E_REFINES_IN_CRYPTOSAFE,
    E_REFINES_INVALID_ARGS, E_REFINES_INVALID_TOLERANCE, E_REFINES_PLACEMENT, E_REFINES_SELF_REF,
    E_REFINES_SIGNATURE_MISMATCH, E_REFINES_SPEC_NOT_STRICT, E_REFINES_UNKNOWN_SPEC, LemmaMode,
    LemmaRefinesConfig, LemmaRefinesReport, LemmaStatus, check_unit_lemma_refines,
    check_unit_lemma_refines_with_config,
};

fn run_check(src: &str, cfg: LemmaRefinesConfig) -> (crate::TypedUnit, LemmaRefinesReport) {
    let mut interner = Interner::new();
    let parsed = parse_module(zed_span::FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
        CheckConfig::default(),
    );
    let report = check_unit_lemma_refines_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
        cfg,
    );
    (typed, report)
}

fn codes(diags: &[zed_diag::DiagDoc]) -> Vec<&str> {
    diags.iter().map(|d| d.code.as_str()).collect()
}

#[test]
fn lemma_static_discharge_and_check_mode_open() {
    let src = r#"
f(x: int[0..=100]) -> int {
  lemma(x >= 0);
  lemma(x <= 100);
  lemma(x > 10);
  x + 1
}
"#;
    let (typed, rep) = run_check(src, LemmaRefinesConfig::default());
    assert!(
        typed.diags.is_empty(),
        "unexpected diags: {:?}",
        typed.diags.as_slice()
    );
    assert!(rep.diags.is_empty());
    assert_eq!(rep.lemmas.len(), 3);
    assert!(matches!(
        rep.lemmas[0].status,
        LemmaStatus::DischargedStatic(_)
    ));
    assert!(matches!(
        rep.lemmas[1].status,
        LemmaStatus::DischargedStatic(_)
    ));
    assert_eq!(rep.lemmas[2].status, LemmaStatus::CheckModeVerified);

    let (_, strict_rep) = run_check(
        src,
        LemmaRefinesConfig {
            mode: LemmaMode::DebugCheck,
            require_static_lemma: true,
        },
    );
    assert_eq!(codes(&strict_rep.diags), vec![E_LEMMA_UNPROVED]);
}

#[test]
fn lemma_rejects_refuted_impure_arity_and_non_bool() {
    let (typed_ref, rep_ref) = run_check(
        "f(x: int[0..=10]) -> int { lemma(x < 0); x }",
        LemmaRefinesConfig::default(),
    );
    assert!(codes(typed_ref.diags.as_slice()).contains(&E_LEMMA_REFUTED));
    assert!(matches!(rep_ref.lemmas[0].status, LemmaStatus::Refuted(_)));

    let (typed_imp, rep_imp) = run_check(
        "f() -> int { lemma(println(\"hi\") == println(\"hi\")); 1 }",
        LemmaRefinesConfig::default(),
    );
    assert!(codes(typed_imp.diags.as_slice()).contains(&E_LEMMA_IMPURE));
    assert_eq!(rep_imp.lemmas[0].status, LemmaStatus::Impure);

    let (typed_arity, _) = run_check(
        "f() -> int { lemma(); lemma(cond: true); 1 }",
        LemmaRefinesConfig::default(),
    );
    assert!(
        codes(typed_arity.diags.as_slice())
            .iter()
            .filter(|&&c| c == E_LEMMA_ARITY)
            .count()
            >= 2
    );

    let (typed_nb, _) = run_check("f() -> int { lemma(42); 1 }", LemmaRefinesConfig::default());
    assert!(codes(typed_nb.diags.as_slice()).contains(&E_LEMMA_NON_BOOL));
}

#[test]
fn refines_valid_fast_kernel_against_strict_ieee_spec() {
    let src = r#"
spec_poly(x: f64[-1.0..=1.0]) -> f64 = x * x + 1.0;

@approx(absErr: 1e-3)
@refines(spec_poly, by: 1e-2)
fast_poly(x: f64[-1.0..=1.0]) -> f64 = x * x + 1.0005;
"#;
    let (typed, rep) = run_check(src, LemmaRefinesConfig::default());
    assert!(
        typed.diags.is_empty(),
        "unexpected diags: {:?}",
        typed.diags.as_slice()
    );
    assert_eq!(rep.refines.len(), 1);
    assert!(rep.refines[0].verified);
    assert!(rep.refines[0].samples_checked >= 7);
    assert!(rep.refines[0].max_abs_err_f64 <= 1e-2);
}

#[test]
fn refines_named_spec_rel_tol_math_builtins_and_int_range() {
    let src = r#"
spec_fn(x: f64) -> f64 = if x >= 0.0 { (x * x + 2.0) / 2.0 } else { -x };

@refines(spec: spec_fn, by: 1e-2, rel: 1e-3)
fast_fn(x: f64) -> f64 {
  t = x * x + 2.001;
  if x >= 0.0 { t / 2.0 } else { -(x) }
}

spec_int(n: int[0..=4]) -> int = n + 1;

@refines(spec_int, by: 0)
fast_int(n: int[0..=4]) -> int = n + 1;
"#;
    let (typed, rep) = run_check(src, LemmaRefinesConfig::default());
    assert!(
        typed.diags.is_empty(),
        "unexpected diags: {:?}",
        typed.diags.as_slice()
    );
    assert_eq!(rep.refines.len(), 2);
    assert!(rep.refines.iter().all(|r| r.verified));
}

#[test]
fn refines_rejects_bound_violation_and_budget_conflict() {
    let viol = r#"
spec_f(x: f64) -> f64 = x + 1.0;

@refines(spec_f, by: 1e-4)
fast_f(x: f64) -> f64 = x + 1.5;
"#;
    let (typed_v, rep_v) = run_check(viol, LemmaRefinesConfig::default());
    assert!(codes(typed_v.diags.as_slice()).contains(&E_REFINES_BOUND_VIOLATED));
    assert!(!rep_v.refines[0].verified);

    let conflict = r#"
spec_g(x: f64) -> f64 = x;

@approx(absErr: 1e-1, prefer: #speed)
@refines(spec_g, by: 1e-3)
fast_g(x: f64) -> f64 = x;
"#;
    let (typed_c, _) = run_check(conflict, LemmaRefinesConfig::default());
    assert!(codes(typed_c.diags.as_slice()).contains(&E_REFINES_BUDGET_CONFLICT));
}

#[test]
fn refines_rejects_bad_targets_signatures_strictness_crypto_and_args() {
    let cases = [
        (
            "@refines(missing_fn, by: 1e-3)\nfast(x: f64) -> f64 = x;",
            E_REFINES_UNKNOWN_SPEC,
        ),
        (
            "@refines(fast, by: 1e-3)\nfast(x: f64) -> f64 = x;",
            E_REFINES_SELF_REF,
        ),
        (
            "spec(x: f64, y: f64) -> f64 = x + y;\n@refines(spec, by: 1e-3)\nfast(x: f64) -> f64 = x;",
            E_REFINES_SIGNATURE_MISMATCH,
        ),
        (
            concat!(
                "@approx(absErr: 1e-3, prefer: #speed)\nspec(x: f64) -> f64 = x;\n",
                "@refines(spec, by: 1e-2)\nfast(x: f64) -> f64 = x;"
            ),
            E_REFINES_SPEC_NOT_STRICT,
        ),
        (
            "spec(x: f64) -> f64 = x;\n@cryptosafe\n@refines(spec, by: 1e-3)\nfast(x: f64) -> f64 = x;",
            E_REFINES_IN_CRYPTOSAFE,
        ),
        (
            "spec(x: f64) -> f64 = x;\n@refines(spec, by: -1e-3)\nfast(x: f64) -> f64 = x;",
            E_REFINES_INVALID_TOLERANCE,
        ),
        (
            "spec(x: f64) -> f64 = x;\n@refines(spec, by: 1.0 / 0.0)\nfast(x: f64) -> f64 = x;",
            E_REFINES_INVALID_TOLERANCE,
        ),
        (
            "spec(x: f64) -> f64 = x;\n@refines(spec, by: x)\nfast(x: f64) -> f64 = x;",
            E_REFINES_INVALID_TOLERANCE,
        ),
        (
            "spec(x: f64) -> f64 = x;\n@refines(spec)\nfast(x: f64) -> f64 = x;",
            E_REFINES_INVALID_ARGS,
        ),
        (
            "spec(x: f64) -> f64 = x;\n@refines(spec, by: 1e-3, bogus: 1)\nfast(x: f64) -> f64 = x;",
            E_REFINES_INVALID_ARGS,
        ),
        (
            "spec(x: f64) -> f64 = x;\n@refines(123, by: 1e-3)\nfast(x: f64) -> f64 = x;",
            E_REFINES_INVALID_ARGS,
        ),
        (
            concat!(
                "spec(x: f64) -> f64 = x;\n",
                "@refines(spec, spec: spec, by: 1e-3, by: 1e-2, rel: 1e-3, rel: 1e-2)\n",
                "fast(x: f64) -> f64 = x;"
            ),
            E_REFINES_INVALID_ARGS,
        ),
        ("@refines(spec, by: 1e-3)\nk = 1;", E_REFINES_PLACEMENT),
    ];
    for (src, expected) in cases {
        let mut interner = Interner::new();
        let parsed = parse_module(zed_span::FileId(0), src, &mut interner);
        assert!(
            parsed.errors.is_empty(),
            "parse failed for {src}: {:?}",
            parsed.errors
        );
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let typed = check_unit_with_config(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut interner,
            Some(src),
            CheckConfig::default(),
        );
        let rep = check_unit_lemma_refines(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
        );
        assert!(
            codes(&rep.diags).contains(&expected),
            "expected {expected} for:\n{src}\ngot: {:?}",
            codes(&rep.diags)
        );
    }
}

#[test]
fn lemma_zir_kernel_erasure_top_level_expr_and_shadowed_callee() {
    let src = "f(x: int[0..=10]) -> int { lemma(x >= 0); x + 1 }";
    let mut interner = Interner::new();
    let (_, _, _, elab) =
        crate::elab::verify::elaborate_module_source(zed_span::FileId(0), src, &mut interner)
            .expect("elaborate_module_source with lemma should succeed");
    assert!(!elab.module.funcs.is_empty());
    let f_sym = interner.intern("f");
    let out = elab
        .kernel
        .eval_call(f_sym, &[zed_kernel::Value::Int(5.into())], &mut interner)
        .expect("kernel eval with erased lemma");
    assert_eq!(out, zed_kernel::Value::Int(6.into()));

    let (_, top_rep) = run_check("lemma(1 == 1);", LemmaRefinesConfig::default());
    assert_eq!(top_rep.lemmas.len(), 1);
    assert!(matches!(
        top_rep.lemmas[0].status,
        LemmaStatus::DischargedStatic(_)
    ));

    let (_, shadow_rep) = run_check(
        "lemma(b: bool) -> bool = b;\ng() -> bool = lemma(true);",
        LemmaRefinesConfig::default(),
    );
    assert!(shadow_rep.lemmas.is_empty());
}

#[test]
fn num_eval_covers_binops_builtins_shadowing_and_fallbacks() {
    let parse_eval = |expr_src: &str, init_x: Option<f64>| -> Option<f64> {
        let mut interner = Interner::new();
        let src = format!("f(x: f64) -> f64 = {expr_src};");
        let parsed = parse_module(zed_span::FileId(0), &src, &mut interner);
        assert!(parsed.errors.is_empty(), "parse failed: {expr_src}");
        let Some(zed_syntax::ast::Decl::Function { body, .. }) =
            parsed.arena.decl(parsed.top_decls[0])
        else {
            return None;
        };
        let mut env = zed_hash::FastHashMap::default();
        if let Some(v) = init_x {
            env.insert(interner.intern("x"), v);
        }
        super::num_eval::eval_numeric_ast(&parsed.arena, *body, &env, &interner)
    };

    assert!((parse_eval("x - 1.5", Some(4.0)).unwrap() - 2.5).abs() < 1e-12);
    assert_eq!(
        parse_eval("if x < 2.0 { 1.0 } else { 0.0 }", Some(1.0)),
        Some(1.0)
    );
    assert_eq!(
        parse_eval("if x <= 2.0 { 1.0 } else { 0.0 }", Some(2.0)),
        Some(1.0)
    );
    assert_eq!(
        parse_eval("if x > 2.0 { 1.0 } else { 0.0 }", Some(3.0)),
        Some(1.0)
    );
    assert_eq!(
        parse_eval("if x == 2.0 { 1.0 } else { 0.0 }", Some(2.0)),
        Some(1.0)
    );
    assert_eq!(
        parse_eval("if x != 2.0 { 1.0 } else { 0.0 }", Some(3.0)),
        Some(1.0)
    );
    assert_eq!(parse_eval("{ x = x - 1.0; x }", Some(5.0)), Some(4.0));
    assert_eq!(
        parse_eval("@approx(absErr: 1e-3) (x + 1.0)", Some(2.0)),
        Some(3.0)
    );

    let math_expr = concat!(
        "abs(-x) + sqrt(x) + sin(0.0) + cos(0.0) + exp(0.0) + ln(1.0) ",
        "+ min(x, 2.0) + max(x, 5.0) + fma(x, 2.0, 1.0)"
    );
    let val = parse_eval(math_expr, Some(4.0)).expect("math builtins");
    assert!((val - (4.0 + 2.0 + 0.0 + 1.0 + 1.0 + 0.0 + 2.0 + 5.0 + 9.0)).abs() < 1e-9);

    assert_eq!(parse_eval("unknown_math(x)", Some(1.0)), None);
    assert_eq!(parse_eval("x && x", Some(3.0)), None);
    assert_eq!(parse_eval("!x", Some(1.0)), None);
    assert_eq!(parse_eval("(1.0)(x)", Some(1.0)), None);
    assert_eq!(parse_eval("\"str\"", Some(1.0)), None);
    assert_eq!(parse_eval("{ lemma(true); x }", Some(2.0)), Some(2.0));
    assert_eq!(parse_eval("x", None), None);
    assert_eq!(parse_eval("{ lemma(true); }", Some(1.0)), None);
    assert_eq!(parse_eval("if x < 0.0 { 1.0 }", Some(1.0)), None);
}

#[test]
fn refines_zero_param_multi_param_cap_and_non_numeric_param() {
    let src = r#"
spec0() -> f64 = 1.0;
@refines(spec0, by: 1e-6)
fast0() -> f64 = 1.0;

spec3(a: f64, b: f64, c: f64) -> f64 = a + b + c;
@refines(spec3, by: 1e-6)
fast3(a: f64, b: f64, c: f64) -> f64 = a + b + c;

spec_t(p: (f64, f64)) -> f64 = 1.0;
@refines(spec_t, by: 1e-6)
fast_t(p: (f64, f64)) -> f64 = 1.0;

helper(v: f64) -> f64 = v;
spec_na(x: f64) -> f64 = helper(x);
@refines(spec_na, by: 1e-6)
fast_na(x: f64) -> f64 = helper(x);
"#;
    let (typed, rep) = run_check(src, LemmaRefinesConfig::default());
    assert!(
        typed.diags.is_empty(),
        "unexpected diags: {:?}",
        typed.diags.as_slice()
    );
    assert_eq!(rep.refines.len(), 4);
    assert_eq!(rep.refines[0].samples_checked, 1);
    assert_eq!(rep.refines[1].samples_checked, 64);
    assert!(rep.refines.iter().all(|r| r.verified));
}
