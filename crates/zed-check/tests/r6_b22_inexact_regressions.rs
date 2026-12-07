//! `#1077` regressions for `PB22` W1 (`inexact`):
//! `P0-3` (`ApproxBounds` single-bound defaults), `B22-R1` (malformed `#approx` refusal),
//! `P0-4` (`>= 64` param propagation & lambda bit-63 isolation), `P0-5` (`Stmt::Decl`
//! local binds/functions & unvisited float fail-closed), `P0-6` (unsummarized float-returning
//! calls fail closed), and `P1-10` (wide param slot mapping equivalence).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_check::inexact::{
    ApproxBounds, E_PRECISION_INVALID_APPROX, E_PRECISION_LEAK, analyze_unit_precision,
};
use zed_check::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_resolve::{DefId, resolve_unit};
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

fn rat(n: i64, d: i64) -> Result<Rat, Box<dyn Error>> {
    Ok(Rat::new(Int::from(n), Int::from(d))?)
}

fn run_inexact(src: &str) -> Result<zed_check::inexact::PrecisionTable, Box<dyn Error>> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    if !parsed.errors.is_empty() {
        return Err(format!("parse errors: {:?}", parsed.errors).into());
    }
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
        CheckConfig::default(),
    );
    Ok(analyze_unit_precision(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    ))
}

#[test]
fn b22_p0_3_approx_bounds_single_bound_defaults_omitted_to_zero() -> TestRes {
    let rel_tight = ApproxBounds::new(Some(rat(1, 1000)?), None);
    let both_loose = ApproxBounds::new(Some(rat(1, 100)?), Some(rat(1, 100)?));
    let abs_only = ApproxBounds::new(None, Some(rat(1, 1000)?));
    let both_zero = ApproxBounds::new(Some(Rat::zero()), Some(Rat::zero()));
    let unb = ApproxBounds::new(None, None);

    assert_eq!(rel_tight.abs_err, Some(Rat::zero()));
    assert_eq!(abs_only.rel_err, Some(Rat::zero()));
    assert!(rel_tight.le(&both_loose));
    assert!(!rel_tight.le(&abs_only));
    assert!(!abs_only.le(&rel_tight));
    assert!(rel_tight.le(&unb) && abs_only.le(&unb));

    assert_eq!(rel_tight.to_string(), "relErr: 1/1000r");
    assert_eq!(abs_only.to_string(), "absErr: 1/1000r");
    assert_eq!(both_zero.to_string(), "relErr: 0r, absErr: 0r");
    assert_eq!(unb.to_string(), "unbounded");
    // Exercise direct struct-literal Display arms for partial None components.
    let direct_rel = ApproxBounds {
        rel_err: Some(rat(1, 10)?),
        abs_err: None,
    };
    let direct_abs = ApproxBounds {
        rel_err: None,
        abs_err: Some(rat(1, 10)?),
    };
    assert_eq!(direct_rel.to_string(), "relErr: 1/10r");
    assert_eq!(direct_abs.to_string(), "absErr: 1/10r");
    Ok(())
}

#[test]
fn b22_r1_malformed_approx_bounds_rejected_and_fail_closed() -> TestRes {
    let src = r#"
need_nonconst(x: f64 with precision(#approx(relErr: tol))) -> f64 = x;
need_neg(x: f64 with precision(#approx(relErr: -1e-3))) -> f64 = x;
need_unknown(x: f64 with precision(#approx(bogus: 1e-3))) -> f64 = x;
need_pos(x: f64 with precision(#approx(1e-3))) -> f64 = x;
need_dup(x: f64 with precision(#approx(relErr: 1e-3, relErr: 1e-2))) -> f64 = x;
need_missing(x: f64 with precision(#approx(relErr:))) -> f64 = x;
@approx(relErr: tol)
bad_decl(x: f64) -> f64 = sqrt(x);
@approx(relErr: -1e-3)
bad_neg_decl(x: f64) -> f64 = sqrt(x);
caller(x: f64) -> f64 = {
    local a = (@approx(relErr: 1e-1) (x + 0.1));
    need_nonconst(a)
};
"#;
    let tab = run_inexact(src)?;
    let invalid_count = tab
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == E_PRECISION_INVALID_APPROX)
        .count();
    let leak_count = tab
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == E_PRECISION_LEAK)
        .count();
    assert!(
        invalid_count >= 7,
        "expected >= 7 E_PRECISION_INVALID_APPROX diagnostics, got {invalid_count}: {:?}",
        tab.diagnostics
    );
    assert!(
        leak_count >= 1,
        "malformed boundary must fail closed and reject #approx caller: {:?}",
        tab.diagnostics
    );
    Ok(())
}

#[test]
fn b22_p0_4_wide_params_over_64_propagate_and_lambdas_never_alias_slot_63() -> TestRes {
    let mut src = String::new();
    src.push_str("need_exact(x: f64 with precision(#exact)) -> f64 = x;\n");
    src.push_str("pick69(");
    for i in 0..70 {
        if i > 0 {
            src.push_str(", ");
        }
        let _ = write!(src, "p{i}: f64");
    }
    src.push_str(") -> f64 = p69;\n");
    src.push_str("bad_wide(x: f64) -> f64 = {\n    local r = pick69(");
    for i in 0..70 {
        if i > 0 {
            src.push_str(", ");
        }
        if i == 69 {
            src.push_str("sqrt(x)");
        } else {
            src.push_str("0.5");
        }
    }
    src.push_str(");\n    need_exact(r)\n};\n");
    // Lambda inside a 65-param function must not taint slot 63 (`p63`).
    src.push_str("lam_safe(");
    for i in 0..65 {
        if i > 0 {
            src.push_str(", ");
        }
        let _ = write!(src, "p{i}: f64");
    }
    src.push_str(") -> f64 = {\n    local _f = (z: f64) -> z;\n    0.5\n};\n");
    src.push_str("good_lam(x: f64) -> f64 = need_exact(lam_safe(");
    for i in 0..65 {
        if i > 0 {
            src.push_str(", ");
        }
        if i == 63 {
            src.push_str("sqrt(x)");
        } else {
            src.push_str("0.5");
        }
    }
    src.push_str("));\n");

    let tab = run_inexact(&src)?;
    let leaks: Vec<_> = tab
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == E_PRECISION_LEAK)
        .collect();
    assert_eq!(
        leaks.len(),
        1,
        "only `bad_wide` (p69 propagation) must leak; `good_lam` must stay exact: {leaks:?}"
    );
    Ok(())
}

#[test]
fn b22_p0_5_and_p0_6_stmt_decl_and_unsummarized_float_calls_fail_closed() -> TestRes {
    // 1. P0-5: annotated local binding (`Stmt::Decl(Decl::Annotated(Decl::Bind))`) & local fn.
    let src_p0_5 = r#"
need_exact(x: f64 with precision(#exact)) -> f64 = x;
outer_bind(a: f64) -> f64 = {
    @approx(relErr: 1e-3)
    local y = a;
    need_exact(y)
};
outer_local_fn(a: f64) -> f64 = {
    inner(x: f64) -> f64 with precision(#exact) = sqrt(x);
    inner(a)
};
"#;
    let tab5 = run_inexact(src_p0_5)?;
    let leaks5 = tab5
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == E_PRECISION_LEAK)
        .count();
    assert!(
        leaks5 >= 2,
        "expected leaks from annotated local bind and nested local fn: {:?}",
        tab5.diagnostics
    );
    assert!(tab5.def_level_opt(DefId(999_999)).is_none());

    // 2. P0-6: higher-order / indirect float-returning call fails closed to `#ieee`.
    let src_p0_6 = r#"
need_exact(x: f64 with precision(#exact)) -> f64 = x;
apply_bad(f: (f64) -> f64, x: f64) -> f64 = need_exact(f(x));
exact_ok(x: f64) -> f64 = need_exact(abs(x));
"#;
    let tab6 = run_inexact(src_p0_6)?;
    let leaks6: Vec<_> = tab6
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == E_PRECISION_LEAK)
        .collect();
    assert_eq!(
        leaks6.len(),
        1,
        "indirect float call `f(x)` must fail closed while exact `abs(x)` stays exact: {leaks6:?}"
    );
    Ok(())
}

#[test]
fn b22_p1_10_wide_labeled_param_slot_mapping_matches_narrow() -> TestRes {
    let mut src = String::new();
    src.push_str("need_exact(x: f64 with precision(#exact)) -> f64 = x;\n");
    src.push_str("wide20(");
    for i in 0..20 {
        if i > 0 {
            src.push_str(", ");
        }
        let _ = write!(src, "p{i}: f64");
    }
    src.push_str(") -> f64 = p18;\n");
    src.push_str("call_wide(x: f64) -> f64 = need_exact(wide20(p18: sqrt(x)");
    for i in 0..19 {
        let _ = write!(src, ", 0.5");
        let _ = i;
    }
    src.push_str("));\n");
    let tab = run_inexact(&src)?;
    let leaks = tab
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == E_PRECISION_LEAK)
        .count();
    assert_eq!(
        leaks, 1,
        "labeled p18 arg in 20-param fn must propagate leak"
    );
    Ok(())
}

#[test]
fn b22_p0_5_stmt_decl_annotated_local_expr_push_and_multi_bind() -> TestRes {
    let src = r#"
need_exact(x: f64 with precision(#exact)) -> f64 = x;

local_decl_forms(x: f64, pair: (f64, int)) -> f64 = {
    @approx(relErr: 1r / 100r)
    local a = sqrt(x);
    @approx(relErr: 1r / 100r)
    local p0, _ = pair;
    @approx(relErr: 1r / 100r)
    0.5;
    @approx(relErr: 1r / 100r)
    grid[i in 0..<2] = 0.5 with grid[-1] = 0.25;
    @approx(relErr: 1r / 100r)
    out[0] <- 0.5;
    local _lhs_pow2 = 2.0 * 0.5;
    need_exact(a + p0)
};
"#;
    let tab = run_inexact(src)?;
    assert!(
        tab.diagnostics
            .iter()
            .any(|d| d.code.as_str() == E_PRECISION_LEAK),
        "annotated local decls must propagate approx into need_exact: {:?}",
        tab.diagnostics
    );
    Ok(())
}
