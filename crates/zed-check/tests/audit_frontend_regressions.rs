//! Regression tests for frontend correctness & soundness audit findings.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::unit_check::{
    E_UNIT_POLYMORPHIC_ERROR, PolyParamSpec, PolyUnitScheme, PolyUnitType, QuantityType,
    UnitCheckEnv, UnitOrigin, instantiate_poly_call,
};
use zed_check::{TypedUnit, check_module_source};
use zed_domains::units::{GradedUnit, UnitVarId};
use zed_domains::units_affine::NumericKind;
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};

type TestRes = Result<(), Box<dyn Error>>;

fn check_src(src: &str) -> (zed_syntax::ParseOutput, TypedUnit) {
    let mut interner = Interner::new();
    let (parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    (parsed, typed)
}

fn diag_codes(typed: &TypedUnit) -> Vec<String> {
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str().to_owned())
        .collect()
}

/// Bug 1: Applied and curried AD/symbolic calls with inline lambdas must still
/// unit-check the inline lambda body rather than silently dropping unit errors.
#[test]
fn ad_inline_lambda_unit_error_not_suppressed() {
    let applied_src = r#"
main() -> f64 = derivative((t: f64 with units("s")) -> t + (1.0 with units("m")), 2.0 with units("s"));
"#;
    let (parsed, typed) = check_src(applied_src);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let codes = diag_codes(&typed);
    assert!(
        codes.iter().any(|c| c == "E_UNIT_MISMATCH"),
        "expected E_UNIT_MISMATCH for applied AD inline lambda, got {codes:?}"
    );

    let curried_src = r#"
main() -> f64 = derivative((t: f64 with units("s")) -> t + (1.0 with units("m")))(2.0 with units("s"));
"#;
    let (parsed2, typed2) = check_src(curried_src);
    assert!(
        parsed2.errors.is_empty(),
        "parse errors: {:?}",
        parsed2.errors
    );
    let codes2 = diag_codes(&typed2);
    assert!(
        codes2.iter().any(|c| c == "E_UNIT_MISMATCH"),
        "expected E_UNIT_MISMATCH for curried AD inline lambda, got {codes2:?}"
    );
}

/// Bug 2: Two-stage `vjp(f, x)` pullback mode must check `x`'s units against
/// `f`'s primal parameter units and propagate `y`'s primal unit on tuple projection.
#[test]
fn vjp_pullback_checks_primal_arg_units_and_propagates_primal_result_unit() {
    let bad_arg_src = r#"
pos(t: f64 with units("s")) -> f64 with units("m") = t * (3.0 with units("m/s"));
main() -> f64 = {
    pair = vjp(pos, 2.0 with units("m"));
    pair[0]
};
"#;
    let (parsed, typed) = check_src(bad_arg_src);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let codes = diag_codes(&typed);
    assert!(
        codes.iter().any(|c| c.starts_with("E_UNIT_")),
        "expected unit error for mismatched vjp pullback primal arg, got {codes:?}"
    );

    let bad_ret_use_src = r#"
pos(t: f64 with units("s")) -> f64 with units("m") = t * (3.0 with units("m/s"));
main() -> f64 = {
    pair = vjp(pos, 2.0 with units("s"));
    pair[0] + (1.0 with units("s"))
};
"#;
    let (parsed2, typed2) = check_src(bad_ret_use_src);
    assert!(
        parsed2.errors.is_empty(),
        "parse errors: {:?}",
        parsed2.errors
    );
    let codes2 = diag_codes(&typed2);
    assert!(
        codes2.iter().any(|c| c == "E_UNIT_MISMATCH"),
        "expected E_UNIT_MISMATCH when adding `m` (pair[0]) and `s`, got {codes2:?}"
    );
}

/// Bug 3: Polymorphic unit instantiation must reject mixing a linear unit and
/// an affine point unit for the same unit variable regardless of argument order.
#[test]
fn poly_call_rejects_linear_then_point_unit_mixing() -> TestRes {
    let mut interner = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut interner)?;
    let span = Span::new(FileId(0), BytePos(0), BytePos(0));
    let degc_unit = env
        .resolve_unit_text("degC", &mut interner, span)
        .map_err(|d| d.headline)?;
    let k_unit = zed_domains::units::Unit::linear(degc_unit.vec.clone(), degc_unit.kind);

    let u0 = UnitVarId(0);
    let scheme = PolyUnitScheme {
        name: interner.intern("pick"),
        quantified_vars: vec![u0],
        product_vars: FastHashSet::default(),
        params: vec![
            PolyParamSpec {
                name: interner.intern("a"),
                numeric: NumericKind::F64,
                unit: PolyUnitType::var(u0),
                assumed: false,
            },
            PolyParamSpec {
                name: interner.intern("b"),
                numeric: NumericKind::F64,
                unit: PolyUnitType::var(u0),
                assumed: false,
            },
        ],
        ret_numeric: NumericKind::F64,
        ret_unit: PolyUnitType::var(u0),
        ret_assumed: false,
    };

    let linear_arg = QuantityType {
        numeric: NumericKind::F64,
        unit: Some(GradedUnit {
            unit: k_unit,
            assumed: false,
        }),
        origin: UnitOrigin::Derived,
        written: None,
        const_val: None,
        int_bounds: None,
    };
    let point_arg = QuantityType {
        numeric: NumericKind::F64,
        unit: Some(GradedUnit {
            unit: degc_unit,
            assumed: false,
        }),
        origin: UnitOrigin::Derived,
        written: None,
        const_val: None,
        int_bounds: None,
    };

    // Order 1: (point, linear) is already rejected.
    let err1 = instantiate_poly_call(
        &env,
        &scheme,
        &[point_arg.clone(), linear_arg.clone()],
        &interner,
        span,
    )
    .expect_err("point then linear must fail");
    assert_eq!(err1.code.as_str(), E_UNIT_POLYMORPHIC_ERROR);

    // Order 2: (linear, point) must ALSO be rejected.
    let err2 = instantiate_poly_call(&env, &scheme, &[linear_arg, point_arg], &interner, span)
        .expect_err("linear then point must also fail");
    assert_eq!(err2.code.as_str(), E_UNIT_POLYMORPHIC_ERROR);
    Ok(())
}

/// Bug 4: Checking an unannotated lambda against an intersection-of-arrows type
/// must check each arrow branch rather than falling back to `any`.
#[test]
fn lambda_checked_against_intersection_of_arrows() {
    let src = r#"
main() -> int = {
    f: (int -> int) & (bool -> bool) = (x) -> x;
    f(41) + 1
};
"#;
    let (parsed, typed) = check_src(src);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    assert!(
        !typed.has_errors(),
        "expected clean check for overloaded lambda, got {:?}",
        typed.diags.as_slice()
    );

    // Negative control: invalid branch must still be rejected.
    let bad_src = r#"
main() -> int = {
    f: (int -> int) & (bool -> bool) = (x) -> 1;
    f(41)
};
"#;
    let (bad_parsed, bad_typed) = check_src(bad_src);
    assert!(bad_parsed.errors.is_empty());
    let bad_codes = diag_codes(&bad_typed);
    assert!(
        bad_codes.iter().any(|c| c == "E_TYPE_MISMATCH"),
        "expected E_TYPE_MISMATCH for unsound intersection lambda, got {bad_codes:?}"
    );

    // Explicit parameter annotation and arity-mismatched intersection arm coverage.
    let ann_src = r#"
main() -> int = {
    f: (int -> int) & (bool -> int) = (x: int | bool) -> {
        if x is int { return x; };
        0
    };
    f(41) + f(true)
};
"#;
    let (ann_parsed, ann_typed) = check_src(ann_src);
    assert!(ann_parsed.errors.is_empty());
    assert!(
        !ann_typed.has_errors(),
        "annotated intersection lambda with early return should typecheck, got {:?}",
        ann_typed.diags.as_slice()
    );

    let arity_src = r#"
main() -> int = {
    f: (int -> int) & ((int, int) -> int) = (x) -> x;
    f(1)
};
"#;
    let (ar_parsed, ar_typed) = check_src(arity_src);
    assert!(ar_parsed.errors.is_empty());
    assert!(ar_typed.has_errors());
}
