//! Tests for occurrence narrowing, domain preimage refinement, `x is [not] T`
//! validation & narrowing, failure-atom bubbling, `else #atom -> handler`, and
//! unreachable handler warnings.

#![forbid(unsafe_code)]

use zed_check::check_module_source;
use zed_check::diag::{
    E_INVALID_ELSE_PAT, E_TYPE_MISMATCH, E_UNHANDLED_FAILURE, E_UNKNOWN_TYPE, W_UNREACHABLE_HANDLER,
};
use zed_intern::Interner;
use zed_span::FileId;

fn check(src: &str) -> (Interner, zed_check::TypedUnit) {
    let mut interner = Interner::new();
    let (_parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    (interner, typed)
}

#[test]
fn occurrence_narrowing_eliminates_div_by_zero_and_proves_clamp() {
    let src = r#"
safe_div_ne(x: int, y: int) -> int = if y != 0 { x / y } else { 0 };
safe_div_gt(x: int, y: int) -> int = if y > 0 { x / y } else { 0 };
safe_div_const_lhs(x: int, y: int) -> int = if 0 < y { x / y } else { 0 };
safe_div_else_branch(x: int, y: int) -> int = if y == 0 { 0 } else { x / y };
safe_div_not(x: int, y: int) -> int = if !(y == 0) { x / y } else { 0 };
safe_div_and(x: int, y: int) -> int = if y != 0 && x >= 0 { x / y } else { 0 };
safe_div_or_else(x: int, y: int) -> int = if y == 0 || x < 0 { 0 } else { x / y };

clamp(x: int) -> int[0..=255] =
    if x < 0 { 0 } else if x > 255 { 255 } else { x };
"#;
    let (_interner, typed) = check(src);
    assert!(
        !typed.has_errors(),
        "expected zero errors for narrowed safe_div and clamp, got: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
}

#[test]
fn preimage_congruence_linear_arithmetic_and_two_var_guards() {
    let src = r#"
mod_even(x: int) -> int = if x mod 2 == 0 { x } else { x + 1 };
mod_const_lhs(x: int) -> int = if 0 == x mod 2 { x } else { x + 1 };
mod_odd_ne(x: int) -> int = if x mod 2 != 0 { x } else { x + 1 };

add_vars(x: int[0..=20], y: int[5..=10]) -> int[0..=5] =
    if x + y <= 10 { x } else { 0 };
sub_vars(x: int[0..=10], y: int[0..=10]) -> int[5..=10] =
    if x - y >= 5 { x } else { 5 };
add_const_rhs(x: int[0..=20]) -> int[0..=9] =
    if x + 1 <= 10 { x } else { 0 };
add_const_lhs(x: int[0..=20]) -> int[0..=9] =
    if 1 + x <= 10 { x } else { 0 };
sub_const_rhs(x: int[0..=20]) -> int[5..=20] =
    if x - 2 >= 3 { x } else { 5 };
scale_lhs(x: int[0..=20]) -> int[0..=5] =
    if 2 * x <= 10 { x } else { 0 };
scale_rhs(x: int[0..=20]) -> int[0..=5] =
    if x * 2 <= 10 { x } else { 0 };
two_var_cmp(x: int[0..=20], y: int[0..=5]) -> int[0..=4] =
    if x < y { x } else { 0 };

bool_var_narrow(b: bool) -> true = if b { b } else { true };
bool_eq_true(b: bool) -> true = if b == true { b } else { true };
bool_ne_false(b: bool) -> true = if b != false { b } else { true };

dead_then(x: int[0..=5]) -> int[0..=5] =
    if x > 10 { 999 } else { x };
dead_else(x: int[0..=5]) -> int[0..=5] =
    if x <= 10 { x } else { 999 };
"#;
    let (_interner, typed) = check(src);
    assert!(
        !typed.has_errors(),
        "expected zero errors for preimage guards, got: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
}

#[test]
fn is_type_tests_narrow_branches_and_validate_everywhere() {
    let src = r#"
narrow_is(x: int | bool) -> int =
    if x is int { x + 1 } else { if x { 1 } else { 0 } };

narrow_is_not(x: int | bool) -> bool =
    if x is not int { x } else { false };

standalone_is(x: int | bool) -> bool = x is int;
static_true_is() -> true = 5 is int;
static_false_is() -> false = 5 is bool;
static_neg_true() -> true = 5 is not bool;
static_neg_false() -> false = 5 is not int;
bubbling_is(x: int, y: int) -> bool | #divByZero = (x / y) is int;
"#;
    let (_interner, typed) = check(src);
    assert!(
        !typed.has_errors(),
        "expected zero errors for valid `is` tests, got: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );

    // Invalid type inside standalone `Expr::Is` MUST be caught!
    let bad = "bad_is(x: int) -> bool = x is UnknownTypeName;";
    let (_interner2, typed2) = check(bad);
    assert!(
        typed2
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_UNKNOWN_TYPE),
        "expected E_UNKNOWN_TYPE for `x is UnknownTypeName`, got: {:?}",
        typed2
            .diags
            .as_slice()
            .iter()
            .map(|d| &d.code)
            .collect::<Vec<_>>()
    );

    // Non-bool `if` condition MUST emit E_TYPE_MISMATCH.
    let bad_cond = "bad_if(x: int) -> int = if x { 1 } else { 2 };";
    let (_interner3, typed3) = check(bad_cond);
    assert!(
        typed3
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_TYPE_MISMATCH),
        "expected E_TYPE_MISMATCH for non-bool `if` cond"
    );
}

#[test]
fn failure_atom_else_handlers_and_payload_extraction() {
    let src = r#"
handled_tag(x: int, y: int) -> int = x / y else #divByZero -> 0;
handled_catchall(x: int, y: int) -> int = x / y else _ -> 0;
handled_wild(x: int, y: int) -> int = x / y else (_) -> 0;
handled_binder(x: int, y: int) -> int | #divByZero = x / y else (e) -> e;

may_fail(flag: bool) -> int | #err(Utf8String) | #empty =
    if flag { 1 } else { #err("boom") };

handle_payload(flag: bool) -> int | Utf8String =
    may_fail(flag)
    else #err(msg) -> msg,
      #empty -> 0;

handle_or(flag: bool) -> int =
    may_fail(flag)
    else (#err | #empty) -> 0;

bubble_arith(x: int, y: int) -> int | #divByZero = (x / y) + 1;
bubble_unary(x: int, y: int) -> int | #divByZero = -(x / y);
bubble_if_cond(x: int, y: int) -> int | #divByZero =
    if (x / y) > 0 { 1 } else { 2 };
"#;
    let (_interner, typed) = check(src);
    assert!(
        !typed.has_errors(),
        "expected zero errors for handled failures, got: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
}

#[test]
fn unhandled_failure_and_unreachable_handler_diagnostics() {
    let src = r#"
unhandled(x: int, y: int) -> int = x / y;
unreach_pure(x: int) -> int = (x + 1) else #divByZero -> 0;
unreach_catchall(x: int) -> int = (x + 1) else _ -> 0;
unreach_wrong_tag(x: int, y: int) -> int | #divByZero = x / y else #other -> 0;
"#;
    let (_interner, typed) = check(src);
    let codes: Vec<&str> = typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert!(
        codes.contains(&E_UNHANDLED_FAILURE),
        "expected E_UNHANDLED_FAILURE, got {codes:?}"
    );
    let warn_count = codes
        .iter()
        .filter(|&&c| c == W_UNREACHABLE_HANDLER)
        .count();
    assert!(
        warn_count >= 3,
        "expected >= 3 W_UNREACHABLE_HANDLER warnings, got {codes:?}"
    );
}

#[test]
fn wild_atom_and_multiarm_else_classification_and_diagnostics() {
    let valid = r#"
catch_wild_atom(x: int | #a | #b) -> int = x else #_ -> 0;
catch_multi_wild_atom(x: int | #a | #b | #err(int)) -> int =
    x else #a -> 1, #err(n) -> n, #_ -> 2;
catch_open_any_atom(x: int | #_) -> int =
    x else #a -> 1, #b -> 2, #_ -> 3;
catch_braced_in_match(x: int, v: int | #a | #b) -> int =
    match x { 0 -> v else { #a -> 1, #b -> 2 }, _ -> 3 };
catch_tuple_payload(v: int | #pair(int, int)) -> int =
    v else #pair(a, b) -> a + b;
"#;
    let (_i_ok, typed_ok) = check(valid);
    assert!(
        !typed_ok.has_errors(),
        "expected zero errors on `#_` and multi-arm `else`, got: {:?}",
        typed_ok
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
    assert_eq!(typed_ok.diags.warning_count(), 0);

    // Exhausted union followed by `#_` or duplicate `#a` arm emits `W_UNREACHABLE_HANDLER`.
    let unreach = r#"
after_exhausted_wild_atom(x: int | #a | #b) -> int =
    x else #a -> 1, #b -> 2, #_ -> 3;
after_exhausted_tag(x: int | #a) -> int =
    x else #a -> 1, #a -> 2;
"#;
    let (_i_w, typed_w) = check(unreach);
    assert!(!typed_w.has_errors());
    let warn_count = typed_w
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == W_UNREACHABLE_HANDLER)
        .count();
    assert_eq!(warn_count, 2, "expected 2 unreachable handler warnings");

    // `#_` inside an or-pattern `(#a | #_)`, `(is int)`, named-field atom `#a(k: x)`,
    // duplicate tag `(#a | #a)`, and literal `0` in braced `else` all emit `E_INVALID_ELSE_PAT`.
    for bad in [
        "f(x: int | #a | #b) -> int = x else (#a | #_) -> 0;",
        "f(x: int | #a | #b) -> int = x else (#a | _) -> 0;",
        "f(x: int | #a) -> int = x else (is int) -> 0;",
        "f(x: int | #a) -> int = x else (#a | #a) -> 0;",
        "f(x: int | #a) -> int = x else #a(k: v) -> 0;",
        "f(x: int | #a) -> int = x else { #a -> 1, 0 -> 2 };",
    ] {
        let (_ib, tb) = check(bad);
        assert!(
            tb.diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_INVALID_ELSE_PAT),
            "expected E_INVALID_ELSE_PAT on `{bad}`, got: {:?}",
            tb.diags
                .as_slice()
                .iter()
                .map(|d| (&d.code, &d.headline))
                .collect::<Vec<_>>()
        );
    }
}
