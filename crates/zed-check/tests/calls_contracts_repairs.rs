//! Tests for return/binding checking, bidirectional lambdas, overload & UFCS
//! resolution, `@checked`/`@ensure`/`@invariant` contracts, `match` arms,
//! tuple destructuring, and end-to-end verified surface repair application.

use zed_check::check_module_source;
use zed_check::diag::{
    E_AMBIGUOUS_CALL, E_ARITY_MISMATCH, E_CONTRACT_NOT_BOOL, E_NO_MATCHING_OVERLOAD,
    E_NOT_CALLABLE, E_RETURN_TYPE_MISMATCH, E_TYPE_MISMATCH, E_UNBOUND, E_UNHANDLED_FAILURE,
};
use zed_check::repairs::wrap_span_repair;
use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};

fn check(src: &str) -> (Interner, zed_check::TypedUnit) {
    let mut interner = Interner::new();
    let (_parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    (interner, typed)
}

#[test]
fn lambdas_blocks_returns_and_tuple_destructuring() {
    let src = r#"
top_a, top_b = (10, true);

apply(f: int -> int, v: int) -> int = f(v);

use_lambda(x: int) -> int = {
    local inc: int -> int = (n) -> n + 1;
    local p, q = (x, true);
    if q {
        return apply((k) -> k + 2, inc(p));
    } else {
        0
    }
};

explicit_lambda() -> int -> int = (x: int) -> x + 1;
"#;
    let (_interner, typed) = check(src);
    assert!(
        !typed.has_errors(),
        "expected zero errors, got: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
}

#[test]
fn overload_resolution_specificity_labels_defaults_ufcs_and_prelude() {
    let src = r#"
pick(x: int[0..=10]) -> bool = true;
pick(x: int) -> int = x;

arity(x: int) -> int = x;
arity(x: int, y: int) -> int = x + y;

sub_labeled(a: int, b: int = 1) -> int = a - b;

int.double() -> int = this + this;
triple(x: int) -> int = x * 3;

use_overloads(n: int) -> (bool, int, int, int, int, int, int) = {
    local a: bool = pick(5);
    local b: int = pick(100);
    local c: int = arity(1);
    local d: int = arity(1, 2);
    local e: int = sub_labeled(b: 2, a: 10);
    local f: int = sub_labeled(10);
    local g: int = n.double() + n.triple();
    (a, b, c, d, e, f, g)
};

use_prelude(a: int[-5..=3], b: int[1..=10], s: Utf8String) -> (int[0..=5], int[-5..=3], int[1..=10], int, Utf8String) =
    (abs(a), min(a, b), max(a, b), len(s), show(a));
"#;
    let (_interner, typed) = check(src);
    assert!(
        !typed.has_errors(),
        "expected zero errors, got: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
    assert!(
        !typed.selected_calls.is_empty(),
        "expected selected_calls to record resolved overload & UFCS targets"
    );
}

#[test]
fn call_error_diagnostics_arity_mismatch_ambiguity_not_callable_unbound() {
    let src = r#"
one(x: int) -> int = x;
amb(x: int[0..=10], y: int) -> int = x + y;
amb(x: int, y: int[0..=10]) -> int = x + y;

ov(x: int) -> int = x;
ov(x: bool) -> bool = x;

call_errors(v: int, fn_val: int -> int) -> int = {
    local a = one(1, 2);
    local b = one(true);
    local c = amb(5, 5);
    local d = ov("str");
    local e = v(1);
    local f = fn_val(1, 2);
    local g = fn_val(true);
    local h = missing_ident;
    0
};
"#;
    let (_interner, typed) = check(src);
    let codes: Vec<&str> = typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    for expected in [
        E_ARITY_MISMATCH,
        E_TYPE_MISMATCH,
        E_AMBIGUOUS_CALL,
        E_NO_MATCHING_OVERLOAD,
        E_NOT_CALLABLE,
        E_UNBOUND,
    ] {
        assert!(
            codes.contains(&expected),
            "expected diagnostic `{expected}`, got {codes:?}"
        );
    }
}

#[test]
fn contracts_checked_ensure_invariant_and_match_arms() {
    let ok_src = r#"
@checked
@ensure(x >= 0)
@invariant(x >= 0)
safe_op(x: int, y: int) -> int = x / y else #divByZero -> 0;

match_demo(v: int | #err(Utf8String), pair: (int, bool)) -> int = {
    local a = match v {
        #err(msg) -> len(msg),
        x -> 1,
    };
    local b = match pair {
        (n, flag) if flag -> n,
        _ -> 0,
    };
    a + b
};
"#;
    let (_interner, ok_typed) = check(ok_src);
    assert!(
        !ok_typed.has_errors(),
        "expected zero errors for valid contracts and match, got: {:?}",
        ok_typed
            .diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );

    let bad_src = r#"
@checked
unhandled_checked(x: int, y: int) = x / y;

@ensure(42)
bad_ensure(x: int) -> int = x;

@ensure
missing_ensure(x: int) -> int = x;

@invariant("nope")
bad_inv(x: int) -> int = x;

bad_default(x: int = true) -> int = x;
"#;
    let (_interner2, bad_typed) = check(bad_src);
    let codes: Vec<&str> = bad_typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert!(codes.contains(&E_UNHANDLED_FAILURE), "got {codes:?}");
    assert!(codes.contains(&E_CONTRACT_NOT_BOOL), "got {codes:?}");
    assert!(codes.contains(&E_TYPE_MISMATCH), "got {codes:?}");
}

#[test]
fn verified_repairs_produce_valid_retypechecking_zed_source() {
    // 1. Unhandled `#divByZero` repairs: every offered repair MUST apply cleanly
    //    AND yield a program that re-checks with ZERO errors!
    let src_div = "f(x: int, y: int) -> int = x / y;";
    let (_interner, typed_div) = check(src_div);
    let div_diag = typed_div
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_UNHANDLED_FAILURE)
        .expect("expected E_UNHANDLED_FAILURE diagnostic");
    assert!(
        div_diag.repairs.len() >= 3,
        "expected >= 3 verified repairs (else, guard, widen), got {}",
        div_diag.repairs.len()
    );
    for repair in &div_diag.repairs {
        let patched = repair
            .apply(src_div, FileId(0))
            .expect("verified repair must apply cleanly");
        let (_i, retyped) = check(&patched);
        assert!(
            !retyped.has_errors(),
            "repaired source `{patched}` (from `{}`) should typecheck cleanly, got: {:?}",
            repair.description,
            retyped
                .diags
                .as_slice()
                .iter()
                .map(|d| &d.headline)
                .collect::<Vec<_>>()
        );
    }

    // 2. Return-type mismatch repair: changing/widening `-> u8` to `-> int` re-checks cleanly.
    let src_ret = "g(x: int) -> u8 = x;";
    let (_interner2, typed_ret) = check(src_ret);
    let ret_diag = typed_ret
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_RETURN_TYPE_MISMATCH)
        .expect("expected E_RETURN_TYPE_MISMATCH");
    assert!(
        !ret_diag.repairs.is_empty(),
        "expected return mismatch repair"
    );
    for repair in &ret_diag.repairs {
        let patched = repair
            .apply(src_ret, FileId(0))
            .expect("mismatch repair must apply cleanly");
        let (_i, retyped) = check(&patched);
        assert!(
            !retyped.has_errors(),
            "repaired return source `{patched}` should check cleanly, got: {:?}",
            retyped
                .diags
                .as_slice()
                .iter()
                .map(|d| &d.headline)
                .collect::<Vec<_>>()
        );
    }

    // 3. Binding-type mismatch repair: changing/widening annotation re-checks cleanly.
    let src_bind = "v: u8 = 300;";
    let (_interner3, typed_bind) = check(src_bind);
    let bind_diag = typed_bind
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_TYPE_MISMATCH)
        .expect("expected E_TYPE_MISMATCH");
    assert!(!bind_diag.repairs.is_empty());
    let patched_bind = bind_diag.repairs[0]
        .apply(src_bind, FileId(0))
        .expect("binding repair must apply");
    let (_i, retyped_bind) = check(&patched_bind);
    assert!(
        !retyped_bind.has_errors(),
        "repaired bind `{patched_bind}` should check cleanly"
    );

    // 4. `wrap_span_repair` helper check.
    let sample = "a / b";
    let sp = Span::new(FileId(0), BytePos(0), BytePos(5));
    let wrapped = wrap_span_repair(sp, "(", ")", "parenthesize", Some(sample)).unwrap();
    assert_eq!(wrapped.apply(sample, FileId(0)).unwrap(), "(a / b)");
}
