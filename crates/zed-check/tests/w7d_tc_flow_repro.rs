//! Reproduction and regression tests for Track C control-flow, narrowing,
//! and statement findings (`C4-01`, `C4-03`, `C4-04`, `C4-12`, `A4-20`/`C4-20`).

use zed_check::diag::{E_RETURN_TYPE_MISMATCH, E_TYPE_MISMATCH, E_UNHANDLED_FAILURE};
use zed_check::{check_module_source, elaborate_module_source};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;

type TestRes = Result<(), Box<dyn std::error::Error>>;

#[test]
fn c4_01_nan_safe_float_comparison_negation() -> TestRes {
    let mut interner = Interner::new();
    // 1. Variable-vs-variable float negation: `!(x < y)` MUST NOT strip `may_nan`.
    let var_src = r#"
@checked
float_unsound(x: f64) -> int = {
    local y = 0.0;
    if x < y {
        1
    } else {
        if x != x { "string returned as int!" } else { 2 }
    }
};
"#;
    let (_, _, ty_var) = check_module_source(FileId(0), var_src, &mut interner);
    assert!(
        ty_var.has_errors(),
        "C4-01: else branch of `x < y` must keep `x != x` live and reject returning string"
    );

    // 2. Variable-vs-literal float negation: `if x < 0.0 { 1 } else { if x != x { "string!" } else { 2 } }`.
    let lit_src = r#"
@checked
float_lit_unsound(x: f64) -> int =
    if x < 0.0 { 1 } else { if x != x { "string!" } else { 2 } };
"#;
    let (_, _, ty_lit) = check_module_source(FileId(0), lit_src, &mut interner);
    assert!(
        ty_lit.has_errors(),
        "C4-01: else branch of `x < 0.0` must keep `x != x` live and reject returning string"
    );

    // 3. Inside `if x != x` (x is NaN), `if x < y { 0 } else { "boom" }` must keep else live!
    let nan_branch = r#"
@checked
nan_else(x: f64) -> int = {
    local y = 0.0;
    if x != x {
        if x < y { 0 } else { "boom" }
    } else {
        1
    }
};
"#;
    let (_, _, ty_nan) = check_module_source(FileId(0), nan_branch, &mut interner);
    assert!(
        ty_nan.has_errors(),
        "C4-01: when x is NaN, else branch of `x < y` is live and must reject string"
    );

    // 4. If rhs may be NaN (`y: f64`), `!(x < y)` must NOT narrow `x` at all (so `x < y` false is live even when x in [1,2], y in [3,4]|NaN).
    let rhs_nan = r#"
@checked
rhs_may_nan(x: f64[1.0..=2.0], y: f64) -> int =
    if x < y { 1 } else { "live_when_y_is_nan" };
"#;
    let (_, _, ty_rhs) = check_module_source(FileId(0), rhs_nan, &mut interner);
    assert!(
        ty_rhs.has_errors(),
        "C4-01: when rhs may be NaN, else branch of `x < y` must stay live"
    );
    Ok(())
}

#[test]
fn c4_03_lambda_return_stack_and_diverging_if_block() -> TestRes {
    let mut interner = Interner::new();
    // 1. Ill-typed return inside lambda under unannotated outer function must be rejected.
    let bad_src = r#"
@checked
outer() = {
    local f: int -> int = (x: int) -> {
        if x > 0 { return "not an int!"; };
        x + 1
    };
    f(5)
};
"#;
    let (_, _, ty_bad) = check_module_source(FileId(0), bad_src, &mut interner);
    assert!(
        ty_bad
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_RETURN_TYPE_MISMATCH),
        "C4-03: ill-typed lambda `return` must emit E_RETURN_TYPE_MISMATCH, got: {:?}",
        ty_bad.diags.as_slice()
    );

    // 2. Valid lambda `return` inside `outer() -> Utf8String` must be accepted & run cleanly.
    let ok_src = r#"
outer() -> Utf8String = {
    local f = (x: int) -> { return x + 1; };
    _ = f(5);
    "ok"
};
main() -> Utf8String = outer();
"#;
    let (_, _, _, elab_ok) = elaborate_module_source(FileId(0), ok_src, &mut interner)?;
    assert_eq!(
        elab_ok.kernel.eval_entry(&mut interner)?,
        Some(Value::Str("ok".to_owned()))
    );

    // 3. Block ending in all-returning `if/else` statement diverges cleanly (`EnterBlock`).
    let div_src = r#"
pick(x: int) -> int = {
    if x > 0 { return 10; } else { return 20; };
};
main() -> int = pick(3) + pick(-1);
"#;
    let (_, _, _, elab_div) = elaborate_module_source(FileId(0), div_src, &mut interner)?;
    assert_eq!(
        elab_div.kernel.eval_entry(&mut interner)?,
        Some(Value::Int(Int::from(30)))
    );
    Ok(())
}

#[test]
fn c4_04_multi_target_destructuring_soundness() -> TestRes {
    let mut interner = Interner::new();
    // 1. `a, b = m[0]` must emit `E_UNHANDLED_FAILURE`.
    let fail_src = r#"
@checked
swallow_atom(m: Map(int, (int, int))) -> int = {
    local a, b = m[0];
    a + b
};
"#;
    let (_, _, ty_fail) = check_module_source(FileId(0), fail_src, &mut interner);
    assert!(
        ty_fail
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_UNHANDLED_FAILURE),
        "C4-04: `a, b = m[0]` must emit E_UNHANDLED_FAILURE, got: {:?}",
        ty_fail.diags.as_slice()
    );

    // 2. `a, b = 42` must emit `E_TYPE_MISMATCH`.
    let non_tup_src = r#"
@checked
bad_non_tuple() -> int = {
    local a, b = 42;
    0
};
"#;
    let (_, _, ty_nt) = check_module_source(FileId(0), non_tup_src, &mut interner);
    assert!(
        ty_nt
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_TYPE_MISMATCH),
        "C4-04: `a, b = 42` must emit E_TYPE_MISMATCH, got: {:?}",
        ty_nt.diags.as_slice()
    );

    // 3. `a, b, c = (1, 2)` must emit `E_TYPE_MISMATCH`.
    let arity_src = r#"
@checked
bad_arity() -> int = {
    local a, b, c = (1, 2);
    0
};
"#;
    let (_, _, ty_ar) = check_module_source(FileId(0), arity_src, &mut interner);
    assert!(
        ty_ar
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_TYPE_MISMATCH),
        "C4-04: `a, b, c = (1, 2)` must emit E_TYPE_MISMATCH, got: {:?}",
        ty_ar.diags.as_slice()
    );

    // 4. Union of tuples preserves precise element types (`1 | 3` and `2 | 4`).
    let union_src = r#"
from_union(cond: bool) -> int[3..=7] = {
    local a, b = if cond { (1, 2) } else { (3, 4) };
    a + b
};
main() -> int = from_union(true) + from_union(false);
"#;
    let (_, _, _, elab_u) = elaborate_module_source(FileId(0), union_src, &mut interner)?;
    assert_eq!(
        elab_u.kernel.eval_entry(&mut interner)?,
        Some(Value::Int(Int::from(10)))
    );
    Ok(())
}

#[test]
fn c4_12_block_local_stmt_decl_checked_and_elaborated() -> TestRes {
    let mut interner = Interner::new();
    // 1. Ill-typed nested function inside a block must be rejected.
    let bad_src = r#"
@checked
f() -> int = {
    bad() -> int = "str";
    0
};
"#;
    let (_, _, ty_bad) = check_module_source(FileId(0), bad_src, &mut interner);
    assert!(
        ty_bad.has_errors(),
        "C4-12: ill-typed block-local fn must be rejected, got 0 errors"
    );

    // 2. Valid nested function capturing outer param checks, elaborates, and runs in kernel.
    let ok_src = r#"
f(k: int) -> int = {
    inc(x: int) -> int = x + k;
    inc(5)
};
main() -> int = f(10);
"#;
    let (_, _, _, elab_ok) = elaborate_module_source(FileId(0), ok_src, &mut interner)?;
    assert_eq!(
        elab_ok.kernel.eval_entry(&mut interner)?,
        Some(Value::Int(Int::from(15)))
    );
    Ok(())
}

#[test]
fn c4_20_active_constraints_and_map_concat_unions() -> TestRes {
    let mut interner = Interner::new();
    // 1. Call mismatch carries live branch premises in `active_constraints`.
    let call_src = r#"
take_neg(n: int[-10..=-1]) -> int = n;
f(x: int) -> int = if x > 0 { take_neg(x) } else { 0 };
"#;
    let (_, _, ty_call) = check_module_source(FileId(0), call_src, &mut interner);
    let call_diag = ty_call
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_TYPE_MISMATCH)
        .ok_or("C4-20: expected E_TYPE_MISMATCH on call")?;
    assert!(
        call_diag
            .active_constraints
            .iter()
            .any(|c| c.starts_with("x: ")),
        "C4-20: call mismatch must carry active constraint on `x`, got: {:?}",
        call_diag.active_constraints
    );

    // 2. Condition mismatch inside narrowed branch carries `active_constraints`.
    let cond_src = r#"
g(x: int) -> int = if x > 0 { if x { 1 } else { 2 } } else { 0 };
"#;
    let (_, _, ty_cond) = check_module_source(FileId(0), cond_src, &mut interner);
    let cond_diag = ty_cond
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_TYPE_MISMATCH)
        .ok_or("C4-20: expected E_TYPE_MISMATCH on non-bool condition")?;
    assert!(
        cond_diag
            .active_constraints
            .iter()
            .any(|c| c.starts_with("x: ")),
        "C4-20: condition mismatch must carry active constraint on `x`, got: {:?}",
        cond_diag.active_constraints
    );

    // 3. `Map(if c { (1, "a") } else { (2, "b") })` accepted & runs cleanly.
    let map_src = r#"
mk(c: bool) -> Map(int, Utf8String) = Map(if c { (1, "a") } else { (2, "b") });
main() -> Utf8String = mk(true)[1] else #notFound -> "miss";
"#;
    let (_, _, _, elab_m) = elaborate_module_source(FileId(0), map_src, &mut interner)?;
    assert_eq!(
        elab_m.kernel.eval_entry(&mut interner)?,
        Some(Value::Str("a".to_owned()))
    );

    // 4. `(if c { [1] } else { [2, 3] }) ++ [4]` accepted & runs cleanly.
    let concat_src = r#"
cat(c: bool) -> [int] = (if c { [1] } else { [2, 3] }) ++ [4];
main() -> int = cat(false).len;
"#;
    let (_, _, _, elab_c) = elaborate_module_source(FileId(0), concat_src, &mut interner)?;
    assert_eq!(
        elab_c.kernel.eval_entry(&mut interner)?,
        Some(Value::Int(Int::from(3)))
    );
    Ok(())
}
