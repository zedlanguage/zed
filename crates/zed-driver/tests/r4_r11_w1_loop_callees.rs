//! Ring-`R4` Round-11 (`R4-R11-U3`) end-to-end 4-way differential regressions
//! for exhaustive AST callee collection in `kernel_bridge_rec::callees`:
//! - Recursive calls inside `loop` bodies (`while` step, `while` guard, `&&` in
//!   step, `@fuel` step, `@fuel` `&&&` step, `@fuel` exhausted step),
//! - `until` guards, `initial` boundary initializers, `IndexedDef` families
//!   (body + `with` boundaries), `for` comprehensions (iter + `where` guard +
//!   body), and nested declarations (`live_objects() == 0`, stripped AOT `< 1 MB`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(tag: &str, src: &str, want: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag}: kernel vs pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "{tag}: pre-PE vs post-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "{tag}: post-PE JIT vs AOT mismatch"
    );
    assert_eq!(rep.aot_canonical, want, "{tag}: unexpected canonical value");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    Ok(())
}

/// Covers all six `l1`–`l6` loop-recursion cases (plus `l0` control) across
/// `Expr::Loop`, `Stmt::While`, `&&`, `@fuel`, and `&&&`. Reverting the
/// `Expr::Loop` or `Stmt::While` arms in `kernel_bridge_rec/callees.rs`
/// deterministically fails with `UnboundVar`.
#[test]
fn r4_r11_u3_recursive_calls_inside_loops_l0_to_l6_4way() -> TestRes {
    let cases = [
        (
            "u3_l0_control_non_recursive",
            r#"
f(n: int) -> int =
    if n <= 0 { 0 } else {
        local r = loop i {
            while i < 3;
            initial s = 0;
            s' = s + ((n - 1) + 1);
        };
        r.s
    };
main() -> int = f(2);
"#,
            "int:6",
        ),
        (
            "u3_l1_while_step_recursive",
            r#"
f(n: int) -> int =
    if n <= 0 { 0 } else {
        local r = loop i {
            while i < 3;
            initial s = 0;
            s' = s + (f(n - 1) + 1);
        };
        r.s
    };
main() -> int = f(2);
"#,
            "int:12",
        ),
        (
            "u3_l2_while_guard_recursive",
            r#"
f(n: int) -> int =
    if n <= 0 { 0 } else {
        local r = loop i {
            while i < f(n - 1) + 2;
            initial s = 0;
            s' = s + 1;
        };
        r.s
    };
main() -> int = f(2);
"#,
            "int:4",
        ),
        (
            "u3_l3_while_step_and_recursive",
            r#"
f(n: int) -> int =
    if n <= 0 { 0 } else {
        local r = loop i {
            while i < 3;
            initial s = 0;
            s' = s + (if ((i > 0) && (f(n - 1) >= 0)) { 1 } else { 0 });
        };
        r.s
    };
main() -> int = f(2);
"#,
            "int:2",
        ),
        (
            "u3_l4_fueled_while_step_recursive",
            r#"
@fuel(50) f(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else {
        local r = loop i {
            while i < 3;
            initial s = 0;
            s' = s + (f(n - 1) + 1);
        };
        r.s
    };
main() -> int = f(2) else #fuelExhausted -> -1;
"#,
            "int:12",
        ),
        (
            "u3_l5_fueled_while_step_par_bool_recursive",
            r#"
@fuel(50) f(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else {
        local r = loop i {
            while i < 3;
            initial s = 0;
            s' = s + (if ((i > 0) &&& (f(n - 1) >= 0)) { 1 } else { 0 });
        };
        r.s
    };
main() -> int = f(2) else #fuelExhausted -> -1;
"#,
            "int:2",
        ),
        (
            "u3_l6_fueled_while_step_exhausted",
            r#"
@fuel(4) f(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else {
        local r = loop i {
            while i < 3;
            initial s = 0;
            s' = s + (f(n - 1) + 1);
        };
        r.s
    };
main() -> int = f(2) else #fuelExhausted -> -1;
"#,
            "int:-1",
        ),
    ];

    for (tag, src, want) in cases {
        assert_4way(tag, src, want)?;
    }
    Ok(())
}

/// Covers recursive calls inside `Stmt::Until`, `Stmt::Initial`,
/// `Stmt::IndexedDef` (keys + body + `with` boundary), `Expr::For` (generator
/// iter + `where` guard + body), and `Expr::Annotated` across all 4 engines.
#[test]
fn r4_r11_u3_recursive_calls_in_until_initial_indexed_def_and_for_4way() -> TestRes {
    let cases = [
        (
            "u3_until_guard_recursive",
            r#"
f(n: int) -> int =
    if n <= 0 { 0 } else {
        local r = loop {
            initial s = 0;
            s' = s + 1;
            until s' >= f(n - 1) + 2;
        };
        r.s
    };
main() -> int = f(2);
"#,
            "int:4",
        ),
        (
            "u3_initial_value_recursive",
            r#"
f(n: int) -> int =
    if n <= 0 { 1 } else {
        local r = loop i {
            while i < 2;
            initial s = f(n - 1);
            s' = s + 1;
        };
        r.s
    };
main() -> int = f(2);
"#,
            "int:5",
        ),
        (
            "u3_indexed_def_recursive_with_boundary",
            r#"
f(n: int) -> int =
    if n <= 0 { 1 } else {
        local a[i in 0..<2] = a[i - 1] + f(n - 1) with a[-1] = f(n - 1);
        a[1] else #outOfBounds -> -1
    };
main() -> int = f(2);
"#,
            "int:9",
        ),
        (
            "u3_for_iter_guard_body_recursive",
            r#"
f(n: int) -> int =
    if n <= 0 { 1 } else {
        local xs = for i in 0..<2 where f(n - 1) > 0 { f(n - 1) + i };
        (xs[0] else #outOfBounds -> 0) + (xs[1] else #outOfBounds -> 0)
    };
main() -> int = f(2);
"#,
            "int:7",
        ),
        (
            "u3_indexed_def_stmt_and_for_iter_recursive",
            r#"
f(n: int) -> int =
    if n <= 0 { 2 } else {
        local a[i in 0..<f(n - 1)] = i + 1;
        local ys = for k in 0..<f(n - 1) { a[k] else #outOfBounds -> 0 };
        ys.len
    };
main() -> int = f(2);
"#,
            "int:2",
        ),
    ];

    for (tag, src, want) in cases {
        assert_4way(tag, src, want)?;
    }
    Ok(())
}
