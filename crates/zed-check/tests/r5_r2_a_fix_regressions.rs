//! Regression tests (`#1077`) for `R5-R2-A` `fix_check` and prelude bitwise
//! interval refinement:
//! - `R5-R2-U1`: user-shadowed `max`/`min`/`bitOr`/`bitAnd` functions (including
//!   parameter-projection bodies) and user-selected methods (`int.max`,
//!   `MutMethodCall`, `contains`/`set`/`insert` in absence guards) MUST fail
//!   closed to `IterationOrder::Gen`, while genuine prelude builtins certify
//!   cleanly.
//! - `R5-R2-U2`: loop-local closures (`local g = () -> !a`), loop-local
//!   functions (`local sneak() -> bool = !a`), loop-local UFCS calls
//!   (`0.sneak()`), and non-top-level `@monotone` declarations MUST fail closed
//!   to `Polarity::Unknown` / `IterationOrder::Gen` (and emit `E_FIX_NON_MONOTONE`
//!   for non-top-level `@monotone`).
//! - `R5-R2-N4`: `@monotone` arithmetic shift (`n + 1`) is sound on `(Z, <=)`
//!   while `verify_finite_height_acc` enforces bounded `int[lo..=hi]` carriers.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::fix_check::{E_FIX_NON_MONOTONE, FixDomainKind, IterationOrder};
use zed_check::{TypedUnit, check_module_source};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{Expr, ExprId};

type TestRes = Result<(), Box<dyn Error>>;

fn loop_order_of(src: &str) -> Result<(TypedUnit, IterationOrder), String> {
    let mut interner = Interner::new();
    let (parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    if !parsed.errors.is_empty() {
        return Err(format!("parse errors for:\n{src}\n{:?}", parsed.errors));
    }
    let mut loop_id = None;
    for raw in 0..parsed.arena.expr_count() {
        let eid = ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
        if matches!(parsed.arena.expr(eid), Some(Expr::Loop { .. })) {
            loop_id = Some(eid);
            break;
        }
    }
    let lid = loop_id.ok_or_else(|| format!("missing loop expr in:\n{src}"))?;
    let order = typed
        .loop_classification(lid)
        .map(|c| c.order)
        .ok_or_else(|| format!("missing fix_classification in:\n{src}"))?;
    Ok((typed, order))
}

#[test]
fn r5_r2_u1_user_shadowed_builtins_and_methods_never_certify_fix() -> TestRes {
    // Oscillating / non-inflationary user-defined shadows MUST downgrade to Gen.
    let shadowed_cases = [
        // A1: max(a, b) = b causes (0, 10) -> (10, 0) -> (0, 10) oscillation.
        r#"
max(a: int[0..=10], b: int[0..=10]) -> int[0..=10] = b;
f() -> int[0..=10] = (loop {
    initial x: int[0..=10] = 0;
    initial y: int[0..=10] = 10;
    x' = max(x, y);
    y' = max(y, x);
    until x' == x && y' == y;
}).x;
"#,
        // A2: bitOr(a, b) = a with swapped args causes (0, 1) <-> (1, 0) oscillation.
        r#"
bitOr(a: int[0..=15], b: int[0..=15]) -> int[0..=15] = a;
f() -> int[0..=15] = (loop {
    initial x: int[0..=15] = 0;
    initial y: int[0..=15] = 1;
    x' = bitOr(y, x);
    y' = bitOr(x, y);
    until x' == x && y' == y;
}).x;
"#,
        // A3: min(a, b) = b causes (0, 10) <-> (10, 0) oscillation.
        r#"
min(a: int[0..=10], b: int[0..=10]) -> int[0..=10] = b;
f() -> int[0..=10] = (loop {
    initial x: int[0..=10] = 0;
    initial y: int[0..=10] = 10;
    x' = min(x, y);
    y' = min(y, x);
    until x' == x && y' == y;
}).x;
"#,
        // A4: bitAnd(a, b) = a with swapped args causes oscillation.
        r#"
bitAnd(a: int[0..=15], b: int[0..=15]) -> int[0..=15] = a;
f() -> int[0..=15] = (loop {
    initial x: int[0..=15] = 7;
    initial y: int[0..=15] = 3;
    x' = bitAnd(y, x);
    y' = bitAnd(x, y);
    until x' == x && y' == y;
}).x;
"#,
        // B3: user method `int.max(other) = other` causes (0, 10) <-> (10, 0) oscillation.
        r#"
int.max(other: int[0..=10]) -> int[0..=10] = other;
f() -> int[0..=10] = (loop {
    initial x: int[0..=10] = 0;
    initial y: int[0..=10] = 10;
    x' = x.max(y);
    y' = y.max(x);
    until x' == x && y' == y;
}).x;
"#,
        // B4: even `@monotone int.max(other) = other` is non-inflationary and must be Gen.
        r#"
@monotone int.max(other: int[0..=10]) -> int[0..=10] = other;
f() -> int[0..=10] = (loop {
    initial x: int[0..=10] = 0;
    initial y: int[0..=10] = 10;
    x' = x.max(y);
    y' = y.max(x);
    until x' == x && y' == y;
}).x;
"#,
        // B5: top-level user-selected `MutMethodCall` `union` must not certify as SetUnion.
        r#"
struct SBox { v: int }
SBox.union(other: SBox) -> SBox = other;
f(a: SBox, b: SBox) = loop {
    initial x = a;
    x*.union(b);
};
"#,
        // B5b (Defect 2): loop-local `union` shadowing `MutMethodCall` `s*.union(...)`
        // (resolved via `Resolution::Ufcs` with empty `selected_calls`) MUST fail closed!
        r#"
f() = loop {
    initial s: Set(bool) = Set();
    local union(a: Set(bool), b: Set(bool)) -> Set(bool) = Set();
    s*.union({ true });
};
"#,
        // B6a: user-selected `contains` in absence-guarded insert must not certify Definedness.
        r#"
struct MBox { v: int[0..=5] }
MBox.contains(k: int[0..=5]) -> bool = false;
MBox.set(k: int[0..=5], val: int[0..=5]) -> MBox = MBox(v: val);
f(init: MBox) = loop {
    initial m = init;
    m' = if !m.contains(0) { m.set(0, 1) } else { m };
};
"#,
        // B6b: user-selected `set` with built-in `not in` guard must not certify Definedness.
        r#"
f() = loop {
    initial m: Map(int[0..=1], int[0..=5]) = Map();
    local set(cur: Map(int[0..=1], int[0..=5]), k: int[0..=1], val: int[0..=5]) -> Map(int[0..=1], int[0..=5]) = cur;
    m' = if 0 not in m { m.set(0, 1) } else { m };
    until m' == m;
};
"#,
    ];
    for src in shadowed_cases {
        let (typed, ord) = loop_order_of(src)?;
        assert!(
            !typed.has_errors(),
            "shadowed reproducer must typecheck cleanly:\n{src}\ndiags: {:?}",
            typed.diags.as_slice()
        );
        assert_eq!(
            ord,
            IterationOrder::Gen,
            "user-shadowed builtin/method must downgrade to Gen:\n{src}"
        );
    }

    // Positive controls: genuine prelude builtins certify Fix cleanly with 0 errors.
    for (src, want) in [
        (
            "f() -> int[0..=10] = (loop { initial x: int[0..=10] = 0; initial y: int[0..=10] = 10; x' = max(x, y); y' = max(y, x); until x' == x && y' == y; }).x;",
            IterationOrder::Fix(FixDomainKind::Lattice),
        ),
        (
            "f() -> int[0..=15] = (loop { initial x: int[0..=15] = 0; initial y: int[0..=15] = 1; x' = bitOr(y, x); y' = bitOr(x, y); until x' == x && y' == y; }).x;",
            IterationOrder::Fix(FixDomainKind::Lattice),
        ),
        (
            "f() -> int[0..=15] = (loop { initial x: int[0..=15] = 7; initial y: int[0..=15] = 3; x' = bitAnd(y, x); y' = bitAnd(x, y); until x' == x && y' == y; }).x;",
            IterationOrder::Fix(FixDomainKind::Lattice),
        ),
        (
            "f() -> int[0..=10] = (loop { initial x: int[0..=10] = 0; initial y: int[0..=10] = 10; x' = x.max(y); y' = y.max(x); until x' == x && y' == y; }).x;",
            IterationOrder::Fix(FixDomainKind::Lattice),
        ),
        (
            "f() = loop { initial m: Map(int[0..=1], int[0..=5]) = Map(); m' = if !m.contains(0) { m.set(0, 1) } else { m }; until m' == m; };",
            IterationOrder::Fix(FixDomainKind::Definedness),
        ),
    ] {
        let (typed, ord) = loop_order_of(src)?;
        assert!(
            !typed.has_errors(),
            "unexpected type errors for genuine prelude loop:\n{src}\ndiags: {:?}",
            typed.diags.as_slice()
        );
        assert_eq!(
            ord, want,
            "genuine prelude loop must certify {want:?}:\n{src}"
        );
    }
    Ok(())
}

#[test]
fn r5_r2_u1_each_check_site_alone_fails_closed() -> TestRes {
    // Each reproducer reaches one independently necessary `R5-R2-U1` check site so
    // removing that check alone fails this regression (`R5-R3-U2` / `#1077`).
    let single_site_cases = [
        // `fix_check/guards.rs`: loop-local `contains` guarding a built-in `set`.
        r#"
f() = loop {
    initial m: Map(int[0..=1], int[0..=5]) = Map();
    local contains(cur: Map(int[0..=1], int[0..=5]), k: int[0..=1]) -> bool = false;
    m' = if !m.contains(0) { m.set(0, 1) } else { m };
    until m' == m;
};
"#,
        // `fix_check/monotone.rs`: user `bitOr` overload (bit-antitone in `p`) nested
        // as an operand of the prelude `bitOr`.
        r#"
bitOr(p: int[0..=15], q: bool) -> int[0..=15] = 15 - p;
f() -> int[0..=15] = (loop {
    initial x: int[0..=15] = 0;
    initial y: int[0..=15] = 0;
    x' = bitOr(x, 15);
    y' = bitOr(y, bitOr(x, true));
    until x' == x && y' == y;
}).y;
"#,
        // `fix_check/updates.rs`: loop-local `insert` selected for `s' = s.insert(1)`.
        r#"
f() = loop {
    initial s: Set(int[0..=3]) = Set();
    local insert(cur: Set(int[0..=3]), k: int[0..=3]) -> Set(int[0..=3]) = Set();
    s' = s.insert(1);
    until s' == s;
};
"#,
    ];
    for src in single_site_cases {
        let (typed, ord) = loop_order_of(src)?;
        assert!(
            !typed.has_errors(),
            "single-site reproducer must typecheck cleanly:\n{src}\ndiags: {:?}",
            typed.diags.as_slice()
        );
        assert_eq!(
            ord,
            IterationOrder::Gen,
            "user-selected callee must downgrade to Gen:\n{src}"
        );
    }

    // `calls_match.rs:69` (`!sig.is_prelude` guard): user-defined `bitOr` returning
    // unconstrained `int` (`-99`) MUST NOT be refined to `int[0..=3]` by prelude logic!
    let user_bitor_ret = r#"
bitOr(a: int[0..=3], b: int[0..=3]) -> int = -99;
f(x: int[0..=3], y: int[0..=3]) -> int[0..=3] = bitOr(x, y);
"#;
    let mut interner = Interner::new();
    let (parsed, _resolved, typed) = check_module_source(FileId(0), user_bitor_ret, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    assert!(
        typed.has_errors(),
        "user-defined `bitOr -> int` must NOT inherit prelude `int[0..=3]` return refinement"
    );

    // Positive control: genuine prelude `bitOr` refines `int[0..=3]` cleanly.
    let prelude_bitor_ret = "f(x: int[0..=3], y: int[0..=3]) -> int[0..=3] = bitOr(x, y);";
    let mut interner_ok = Interner::new();
    let (parsed_ok, _resolved_ok, typed_ok) =
        check_module_source(FileId(0), prelude_bitor_ret, &mut interner_ok);
    assert!(parsed_ok.errors.is_empty(), "{:?}", parsed_ok.errors);
    assert!(
        !typed_ok.has_errors(),
        "prelude `bitOr` positive control must typecheck cleanly: {:?}",
        typed_ok.diags.as_slice()
    );
    Ok(())
}

#[test]
fn r5_r2_u2_loop_local_captures_and_local_monotone_fns_fail_closed() -> TestRes {
    // C1: loop-local zero-arg closure capturing generation variable `a` antitonely.
    let c1 = r#"
f() -> bool = (loop {
    initial a = false;
    initial b = false;
    local g = () -> !a;
    a' = a || true;
    b' = b || g();
    until a' == a && b' == b;
}).b;
"#;
    // C3: loop-local zero-arg function capturing generation variable `a` antitonely.
    let c3 = r#"
f() -> bool = (loop {
    initial a = false;
    initial b = false;
    local sneak() -> bool = !a;
    a' = a || true;
    b' = b || sneak();
    until a' == a && b' == b;
}).b;
"#;
    // C4: loop-local capturing function invoked via UFCS method call on invariant receiver.
    let c4 = r#"
f() -> bool = (loop {
    initial a = false;
    initial b = false;
    local sneak(x: int) -> bool = !a;
    a' = a || true;
    b' = b || 0.sneak();
    until a' == a && b' == b;
}).b;
"#;
    // Defect 1 (first-class value-position escapes of loop-local capturing functions):
    // Q1: passed to top-level higher-order function `apply(sneak)`.
    let q1 = r#"
apply(cb: () -> bool) -> bool = cb();
f() -> bool = (loop {
    initial a = false;
    initial b = false;
    local sneak() -> bool = !a;
    a' = a || true;
    b' = b || apply(sneak);
    until a' == a && b' == b;
}).b;
"#;
    // Q2: passed to top-level method `0.apply(sneak)`.
    let q2 = r#"
int.apply(cb: () -> bool) -> bool = cb();
f() -> bool = (loop {
    initial a = false;
    initial b = false;
    local sneak() -> bool = !a;
    a' = a || true;
    b' = b || 0.apply(sneak);
    until a' == a && b' == b;
}).b;
"#;
    // Q3: wrapped in record literal `{ cb: sneak }` passed to top-level helper.
    let q3 = r#"
apply_rec(r: { cb: () -> bool }) -> bool = { local f = r.cb; f() };
f() -> bool = (loop {
    initial a = false;
    initial b = false;
    local sneak() -> bool = !a;
    a' = a || true;
    b' = b || apply_rec({ cb: sneak });
    until a' == a && b' == b;
}).b;
"#;
    // Q8: used as `match` scrutinee binding `h -> b || apply(h)`.
    let q8 = r#"
apply(cb: () -> bool) -> bool = cb();
f() -> bool = (loop {
    initial a = false;
    initial b = false;
    local sneak() -> bool = !a;
    a' = a || true;
    b' = match sneak { h -> b || apply(h) };
    until a' == a && b' == b;
}).b;
"#;
    // Q9: overloaded loop-local capturing functions (`Resolution::Overload`).
    let q9 = r#"
apply(cb: () -> bool) -> bool = cb();
f() -> bool = (loop {
    initial a = false;
    initial b = false;
    local sneak() -> bool = !a;
    local sneak(k: int) -> bool = k > 0 && !a;
    a' = a || true;
    b' = b || apply(sneak);
    until a' == a && b' == b;
}).b;
"#;
    for src in [c1, c3, c4, q1, q2, q3, q8, q9] {
        let (typed, ord) = loop_order_of(src)?;
        assert!(
            !typed.has_errors(),
            "capturing reproducer must typecheck cleanly:\n{src}\ndiags: {:?}",
            typed.diags.as_slice()
        );
        assert_eq!(
            ord,
            IterationOrder::Gen,
            "loop-local capturing callable must fail closed to Gen:\n{src}"
        );
    }

    // Q10: loop-local capturing fn passed into top-level `@monotone` higher-order helper.
    let q10 = r#"
@monotone call_with(cb: () -> bool, x: bool) -> bool = x || cb();
f() -> bool = (loop {
    initial a = false;
    initial b = false;
    local sneak() -> bool = !a;
    a' = a || true;
    b' = b || call_with(sneak, b);
    until a' == a && b' == b;
}).b;
"#;
    let (_tq10, oq10) = loop_order_of(q10)?;
    assert_eq!(oq10, IterationOrder::Gen);

    // C2 & C5: loop-local / function-local `@monotone` MUST emit E_FIX_NON_MONOTONE and downgrade.
    let c2 = r#"
f() = loop {
    initial a: Set(bool) = Set();
    initial b: Set(bool) = Set();
    @monotone sneak(x: Set(bool)) -> Set(bool) = if a.contains(true) { Set() } else { { false } };
    a' = a.union({ true });
    b' = b.union(sneak(b));
    until a' == a && b' == b;
};
"#;
    let c5 = r#"
f() = {
    @monotone local_id(x: Set(bool)) -> Set(bool) = x;
    loop {
        initial s: Set(bool) = Set();
        s' = s.union(local_id(s));
        until s' == s;
    }
};
"#;
    for src in [c2, c5] {
        let (typed, ord) = loop_order_of(src)?;
        assert!(
            typed
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_FIX_NON_MONOTONE),
            "non-top-level `@monotone` must emit {E_FIX_NON_MONOTONE}:\n{src}\ndiags: {:?}",
            typed.diags.as_slice()
        );
        assert_eq!(ord, IterationOrder::Gen);
    }

    // Positive controls: top-level non-capturing helpers, first-class top-level fn ref,
    // and UFCS methods with invariant args certify Fix cleanly.
    for ok_src in [
        "const_true() -> bool = true;\nf() -> bool = (loop { initial b = false; b' = b || const_true(); until b' == b; }).b;",
        "int.always_true() -> bool = true;\nf() -> bool = (loop { initial b = false; b' = b || 0.always_true(); until b' == b; }).b;",
        "const_true() -> bool = true;\napply(cb: () -> bool) -> bool = cb();\nf() -> bool = (loop { initial b = false; b' = b || apply(const_true); until b' == b; }).b;",
    ] {
        let (typed, ord) = loop_order_of(ok_src)?;
        assert!(
            !typed.has_errors(),
            "unexpected errors for top-level helper:\n{ok_src}\n{:?}",
            typed.diags.as_slice()
        );
        assert_eq!(ord, IterationOrder::Fix(FixDomainKind::Lattice));
    }
    Ok(())
}

#[test]
fn r5_r2_n4_monotone_arith_shift_acc_boundary_and_prelude_bitwise_refinement() -> TestRes {
    // R5-R2-N4: `@monotone bump(n) = n + 1` is order-preserving on `(Z, <=)` (no E_FIX_NON_MONOTONE),
    // yet an unbounded `int` loop MUST still downgrade to Gen via `verify_finite_height_acc`.
    let unbounded_src = r#"
@monotone bump(n: int) -> int = n + 1;
f() = loop {
    initial n: int = 0;
    n' = max(n, bump(n));
    until n' == n;
};
"#;
    let (t_unb, o_unb) = loop_order_of(unbounded_src)?;
    assert!(
        !t_unb
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_FIX_NON_MONOTONE)
    );
    assert_eq!(o_unb, IterationOrder::Gen);

    // Bounded `int[0..=100]` carrier with clamped `@monotone` certifies Fix(Lattice) cleanly.
    let bounded_src = r#"
@monotone clamp_inc(n: int[0..=100]) -> int[0..=100] = if n < 100 { n + 1 } else { 100 };
f() = loop {
    initial n: int[0..=100] = 0;
    n' = max(n, clamp_inc(n));
    until n' == n;
};
"#;
    let (t_bnd, o_bnd) = loop_order_of(bounded_src)?;
    assert!(!t_bnd.has_errors(), "diags: {:?}", t_bnd.diags.as_slice());
    assert_eq!(o_bnd, IterationOrder::Fix(FixDomainKind::Lattice));

    // Prelude `bitOr`/`bitAnd` interval refinement: exact non-negative bounds + safe fallbacks.
    let refine_ok = r#"
zero_or(a: int[0..=0], b: int[0..=0]) -> int[0..=0] = bitOr(a, b);
mask_or(a: int[2..=5], b: int[1..=6]) -> int[2..=7] = bitOr(a, b);
mask_and(a: int[0..=15], b: int[0..=7]) -> int[0..=7] = bitAnd(a, b);
neg_lhs(a: int[-5..=5], b: int[0..=5]) -> int = bitOr(a, b);
neg_rhs(a: int[0..=5], b: int[-5..=5]) -> int = bitAnd(a, b);
unb_or(a: int, b: int[0..=5]) -> int = bitOr(a, b);
huge_or(a: int[0..=170141183460469231731687303715884105728], b: int[0..=1]) -> int = bitOr(a, b);
"#;
    let mut interner = Interner::new();
    let (parsed, _res, typed) = check_module_source(FileId(0), refine_ok, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    assert!(
        !typed.has_errors(),
        "prelude bitwise interval refinement failed:\n{:?}",
        typed.diags.as_slice()
    );

    // Negative check: `bitOr(int[0..=5], int[0..=5])` can reach `7`, so returning `int[0..=5]` fails.
    let refine_tight_fail = "bad_or(a: int[0..=5], b: int[0..=5]) -> int[0..=5] = bitOr(a, b);";
    let (_, _, typed_bad) = check_module_source(FileId(0), refine_tight_fail, &mut interner);
    assert!(
        typed_bad.has_errors(),
        "bitOr([0..=5], [0..=5]) must widen upper bound to 7, not 5"
    );
    Ok(())
}
