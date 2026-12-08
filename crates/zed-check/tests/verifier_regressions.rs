//! Adversarial soundness and spec regression tests covering union-preserving
//! narrowing, out-of-range modulo guards, interval power soundness, prelude-only
//! specialization, short-circuit `&&`/`||` narrowing, bare/multi/bidirectional
//! `return`, strict same-carrier ordering, punned args, positional-only params,
//! and indirect calls through arrow intersections.

use zed_check::check_module_source;
use zed_check::diag::{
    E_AMBIGUOUS_CALL, E_INVALID_OPERATOR, E_NO_MATCHING_OVERLOAD, E_RETURN_TYPE_MISMATCH,
    E_TYPE_MISMATCH, E_UNBOUND,
};
use zed_intern::Interner;
use zed_span::FileId;

fn check(src: &str) -> zed_check::TypedUnit {
    let mut interner = Interner::new();
    let (_parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    typed
}

#[test]
fn defect_1a_union_int_comparison_preserves_non_int_members() {
    // Sound cases: `x == 0` narrows `then` to `0`, `x != 0` keeps `Utf8String`.
    let ok = check(
        r#"
eq_then(x: int | Utf8String) -> 0 = if x == 0 { x } else { 0 };
ne_keep(x: int | Utf8String) -> int | Utf8String = if x != 0 { x } else { "zero" };
"#,
    );
    assert!(
        !ok.has_errors(),
        "expected valid union narrowings, got: {:?}",
        ok.diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );

    // Unsound-if-stripped cases: MUST be rejected!
    let bad_else_int = check("f(x: int | Utf8String) -> int = if x == 0 { 0 } else { x };");
    assert!(
        bad_else_int
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_RETURN_TYPE_MISMATCH),
        "else branch of `x == 0` must retain Utf8String"
    );

    let bad_then_ne = check("f(x: int | Utf8String) -> int = if x != 0 { x } else { 0 };");
    assert!(
        bad_then_ne
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_RETURN_TYPE_MISMATCH),
        "then branch of `x != 0` must retain Utf8String"
    );

    let bad_else_str =
        check("f(x: int | Utf8String) -> Utf8String = if x == 0 { \"z\" } else { x };");
    assert!(
        bad_else_str
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_RETURN_TYPE_MISMATCH),
        "else branch of `x == 0` must retain `int \\ 0`"
    );
}

#[test]
fn defect_1b_bool_comparison_preserves_union_and_handles_flipped() {
    let ok = check(
        r#"
eq_flipped(x: bool | int) -> true = if true == x { x } else { true };
ne_bool_only(x: bool) -> false = if x != true { x } else { false };
ne_bool_flipped(x: bool) -> true = if false != x { x } else { true };
"#,
    );
    assert!(
        !ok.has_errors(),
        "expected valid bool narrowings, got: {:?}",
        ok.diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );

    let bad1 = check("f(x: bool | int) -> bool = if x != true { x } else { false };");
    assert!(
        bad1.has_errors(),
        "`x != true` on `bool | int` must retain `int`"
    );

    let bad2 = check("f(x: bool | int) -> bool = if true != x { x } else { false };");
    assert!(
        bad2.has_errors(),
        "`true != x` on `bool | int` must retain `int`"
    );
}

#[test]
fn defect_1c_out_of_range_modulo_is_unreachable_or_tautology() {
    let ok = check(
        r#"
impossible_hi(x: int) -> int[0..=5] = if x mod 2 == 3 { 999 } else { 0 };
impossible_neg(x: int) -> int[0..=5] = if x mod 2 == -1 { 999 } else { 0 };
"#,
    );
    assert!(
        !ok.has_errors(),
        "out-of-range `x mod 2 == 3` / `-1` must mark then-branch unreachable, got: {:?}",
        ok.diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );

    // `x mod 2 != 3` is a tautology and MUST NOT narrow `x` to even (`0 mod 2`)!
    let taut = check("f(x: int) -> int[0..=0] = if x mod 2 != 3 { x mod 2 } else { 0 };");
    assert!(
        taut.diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_RETURN_TYPE_MISMATCH),
        "`x mod 2 != 3` must NOT narrow `x` to even"
    );
}

#[test]
fn defect_2_interval_pow_soundly_includes_zero() {
    let ok = check(
        r#"
pow_0_2(a: int[0..=2], e: int[0..=2]) -> int[0..=4] = a ^ e;
pow_0_0(a: int[0..=0], e: int[0..=0]) -> int[1..=1] = a ^ e;
pow_0_any(a: int[0..=0], e: int[0..=2]) -> int[0..=1] = a ^ e;
pow_0_pos(a: int[0..=0], e: int[1..=2]) -> int[0..=0] = a ^ e;
"#,
    );
    assert!(
        !ok.has_errors(),
        "expected sound pow intervals, got: {:?}",
        ok.diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );

    let bad = check("f(a: int[0..=2], e: int[0..=2]) -> int[1..=4] = a ^ e;");
    assert!(
        bad.diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_RETURN_TYPE_MISMATCH),
        "`int[0..=2] ^ int[0..=2]` includes 0 (`0^1 = 0`) and must NOT satisfy `int[1..=4]`"
    );
}

#[test]
fn defect_3_user_defined_abs_min_max_not_hijacked_by_prelude() {
    // User overloads strictly more specific than prelude `abs`/`min`/`max` win
    // resolution and MUST return their declared `int`, NEVER the prelude preimage!
    let bad_abs = check(
        r#"
abs(x: int[-10..=10]) -> int = -x;
f() -> int[5..=5] = abs(-5);
"#,
    );
    assert!(
        bad_abs
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_RETURN_TYPE_MISMATCH),
        "user `abs` must NOT be rewritten to prelude interval"
    );

    let bad_min = check(
        r#"
min(a: int[-10..=10], b: int[-10..=10]) -> int = a + b;
f() -> int[1..=1] = min(1, 5);
"#,
    );
    assert!(
        bad_min
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_RETURN_TYPE_MISMATCH),
        "user `min` must NOT be rewritten to prelude interval"
    );

    let bad_max = check(
        r#"
max(a: int[-10..=10], b: int[-10..=10]) -> int = a - b;
f() -> int[5..=5] = max(1, 5);
"#,
    );
    assert!(
        bad_max
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_RETURN_TYPE_MISMATCH),
        "user `max` must NOT be rewritten to prelude interval"
    );

    // Also test a standalone user `abs(x: int) -> int` with an empty prelude!
    let mut interner = Interner::new();
    let src = "abs(x: int) -> int = -x; f() -> int[5..=5] = abs(-5);";
    let parsed = zed_syntax::parse_module(FileId(0), src, &mut interner);
    let empty_prelude = zed_resolve::PreludeConfig::default();
    let resolved =
        zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &empty_prelude);
    let typed = zed_check::check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    assert!(
        typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_RETURN_TYPE_MISMATCH),
        "standalone user `abs` must NOT be rewritten to prelude interval"
    );
}

#[test]
fn defect_4_short_circuit_and_or_narrowing() {
    let ok = check(
        r#"
sc_and_div(x: int, y: int) -> bool = y != 0 && x / y > 0;
sc_and_is(x: int | bool) -> bool = x is int && x + 1 > 0;
sc_or_div(x: int, y: int) -> bool = y == 0 || x / y > 0;
sc_or_is(x: int | bool) -> bool = x is not int || x + 1 > 0;
sc_if_and(x: int, y: int) -> int = if y != 0 && x / y > 0 { x / y } else { 0 };
sc_false_short(x: int, y: int) -> bool = false && (x / y > 0);
sc_true_short(x: int, y: int) -> bool = true || (x / y > 0);
sc_bubble_lhs(x: int, y: int) -> bool | #divByZero = (x / y > 0) && true;
sc_only_atom() -> #err = #err && true;
"#,
    );
    assert!(
        !ok.has_errors(),
        "expected short-circuit narrowings to pass cleanly, got: {:?}",
        ok.diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );

    let bad_rhs = check("f() -> bool = true && 1;");
    assert!(
        bad_rhs
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_INVALID_OPERATOR),
        "non-bool rhs in `&&` must emit E_INVALID_OPERATOR"
    );
}

#[test]
fn defect_5_return_checking_and_strict_same_carrier_ordering() {
    let ok = check(
        r#"
ok_bare() -> Unit = { return; };
ok_multi() -> (int, bool) = { return 1, true; };
ok_bidi() -> int -> int = { return (x) -> x + 1; };
ok_ord(
    a: int, b: int,
    s1: Utf8String, s2: Utf8String,
    b1: Bytes, b2: Bytes,
    r1: rat, r2: rat,
    f1: f64, f2: f64,
) -> bool = (a < b) && (s1 < s2) && (b1 < b2) && (r1 < r2) && (f1 < f2);
"#,
    );
    assert!(
        !ok.has_errors(),
        "expected valid returns & same-carrier ordering, got: {:?}",
        ok.diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );

    let bad_bare = check("f() -> int = { return; };");
    assert!(
        bad_bare
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_RETURN_TYPE_MISMATCH),
        "bare `return;` in `-> int` must fail"
    );

    let bad_multi = check("f() -> (int, int) = { return 1, true; };");
    assert!(
        bad_multi
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_RETURN_TYPE_MISMATCH),
        "`return 1, true;` in `-> (int, int)` must fail"
    );

    let bad_ords = check(
        r#"
o1() -> bool = 1 < "hello";
o2() -> bool = 1 < 1.5;
o3(a: Utf8String, b: Bytes) -> bool = a < b;
o4(a: f32, b: f64) -> bool = a < b;
"#,
    );
    let op_err_count = bad_ords
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == E_INVALID_OPERATOR)
        .count();
    assert_eq!(
        op_err_count, 4,
        "all 4 cross-carrier orderings must emit E_INVALID_OPERATOR"
    );
}

#[test]
fn defect_6_punned_args_positional_params_and_indirect_arrow_inter() {
    let ok = check(
        r#"
pair(x: int, y: bool) -> int = x;
need_nz(y: int \ 0) -> int = 10 / y;
pos_fn(x: int, y: int) -> int = x + y;

ov(x: int[0..=10]) -> bool = true;
ov(x: int) -> int = x;
ov(x: Utf8String) -> Utf8String = x;

use_all(y: int) -> (int, int, int, bool, int | bool, int, Utf8String) = {
    local x = 5;
    local flag = true;
    local a = pair(x:, y: flag);
    local b = if y != 0 { need_nz(y:) } else { 0 };
    local c = pos_fn(1, y: 2);
    local f = ov;
    local d: bool = f(5);
    local e_split: int | bool = f(y);
    local e_hi: int = f(100);
    local g: Utf8String = f("hi");
    (a, b, c, d, e_split, e_hi, g)
};
"#,
    );
    assert!(
        !ok.has_errors(),
        "expected punned args, positional ok, and indirect arrow-inter calls to pass, got: {:?}",
        ok.diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );

    // 6a: punned wrong type & unbound pun.
    let bad_pun = check(
        r#"
pair(x: int, y: bool) -> int = x;
f() -> int = { local x = "bad"; local y = true; pair(x:, y:) };
g() -> int = pair(missing:, y: true);
"#,
    );
    let pun_codes: Vec<&str> = bad_pun
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert!(pun_codes.contains(&E_TYPE_MISMATCH), "got {pun_codes:?}");
    assert!(pun_codes.contains(&E_UNBOUND), "got {pun_codes:?}");

    // 6b: positional argument after named argument MUST be rejected (`E_POSITIONAL_AFTER_NAMED`),
    //     while labeling any param works cleanly and out-of-order labeled mismatch reports `bool`.
    let bad_pos = check(
        r#"
pos_fn(x: int, y: int) -> int = x + y;
ok() -> int = pos_fn(x: 1, y: 2);
bad() -> int = pos_fn(x: 1, 2);
"#,
    );
    assert!(
        bad_pos
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == zed_check::E_POSITIONAL_AFTER_NAMED),
        "positional arg after named arg must be rejected"
    );

    let bad_label_order = check(
        r#"
sub(a: int, b: bool) -> int = a;
f() -> int = sub(b: 42, a: 1);
"#,
    );
    let diag = bad_label_order
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_TYPE_MISMATCH)
        .expect("expected E_TYPE_MISMATCH for labeled `b: 42`");
    assert!(
        diag.headline.contains("expected `bool`"),
        "labeled mismatch must check against `b: bool`, got: {}",
        diag.headline
    );

    // 6c: indirect arrow-intersection no-match and ambiguity.
    let bad_inter = check(
        r#"
amb(x: int[0..=10], y: int) -> int = x + y;
amb(x: int, y: int[0..=10]) -> int = x + y;
f() -> int = {
    local h = amb;
    local a = h(5, 5);
    local b = h("bad", "bad");
    0
};
"#,
    );
    let icodes: Vec<&str> = bad_inter
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert!(icodes.contains(&E_AMBIGUOUS_CALL), "got {icodes:?}");
    assert!(icodes.contains(&E_NO_MATCHING_OVERLOAD), "got {icodes:?}");
}
