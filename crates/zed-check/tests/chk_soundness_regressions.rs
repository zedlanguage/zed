//! Adversarial soundness & DoS regression suite for `CHK-M-B-01..04`,
//! `CHK-M-01/02/04/05`, `CHK-I-1`, and `CHK-S-11`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::check_module_source;
use zed_intern::Interner;
use zed_span::FileId;
use zed_types::format_type;

type TestRes = Result<(), Box<dyn Error>>;

fn check_diags_raw(src: &str, allow_res_err: bool) -> Vec<(String, String)> {
    let mut interner = Interner::new();
    let (_, res, typed) = check_module_source(FileId(0), src, &mut interner);
    if !allow_res_err {
        assert!(res.errors.is_empty(), "resolve errors: {:?}", res.errors);
    }
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| {
            let mut full = d.headline.clone();
            for n in &d.notes {
                full.push(' ');
                full.push_str(n);
            }
            for l in &d.labels {
                full.push(' ');
                full.push_str(&l.message);
            }
            (d.code.to_string(), full)
        })
        .collect()
}

fn check_diags(src: &str) -> Vec<(String, String)> {
    check_diags_raw(src, false)
}

fn fn_ret_type_str(src: &str, fn_name: &str) -> String {
    let mut interner = Interner::new();
    let (_, res, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(res.errors.is_empty(), "resolve errors: {:?}", res.errors);
    let Some(sym) = interner.get(fn_name) else {
        return "<missing-sym>".to_owned();
    };
    let Some((def_id, _)) = res.defs.iter_enumerated().find(|(_, d)| d.name == sym) else {
        return "<missing-def>".to_owned();
    };
    let Some(&fn_ty) = typed.def_types.get(def_id) else {
        return "<missing-ty>".to_owned();
    };
    let ret_ty = match typed.arena.get(fn_ty) {
        Some(zed_types::TypeNode::Fn { ret, .. }) => *ret,
        _ => fn_ty,
    };
    format_type(&typed.arena, &interner, ret_ty)
}

#[test]
fn chk_m_b_01_annotated_expr_in_rekey_cannot_forge_injectivity() -> TestRes {
    // `k - (@note k)` is constant `0` — NOT injective! Previously `Expr::Annotated`
    // fell into `_ => {}` (pushing nothing), masking stack underflow via `pop_n` so
    // `(0, k - (@note k))` was unsoundly graded injective.
    let bad = r#"
f(m: Map(int, int)) -> Map((int, int), int) =
    m.rekey(k -> (0, k - (@note k)))
"#;
    let diags = check_diags(bad);
    assert!(
        !diags.is_empty(),
        "constant `(0, k - (@note k))` must be rejected or require `#collision`, got 0 diags"
    );

    // Positive control: `(@note k) + 1` IS injective (affine shift).
    let good = r#"
f(m: Map(int, int)) -> Map(int, int) =
    m.rekey(k -> (@note k) + 1)
"#;
    let good_diags = check_diags(good);
    assert!(
        good_diags.is_empty(),
        "injective `(@note k) + 1` must check cleanly: {good_diags:?}"
    );
    Ok(())
}

#[test]
fn chk_m_b_02_block_return_in_rekey_cannot_forge_injectivity() -> TestRes {
    // Early `return 0;` makes the key map constant `0`, NOT identity `k`.
    let bad_top = r#"
f(m: Map(int, int)) -> Map(int, int) =
    m.rekey(k -> {
        return 0;
        k
    })
"#;
    let diags_top = check_diags(bad_top);
    assert!(
        !diags_top.is_empty(),
        "early `return 0;` in rekey block must not be certified injective"
    );

    // Nested `return 0;` inside `if` branch must refuse extraction (opaque), not
    // certify the trailing `k` as Identity.
    let bad_nested = r#"
f(m: Map(int, int)) -> Map(int, int) =
    m.rekey(k -> {
        if k > 0 { return 0; } else { 0 };
        k
    })
"#;
    let diags_nested = check_diags(bad_nested);
    assert!(
        !diags_nested.is_empty(),
        "nested `return 0;` in rekey block must not be certified injective"
    );

    // Positive control: `return k + 1;` at top level IS injective.
    let good = r#"
f(m: Map(int, int)) -> Map(int, int) =
    m.rekey(k -> {
        return k + 1;
    })
"#;
    let good_diags = check_diags(good);
    assert!(
        good_diags.is_empty(),
        "top-level `return k + 1;` should certify injective: {good_diags:?}"
    );
    Ok(())
}

#[test]
fn chk_m_b_03_unreduced_truncate_requires_literal_key_prefix() -> TestRes {
    // Output key `0` is NOT the prefix key `k1` — dropping singleton `k2` does NOT
    // make `0` collision-free!
    let bad = r#"
f(m: Map(int, Map(0..=0, int))) -> Map(int, int) =
    m as k1 -> k2 -> v into 0 -> v
"#;
    let diags = check_diags(bad);
    assert!(
        !diags.is_empty(),
        "constant `into 0 -> v` must not pass unreduced-truncate shortcut"
    );

    // Non-prefix `into k2 -> v` must NOT use `k2`'s singleton-ness as the dropped suffix!
    let bad_swap = r#"
f(m: Map(int, Map(0..=0, int))) -> Map(0..=0, int) =
    m as k1 -> k2 -> v into k2 -> v
"#;
    let diags_swap = check_diags(bad_swap);
    assert!(
        !diags_swap.is_empty(),
        "non-prefix `into k2 -> v` must not pass unreduced-truncate shortcut"
    );

    // Positive control: literal prefix `into k1 -> v` with singleton `k2: 0..=0`.
    let good = r#"
f(m: Map(int, Map(0..=0, int))) -> Map(int, int) =
    m as k1 -> k2 -> v into k1 -> v
"#;
    let good_diags = check_diags(good);
    assert!(
        good_diags.is_empty(),
        "literal prefix `into k1 -> v` with singleton `k2` must pass: {good_diags:?}"
    );
    Ok(())
}

#[test]
fn chk_m_b_04_patch_splice_update_fn_sees_sequential_inserted_and_updated_types() -> TestRes {
    // Array `splice` with `#insert("hi")` followed by `#update((x: int) -> x + 1)` on `[int]`:
    // `#update` can see `"hi"` inserted by an earlier edit in the sequence!
    let bad_splice = r#"
f(xs: [int]) -> [int | Utf8String] | #outOfBounds =
    xs.splice({ 0 -> [#insert("hi"), #update((x: int) -> x + 1)] })
"#;
    let diags_splice = check_diags(bad_splice);
    assert!(
        !diags_splice.is_empty(),
        "sequential array splice `#update` must reject `int`-only callback when `Utf8String` is inserted"
    );

    // Ranked map `patch` with `#insert("hi")` and `#update((x: int) -> x + 1)`
    let bad_patch = r#"
f(m: Map(int, int)) -> Map(int, int | Utf8String | #exists | #missing) =
    m.patch({ 1 -> { 0 -> #insert("hi"), 1 -> #update((x: int) -> x + 1) } })
"#;
    let diags_patch = check_diags(bad_patch);
    assert!(
        !diags_patch.is_empty(),
        "ranked map patch `#update` must reject `int`-only callback when `Utf8String` is inserted"
    );

    // Positive control: `#update` accepts `int | Utf8String`.
    let good_splice = r#"
f(xs: [int]) -> [int | Utf8String] | #outOfBounds =
    xs.splice({ 0 -> [#insert("hi"), #update((x: int | Utf8String) -> x)] })
"#;
    let good_diags = check_diags(good_splice);
    assert!(
        good_diags.is_empty(),
        "callback accepting `int | Utf8String` should pass: {good_diags:?}"
    );
    Ok(())
}

#[test]
fn chk_m_01_int_pow_negative_or_unproved_exponent_includes_invalid() -> TestRes {
    // Unrefined `y: int` may be negative -> result MUST include `#invalid`.
    let bad_unrefined = r#"
f(x: int, y: int) -> int = x ^ y
"#;
    let diags_unrefined = check_diags(bad_unrefined);
    assert!(
        !diags_unrefined.is_empty(),
        "`x ^ y` with unrefined `y: int` must require `#invalid` handling"
    );

    // Definitely negative exponent `2 ^ -1` -> result is `#invalid` only.
    let bad_neg = r#"
f() -> int = 2 ^ -1
"#;
    let diags_neg = check_diags(bad_neg);
    assert!(
        !diags_neg.is_empty(),
        "`2 ^ -1` must not typecheck as `int`"
    );
    let neg_ret = fn_ret_type_str("f() = 2 ^ -1", "f");
    assert!(
        neg_ret.contains("#invalid") && !neg_ret.contains("int"),
        "`2 ^ -1` should synthesize `#invalid`, got `{neg_ret}`"
    );

    // Positive controls: `y: int[0..]` and literal `2 ^ 3` are clean `int`.
    let good = r#"
f(x: int, y: int[0..]) -> int = x ^ y
g() -> int = 2 ^ 3
h(x: int, y: int) -> int | #invalid = x ^ y
"#;
    let good_diags = check_diags(good);
    assert!(
        good_diags.is_empty(),
        "non-negative exponent and handled `#invalid` must pass: {good_diags:?}"
    );
    Ok(())
}

#[test]
fn chk_m_02_huge_const_and_interval_arithmetic_bounded_without_dos() -> TestRes {
    // Chained doubling in const range bounds & interval arithmetic must terminate
    // rapidly without OOM or exponential bigint blowup.
    let src = r#"
a() -> int = 2 ^ 1000000
b(x: int[0..=1000000]) -> int | #invalid = 2 ^ x
c(x: int[0..=(1000000 * 1000000 * 1000000 * 1000000)]) -> int = x + 1
"#;
    let diags = check_diags(src);
    assert!(
        diags.is_empty(),
        "capped huge pow / const mul should typecheck cleanly and rapidly: {diags:?}"
    );
    Ok(())
}

#[test]
fn chk_m_04_model_carrier_inferred_from_ops_rejects_f64_without_reals() -> TestRes {
    // `@model(Semi)` with no explicit `carrier:` arg whose `op` operates on `f64`
    // MUST NOT default to `"int"` and prove exact IEEE-754 float associativity!
    let bad_f64 = r#"
@theory
interface Semi(T) {
    op: (T, T) -> T,
    law assoc(a: T, b: T, c: T) = op(op(a, b), c) == op(a, op(b, c)),
}
@model(Semi)
struct F64Add {
    op: (f64, f64) -> f64 = (x, y) -> x + y,
}
main() -> int = 0;
"#;
    let diags = check_diags_raw(bad_f64, true);
    assert!(
        !diags.is_empty(),
        "`@model(Semi)` on `f64` ops without `#reals` must be rejected"
    );

    // Positive control: `int` ops with no explicit `carrier:` infer `"int"` and pass.
    let good_int = r#"
@theory
interface Semi(T) {
    op: (T, T) -> T,
    law assoc(a: T, b: T, c: T) = op(op(a, b), c) == op(a, op(b, c)),
}
@model(Semi)
struct IntAdd {
    op: (int, int) -> int = (x, y) -> x + y,
}
main() -> int = 0;
"#;
    let good_diags = check_diags_raw(good_int, true);
    assert!(
        good_diags.is_empty(),
        "`@model(Semi)` on `int` ops should infer `int` carrier and pass: {good_diags:?}"
    );
    Ok(())
}

#[test]
fn chk_m_05_ad_jvp_detects_ufcs_method_kink_calls() -> TestRes {
    // `x.abs()` and `x.max(0.0)` are non-differentiable kinks via UFCS method syntax.
    let bad_abs = r#"
kink_abs(x: f64) -> f64 = x.abs()
main(x: f64) -> (f64, f64) = jvp(kink_abs, x, 1.0)
"#;
    let diags_abs = check_diags(bad_abs);
    assert!(
        !diags_abs.is_empty(),
        "`jvp` over `x.abs()` must report a differentiability kink error"
    );

    let bad_max = r#"
kink_max(x: f64) -> f64 = x.max(0.0)
main(x: f64) -> (f64, f64) = jvp(kink_max, x, 1.0)
"#;
    let diags_max = check_diags(bad_max);
    assert!(
        !diags_max.is_empty(),
        "`jvp` over `x.max(0.0)` must report a differentiability kink error"
    );
    Ok(())
}

#[test]
fn chk_i_1_short_circuit_preserves_bool_on_never_rhs_and_checks_lhs() -> TestRes {
    // `c && #nope` can short-circuit to `false` when `c == false`!
    // Previously it synthesized only `#nope`, dropping `false`.
    let bad_drop = r#"
f(c: bool) -> #nope = c && #nope
"#;
    let diags_drop = check_diags(bad_drop);
    assert!(
        !diags_drop.is_empty(),
        "`c && #nope` can return `false`, so return type `#nope` must be rejected"
    );
    let and_ty = fn_ret_type_str("f(c: bool) = c && #nope", "f");
    assert!(
        and_ty.contains("false") && and_ty.contains("#nope"),
        "`c && #nope` should synthesize `false | #nope`, got `{and_ty}`"
    );

    let or_ty = fn_ret_type_str("f(c: bool) = c || #nope", "f");
    assert!(
        or_ty.contains("true") && or_ty.contains("#nope"),
        "`c || #nope` should synthesize `true | #nope`, got `{or_ty}`"
    );

    // Non-bool LHS `5 && #nope` MUST be rejected!
    let bad_lhs = r#"
f() -> #nope = 5 && #nope
"#;
    let diags_lhs = check_diags(bad_lhs);
    assert!(
        !diags_lhs.is_empty(),
        "non-bool LHS `5 && #nope` must emit an invalid-operator diagnostic"
    );

    // Positive controls: `true && #nope` has type `#nope`; `false || #nope` has type `#nope`.
    let good = r#"
a() -> #nope = true && #nope
b() -> #nope = false || #nope
c(x: bool) -> false | #nope = x && #nope
d(x: bool) -> true | #nope = x || #nope
"#;
    let good_diags = check_diags(good);
    assert!(
        good_diags.is_empty(),
        "sound short-circuit forms must pass: {good_diags:?}"
    );
    Ok(())
}

#[test]
fn chk_s_11_user_facet_lattice_caps_excessive_elements() -> TestRes {
    // A user facet with 65 elements exceeds `MAX_USER_FACET_ELEMS = 64` and must
    // be rejected cleanly without quadratic `7n^2` blowup.
    let elems: Vec<String> = (0..64).map(|i| format!("#e{i}")).collect();
    let all_ty = format!("{} | #top", elems.join(" | "));
    let src = format!(
        "type Big = {all_ty};
         big: Facet(Big, int) = Facet(
           kind: #evidence,
           lattice: flat([{}], top: #top),
           holds: (s, x) -> true,
           evalBinary: (op, a, b) -> #top,
         );
         main() -> int = 0;
",
        elems.join(", ")
    );
    let diags = check_diags(&src);
    assert!(
        diags.iter().any(|(_, msg)| msg.contains("limit")),
        "user facet with 65 elements must be rejected with limit diagnostic, got: {diags:?}"
    );
    Ok(())
}
