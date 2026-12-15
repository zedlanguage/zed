//! Regression tests for 11 independently verified MEDIUM audit findings in `zed-check`.

#![forbid(unsafe_code)]

use zed_check::cost_check::{CostCheckConfig, check_unit_cost_plan};
use zed_check::lit::{parse_int_lexeme, parse_rat_lit};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::FileId;

fn check_src(src: &str) -> zed_check::TypedUnit {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
    assert!(
        parsed.errors.is_empty(),
        "parse errors on:\n{src}\n{:?}",
        parsed.errors
    );
    assert!(
        resolved.errors.is_empty(),
        "resolve errors on:\n{src}\n{:?}",
        resolved.errors
    );
    typed
}

fn has_code(typed: &zed_check::TypedUnit, code: &str) -> bool {
    typed.diags.as_slice().iter().any(|d| d.code == code)
}

#[test]
fn chk_i_b_2_typed_holes_in_all_expr_and_decl_positions_emit_e_typed_hole() {
    let cases = [
        "f(x: int) -> int = -?;",
        "f(x: int) -> int = x + ?;",
        "f(x: int) -> (int, int) = (x, ?);",
        "f(x: int) -> [int] = [x, ?];",
        "f() -> { a: int } = { a: ? };",
        "g(x: int) -> int = x;\nf() -> int = g(?);",
        "f(s: Utf8String) -> Utf8String = \"val: ${?}\";",
        "f(xs: [int]) -> [int] = for x in xs { x + ? };",
        "f() -> (int -> int) = (x: int = (if 1 is ? then 1 else 0)) -> x;",
        "struct S { x: int = (if 1 is ? then 1 else 0) }\nf(s: S) -> int = s.x;",
    ];
    for src in cases {
        let typed = check_src(src);
        assert!(
            has_code(&typed, "E_TYPED_HOLE"),
            "expected E_TYPED_HOLE for:\n{src}\ngot: {:?}",
            typed.diags
        );
    }
}

#[test]
fn chk_i_b_3_duplicate_imported_field_preserves_own_refinement() {
    let ok_src = r#"
struct Base { x: Utf8String }
struct Sub {
  import Base,
  x: (t: Utf8String where t.startsWith("ok")),
}
f() -> Sub = Sub(x: "ok!");
"#;
    let typed_ok = check_src(ok_src);
    assert!(
        typed_ok.diags.is_empty(),
        "expected valid refined Sub, got: {:?}",
        typed_ok.diags
    );

    let bad_src = r#"
struct Base { x: Utf8String }
struct Sub {
  import Base,
  x: (t: Utf8String where t.startsWith("ok")),
}
f() -> Sub = Sub(x: "bad");
"#;
    let typed_bad = check_src(bad_src);
    assert!(
        !typed_bad.diags.is_empty(),
        "expected Sub(x: bad) to fail refinement check on own field"
    );
}

#[test]
fn chk_i_b_5_intersection_arrow_named_args_rejected_when_unnamed() {
    let ok_pos = r#"
f(g: ((int, bool) -> int) & ((bool, int) -> bool)) -> int = g(7, true);
"#;
    let typed_ok = check_src(ok_pos);
    assert!(
        typed_ok.diags.is_empty(),
        "expected positional call on intersection arrow to succeed, got: {:?}",
        typed_ok.diags
    );

    let bad_label = r#"
f(g: ((int, bool) -> int) & ((bool, int) -> bool)) -> int = g(bogus: 7, b: true);
"#;
    let typed_bad = check_src(bad_label);
    assert!(
        has_code(&typed_bad, "E_UNKNOWN_ARG"),
        "expected named args on unnamed intersection arrow to fail with E_UNKNOWN_ARG, got: {:?}",
        typed_bad.diags
    );
}

#[test]
fn chk_m_b_05_stream_and_zset_ops_reject_non_array_and_bad_entry_args() {
    let bad_cases = [
        "f() = zset(42);",
        "f() = zset_negate(42);",
        "f() = zset_distinct(42);",
        "f() = zset_count(42);",
        "f(z: ZSet(int, int)) = zset_insert(z, 42);",
        "f(z: ZSet(int, int)) = zset_add(z, 42);",
        "f(z: ZSet(int, int)) = zset_join(z, 42);",
        "f() = integrate(42);",
        "f() = differentiate(42);",
        "f() = zset_distinct(42);",
        "f(s: [ZSet(int, int)]) = stream_join(s, 42);",
        "f() = wave_validate_graph(42, []);",
        "f() = wave_validate_graph([], 42);",
    ];
    for src in bad_cases {
        let typed = check_src(src);
        assert!(
            !typed.diags.is_empty(),
            "expected stream/ZSet carrier diagnostic for:\n{src}"
        );
    }
}

#[test]
fn chk_s_01_and_chk_s_12_impure_builtins_and_erased_consistency() {
    let erased_bad = r#"
@erased
leak() -> int = heap_live_objects();
f() -> int = 1;
"#;
    let typed = check_src(erased_bad);
    assert!(
        !typed.diags.is_empty(),
        "expected @erased calling external-effect builtin `env_var` to fail"
    );
}

#[test]
fn chk_m_07_reduce_rejects_non_associative_ops_and_accepts_monoids() {
    let ok_src = r#"
f(xs: [int]) -> int | #empty = xs >< (+);
g(xs: [int]) -> int | #empty = xs >< (*);
"#;
    let typed_ok = check_src(ok_src);
    assert!(
        typed_ok.diags.is_empty(),
        "expected associative monoids `+` and `*` to pass reduce, got: {:?}",
        typed_ok.diags
    );

    let bad_cases = [
        "f(xs: [int]) -> int | #empty = xs >< (-);",
        "f(xs: [int]) -> int | #divByZero | #empty = xs >< (/);",
        "f(xs: [int]) -> int | #empty = xs >< (^);",
    ];
    for src in bad_cases {
        let typed = check_src(src);
        assert!(
            !typed.diags.is_empty(),
            "expected non-associative reduce op to be rejected:\n{src}"
        );
    }
}

#[test]
fn chk_m_08_balanced_big_int_and_rat_literal_parsing_exact()
-> Result<(), Box<dyn std::error::Error>> {
    let big_dec = "9".repeat(200);
    let got = parse_int_lexeme(&big_dec, false).ok_or("200-digit decimal")?;
    let expected = Int::from(10u64).pow(200).sub(&Int::one());
    assert_eq!(got, expected);

    let big_neg = parse_int_lexeme(&big_dec, true).ok_or("negative 200-digit")?;
    assert_eq!(big_neg, expected.neg());

    let big_hex = format!("0x{}", "f".repeat(64));
    let got_hex = parse_int_lexeme(&big_hex, false).ok_or("64-hex-digit")?;
    assert_eq!(got_hex, Int::from(16u64).pow(64).sub(&Int::one()));

    let big_bin = format!("0b{}", "1".repeat(130));
    let got_bin = parse_int_lexeme(&big_bin, false).ok_or("130-bin-digit")?;
    assert_eq!(got_bin, Int::from(2u64).pow(130).sub(&Int::one()));

    let big_oct = format!("0o{}", "7".repeat(50));
    let got_oct = parse_int_lexeme(&big_oct, false).ok_or("50-oct-digit")?;
    assert_eq!(got_oct, Int::from(8u64).pow(50).sub(&Int::one()));

    assert!(parse_int_lexeme("123\u{00e9}456", false).is_none());

    let rat_str = format!("0.{}1", "0".repeat(99));
    let got_rat = parse_rat_lit(&rat_str).ok_or("100-frac-digit rat")?;
    let exp_rat = Rat::new(Int::one(), Int::from(10u64).pow(100))?;
    assert_eq!(got_rat, exp_rat);
    Ok(())
}

#[test]
fn chk_t_04_unconditional_self_recursion_derives_unbounded_cost() {
    let bad_src = r#"
@cost(O(n))
spin(n: int[0..]) -> int = spin(n - 1);
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, _typed) =
        check_module_source_with_config(FileId(0), bad_src, &mut interner, CheckConfig::default());
    let rep_bad = check_unit_cost_plan(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &interner,
        CostCheckConfig::default(),
    );
    assert!(
        !rep_bad.refusals.is_empty(),
        "expected unconditional self-recursion without base case to fail @cost(O(n))"
    );

    let ok_src = r#"
@cost(O(n))
countdown(n: int[0..]) -> int = if n <= 0 { 0 } else { countdown(n - 1) };
"#;
    let mut interner2 = Interner::new();
    let (p2, r2, _t2) =
        check_module_source_with_config(FileId(0), ok_src, &mut interner2, CheckConfig::default());
    let rep_ok = check_unit_cost_plan(
        &p2.arena,
        &p2.top_decls,
        &r2,
        &interner2,
        CostCheckConfig::default(),
    );
    assert!(
        rep_ok.refusals.is_empty(),
        "expected countdown with base case to satisfy @cost(O(n)), got: {:?}",
        rep_ok.refusals
    );
}

#[test]
fn chk_t_b_01_and_chk_t_b_04_euclid_div_and_variant_fp() {
    let src = r#"
f() -> int[-3..=-3] = (-7) / 3;
"#;
    let typed = check_src(src);
    assert!(
        typed.diags.is_empty(),
        "expected Euclidean division (-7)/3 == -3, got: {:?}",
        typed.diags
    );

    let loop_src = r#"
struct Box { v: int }
step(b: Box, a: int = 0, c: int = 0) -> int = b.v - a - c;
run(n: int[0..=100]) -> int = loop {
  initial .k = n;
  while k > 0;
  k' = Box(v: k).step(a: 1);
}.k;
"#;
    let typed_loop = check_src(loop_src);
    assert!(
        typed_loop.diags.is_empty(),
        "expected loop with labeled method call to check cleanly, got: {:?}",
        typed_loop.diags
    );
}
