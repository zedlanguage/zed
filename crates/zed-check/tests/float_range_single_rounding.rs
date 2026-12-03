//! Single-rounding verification for `f32`, `f16`, and `bf16` literals and range
//! endpoints (`R3-CONV-1` Item 5): eliminates all `f64` double-rounding across
//! integer endpoints, integer operands in float expressions, unsuffixed decimals,
//! and suffixed narrow float literals.

use zed_check::check_unit;
use zed_check::lit::{
    eval_const_f64, parse_float_lexeme, parse_float_pat_type, parse_float_singleton,
};
use zed_intern::Interner;
use zed_num::{CanonBf16, CanonF16};
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::parse_module;
use zed_types::TypeArena;

fn check_src(src: &str) -> zed_check::TypedUnit {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(
        resolved.errors.is_empty(),
        "resolve errors: {:?}",
        resolved.errors
    );
    check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    )
}

#[test]
fn suffixed_narrow_literals_single_round_for_f32_f16_and_bf16() {
    // f32 midpoint between 1.0 and 1.0 + 2^-23 is 1.000000059604644775390625.
    // Adding 10^-26 pushes strictly above the midpoint -> must round UP to 1 + 2^-23.
    let f32_up = f64::from(1.0_f32 + f32::EPSILON);
    assert_eq!(
        parse_float_lexeme("1.00000005960464477539062501f32", false).map(|(v, _)| v),
        Some(f32_up)
    );
    assert_eq!(
        parse_float_lexeme("1.00000005960464477539062501e0f32", false).map(|(v, _)| v),
        Some(f32_up)
    );
    // Negative symmetry: -1.00000005960464477539062501f32 rounds away from zero to -(1 + 2^-23).
    assert_eq!(
        parse_float_lexeme("1.00000005960464477539062501f32", true).map(|(v, _)| v),
        Some(-f32_up)
    );
    assert_eq!(
        parse_float_lexeme("-1.00000005960464477539062501f32", false).map(|(v, _)| v),
        Some(-f32_up)
    );
    assert_eq!(
        parse_float_lexeme("+1.00000005960464477539062501f32", false).map(|(v, _)| v),
        Some(f32_up)
    );
    // Exact tie rounds to even (1.0), and strictly below midpoint also rounds to 1.0.
    assert_eq!(
        parse_float_lexeme("1.000000059604644775390625f32", false).map(|(v, _)| v),
        Some(1.0)
    );
    assert_eq!(
        parse_float_lexeme("1.00000005960464477539062499f32", false).map(|(v, _)| v),
        Some(1.0)
    );

    // f16 midpoint between 1.0 and 1.0 + 2^-10 is 1.00048828125.
    let f16_up = CanonF16::from_f64(1.0 + 2.0_f64.powi(-10)).to_f64();
    assert_eq!(
        parse_float_lexeme("1.0004882812500000000000001f16", false).map(|(v, _)| v),
        Some(f16_up)
    );
    assert_eq!(
        parse_float_lexeme("1.00048828125f16", false).map(|(v, _)| v),
        Some(1.0)
    );
    assert_eq!(
        parse_float_lexeme("1.0004882812499999999999999f16", false).map(|(v, _)| v),
        Some(1.0)
    );

    // bf16 midpoint between 1.0 and 1.0 + 2^-7 is 1.00390625.
    let bf16_up = CanonBf16::from_f64(1.0 + 2.0_f64.powi(-7)).to_f64();
    assert_eq!(
        parse_float_lexeme("1.0039062500000000000000001bf16", false).map(|(v, _)| v),
        Some(bf16_up)
    );
    assert_eq!(
        parse_float_lexeme("1.00390625bf16", false).map(|(v, _)| v),
        Some(1.0)
    );

    // Long (>1074 fractional digits) sticky tail past f64's exact decimal precision.
    let mut long_above = String::from("1.000000059604644775390625");
    long_above.push_str(&"0".repeat(1100));
    long_above.push_str("1f32");
    assert_eq!(
        parse_float_lexeme(&long_above, false).map(|(v, _)| v),
        Some(f32_up)
    );
    assert_eq!(
        parse_float_lexeme(&long_above, true).map(|(v, _)| v),
        Some(-f32_up)
    );

    // Extreme subnormal underflow and overflow exponents must not allocate huge powers.
    assert_eq!(
        parse_float_lexeme("1e-100000f32", false).map(|(v, _)| v.to_bits()),
        Some(0.0_f64.to_bits())
    );
    assert_eq!(
        parse_float_lexeme("1e-100000f32", true).map(|(v, _)| v.to_bits()),
        Some((-0.0_f64).to_bits())
    );
    assert_eq!(
        parse_float_lexeme("0.0f32", false).map(|(v, _)| v.to_bits()),
        Some(0.0_f64.to_bits())
    );
    assert_eq!(
        parse_float_lexeme("1e100000f32", false).map(|(v, _)| v),
        Some(f64::INFINITY)
    );
    // Odd-LSB f64 fast path (1.3f32 has odd LSB in f64) & singleton/pat helpers.
    let mut arena = TypeArena::new();
    assert!(parse_float_singleton(&mut arena, "1.3f32", false).is_some());
    assert!(parse_float_pat_type(&mut arena, "1.00000005960464477539062501f32", false).is_some());
}

#[test]
fn integer_endpoints_and_integer_ops_in_float_ranges_avoid_double_rounding() {
    // 2^60 + 2^36 + 1 = 1152921573326323713:
    //   double-rounded via f64 -> 2^60 = 1152921504606846976.0f32 (WRONG)
    //   single-rounded to f32  -> 2^60 + 2^37 = 1152921642045800448.0f32 (EXACT)
    let ok_f32_int = "\
type T = f32[1152921573326323713..=1152921573326323713];
ok() -> T = 1152921642045800448.0f32;
";
    assert!(
        !check_src(ok_f32_int).has_errors(),
        "exact f32 single-rounded neighbor must be accepted"
    );

    let bad_f32_int = "\
type T = f32[1152921573326323713..=1152921573326323713];
bad() -> T = 1152921504606846976.0f32;
";
    assert!(
        check_src(bad_f32_int).has_errors(),
        "double-rounded f32 value 2^60 must be rejected"
    );

    // Integer operand in a float constant expression (`int + 0.0f32`).
    let ok_f32_op = "\
type T = f32[(1152921573326323713 + 0.0f32)..=(1152921573326323713 + 0.0f32)];
ok() -> T = 1152921642045800448.0f32;
";
    assert!(
        !check_src(ok_f32_op).has_errors(),
        "integer + 0.0f32 must single-round directly to f32"
    );

    let bad_f32_op = "\
type T = f32[(1152921573326323713 + 0.0f32)..=(1152921573326323713 + 0.0f32)];
bad() -> T = 1152921504606846976.0f32;
";
    assert!(
        check_src(bad_f32_op).has_errors(),
        "double-rounded value must be rejected for int + 0.0f32 endpoint"
    );

    // bf16 integer endpoint: 2^60 + 2^52 + 1 = 1157425104234217473
    //   double-rounded via f64 -> 2^60 = 1152921504606846976.0bf16 (WRONG)
    //   single-rounded to bf16 -> 2^60 + 2^53 = 1161928703861587968.0bf16 (EXACT)
    let ok_bf16_int = "\
type B = bf16[1157425104234217473..=1157425104234217473];
ok() -> B = 1161928703861587968.0bf16;
";
    assert!(
        !check_src(ok_bf16_int).has_errors(),
        "exact bf16 single-rounded integer endpoint must be accepted"
    );

    let bad_bf16_int = "\
type B = bf16[1157425104234217473..=1157425104234217473];
bad() -> B = 1152921504606846976.0bf16;
";
    assert!(
        check_src(bad_bf16_int).has_errors(),
        "double-rounded bf16 integer endpoint must be rejected"
    );

    // Big-int (> i128::MAX) endpoint: (2^128 - 2^103 - 1) single-rounds to finite f32::MAX,
    // whereas double-rounding via f64 rounds to 2^128 - 2^103 and overflows f32 to +inf!
    let ok_big_f32 = "\
type Big = f32[0..=340282356779733661637539395458142568447];
ok() -> Big = 340282346638528859811704183484516925440.0f32;
";
    assert!(
        !check_src(ok_big_f32).has_errors(),
        "big-int right below f32 overflow midpoint must single-round to finite f32::MAX"
    );

    // Huge integer (> 2^1024) overflows cleanly to +inf without crashing, and
    // i128::MAX + f64 big-int endpoints exercise both exact i128 and big-int paths.
    let huge_digits = "1".to_owned() + &"0".repeat(320);
    let ok_huge = format!(
        "type Huge = f32[-{huge_digits}..={huge_digits}];\n\
         type MaxI128 = f32[0..=170141183460469231731687303715884105727];\n\
         type Big64 = f64[0..=340282356779733661637539395458142568447];\n\
         ok() -> Huge = 1.0f32;\n\
         ok_max() -> MaxI128 = 1.0f32;\n\
         ok_b64() -> Big64 = 1.0;\n"
    );
    assert!(!check_src(&ok_huge).has_errors());

    // Exercise `eval_const_f64` across float, integer, unary negation, and non-numeric exprs.
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), "A = -1.5;\nB = -42;\nC = true;\n", &mut interner);
    assert!(parsed.errors.is_empty());
    let mut bodies = Vec::new();
    for &did in &parsed.top_decls {
        if let Some(zed_syntax::ast::Decl::Bind { value, .. }) = parsed.arena.decl(did) {
            bodies.push(*value);
        }
    }
    assert_eq!(
        eval_const_f64(&parsed.arena, &interner, bodies[0]),
        Some(-1.5)
    );
    assert_eq!(
        eval_const_f64(&parsed.arena, &interner, bodies[1]),
        Some(-42.0)
    );
    assert_eq!(eval_const_f64(&parsed.arena, &interner, bodies[2]), None);

    // Exercise tiny subnormal-zero decimal sticky branches (+ and -) and >1024-digit fractional tail.
    let long_tail = format!("1.{}1f32", "0".repeat(1030));
    let (v_pos_tiny, _) = parse_float_lexeme("1e-400f32", false).expect("tiny +f32");
    let (v_neg_tiny, _) = parse_float_lexeme("1e-400f32", true).expect("tiny -f32");
    let (v_long_tail, _) = parse_float_lexeme(&long_tail, false).expect("long tail f32");
    assert_eq!(v_pos_tiny.to_bits(), 0.0f64.to_bits());
    assert_eq!(v_neg_tiny.to_bits(), (-0.0f64).to_bits());
    assert_eq!(v_long_tail, 1.0);
}

#[test]
fn unsuffixed_decimal_and_suffixed_narrow_range_endpoints_reject_double_rounding() {
    // Unsuffixed decimal inside f32, f16, and bf16 range refinements.
    let ok_unsuf = "\
type R32 = f32[1.00000005960464477539062501..=1.00000005960464477539062501];
type R16 = f16[1.0004882812500000000000001..=1.0004882812500000000000001];
type RBF = bf16[1.0039062500000000000000001..=1.0039062500000000000000001];
a() -> R32 = 1.00000005960464477539062501f32;
b() -> R16 = 1.0009765625f16;
c() -> RBF = 1.0078125bf16;
";
    let t_ok = check_src(ok_unsuf);
    assert!(!t_ok.has_errors(), "{:?}", t_ok.diags.as_slice());

    for (label, bad_src, expected_code) in [
        (
            "f32 unsuffixed rejects 1.0f32",
            "type R32 = f32[1.00000005960464477539062501..=1.00000005960464477539062501];\nbad() -> R32 = 1.0f32;\n",
            zed_check::diag::E_RETURN_TYPE_MISMATCH,
        ),
        (
            "f16 unsuffixed rejects 1.0f16",
            "type R16 = f16[1.0004882812500000000000001..=1.0004882812500000000000001];\nbad() -> R16 = 1.0f16;\n",
            zed_check::diag::E_RETURN_TYPE_MISMATCH,
        ),
        (
            "bf16 unsuffixed rejects 1.0bf16",
            "type RBF = bf16[1.0039062500000000000000001..=1.0039062500000000000000001];\nbad() -> RBF = 1.0bf16;\n",
            zed_check::diag::E_RETURN_TYPE_MISMATCH,
        ),
        (
            "suffixed f32 literal rejects 1.0f32 bound",
            "type One = f32[1.0..=1.0];\nbad() -> One = 1.00000005960464477539062501f32;\n",
            zed_check::diag::E_RETURN_TYPE_MISMATCH,
        ),
        (
            "inverted narrow f32 range after single rounding fails E_INVALID_RANGE",
            "type Inv32 = f32[1.00000005960464477539062501..=1.0];\nf(x: Inv32) -> f32 = x;\n",
            zed_check::diag::E_INVALID_RANGE,
        ),
    ] {
        let typed = check_src(bad_src);
        assert!(
            typed
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code == expected_code),
            "expected {expected_code} for {label}, got {:?}",
            typed.diags.as_slice()
        );
    }
}
