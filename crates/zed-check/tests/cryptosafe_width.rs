//! Regression tests for `@cryptosafe` static 64-bit inline integer width verification
//! (`design/04-04 §7.3`, [`E_CRYPTOSAFE_UNBOUNDED_INT`], including BUG-02 regressions).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::effects::E_CRYPTOSAFE_UNBOUNDED_INT;
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::Interner;
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

fn count_width_diags(src: &str) -> usize {
    let mut interner = Interner::new();
    let (_parsed, _resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == E_CRYPTOSAFE_UNBOUNDED_INT)
        .count()
}

#[test]
fn cryptosafe_width_rejects_unbounded_and_bigint_overflow_secret_ops() -> TestRes {
    assert_eq!(
        count_width_diags(
            "@cryptosafe\nf(a: int with taint(#secret), b: int with taint(#secret)) -> int = a * b;"
        ),
        1
    );
    // BUG-02 exact repro: `shl(1, s)` with `s: int[0..=100]` allocates BigInt for s >= 63.
    assert_eq!(
        count_width_diags(
            "@cryptosafe\nf(s: int[0..=100] with taint(#secret)) -> int = shl(1, s);"
        ),
        1
    );
    // BUG-02 exact boundary: `s: int[0..=63]` reaches `2^63 > i64::MAX` -> rejected!
    assert_eq!(
        count_width_diags("@cryptosafe\nf(s: int[0..=63] with taint(#secret)) -> int = shl(1, s);"),
        1
    );
    assert_eq!(
        count_width_diags(
            "@cryptosafe\nf(s: int with taint(#secret)) -> int = shl(bitAnd(s, 1), 63);"
        ),
        1
    );
    assert_eq!(
        count_width_diags("@cryptosafe\nf(a: int with taint(#secret)) -> int = bitAnd(a, -1);"),
        1
    );
    // Negating `i64::MIN` overflows signed 64-bit (`+2^63` promotes to BigInt) -> rejected!
    assert_eq!(
        count_width_diags(
            "@cryptosafe\nf(a: int[-9223372036854775808..=0] with taint(#secret)) -> int = -a;"
        ),
        1
    );
    let bad_loop = r#"
@cryptosafe
f(s: int with taint(#secret)) -> int {
    local x = bitAnd(s, 0xFFFF);
    loop i {
        initial acc = 1;
        while i < 8;
        acc' = acc * x;
    }.acc
}
"#;
    assert!(count_width_diags(bad_loop) >= 1);
    // 32-bit unsigned product `(2^32 - 1)^2 > i64::MAX` promotes to BigInt -> rejected!
    let bad_i64_ovf = r#"
@cryptosafe
f(a: int with taint(#secret), b: int with taint(#secret)) -> int {
    local x = bitAnd(a, 0xFFFF_FFFF);
    local y = bitAnd(b, 0xFFFF_FFFF);
    x * y
}
"#;
    assert_eq!(count_width_diags(bad_i64_ovf), 1);
    Ok(())
}

#[test]
fn cryptosafe_width_accepts_proved_inline_i64_and_public_ops() -> TestRes {
    // 31-bit product `(2^31 - 1)^2 < 2^62 < i64::MAX` stays strictly inline.
    let ok_masked = "@cryptosafe\nf(a: int with taint(#secret), b: int with taint(#secret)) -> int = bitAnd(a, 0x7FFF_FFFF) * bitAnd(b, 0x7FFF_FFFF);";
    assert_eq!(count_width_diags(ok_masked), 0);

    // BUG-02 safe boundary: `shl(1, s)` with `s: int[0..=62]` stays `<= 2^62 < i64::MAX`.
    assert_eq!(
        count_width_diags("@cryptosafe\nf(s: int[0..=62] with taint(#secret)) -> int = shl(1, s);"),
        0
    );
    assert_eq!(
        count_width_diags("@cryptosafe\nf(s: int[0..=61] with taint(#secret)) -> int = shl(1, s);"),
        0
    );

    // Full signed i64 constant-time select (`i64::MIN..=i64::MAX`) stays strictly inline.
    let ok_ct_select_i64 = r#"
@cryptosafe
ct_select_i64(
    flag: int with taint(#secret),
    a: int[-9223372036854775808..=9223372036854775807] with taint(#secret),
    b: int[-9223372036854775808..=9223372036854775807] with taint(#secret),
) -> int {
    local mask = 0 - bitAnd(flag, 1);
    bitXor(b, bitAnd(bitXor(a, b), mask))
}
"#;
    assert_eq!(count_width_diags(ok_ct_select_i64), 0);

    let ok_public_shift = r#"
@cryptosafe
f(a: int with taint(#secret)) -> int {
    local pub_big = shl(1, 130);
    local masked = bitAnd(a, 0xFF);
    masked + 1 + bitAnd(pub_big, 1)
}
"#;
    assert_eq!(count_width_diags(ok_public_shift), 0);

    let ok_refined = "@cryptosafe\nf(a: int[0..=65535] with taint(#secret), b: int[0..=65535] with taint(#secret)) -> int = a * b + (a - b) + (-a);";
    assert_eq!(count_width_diags(ok_refined), 0);

    // 26-bit limbs (radix-2^25.5 / Poly1305) keep every product sum `< 2^57 < 2^63`.
    let ok_limb = r#"
@cryptosafe
f(a: int with taint(#secret), b: int with taint(#secret)) -> int {
    local a0 = bitAnd(a, 0x3FF_FFFF);
    local b0 = bitAnd(b, 0x3FF_FFFF);
    local p = a0 * b0 + a0 * (b0 * 19);
    local c = shr(p, 26);
    bitAnd(p, 0x3FF_FFFF) + c * 19
}
"#;
    assert_eq!(count_width_diags(ok_limb), 0);
    assert_eq!(
        count_width_diags(
            "f(a: int with taint(#secret), b: int with taint(#secret)) -> int = a * b;"
        ),
        0
    );
    Ok(())
}

const OK_EDGES_SRC: &str = r#"
@cryptosafe
edges(
    flag: bool,
    k: int with taint(#secret),
    s: int[-100..=100] with taint(#secret),
    u: int[0..=255] | #err,
) -> int {
    local b = bitAnd(k, 0xFF);
    local sh_var = bitAnd(k, 7);
    local shifted = shr(b, sh_var);
    local zero_sh = shr(b, 130);
    local shl_zero = shl(0, sh_var);
    local shl_var = shl(b, sh_var);
    local signed_and = bitAnd(s, -s);
    local or_v = bitOr(b, shifted);
    local xor_v = bitXor(or_v, zero_sh);
    local mul_z = (b * 0) + (0 * b);
    local br = if flag { xor_v } else { shl_var };
    local m = match flag { true -> br, false -> signed_and };
    local u_sec = (u else #err -> 0) with taint(#secret);
    local un = bitAnd(u_sec, 0xFF) + shl_zero + mul_z;
    @cryptosafe (m + un)
}
"#;

#[test]
fn cryptosafe_width_covers_bitwise_branches_unions_and_shifts() -> TestRes {
    assert_eq!(count_width_diags(OK_EDGES_SRC), 0);
    assert_eq!(
        count_width_diags("@cryptosafe\nf(x: f64 with taint(#secret)) -> f64 = x + 1.0;"),
        0
    );
    let bad_cases = [
        "@cryptosafe\nf(a: int with taint(#secret), sh: int[0..]) -> int = shr(bitAnd(a, 0xFF), sh);",
        "@cryptosafe\nf(a: int with taint(#secret)) -> int = shr(a, 1);",
        "@cryptosafe\nf(flag: bool, a: int with taint(#secret)) -> int { local v = if flag { bitAnd(a, 0xFF) } else { a }; v + 1 }",
        "@cryptosafe\nf(a: int with taint(#secret), b: int) -> int = bitXor(a, b);",
        "@cryptosafe\nf(a: int with taint(#secret)) -> int | #divByZero = bitAnd(a, 0xFF) div 3;",
        "@cryptosafe\nf(a: int with taint(#secret)) -> int = -(a + 1);",
        "@cryptosafe\nf(a: int with taint(#secret)) -> int = shl(a, 2);",
        "@cryptosafe\nf(a: int[0..=9223372036854775808] with taint(#secret)) -> int = a + 1;",
        "@cryptosafe\nf(a: int[-9223372036854775809..=0] with taint(#secret)) -> int = bitXor(a, 1);",
        "@cryptosafe\nf(a: int[-9223372036854775809..=0] with taint(#secret)) -> int = bitAnd(a, -2);",
        "@cryptosafe\nf(k: int with taint(#secret)) -> int = k * 0;",
        "@cryptosafe\nf(k: int with taint(#secret)) -> int = 0 * k;",
        "@cryptosafe\nf(s: int[0..] with taint(#secret)) -> int = shl(0, s);",
        "@cryptosafe\nf(a: int[0..=9223372036854775807] with taint(#secret)) -> int = a + 1;",
        "@cryptosafe\nf(a: int[-9223372036854775808..=0] with taint(#secret)) -> int = a - 1;",
    ];
    for src in bad_cases {
        assert_eq!(count_width_diags(src), 1, "expected 1 diag for:\n{src}");
    }
    Ok(())
}
