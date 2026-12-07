//! Regression tests for `@cryptosafe` static 128-bit integer width verification
//! (`design/04-04 §7.3`, [`E_CRYPTOSAFE_UNBOUNDED_INT`]).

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
fn cryptosafe_width_rejects_unbounded_secret_ops() -> TestRes {
    assert_eq!(
        count_width_diags(
            "@cryptosafe\nf(a: int with taint(#secret), b: int with taint(#secret)) -> int = a * b;"
        ),
        1
    );
    assert_eq!(
        count_width_diags(
            "@cryptosafe\nf(s: int with taint(#secret)) -> int = shl(bitAnd(s, 1), 128);"
        ),
        1
    );
    assert_eq!(
        count_width_diags("@cryptosafe\nf(a: int with taint(#secret)) -> int = bitAnd(a, -1);"),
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
    let bad_u128_ovf = r#"
@cryptosafe
f(a: int with taint(#secret), b: int with taint(#secret)) -> int {
    local x = bitAnd(a, 0x1_FFFF_FFFF_FFFF_FFFF);
    local y = bitAnd(b, 0x1_FFFF_FFFF_FFFF_FFFF);
    x * y
}
"#;
    assert_eq!(count_width_diags(bad_u128_ovf), 1);
    Ok(())
}

#[test]
fn cryptosafe_width_accepts_proved_bounded_and_public_ops() -> TestRes {
    let ok_masked = "@cryptosafe\nf(a: int with taint(#secret), b: int with taint(#secret)) -> int = bitAnd(a, 0xFFFF_FFFF) * bitAnd(b, 0xFFFF_FFFF);";
    assert_eq!(count_width_diags(ok_masked), 0);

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

    let ok_limb = r#"
@cryptosafe
f(a: int with taint(#secret), b: int with taint(#secret)) -> int {
    local a0 = bitAnd(a, 0xF_FFFF_FFFF_FFFF);
    local b0 = bitAnd(b, 0xF_FFFF_FFFF_FFFF);
    local p = a0 * b0 + a0 * (b0 * 19);
    local c = shr(p, 51);
    bitAnd(p, 0x7_FFFF_FFFF_FFFF) + c * 19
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
        "@cryptosafe\nf(a: int[0..=340282366920938463463374607431768211456] with taint(#secret)) -> int = a + 1;",
        "@cryptosafe\nf(a: int[-340282366920938463463374607431768211455..=0] with taint(#secret)) -> int = bitXor(a, 1);",
        "@cryptosafe\nf(a: int[-340282366920938463463374607431768211455..=0] with taint(#secret)) -> int = bitAnd(a, -2);",
        "@cryptosafe\nf(k: int with taint(#secret)) -> int = k * 0;",
        "@cryptosafe\nf(k: int with taint(#secret)) -> int = 0 * k;",
        "@cryptosafe\nf(s: int[0..] with taint(#secret)) -> int = shl(0, s);",
    ];
    for src in bad_cases {
        assert_eq!(count_width_diags(src), 1, "expected 1 diag for:\n{src}");
    }
    Ok(())
}
