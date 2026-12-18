//! Family A (24 seeded programs): Strict-IEEE SLP SIMD (`#58`) + 4x Inner-`Theta`
//! Strict-IEEE Unrolling (`#63`) across trip counts `{0, 1, 2, 3, 4, 5, 7, 8, 9,
//! 15, 16, 17, 31, 32, 33}` and nasty IEEE-754 edge values (`+0.0`, `-0.0`,
//! `1e-308` subnormals, `1e308` overflow to `Inf`, `NaN`, `1e16 + 1.0 - 1e16`).

use std::fmt::Write as _;

use super::harness::{
    FamilySummary, SeededRng, assert_4way_f64_bit_exact, assert_elf_and_zero_leaks,
};

const TRIP_COUNTS: &[usize] = &[0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33];

fn build_fp64_nonassoc_dot(n: usize, mode: usize) -> String {
    let mut s = String::with_capacity(1400);
    let (v0, v1, v2, v3) = match mode % 6 {
        0 => ("1.0e16", "1.0", "-1.0e16", "0.25"),
        1 => ("-0.0", "-0.0", "0.0", "-0.0"),
        2 => ("1.0e-308", "2.0e-308", "-1.0e-308", "0.5e-308"),
        3 => ("1.0e308", "1.0e308", "-1.0e308", "1.0"),
        4 => ("0.0 / 0.0", "1.5", "-2.5", "3.0"),
        _ => ("1.0e16", "-1.0e16", "1.0", "1.0e-16"),
    };
    let _ = writeln!(
        s,
        r#"
make_a(n: int) -> [f64] = loop i {{
    initial .xs: [f64] = [];
    while i < n;
    m = i mod 4;
    v = if m == 0 then {v0} else if m == 1 then {v1} else if m == 2 then {v2} else {v3};
    xs' = xs.push(v);
}}.xs;

make_b(n: int) -> [f64] = loop i {{
    initial .xs: [f64] = [];
    while i < n;
    v = if (i mod 2) == 0 then 1.0 else -1.0;
    xs' = xs.push(v);
}}.xs;

dot_strict(a: [f64], b: [f64], n: int) -> f64 = loop k {{
    initial .acc = -0.0;
    while k < n;
    va = a[k] else #outOfBounds -> 0.0;
    vb = b[k] else #outOfBounds -> 0.0;
    acc' = acc + va * vb;
}}.acc;

axpy_strict(a: [f64], b: [f64], n: int) -> f64 = loop k {{
    initial .acc = 0.0;
    while k < n;
    va = a[k] else #outOfBounds -> 0.0;
    vb = b[k] else #outOfBounds -> 0.0;
    acc' = acc + (vb + 2.5 * va);
}}.acc;

main() -> f64 {{
    a = make_a({n});
    b = make_b({n});
    d = dot_strict(a, b, {n});
    x = axpy_strict(a, b, {n});
    if d == 0.0 then 1.0 / (d + (-0.0)) + x else d + x
}}"#
    );
    s
}

fn build_fp32_slp_and_matmul(dim: usize, mode: usize) -> String {
    let mut s = String::with_capacity(1400);
    let alpha = match mode % 4 {
        0 => "1.5f32",
        1 => "-0.0f32",
        2 => "1.0e38f32",
        _ => "1.0e-38f32",
    };
    let _ = writeln!(
        s,
        r#"
make_f32_vec(n: int) -> [f32] = loop i {{
    initial .xs: [f32] = [];
    while i < n;
    v = if (i mod 3) == 0 then 0.5f32 else if (i mod 3) == 1 then -0.25f32 else 0.125f32;
    xs' = xs.push(v);
}}.xs;

slp4_f64(x0: f64, x1: f64, x2: f64, x3: f64) -> f64 {{
    p0 = x0 * 1.25 + 0.5;
    p1 = x1 * 1.25 + 0.5;
    p2 = x2 * 1.25 + 0.5;
    p3 = x3 * 1.25 + 0.5;
    ((p0 + p1) + p2) + p3
}}

dot_f32(a: [f32], b: [f32], n: int) -> f32 = loop k {{
    initial .acc = -0.0f32;
    while k < n;
    va = a[k] else #outOfBounds -> 0.0f32;
    vb = b[k] else #outOfBounds -> 0.0f32;
    acc' = acc + va * vb;
}}.acc;

matmul_trace(a: [f64], b: [f64], n: int) -> f64 = loop i {{
    initial .tr = 0.0;
    while i < n;
    row = i * n;
    cell = loop k {{
        initial .s = 0.0;
        while k < n;
        aik = a[row + k] else #outOfBounds -> 0.0;
        bki = b[k * n + i] else #outOfBounds -> 0.0;
        s' = s + aik * bki;
    }}.s;
    tr' = tr + cell;
}}.tr;

make_f64_mat(n: int) -> [f64] = loop i {{
    initial .xs: [f64] = [];
    while i < n * n;
    v = if (i mod 2) == 0 then 1.0e16 else -1.0e16 + 1.0;
    xs' = xs.push(v);
}}.xs;

main() -> f64 {{
    fa = make_f32_vec({dim} * 4 + 3);
    fb = make_f32_vec({dim} * 4 + 3);
    r32 = dot_f32(fa, fb, {dim} * 4 + 3) + {alpha};
    ma = make_f64_mat({dim});
    mb = make_f64_mat({dim});
    tr = matmul_trace(ma, mb, {dim});
    slp = slp4_f64(1.0e16, 1.0, -1.0e16, -0.0);
    f64(r32) + tr + slp
}}"#
    );
    s
}

/// Runs 24 deterministic seeded Family A programs verifying bit-exact 4-way parity.
pub fn run_family_a(rng: &mut SeededRng) -> Result<FamilySummary, Box<dyn std::error::Error>> {
    let mut summary = FamilySummary::default();
    for idx in 0..24 {
        let tag = format!("wave2_fam_a_{idx:02}");
        let src = if let Some(&n) = TRIP_COUNTS.get(idx) {
            build_fp64_nonassoc_dot(n, idx)
        } else if idx < 18 {
            let n = *rng.pick(TRIP_COUNTS);
            build_fp64_nonassoc_dot(n, idx + rng.gen_range(6))
        } else {
            let dim = (idx - 17).min(6);
            build_fp32_slp_and_matmul(dim, idx)
        };
        let rep = assert_4way_f64_bit_exact(&tag, &src)?;
        let elf_bytes = if idx % 6 == 0 {
            assert_elf_and_zero_leaks(&tag, &src)?
        } else {
            rep.aot_size_bytes
        };
        summary.record(elf_bytes);
    }
    Ok(summary)
}
