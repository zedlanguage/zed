//! Family 5 — Floating-point NaN canonicalization sinking & signed zero.
//!
//! Generates 20 deterministic seeded programs exercising `-0.0` vs `+0.0`,
//! `0.0 / 0.0`, `Inf - Inf`, NaN propagation through records, arrays, branches,
//! and comparisons, verified with bit-exact `Off` vs `Release` 4-way parity.

use std::error::Error;
use std::fmt::Write;

use super::harness::{
    FamilySummary, SeededRng, assert_4way_f64_bit_exact, assert_elf_unique_and_zero_leaks,
};

pub const FAMILY_COUNT: usize = 20;

fn emit_nan_body(s: &mut String, idx: usize, variant: usize, k: usize, scale: f64) {
    match variant {
        0 => {
            let _ = writeln!(
                s,
                "  bx = FpBox(x: nzero * {scale:.2}, y: pzero + nzero, tag: {k});"
            );
            let _ = writeln!(
                s,
                "  sel = if ({idx} mod 2) == 0 {{ bx.x }} else {{ bx.y }};"
            );
            let _ = writeln!(
                s,
                "  chk = sign_probe(bx.x) + sign_probe(bx.y) + sign_probe(nan_div);"
            );
            let _ = writeln!(s, "  if chk == 900 {{ sel }} else {{ sel + 0.0 }}");
        }
        1 => {
            let _ = writeln!(
                s,
                "  xs: [f64] = [nzero, {scale:.2}, nan_div, nan_inf, pzero];"
            );
            let _ = writeln!(s, "  res = loop i {{");
            let _ = writeln!(s, "    initial .acc = 0.0;");
            let _ = writeln!(s, "    initial .nans = 0;");
            let _ = writeln!(s, "    while i < xs.len;");
            let _ = writeln!(s, "    v = xs[i] else #outOfBounds -> 0.0;");
            let _ = writeln!(s, "    nans' = if v != v {{ nans + 1 }} else {{ nans }};");
            let _ = writeln!(
                s,
                "    acc' = if v != v {{ acc }} else {{ acc + v * {scale:.2} }};"
            );
            let _ = writeln!(s, "  }};");
            let _ = writeln!(
                s,
                "  if res.nans == 2 {{ res.acc + nzero }} else {{ nan_inf }}"
            );
        }
        2 => {
            let _ = writeln!(
                s,
                "  b1 = FpBox(x: nan_div + {scale:.2}, y: nan_inf * {scale:.2}, tag: {k});"
            );
            let _ = writeln!(
                s,
                "  chosen = if b1.x == b1.y {{ 1.0 }} else {{ b1.x + b1.y }};"
            );
            let _ = writeln!(s, "  chosen");
        }
        _ => {
            let _ = writeln!(s, "  z1 = nzero + nzero;");
            let _ = writeln!(s, "  z2 = -({scale:.2} * pzero);");
            let _ = writeln!(
                s,
                "  p = sign_probe(z1) + sign_probe(z2) + sign_probe(nan_inf);"
            );
            let _ = writeln!(s, "  if p == 880 {{ z1 }} else {{ z2 + ({k}.0 * 0.0) }}");
        }
    }
}

fn build_nan_sinking_program(idx: usize, rng: &mut SeededRng) -> String {
    let k = 1 + rng.gen_range(9);
    let scale = [0.5, 1.25, 2.5, 4.0, 0.25][rng.gen_range(5)];
    let variant = idx % 4;

    let mut s = String::with_capacity(1500);
    let _ = writeln!(
        s,
        "// Wave 13 Family 5 case {idx} (k={k}, variant={variant})"
    );
    let _ = writeln!(s, "struct FpBox {{ x: f64, y: f64, tag: int }}");
    if variant == 0 || variant == 3 {
        let _ = writeln!(s, "local sign_probe(z: f64) -> int =");
        let _ = writeln!(s, "  if z != z {{ 900 }}");
        let _ = writeln!(
            s,
            "  else if z == 0.0 {{ if (1.0 / z) < 0.0 {{ -10 }} else {{ 10 }} }}"
        );
        let _ = writeln!(s, "  else if z < 0.0 {{ -1 }} else {{ 1 }};");
    }
    let _ = writeln!(s, "main() -> f64 {{");
    let _ = writeln!(s, "  pzero: f64 = 0.0;");
    let _ = writeln!(s, "  nzero: f64 = -0.0;");
    if variant != 3 {
        let _ = writeln!(s, "  nan_div: f64 = pzero / pzero;");
    }
    if variant != 0 {
        let _ = writeln!(s, "  pinf: f64 = 1.0 / pzero;");
        let _ = writeln!(s, "  nan_inf: f64 = pinf - pinf;");
    }
    emit_nan_body(&mut s, idx, variant, k, scale);
    let _ = writeln!(s, "}}");
    s
}

/// Generates all 20 deterministic Family 5 programs.
pub fn generate_family_5(rng: &mut SeededRng) -> Vec<(String, String)> {
    (0..FAMILY_COUNT)
        .map(|i| {
            (
                format!("w13_f5_nan_{i:02}"),
                build_nan_sinking_program(i, rng),
            )
        })
        .collect()
}

/// Executes bit-exact `f64` 4-way differential parity + stripped ELF audit.
pub fn run_family_5(rng: &mut SeededRng) -> Result<FamilySummary, Box<dyn Error>> {
    let mut summary = FamilySummary::default();
    for (idx, (tag, src)) in generate_family_5(rng).iter().enumerate() {
        let rep = assert_4way_f64_bit_exact(tag, src)?;
        let elf = if idx % 4 == 0 {
            assert_elf_unique_and_zero_leaks(tag, src)?
        } else {
            rep.aot_size_bytes
        };
        summary.record(elf);
    }
    Ok(summary)
}
