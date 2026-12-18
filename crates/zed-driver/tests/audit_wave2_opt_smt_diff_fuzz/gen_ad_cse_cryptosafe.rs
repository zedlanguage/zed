//! Family C (24 seeded programs): AD Loop-Interior Scalar `grad`/`vjp`/`jvp`
//! Inlining + Bit-Exact `ConstKey` & `StrictIeee` CSE (`#65`) with dead gradient
//! components, `-0.0`, `+0.0`, `NaN`, `+Inf`, `-Inf`, `Gamma`, `ElseHandle`, and
//! `@cryptosafe` isolation guards.

use std::fmt::Write as _;

use super::harness::{
    FamilySummary, SeededRng, assert_4way_f64_bit_exact, assert_elf_and_zero_leaks,
};

const IEEE_INPUTS: &[&str] = &["0.0", "-0.0", "0.5", "-1.25", "1.0e308", "0.0 / 0.0"];

fn build_grad_loop_program(iters: usize, init_x: &str, init_y: &str, dead_y: bool) -> String {
    let bind = if dead_y { "(gx, _)" } else { "(gx, gy)" };
    let update = if dead_y {
        "x' = x - 0.01 * gx;"
    } else {
        "x' = x - 0.01 * gx + 0.005 * gy;"
    };
    let mut s = String::with_capacity(900);
    let _ = writeln!(
        s,
        r#"
local energy(x: f64, y: f64) -> f64 {{
    t = x * x - 1.0;
    0.25 * t * t + 0.5 * y * y + x * 0.0
}}

step_loop(n: int, x0: f64, y0: f64) -> f64 = loop i {{
    initial .x = x0;
    while i < n;
    {bind} = grad(energy, x, y0);
    {update}
}}.x;

main() -> f64 {{
    r = step_loop({iters}, {init_x}, {init_y});
    if r == 0.0 then 1.0 / (r + (-0.0)) else r
}}"#
    );
    s
}

fn build_vjp_jvp_gamma_program(iters: usize, init_x: &str, use_jvp: bool) -> String {
    let mut s = String::with_capacity(1100);
    let body = if use_jvp {
        r#"
    (pv, dv) = jvp(poly, x, 1.5, 1.0, 0.0);
    nx = if (i mod 2) == 0 then x + 0.001 * dv else x - 0.0005 * pv;"#
    } else {
        r#"
    (val, pb) = vjp(poly, x, 1.5);
    (gx, _) = pb(1.0);
    nx = if (i mod 2) == 0 then x + 0.001 * (gx - 0.1 * val) else x - 0.001 * gx;"#
    };
    let _ = writeln!(
        s,
        r#"
local poly(x: f64, y: f64) -> f64 = x * x * x + 2.0 * x * y + y * y;

run_ad(n: int, xs: [f64]) -> f64 = loop i {{
    initial .x = {init_x};
    while i < n;
    bias = xs[i] else #outOfBounds -> -0.0;{body}
    x' = nx + bias * 0.0;
}}.x;

main() -> f64 {{
    xs = [0.25, -0.5, 0.0, -0.0];
    run_ad({iters}, xs)
}}"#
    );
    s
}

fn build_cryptosafe_ad_program(x0: &str, y0: &str, mode: usize) -> String {
    let mut s = String::with_capacity(900);
    let op = if mode % 2 == 0 {
        "(gx, _) = grad(secret_energy, x, y);\n    x - 0.01 * gx"
    } else {
        "(v, pb) = vjp(secret_energy, x, y);\n    (gx, gy) = pb(1.0);\n    v + 0.01 * (gx - gy)"
    };
    let _ = writeln!(
        s,
        r#"
local secret_energy(x: f64, y: f64) -> f64 = 0.5 * (x * x + y * y) + x * y * 0.25;

@cryptosafe
secret_ad(x: f64, y: f64) -> f64 {{
    {op}
}}

main() -> f64 = secret_ad({x0}, {y0});"#
    );
    s
}

/// Runs 24 deterministic seeded Family C programs verifying bit-exact 4-way AD parity.
pub fn run_family_c(rng: &mut SeededRng) -> Result<FamilySummary, Box<dyn std::error::Error>> {
    let mut summary = FamilySummary::default();
    for idx in 0..24 {
        let tag = format!("wave2_fam_c_{idx:02}");
        let src = if idx < 10 {
            let x0 = IEEE_INPUTS[idx % IEEE_INPUTS.len()];
            let y0 = *rng.pick(IEEE_INPUTS);
            build_grad_loop_program(4 + (idx % 5) * 3, x0, y0, idx % 2 == 0)
        } else if idx < 18 {
            let x0 = IEEE_INPUTS[idx % IEEE_INPUTS.len()];
            build_vjp_jvp_gamma_program(4 + (idx % 4) * 3, x0, idx % 2 == 1)
        } else {
            let x0 = IEEE_INPUTS[idx % IEEE_INPUTS.len()];
            let y0 = IEEE_INPUTS[(idx + 2) % IEEE_INPUTS.len()];
            build_cryptosafe_ad_program(x0, y0, idx)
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
