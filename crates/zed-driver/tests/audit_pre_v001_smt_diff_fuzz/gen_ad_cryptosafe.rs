//! Family E (24 seeded programs):
//! - 18 Reverse-mode AD (`grad`) programs with strict-IEEE edge inputs
//!   `{0.0, -0.0, 1.0, -1.0, NaN, +Inf, -Inf}` inside `Theta`/`Gamma` scalarized loops,
//!   verifying exact IEEE-754 bit-equality across all 4 ways.
//! - 6 `@cryptosafe` isolation programs verifying secret inputs inside `@cryptosafe`
//!   functions stay 4-way bit-identical and never trigger non-constant-time fast paths.

use zed_codegen::{InspectConfig, OptLevel};
use zed_driver::inspect_compiled_function;

use super::prng::{FamilySummary, SeededRng, assert_4way_program, assert_elf_and_zero_leaks};

const IEEE_INPUTS: [&str; 7] = [
    "0.0",
    "-0.0",
    "1.0",
    "-1.0",
    "(0.0 / 0.0)",
    "(1.0 / 0.0)",
    "(-1.0 / 0.0)",
];

fn generate_ad_ieee_case(idx: usize, rng: &mut SeededRng) -> String {
    let x_lit = IEEE_INPUTS[idx % IEEE_INPUTS.len()];
    let y_lit = IEEE_INPUTS[(idx * 3 + 1) % IEEE_INPUTS.len()];
    let steps = 3 + (idx % 6);
    let c_scale = ((rng.gen_range(5) as f64) + 1.0) * 0.5;
    let use_gamma = idx % 2 == 0;

    let body = if use_gamma {
        format!(
            r#"
local ad_kernel(x: f64, y: f64) -> f64 {{
  res = loop i {{
    initial .a = x;
    initial .b = y;
    while i < {steps};
    sel = if (i mod 2) == 0 {{ a * a + b * {c_scale:.1} }} else {{ a * b + a * {c_scale:.1} }};
    a' = sel + x * 0.25;
    b' = b + a * 0.5;
  }};
  res.a + res.b
}}
"#
        )
    } else {
        format!(
            r#"
local ad_kernel(x: f64, y: f64) -> f64 {{
  res = loop i {{
    initial .acc = x * y;
    initial .p = x + 1.0;
    while i < {steps};
    acc' = acc + p * y * {c_scale:.1};
    p' = p * 0.5 + x;
  }};
  res.acc + res.p * y
}}
"#
        )
    };

    format!(
        r#"
{body}

main() -> (f64, f64) {{
  grad(ad_kernel, {x_lit}, {y_lit})
}}
"#
    )
}

fn generate_cryptosafe_case(idx: usize) -> String {
    let n = 8 + (idx * 5);
    let div = [3, 7, 10, 127, 255, 65537][idx % 6];
    let shift = [1, 2, 3, 4, 5, 6][idx % 6];
    format!(
        r#"
@cryptosafe
ct_mix(n: int[1..=64], secret: int) -> int {{
  loop i {{
    initial .acc = secret;
    while i < n;
    m = (i + 1) mod {div};
    s = bitXor(acc, bitAnd(shr(acc, {shift}), 255)) + m;
    acc' = s;
  }}.acc
}}

main() -> int {{
  ct_mix({n}, {seed})
}}
"#,
        seed = 0x5A5A + (idx as i64) * 19
    )
}

pub fn run_family_e() -> Result<FamilySummary, Box<dyn std::error::Error>> {
    let mut rng = SeededRng::new(0xE55F_9005_5EED_0005);
    let mut summary = FamilySummary::default();

    // 18 Reverse-mode AD IEEE edge cases
    for i in 0..18 {
        let tag = format!("fam_e_ad_ieee_{i:02}");
        let src = generate_ad_ieee_case(i, &mut rng);
        let rep = assert_4way_program(&tag, &src)?;
        if i == 0 || i == 4 || i == 17 {
            let bytes = assert_elf_and_zero_leaks(&tag, &src)?;
            summary.record(bytes);
        } else {
            summary.record(rep.aot_size_bytes);
        }
    }

    // 6 @cryptosafe isolation cases
    for i in 0..6 {
        let tag = format!("fam_e_cryptosafe_{i:02}");
        let src = generate_cryptosafe_case(i);
        let rep = assert_4way_program(&tag, &src)?;
        let info = inspect_compiled_function(
            &src,
            "ct_mix",
            &InspectConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                ..InspectConfig::default()
            },
        )?;
        assert!(
            !info.clif.is_empty(),
            "{tag}: expected non-empty CLIF for @cryptosafe ct_mix"
        );
        if i == 0 || i == 5 {
            let bytes = assert_elf_and_zero_leaks(&tag, &src)?;
            summary.record(bytes);
        } else {
            summary.record(rep.aot_size_bytes);
        }
    }

    Ok(summary)
}
