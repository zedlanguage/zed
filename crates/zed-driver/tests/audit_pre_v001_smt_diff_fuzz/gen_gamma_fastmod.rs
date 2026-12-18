//! Family A (24 seeded programs): Nested `Gamma` trees (`depth 2..=10`, `arity 4..=48`)
//! and Lemire `fastmod` (`d in {1, 2, 3, 7, 10, 127, 255, 65537}`) + `bv_peephole`
//! (`x ^ (x & -x)` on `0`, `1`, `i64::MIN`, `i64::MAX`, boundary values).

use std::fmt::Write as _;

use super::prng::{FamilySummary, SeededRng, assert_4way_program, assert_elf_and_zero_leaks};

const DIVISORS: [i64; 8] = [1, 2, 3, 7, 10, 127, 255, 65537];
const EDGE_VALS: [i64; 10] = [
    0,
    1,
    -1,
    2,
    -2,
    127,
    255,
    65537,
    9_223_372_036_854_775_807,
    -9_223_372_036_854_775_808,
];

fn emit_tuple_expr(arity: usize, seed_var: &str, div: i64, bias: i64) -> String {
    let mut s = String::from("(");
    for i in 0..arity {
        if i > 0 {
            s.push_str(", ");
        }
        let d = DIVISORS[(i + (bias.unsigned_abs() as usize)) % DIVISORS.len()];
        let _ = write!(
            s,
            "(({seed_var} + {bias}) mod {d}) + (({seed_var} mod {div}) + {i})"
        );
    }
    s.push(')');
    s
}

fn emit_nested_gamma(depth: usize, arity: usize, div: i64, rng: &mut SeededRng) -> String {
    if depth == 0 {
        let bias = (rng.gen_range(31) as i64) - 15;
        return emit_tuple_expr(arity, "x", div, bias);
    }
    let thresh = (rng.gen_range(20) as i64) - 10;
    let d_cond = *rng.pick(&DIVISORS);
    let lhs = emit_nested_gamma(depth - 1, arity, div, rng);
    let rhs = emit_nested_gamma(depth - 1, arity, div, rng);
    format!("if ((x mod {d_cond}) + {depth}) > {thresh} {{ {lhs} }} else {{ {rhs} }}")
}

fn generate_gamma_fastmod_case(idx: usize, rng: &mut SeededRng) -> String {
    let depth = 2 + (idx % 9); // depth 2..=10
    let arity = match idx % 6 {
        0 => 4,
        1 => 8,
        2 => 12,
        3 => 16,
        4 => 24,
        _ => 48,
    };
    let div = DIVISORS[idx % DIVISORS.len()];
    let edge_a = EDGE_VALS[idx % EDGE_VALS.len()];
    let edge_b = EDGE_VALS[(idx * 3 + 1) % EDGE_VALS.len()];
    // Cap recursive branching explosion for deep trees by using a spine of nested if-chains
    // when depth > 4 so compile time stays fast while still exercising depth up to 10.
    let tree_expr = if depth <= 4 {
        emit_nested_gamma(depth, arity, div, rng)
    } else {
        let mut expr = emit_tuple_expr(arity, "x", div, 1);
        for lv in 1..=depth {
            let d_c = DIVISORS[(idx + lv) % DIVISORS.len()];
            let leaf = emit_tuple_expr(arity, "x", div, lv as i64);
            expr = format!(
                "if ((x mod {d_c}) + {lv}) > {} {{ {expr} }} else {{ {leaf} }}",
                (lv as i64) - 3
            );
        }
        expr
    };

    let mut tuple_ty = String::from("(");
    let mut pat = String::from("(");
    let mut sum_expr = String::new();
    for i in 0..arity {
        if i > 0 {
            tuple_ty.push_str(", ");
            pat.push_str(", ");
            sum_expr.push_str(" + ");
        }
        tuple_ty.push_str("int");
        let _ = write!(pat, "v{i}");
        let _ = write!(sum_expr, "v{i}");
    }
    tuple_ty.push(')');
    pat.push(')');

    format!(
        r#"
local gamma_step(x: int) -> {tuple_ty} {{
  {tree_expr}
}}

local bv_edge(y: int) -> int {{
  lsb = bitAnd(y, -y);
  cleared = bitXor(y, lsb);
  blsr = bitAnd(y, y - 1);
  m1 = (y mod {div});
  m2 = (bitAnd(cleared, 65535) mod 127);
  bitAnd(cleared, 255) + bitAnd(blsr, 255) + m1 + m2
}}

main() -> int {{
  {pat} = gamma_step({seed_in});
  s_tree = {sum_expr};
  e0 = bv_edge(0);
  e1 = bv_edge(1);
  ea = bv_edge({edge_a});
  eb = bv_edge({edge_b});
  e_min = bv_edge(-9223372036854775808);
  e_max = bv_edge(9223372036854775807);
  s_tree + (e0 mod 97) + (e1 mod 97) + (ea mod 97) + (eb mod 97) + (e_min mod 97) + (e_max mod 97)
}}
"#,
        seed_in = (idx as i64) * 13 - 7
    )
}

pub fn run_family_a() -> Result<FamilySummary, Box<dyn std::error::Error>> {
    let mut rng = SeededRng::new(0xA11C_E001_5EED_0001);
    let mut summary = FamilySummary::default();
    for i in 0..24 {
        let tag = format!("fam_a_gamma_fastmod_{i:02}");
        let src = generate_gamma_fastmod_case(i, &mut rng);
        let rep = assert_4way_program(&tag, &src)?;
        if i == 0 || i == 23 {
            let bytes = assert_elf_and_zero_leaks(&tag, &src)?;
            summary.record(bytes);
        } else {
            summary.record(rep.aot_size_bytes);
        }
    }
    Ok(summary)
}
