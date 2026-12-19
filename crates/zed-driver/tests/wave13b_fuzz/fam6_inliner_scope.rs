//! Family 6 — Bounded inliner, mutual/deep call graphs & `ScopeStack` shadowing.
//!
//! Generates 20 deterministic seeded programs exercising deeply nested lexical
//! blocks with shadowed bindings, diamond call graphs, and bounded recursive /
//! non-recursive mixes testing inliner growth caps and `O(1)` `ScopeStack` undo.

use std::error::Error;
use std::fmt::Write;

use super::harness::{
    FamilySummary, SeededRng, assert_4way_program, assert_elf_unique_and_zero_leaks,
};

pub const FAMILY_COUNT: usize = 20;

fn build_inliner_scope_program(idx: usize, rng: &mut SeededRng) -> String {
    let depth = 3 + rng.gen_range(5);
    let a0 = 2 + rng.gen_range(13);
    let b0 = 3 + rng.gen_range(17);
    let rec_n = 3 + rng.gen_range(7);

    let mut s = String::with_capacity(1800);
    let _ = writeln!(
        s,
        "// Wave 13 Family 6 case {idx} (depth={depth}, rec_n={rec_n})"
    );
    let _ = writeln!(
        s,
        "local leaf(x: int, y: int) -> int = ((x * 5 + y * 3 + {idx}) mod 997) + 1;"
    );
    let _ = writeln!(
        s,
        "local branch_l(x: int) -> int = leaf(x + {a0}, x * 2) + leaf(x, {b0});"
    );
    let _ = writeln!(
        s,
        "local branch_r(x: int) -> int = leaf(x * 3, x + {b0}) - leaf({a0}, x);"
    );
    let _ = writeln!(
        s,
        "local diamond(x: int) -> int = branch_l(x) + branch_r(x + 1);"
    );
    let _ = writeln!(s, "local rec_even(n: int, acc: int) -> int =");
    let _ = writeln!(
        s,
        "  if n <= 0 {{ acc }} else {{ rec_odd(n - 1, (acc + diamond(n)) mod 1000003) }};"
    );
    let _ = writeln!(s, "local rec_odd(n: int, acc: int) -> int =");
    let _ = writeln!(
        s,
        "  if n <= 0 {{ acc + 1 }} else {{ rec_even(n - 1, (acc + branch_l(n)) mod 1000003) }};"
    );
    let _ = writeln!(s, "main() -> int {{");
    let _ = writeln!(s, "  x = {a0};");
    let _ = writeln!(s, "  y = {b0};");
    let _ = writeln!(s, "  inner = {{");
    for d in 0..depth {
        let _ = writeln!(s, "    v_{d} = {{");
        let _ = writeln!(s, "      x = x + {d} + 1;");
        let _ = writeln!(s, "      y = diamond(x + y) mod 997;");
        let _ = writeln!(s, "      x + y");
        let _ = writeln!(s, "    }};");
    }
    let sum_expr: Vec<String> = (0..depth).map(|d| format!("v_{d}")).collect();
    let _ = writeln!(s, "    {}", sum_expr.join(" + "));
    let _ = writeln!(s, "  }};");
    let _ = writeln!(
        s,
        "  // Outer x and y must remain untouched after shadowed blocks"
    );
    let _ = writeln!(
        s,
        "  outer_check = x * 100 + y + rec_even({rec_n}, inner mod 997);"
    );
    let _ = writeln!(s, "  outer_check + diamond(x + y)");
    let _ = writeln!(s, "}}");
    s
}

/// Generates all 20 deterministic Family 6 programs.
pub fn generate_family_6(rng: &mut SeededRng) -> Vec<(String, String)> {
    (0..FAMILY_COUNT)
        .map(|i| {
            (
                format!("w13_f6_inline_{i:02}"),
                build_inliner_scope_program(i, rng),
            )
        })
        .collect()
}

/// Executes 4-way differential parity + stripped ELF & `ZED_RT_ASSERT_UNIQUE=1` audit.
pub fn run_family_6(rng: &mut SeededRng) -> Result<FamilySummary, Box<dyn Error>> {
    let mut summary = FamilySummary::default();
    for (idx, (tag, src)) in generate_family_6(rng).iter().enumerate() {
        let rep = assert_4way_program(tag, src)?;
        let elf = if idx % 4 == 0 {
            assert_elf_unique_and_zero_leaks(tag, src)?
        } else {
            rep.aot_size_bytes
        };
        summary.record(elf);
    }
    Ok(summary)
}
