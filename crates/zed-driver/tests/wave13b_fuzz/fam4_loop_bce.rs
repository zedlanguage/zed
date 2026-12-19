//! Family 4 — Loop bounds elimination (`while i < arr.len`) & index arithmetic.
//!
//! Generates 20 deterministic seeded programs exercising ascending/descending
//! loops, stride-`k` loops, dynamic mutation of `arr` inside the loop (where
//! bounds checks MUST NOT be falsely elided), off-by-one `i <= arr.len`, and
//! negative start indices.

use std::error::Error;
use std::fmt::Write;

use super::harness::{
    FamilySummary, SeededRng, assert_4way_program, assert_elf_unique_and_zero_leaks,
};

pub const FAMILY_COUNT: usize = 20;

fn emit_bce_body(s: &mut String, variant: usize, n: usize, stride: usize, neg_start: usize) {
    match variant {
        0 => {
            let _ = writeln!(s, "  sum_up = loop {{");
            let _ = writeln!(s, "    initial i = 0;");
            let _ = writeln!(s, "    initial .acc = 0;");
            let _ = writeln!(s, "    while i < arr.len;");
            let _ = writeln!(s, "    v = arr[i] else #outOfBounds -> -1000;");
            let _ = writeln!(s, "    acc' = acc + v;");
            let _ = writeln!(s, "    i' = i + {stride};");
            let _ = writeln!(s, "  }}.acc;");
            let _ = writeln!(s, "  sum_dn = loop {{");
            let _ = writeln!(s, "    initial i = arr.len - 1;");
            let _ = writeln!(s, "    initial .acc = 0;");
            let _ = writeln!(s, "    while i >= 0;");
            let _ = writeln!(s, "    v = arr[i] else #outOfBounds -> -2000;");
            let _ = writeln!(s, "    acc' = acc + v * 2;");
            let _ = writeln!(s, "    i' = i - 1;");
            let _ = writeln!(s, "  }}.acc;");
            let _ = writeln!(s, "  sum_up + sum_dn");
        }
        1 => {
            let _ = writeln!(s, "  mut_sum = loop {{");
            let _ = writeln!(s, "    initial i = 0;");
            let _ = writeln!(s, "    initial cur = arr;");
            let _ = writeln!(s, "    initial .acc = 0;");
            let _ = writeln!(s, "    while i < {n};");
            let _ = writeln!(s, "    v = cur[i] else #outOfBounds -> 77;");
            let _ = writeln!(s, "    acc' = acc + v;");
            let _ = writeln!(
                s,
                "    cur' = match cur.pop() {{ #empty -> [], (rest, _) -> rest }};"
            );
            let _ = writeln!(s, "    i' = i + 1;");
            let _ = writeln!(s, "  }}.acc;");
            let _ = writeln!(s, "  mut_sum");
        }
        2 => {
            let _ = writeln!(s, "  obo = loop {{");
            let _ = writeln!(s, "    initial i = 0;");
            let _ = writeln!(s, "    initial .acc = 0;");
            let _ = writeln!(s, "    while i <= arr.len;");
            let _ = writeln!(s, "    v = arr[i] else #outOfBounds -> 503;");
            let _ = writeln!(s, "    acc' = acc + v;");
            let _ = writeln!(s, "    i' = i + 1;");
            let _ = writeln!(s, "  }}.acc;");
            let _ = writeln!(s, "  obo");
        }
        _ => {
            let _ = writeln!(s, "  neg_scan = loop {{");
            let _ = writeln!(s, "    initial i = -{neg_start};");
            let _ = writeln!(s, "    initial .acc = 0;");
            let _ = writeln!(s, "    while i < arr.len;");
            let _ = writeln!(s, "    v = arr[i] else #outOfBounds -> 31;");
            let _ = writeln!(s, "    acc' = acc + v;");
            let _ = writeln!(s, "    i' = i + 1;");
            let _ = writeln!(s, "  }}.acc;");
            let _ = writeln!(s, "  neg_scan");
        }
    }
}

fn build_loop_bce_program(idx: usize, rng: &mut SeededRng) -> String {
    let n = [0, 1, 2, 5, 9, 14, 21][rng.gen_range(7)];
    let stride = 1 + rng.gen_range(4);
    let neg_start = 1 + rng.gen_range(4);
    let variant = idx % 4;

    let mut s = String::with_capacity(1400);
    let _ = writeln!(
        s,
        "// Wave 13 Family 4 case {idx} (n={n}, stride={stride}, variant={variant})"
    );
    let _ = writeln!(s, "main() -> int {{");
    let _ = writeln!(s, "  arr: [int] = loop i {{");
    let _ = writeln!(s, "    initial .xs: [int] = [];");
    let _ = writeln!(s, "    while i < {n};");
    let _ = writeln!(s, "    xs' = xs.push(i * 3 + {idx} + 1);");
    let _ = writeln!(s, "  }}.xs;");
    emit_bce_body(&mut s, variant, n, stride, neg_start);
    let _ = writeln!(s, "}}");
    s
}

/// Generates all 20 deterministic Family 4 programs.
pub fn generate_family_4(rng: &mut SeededRng) -> Vec<(String, String)> {
    (0..FAMILY_COUNT)
        .map(|i| (format!("w13_f4_bce_{i:02}"), build_loop_bce_program(i, rng)))
        .collect()
}

/// Executes 4-way differential parity + stripped ELF & `ZED_RT_ASSERT_UNIQUE=1` audit.
pub fn run_family_4(rng: &mut SeededRng) -> Result<FamilySummary, Box<dyn Error>> {
    let mut summary = FamilySummary::default();
    for (idx, (tag, src)) in generate_family_4(rng).iter().enumerate() {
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
