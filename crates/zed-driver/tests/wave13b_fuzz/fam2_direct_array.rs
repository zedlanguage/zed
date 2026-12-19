//! Family 2 — Direct-array `ArrayPush` `flatMap` & `first`/`last`/`fold`.
//!
//! Generates 20 deterministic seeded programs exercising nested `flatMap`
//! producing empty, singleton, and multi-element sub-arrays, aliased (`RC > 1`)
//! vs unique (`RC == 1`) receivers, `.first`/`.last`, and bounds-checked `.set`.

use std::error::Error;
use std::fmt::Write;

use super::harness::{
    FamilySummary, SeededRng, assert_4way_program, assert_elf_unique_and_zero_leaks,
};

pub const FAMILY_COUNT: usize = 20;

fn build_direct_array_program(idx: usize, rng: &mut SeededRng) -> String {
    let n = [0, 1, 2, 3, 5, 8, 12, 16][rng.gen_range(8)];
    let stride = 2 + rng.gen_range(5);
    let offset = 1 + rng.gen_range(13);
    let upd_idx = rng.gen_range(n + 3);
    let alias_mode = idx % 2 == 0;

    let mut s = String::with_capacity(1400);
    let _ = writeln!(
        s,
        "// Wave 13 Family 2 case {idx} (n={n}, alias={alias_mode})"
    );
    let _ = writeln!(s, "local expand_one(x: int) -> [int] =");
    let _ = writeln!(s, "  if (x mod 3) == 0 {{ [] }}");
    let _ = writeln!(s, "  else if (x mod 3) == 1 {{ [x + {offset}] }}");
    let _ = writeln!(s, "  else {{ [x, x * {stride}, x + 2] }};");
    let _ = writeln!(s, "main() -> int {{");
    let _ = writeln!(s, "  seed_arr: [int] = loop i {{");
    let _ = writeln!(s, "    initial .xs: [int] = [];");
    let _ = writeln!(s, "    while i < {n};");
    let _ = writeln!(s, "    xs' = xs.push(i + {idx});");
    let _ = writeln!(s, "  }}.xs;");
    if alias_mode {
        let _ = writeln!(s, "  snap = seed_arr;");
        let _ = writeln!(s, "  ep: [int] = [];");
        let _ = writeln!(
            s,
            "  mutated = seed_arr.set({upd_idx}, 777) else #outOfBounds -> ep;"
        );
        let _ = writeln!(s, "  flat_a = snap.flatMap(x -> expand_one(x));");
        let _ = writeln!(
            s,
            "  flat_b = mutated.flatMap(x -> if x > 100 {{ [x, 1] }} else {{ expand_one(x) }});"
        );
        let _ = writeln!(s, "  fa = flat_a.first else #none -> -3;");
        let _ = writeln!(s, "  la = flat_a.last else #none -> -5;");
        let _ = writeln!(s, "  fb = flat_b.first else #none -> -7;");
        let _ = writeln!(s, "  lb = flat_b.last else #none -> -11;");
        let _ = writeln!(s, "  sa = flat_a.fold(0, (a, v) -> (a + v) mod 1000003);");
        let _ = writeln!(s, "  sb = flat_b.fold(0, (a, v) -> (a + v) mod 1000003);");
        let _ = writeln!(s, "  sa + sb + fa + la + fb + lb + snap.len");
    } else {
        let _ = writeln!(s, "  nested = seed_arr.flatMap(x -> expand_one(x))");
        let _ = writeln!(
            s,
            "    .flatMap(y -> if (y mod 2) == 0 {{ [y] }} else {{ [y, y + 1] }});"
        );
        let _ = writeln!(s, "  ep: [int] = [];");
        let _ = writeln!(
            s,
            "  patched = nested.set({upd_idx}, 991) else #outOfBounds -> ep;"
        );
        let _ = writeln!(s, "  f0 = patched.first else #none -> -13;");
        let _ = writeln!(s, "  l0 = patched.last else #none -> -17;");
        let _ = writeln!(
            s,
            "  tot = patched.fold({offset}, (acc, v) -> (acc * 3 + v) mod 1000003);"
        );
        let _ = writeln!(s, "  tot + f0 + l0 + patched.len");
    }
    let _ = writeln!(s, "}}");
    s
}

/// Generates all 20 deterministic Family 2 programs.
pub fn generate_family_2(rng: &mut SeededRng) -> Vec<(String, String)> {
    (0..FAMILY_COUNT)
        .map(|i| {
            (
                format!("w13_f2_array_{i:02}"),
                build_direct_array_program(i, rng),
            )
        })
        .collect()
}

/// Executes 4-way differential parity + stripped ELF & `ZED_RT_ASSERT_UNIQUE=1` audit.
pub fn run_family_2(rng: &mut SeededRng) -> Result<FamilySummary, Box<dyn Error>> {
    let mut summary = FamilySummary::default();
    for (idx, (tag, src)) in generate_family_2(rng).iter().enumerate() {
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
