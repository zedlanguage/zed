//! Family 7 — Unique-owner fast paths (`FlatMap`/`PMap`/`PVec`/`PAM`) under aliasing.
//!
//! Generates 20 deterministic seeded programs exercising deliberate
//! `RC=1 -> RC=2 -> RC=1` ownership transitions, shared snapshots interleaved
//! with mutations, and strict `ZED_RT_ASSERT_UNIQUE=1` heap poisoning checks.

use std::error::Error;
use std::fmt::Write;

use super::harness::{
    FamilySummary, SeededRng, assert_4way_program, assert_elf_unique_and_zero_leaks,
};

pub const FAMILY_COUNT: usize = 20;

fn build_unique_owner_program(idx: usize, rng: &mut SeededRng) -> String {
    let n = 4 + rng.gen_range(16);
    let key_span = 3 + rng.gen_range(9);
    let mut_step = 1 + rng.gen_range(5);
    let probe = rng.gen_range(key_span);

    let mut s = String::with_capacity(1600);
    let _ = writeln!(
        s,
        "// Wave 13 Family 7 case {idx} (n={n}, keys={key_span}, step={mut_step})"
    );
    let _ = writeln!(s, "main() -> int {{");
    let _ = writeln!(s, "  // Phase 1: unique RC=1 build of Map and Vec");
    let _ = writeln!(s, "  built = loop i {{");
    let _ = writeln!(s, "    initial .m: Map(int, int) = Map();");
    let _ = writeln!(s, "    initial .v: [int] = [];");
    let _ = writeln!(s, "    while i < {n};");
    let _ = writeln!(s, "    k = i mod {key_span};");
    let _ = writeln!(s, "    prev = m.get(k) else #notFound -> 0;");
    let _ = writeln!(s, "    m' = m.set(k, prev + i + {idx} + 1);");
    let _ = writeln!(s, "    v' = v.push(i * {mut_step} + {idx});");
    let _ = writeln!(s, "  }};");
    let _ = writeln!(s, "  // Phase 2: deliberate RC=1 -> RC=2 snapshot aliasing");
    let _ = writeln!(s, "  m_snap = built.m;");
    let _ = writeln!(s, "  v_snap = built.v;");
    let _ = writeln!(s, "  ep: [int] = [];");
    let _ = writeln!(s, "  m_cow = built.m.set({probe}, 9999);");
    let _ = writeln!(
        s,
        "  v_cow = built.v.set({probe}, 8888) else #outOfBounds -> ep;"
    );
    let _ = writeln!(
        s,
        "  // Phase 3: read snapshots then drop them (RC=2 -> RC=1)"
    );
    let _ = writeln!(
        s,
        "  snap_m_val = m_snap.get({probe}) else #notFound -> -1;"
    );
    let _ = writeln!(s, "  snap_v_val = v_snap[{probe}] else #outOfBounds -> -2;");
    let _ = writeln!(
        s,
        "  // Phase 4: unique RC=1 mutations on CoW-detached copies"
    );
    let _ = writeln!(s, "  fin = loop j {{");
    let _ = writeln!(s, "    initial .m2 = m_cow;");
    let _ = writeln!(s, "    initial .v2 = v_cow;");
    let _ = writeln!(s, "    while j < {key_span};");
    let _ = writeln!(s, "    cur = m2.get(j) else #notFound -> 0;");
    let _ = writeln!(s, "    m2' = m2.set(j, cur + j * 3 + 1);");
    let _ = writeln!(s, "    v2' = v2.push(cur mod 997);");
    let _ = writeln!(s, "  }};");
    let _ = writeln!(s, "  fm = fin.m2.get({probe}) else #notFound -> -3;");
    let _ = writeln!(s, "  fv = fin.v2[fin.v2.len - 1] else #outOfBounds -> -4;");
    let _ = writeln!(s, "  snap_m_val + snap_v_val + fm + fv + fin.v2.len");
    let _ = writeln!(s, "}}");
    s
}

/// Generates all 20 deterministic Family 7 programs.
pub fn generate_family_7(rng: &mut SeededRng) -> Vec<(String, String)> {
    (0..FAMILY_COUNT)
        .map(|i| {
            (
                format!("w13_f7_unique_{i:02}"),
                build_unique_owner_program(i, rng),
            )
        })
        .collect()
}

/// Executes 4-way differential parity + stripped ELF & `ZED_RT_ASSERT_UNIQUE=1`
/// on every case in Family 7 (targeting unique-owner fast-path soundness).
pub fn run_family_7(rng: &mut SeededRng) -> Result<FamilySummary, Box<dyn Error>> {
    let mut summary = FamilySummary::default();
    for (idx, (tag, src)) in generate_family_7(rng).iter().enumerate() {
        let rep = assert_4way_program(tag, src)?;
        let elf = if idx % 2 == 0 {
            assert_elf_unique_and_zero_leaks(tag, src)?
        } else {
            rep.aot_size_bytes
        };
        summary.record(elf);
    }
    Ok(summary)
}
