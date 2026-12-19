//! Family 3 — `BiMap` (`{ k <-> v }`) & `.inv` dense vs sparse lookups.
//!
//! Generates 20 deterministic seeded programs exercising contiguous `0..=k` int
//! domains, sparse int/string/atom bijective maps, `.inv` and `.inv.inv`
//! round-trips, UFCS `.inv` method non-shadowing, and `else #notFound` fallbacks.

use std::error::Error;
use std::fmt::Write;

use super::harness::{
    FamilySummary, SeededRng, assert_4way_program, assert_elf_unique_and_zero_leaks,
};

pub const FAMILY_COUNT: usize = 20;

fn build_bimap_program(idx: usize, rng: &mut SeededRng) -> String {
    let base_val = 10 + rng.gen_range(90);
    let step = 3 + rng.gen_range(11);
    let probe_k = rng.gen_range(8);
    let miss_k = 500 + rng.gen_range(400);
    let ufcs_v = 2 + rng.gen_range(19);
    let v0 = base_val;
    let v1 = base_val + step;
    let v2 = base_val + step * 2;
    let v3 = base_val + step * 3;
    let v4 = base_val + step * 4;
    let s0 = 11 + idx * 7;
    let s1 = 37 + idx * 11;
    let s2 = 73 + idx * 13;

    let mut s = String::with_capacity(1500);
    let _ = writeln!(s, "// Wave 13 Family 3 case {idx}");
    let _ = writeln!(s, "struct BoxInv {{ v: int }}");
    let _ = writeln!(s, "inv(b: BoxInv) -> int = b.v * 7 + {idx};");
    let _ = writeln!(
        s,
        "local DENSE = {{ 0 <-> {v0}, 1 <-> {v1}, 2 <-> {v2}, 3 <-> {v3}, 4 <-> {v4} }};"
    );
    let _ = writeln!(
        s,
        "local SPARSE_ATOM = {{ #kA <-> {s0}, #kB <-> {s1}, #kC <-> {s2} }};"
    );
    let _ = writeln!(
        s,
        "local SPARSE_STR = {{ {s0} <-> \"alpha\", {s1} <-> \"beta\", {s2} <-> \"gamma\" }};"
    );
    let _ = writeln!(s, "main() -> int {{");
    let _ = writeln!(s, "  dyn_k = {probe_k};");
    let _ = writeln!(s, "  f_dense = DENSE[dyn_k] else #notFound -> -1;");
    let _ = writeln!(s, "  r_dense = DENSE.inv[{v2}] else #notFound -> -2;");
    let _ = writeln!(s, "  m_dense = DENSE.inv[{miss_k}] else #notFound -> 99;");
    let _ = writeln!(s, "  rr_dense = DENSE.inv.inv[3] else #notFound -> -3;");
    let _ = writeln!(s, "  a_fwd = SPARSE_ATOM[#kB];");
    let _ = writeln!(
        s,
        "  a_inv = match SPARSE_ATOM.inv[a_fwd] {{ #kA -> 1, #kB -> 2, #kC -> 3 }};"
    );
    let _ = writeln!(s, "  s_fwd = SPARSE_STR[{s1}] else #notFound -> \"miss\";");
    let _ = writeln!(s, "  s_inv = SPARSE_STR.inv[s_fwd] else #notFound -> -4;");
    let _ = writeln!(
        s,
        "  s_miss = SPARSE_STR.inv[\"missing\"] else #notFound -> 17;"
    );
    let _ = writeln!(s, "  ufcs_res = BoxInv(v: {ufcs_v}).inv;");
    let _ = writeln!(
        s,
        "  f_dense + r_dense + m_dense + rr_dense + a_fwd + a_inv + s_inv + s_miss + ufcs_res"
    );
    let _ = writeln!(s, "}}");
    s
}

/// Generates all 20 deterministic Family 3 programs.
pub fn generate_family_3(rng: &mut SeededRng) -> Vec<(String, String)> {
    (0..FAMILY_COUNT)
        .map(|i| (format!("w13_f3_bimap_{i:02}"), build_bimap_program(i, rng)))
        .collect()
}

/// Executes 4-way differential parity + stripped ELF & `ZED_RT_ASSERT_UNIQUE=1` audit.
pub fn run_family_3(rng: &mut SeededRng) -> Result<FamilySummary, Box<dyn Error>> {
    let mut summary = FamilySummary::default();
    for (idx, (tag, src)) in generate_family_3(rng).iter().enumerate() {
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
