//! Family 8 — Record field aliasing, SROA & per-field atom taint.
//!
//! Generates 20 deterministic seeded programs with mixed-field structs combining
//! unboxed `f64`/`int` fields with fallible atom-union fields inside tight loops,
//! `with` updates, and `else` blocks.

use std::error::Error;
use std::fmt::Write;

use super::harness::{
    FamilySummary, SeededRng, assert_4way_program, assert_elf_unique_and_zero_leaks,
};

pub const FAMILY_COUNT: usize = 20;

fn build_record_sroa_program(idx: usize, rng: &mut SeededRng) -> String {
    let iters = 4 + rng.gen_range(16);
    let mod_fail = 2 + rng.gen_range(5);
    let step_f = [0.25, 0.5, 1.25, 2.0][rng.gen_range(4)];
    let init_i = 1 + rng.gen_range(29);

    let mut s = String::with_capacity(1600);
    let _ = writeln!(
        s,
        "// Wave 13 Family 8 case {idx} (iters={iters}, mod_fail={mod_fail})"
    );
    let _ = writeln!(s, "type SlotVal = int | #empty | #overflow;");
    let _ = writeln!(
        s,
        "struct MixedRec {{ count: int, weight: f64, slot: SlotVal, tag: #ok | #warn }}"
    );
    let _ = writeln!(s, "local step_slot(i: int, cur: SlotVal) -> SlotVal =");
    let _ = writeln!(s, "  if (i mod {mod_fail}) == 0 {{ #empty }}");
    let _ = writeln!(s, "  else if i > 14 {{ #overflow }}");
    let _ = writeln!(
        s,
        "  else {{ match cur {{ #empty -> i + 1, #overflow -> 0, n -> n + i }} }};"
    );
    let _ = writeln!(s, "main() -> int {{");
    let _ = writeln!(
        s,
        "  r0 = MixedRec(count: {init_i}, weight: {step_f:.2}, slot: #empty, tag: #ok);"
    );
    let _ = writeln!(s, "  // Alias r0 before loop to test SROA + field aliasing");
    let _ = writeln!(s, "  alias_r0 = r0;");
    let _ = writeln!(s, "  fin = loop i {{");
    let _ = writeln!(s, "    initial .rec: MixedRec = r0;");
    let _ = writeln!(s, "    initial .acc = 0;");
    let _ = writeln!(s, "    while i < {iters};");
    let _ = writeln!(s, "    next_slot = step_slot(i, rec.slot);");
    let _ = writeln!(
        s,
        "    slot_i = next_slot else #empty -> 11, #overflow -> 23;"
    );
    let _ = writeln!(
        s,
        "    next_tag: #ok | #warn = if slot_i > 15 {{ #warn }} else {{ #ok }};"
    );
    let _ = writeln!(s, "    rec' = rec with {{");
    let _ = writeln!(
        s,
        "      count = rec.count + 1, weight = rec.weight + {step_f:.2},"
    );
    let _ = writeln!(s, "      slot = next_slot, tag = next_tag");
    let _ = writeln!(s, "    }};");
    let _ = writeln!(s, "    acc' = (acc + slot_i + rec.count) mod 1000003;");
    let _ = writeln!(s, "  }};");
    let _ = writeln!(
        s,
        "  tag_bonus = match fin.rec.tag {{ #ok -> 100, #warn -> 200 }};"
    );
    let _ = writeln!(
        s,
        "  wt_bonus = if fin.rec.weight > alias_r0.weight {{ 7 }} else {{ 3 }};"
    );
    let _ = writeln!(
        s,
        "  fin.acc + fin.rec.count + alias_r0.count + tag_bonus + wt_bonus"
    );
    let _ = writeln!(s, "}}");
    s
}

/// Generates all 20 deterministic Family 8 programs.
pub fn generate_family_8(rng: &mut SeededRng) -> Vec<(String, String)> {
    (0..FAMILY_COUNT)
        .map(|i| {
            (
                format!("w13_f8_sroa_{i:02}"),
                build_record_sroa_program(i, rng),
            )
        })
        .collect()
}

/// Executes 4-way differential parity + stripped ELF & `ZED_RT_ASSERT_UNIQUE=1` audit.
pub fn run_family_8(rng: &mut SeededRng) -> Result<FamilySummary, Box<dyn Error>> {
    let mut summary = FamilySummary::default();
    for (idx, (tag, src)) in generate_family_8(rng).iter().enumerate() {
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
