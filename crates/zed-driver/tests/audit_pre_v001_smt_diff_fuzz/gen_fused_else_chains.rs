//! Family B (24 seeded programs): Guarded `FusedElse` (`shr`/`shl` with
//! `s in {-1, 0, 1, 63, 64, 65}`, checked `add`/`sub` overflow near `i64::MAX`/`i64::MIN`)
//! and straight-line `FlatI64`/`FlatF64` chains with aliasing / CoW `Dup` interleaved.

use super::prng::{FamilySummary, SeededRng, assert_4way_program, assert_elf_and_zero_leaks};

const SHIFTS: [i64; 6] = [-1, 0, 1, 63, 64, 65];
const OVF_BASES: [i64; 6] = [
    9_223_372_036_854_775_807,
    9_223_372_036_854_775_806,
    -9_223_372_036_854_775_808,
    -9_223_372_036_854_775_807,
    0,
    2,
];

fn cow_chain_body(dup_mid: bool) -> &'static str {
    if dup_mid {
        r#"  b1 = buf.set(0, bitAnd(v, 255)) else #outOfBounds -> buf;
  b2 = b1.set(1, bitAnd(shr(v, 8), 255)) else #outOfBounds -> b1;
  b3 = b2.set(2, bitAnd(shr(v, 16), 255)) else #outOfBounds -> b2;
  snap = (b1[1] else #outOfBounds -> 0) + (b1[2] else #outOfBounds -> 0);
  live = (b3[0] else #outOfBounds -> 0) + (b3[1] else #outOfBounds -> 0)
    + (b3[2] else #outOfBounds -> 0);
  snap * 17 + live"#
    } else {
        r#"  b1 = buf.set(0, bitAnd(v, 255)) else #outOfBounds -> buf;
  b2 = b1.set(1, bitAnd(shr(v, 8), 255)) else #outOfBounds -> b1;
  b3 = b2.set(2, bitAnd(shr(v, 16), 255)) else #outOfBounds -> b2;
  b4 = b3.set(3, bitAnd(shr(v, 24), 255)) else #outOfBounds -> b3;
  orig = (buf[0] else #outOfBounds -> 0) + (buf[3] else #outOfBounds -> 0);
  upd = (b4[0] else #outOfBounds -> 0) + (b4[3] else #outOfBounds -> 0);
  orig * 13 + upd"#
    }
}

fn generate_fused_else_chain_case(idx: usize, rng: &mut SeededRng) -> String {
    let sh_a = SHIFTS[idx % SHIFTS.len()];
    let sh_b = SHIFTS[(idx + 2) % SHIFTS.len()];
    let base_a = OVF_BASES[idx % OVF_BASES.len()];
    let base_b = OVF_BASES[(idx + 3) % OVF_BASES.len()];
    let val_seed = (rng.next_u64() & 0x7FFF_FFFF) as i64;
    let f_seed = ((idx % 11) as f64) + 0.5;
    let cow_check = cow_chain_body(idx.is_multiple_of(2));

    format!(
        r#"
local safe_shr_byte(v: int, sh: int) -> int {{
  if sh < 0 {{ 0 }} else {{ bitAnd(shr(v, sh), 255) }}
}}

local safe_shl_byte(v: int, sh: int) -> int {{
  if sh < 0 {{ 0 }} else {{ bitAnd(shl(v, sh), 255) }}
}}

local fused_edges(b0: [int], big_a: int, big_b: int, v: int, sa: int, sb: int) -> [int] {{
  b1 = b0.set(big_a + 1, 71) else #outOfBounds -> b0;
  b2 = b1.set(big_b - 1, 83) else #outOfBounds -> b1;
  b3 = b2.set(0, safe_shr_byte(v, sa)) else #outOfBounds -> b2;
  b4 = b3.set(1, safe_shl_byte(v, sb)) else #outOfBounds -> b3;
  b5 = b4.set(2, bitAnd(shr(v, 63), 255)) else #outOfBounds -> b4;
  b6 = b5.set(3, bitAnd(shl(v, 64), 255)) else #outOfBounds -> b5;
  b6.set(4, bitAnd(shr(v, 65), 255)) else #outOfBounds -> b6
}}

local flat_f64_chain(a0: [f64], s: f64) -> f64 {{
  a1 = a0.set(0, s + 1.25) else #outOfBounds -> a0;
  a2 = a1.set(1, s * 2.0) else #outOfBounds -> a1;
  a3 = a2.set(2, s - 0.5) else #outOfBounds -> a2;
  a4 = a3.set(3, s + 3.75) else #outOfBounds -> a3;
  old1 = a1[1] else #outOfBounds -> 0.0;
  n0 = a4[0] else #outOfBounds -> 0.0;
  n1 = a4[1] else #outOfBounds -> 0.0;
  n2 = a4[2] else #outOfBounds -> 0.0;
  n3 = a4[3] else #outOfBounds -> 0.0;
  old1 + n0 + n1 + n2 + n3
}}

local cow_chain(buf: [int], v: int) -> int {{
{cow_check}
}}

main() -> (int, f64) {{
  v = {val_seed};
  b = fused_edges([10, 20, 30, 40, 50, 60], {base_a}, {base_b}, v, {sh_a}, {sh_b});
  s = (b[0] else #outOfBounds -> 0) + (b[1] else #outOfBounds -> 0)
    + (b[2] else #outOfBounds -> 0) + (b[3] else #outOfBounds -> 0)
    + (b[4] else #outOfBounds -> 0) + (b[5] else #outOfBounds -> 0);
  c = cow_chain([3, 5, 7, 11, 13], v);
  f = flat_f64_chain([0.25, 0.5, 0.75, 1.0], {f_seed:.1});
  (s + c, f)
}}
"#
    )
}

pub fn run_family_b() -> Result<FamilySummary, Box<dyn std::error::Error>> {
    let mut rng = SeededRng::new(0xB22D_F002_5EED_0002);
    let mut summary = FamilySummary::default();
    for i in 0..24 {
        let tag = format!("fam_b_fused_else_{i:02}");
        let src = generate_fused_else_chain_case(i, &mut rng);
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
