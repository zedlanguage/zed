//! Families 3 & 4 (40 programs):
//! - Family 3 (`bv_peephole` + `int_interval_prop`): Negative vs non-negative `x mod 2^k`,
//!   `x div 2^k`, mask chains `bitAnd(bitAnd(x, m1), m2)`, shift chains, and signed/unsigned
//!   boundary crosses.
//! - Family 4 (`theta_licm`): Loop-Invariant Code Motion on `0`-trip and guarded loops
//!   with division/indexing inside loops that execute `0` times (must NOT trap!) vs `>= 1` times.

use super::prng::{FuzzProgram, SeedRng, fmt_int_arr};

/// Family 3 (20 programs): Bitwise & interval strength reduction.
pub fn generate_bv_peephole_interval_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w14_f3_bv_interval_{idx:02}");
        let source = match idx % 4 {
            0 => build_neg_vs_nonneg_pow2_div_mod(rng),
            1 => build_mask_and_shift_chains(rng),
            2 => build_interval_narrowing_signed_cross(rng),
            _ => build_loop_bv_strength_reduction(rng),
        };
        out.push(FuzzProgram {
            tag,
            family: "fam3_bv_peephole_interval",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

/// Family 4 (20 programs): `theta_licm` on 0-trip and guarded loops.
pub fn generate_theta_licm_zero_trip_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w14_f4_theta_licm_0trip_{idx:02}");
        let source = match idx % 4 {
            0 => build_zero_trip_div_zero_licm(rng),
            1 => build_zero_trip_oob_index_licm(rng),
            2 => build_guarded_branch_licm_inside_theta(rng),
            _ => build_zero_vs_nonzero_dual_licm(rng),
        };
        out.push(FuzzProgram {
            tag,
            family: "fam4_theta_licm_zero_trip",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn build_neg_vs_nonneg_pow2_div_mod(rng: &mut SeedRng) -> String {
    let k = *rng.pick(&[2_i64, 4, 8, 16, 32, 64]);
    let pos = rng.range_i64(1, 500);
    let neg = -rng.range_i64(1, 500);
    format!(
        r#"main() -> int {{
  p_div = {pos} div {k};
  p_mod = {pos} mod {k};
  n_div = ({neg}) div {k};
  n_mod = ({neg}) mod {k};
  p_and = bitAnd({pos}, {k} - 1);
  n_and = bitAnd({neg}, {k} - 1);
  ok_pos = if p_mod == p_and then 1 else 0;
  ok_id = if n_div * {k} + n_mod == ({neg}) then 1 else 0;
  ok_pos * 10000 + ok_id * 1000 + p_div + n_div + p_mod + n_mod + n_and
}}
"#
    )
}

fn build_mask_and_shift_chains(rng: &mut SeedRng) -> String {
    let x = rng.range_i64(-10000, 10000);
    let m1 = *rng.pick(&[255_i64, 1023, 4095, 65535]);
    let m2 = *rng.pick(&[15_i64, 63, 127, 255]);
    let s1 = rng.range_i64(1, 4);
    let s2 = rng.range_i64(1, 4);
    format!(
        r#"main() -> int {{
  x = {x};
  c1 = bitAnd(bitAnd(x, {m1}), {m2});
  c2 = bitAnd(x, bitAnd({m1}, {m2}));
  sh = shr(shl(bitAnd(x, 1023), {s1}), {s2});
  xo = bitXor(bitXor(c1, {m2}), {m2});
  or_id = bitOr(c1, c1);
  ok = if c1 == c2 && xo == c1 && or_id == c1 then 1 else 0;
  ok * 10000 + c1 + sh
}}
"#
    )
}

fn build_interval_narrowing_signed_cross(rng: &mut SeedRng) -> String {
    let lo = rng.range_i64(-16, -2);
    let hi = rng.range_i64(2, 16);
    format!(
        r#"eval_cross(x: int) -> int {{
  d = x div 8;
  m = x mod 8;
  b = bitAnd(x, 7);
  d * 10 + m + b
}}

main() -> int {{
  loop {{
    initial i = {lo};
    initial .acc = 0;
    while i <= {hi};
    acc' = acc + eval_cross(i);
    i' = i + 1;
  }}.acc
}}
"#
    )
}

fn build_loop_bv_strength_reduction(rng: &mut SeedRng) -> String {
    let n = rng.range_usize(10, 26);
    let mask = *rng.pick(&[7_i64, 15, 31]);
    format!(
        r#"main() -> int {{
  loop i {{
    initial .acc = 0;
    while i < {n};
    signed = i - 8;
    q = signed div 4;
    r = signed mod 4;
    m = bitAnd(bitAnd(i * 3 + 5, 255), {mask});
    acc' = acc + q + r + m + shl(1, bitAnd(i, 7));
  }}.acc
}}
"#
    )
}

fn build_zero_trip_div_zero_licm(rng: &mut SeedRng) -> String {
    let init_acc = rng.range_i64(10, 99);
    let num = rng.range_i64(50, 200);
    format!(
        r#"zero_trip_div(n: int, denom: int) -> int | #divByZero {{
  loop i {{
    initial .acc = {init_acc};
    while i < n;
    q = {num} div denom;
    acc' = acc + q + i;
  }}.acc
}}

main() -> int {{
  r0 = zero_trip_div(0, 0) else #divByZero -> -1;
  r1 = zero_trip_div(3, 5) else #divByZero -> -2;
  r2 = zero_trip_div(2, 0) else #divByZero -> -3;
  r0 * 100 + r1 + r2
}}
"#
    )
}

fn build_zero_trip_oob_index_licm(rng: &mut SeedRng) -> String {
    let arr = fmt_int_arr(&rng.int_vec(4, 3, 25));
    let oob_idx = rng.range_i64(8, 20);
    format!(
        r#"zero_trip_idx(xs: [int], n: int, idx: int) -> int | #outOfBounds {{
  loop i {{
    initial .acc = 7;
    while i < n;
    v = xs[idx];
    acc' = acc + v + i;
  }}.acc
}}

main() -> int {{
  xs = {arr};
  a0 = zero_trip_idx(xs, 0, {oob_idx}) else #outOfBounds -> -11;
  a1 = zero_trip_idx(xs, 3, 1) else #outOfBounds -> -22;
  a2 = zero_trip_idx(xs, 2, {oob_idx}) else #outOfBounds -> -33;
  a0 * 100 + a1 + a2
}}
"#
    )
}

fn build_guarded_branch_licm_inside_theta(rng: &mut SeedRng) -> String {
    let n = rng.range_usize(4, 10);
    let base = rng.range_i64(20, 80);
    format!(
        r#"guarded_loop(n: int, flag: bool, d: int) -> int | #divByZero {{
  loop i {{
    initial .acc = 1;
    while i < n;
    step = if flag then ({base} div d) else i;
    acc' = acc + step;
  }}.acc
}}

main() -> int {{
  g0 = guarded_loop({n}, false, 0) else #divByZero -> -50;
  g1 = guarded_loop({n}, true, 4) else #divByZero -> -60;
  g2 = guarded_loop({n}, true, 0) else #divByZero -> -70;
  g0 * 10 + g1 + g2
}}
"#
    )
}

fn build_zero_vs_nonzero_dual_licm(rng: &mut SeedRng) -> String {
    let k = rng.range_i64(2, 9);
    let n = rng.range_usize(3, 8);
    format!(
        r#"dual_licm(n: int, d: int, xs: [int]) -> int {{
  loop i {{
    initial .acc = 0;
    while i < n;
    inv_q = (100 * {k}) div d else #divByZero -> -9;
    inv_e = xs[0] else #outOfBounds -> -4;
    acc' = acc + inv_q + inv_e + i;
  }}.acc
}}

main() -> int {{
  a = dual_licm(0, 0, []);
  b = dual_licm({n}, {k}, [12, 24]);
  c = dual_licm({n}, 0, []);
  a * 1000 + b + c
}}
"#
    )
}
