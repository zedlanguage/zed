//! Families 1 & 2 (40 programs):
//! - Family 1 (`ssa_prim_int_fast`): `i64::MIN`/`i64::MAX` boundary arithmetic, shifts by
//!   `0, 1, 62, 63, >= 64`, negative dividends/modulos, and `#divByZero` preservation.
//! - Family 2 (`cse_record_len`): Interleaved reads and in-place mutations (`arr.set`,
//!   `arr.push`, `rec with { ... }`) inside loops and branches proving CSE never serves
//!   a stale field or stale `.len`.

use super::prng::{FuzzProgram, SeedRng, fmt_int_arr};

/// Family 1 (20 programs): `i64` overflow elision & shift edge cases.
pub fn generate_i64_overflow_shift_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w14_f1_i64_ovf_shift_{idx:02}");
        let source = match idx % 4 {
            0 => build_i64_minmax_boundary_prog(rng),
            1 => build_shift_edge_cases_prog(rng),
            2 => build_neg_div_mod_and_divzero_prog(rng),
            _ => build_loop_i64_promotion_guard_prog(rng),
        };
        out.push(FuzzProgram {
            tag,
            family: "fam1_i64_overflow_shift",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

/// Family 2 (20 programs): Record-field & `.len` CSE under interleaved mutation.
pub fn generate_cse_record_len_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w14_f2_cse_rec_len_{idx:02}");
        let source = match idx % 4 {
            0 => build_arr_set_and_push_len_cse_prog(rng),
            1 => build_record_update_branch_cse_prog(rng),
            2 => build_loop_interleaved_rec_arr_cse_prog(rng),
            _ => build_nested_record_len_aliasing_cse_prog(rng),
        };
        out.push(FuzzProgram {
            tag,
            family: "fam2_cse_record_len_mutation",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn build_i64_minmax_boundary_prog(rng: &mut SeedRng) -> String {
    let delta = rng.range_i64(1, 17);
    let mul_k = rng.range_i64(2, 5);
    format!(
        r#"main() -> int {{
  imax = 9223372036854775807;
  imin = -9223372036854775808;
  over_max = imax + {delta};
  under_min = imin - {delta};
  neg_min = 0 - imin;
  prod_big = (imax div 2) * {mul_k};
  back_max = over_max - {delta};
  back_min = under_min + {delta};
  ok1 = if back_max == imax && back_min == imin then 1 else 0;
  ok2 = if neg_min == imax + 1 then 1 else 0;
  ok3 = if prod_big > imax then 1 else 0;
  ok1 * 100 + ok2 * 10 + ok3 + ((over_max + under_min) mod 97)
}}
"#
    )
}

fn build_shift_edge_cases_prog(rng: &mut SeedRng) -> String {
    let base = rng.range_i64(1, 31);
    let big_sh = rng.range_i64(64, 72);
    format!(
        r#"main() -> int {{
  x = {base};
  s0 = shl(x, 0);
  s1 = shl(x, 1);
  s62 = shl(1, 62);
  s63 = shl(1, 63);
  s_big = shl(x, {big_sh});
  r0 = shr(s62, 0);
  r62 = shr(s62, 62);
  r63 = shr(s63, 63);
  r_big = shr(s_big, {big_sh});
  neg_shr = shr(-17, 2);
  ok = if s0 == x && r62 == 1 && r63 == 1 && r_big == x then 1 else 0;
  ok * 1000 + s1 + (r0 mod 101) + neg_shr
}}
"#
    )
}

fn build_neg_div_mod_and_divzero_prog(rng: &mut SeedRng) -> String {
    let a = -rng.range_i64(13, 97);
    let b = rng.range_i64(2, 11);
    let c = rng.range_i64(-9, -2);
    format!(
        r#"safe_div(x: int, y: int) -> int | #divByZero = x div y;

main() -> int {{
  q1 = ({a}) div {b} else #divByZero -> -999;
  r1 = ({a}) mod {b} else #divByZero -> -999;
  q2 = ({a}) div ({c}) else #divByZero -> -999;
  r2 = ({a}) mod ({c}) else #divByZero -> -999;
  z1 = match safe_div({a}, 0) {{ #divByZero -> 77, v -> v }};
  z2 = ({a}) mod 0 else #divByZero -> 88;
  imin_q = (-9223372036854775808) div (-1) else #divByZero -> 0;
  ok_min = if imin_q == 9223372036854775808 then 1 else 0;
  ok_min * 10000 + q1 * 100 + r1 + q2 * 10 + r2 + z1 + z2
}}
"#
    )
}

fn build_loop_i64_promotion_guard_prog(rng: &mut SeedRng) -> String {
    let steps = rng.range_usize(4, 10);
    let seed = rng.range_i64(3, 19);
    format!(
        r#"main() -> int {{
  start = 9223372036854775800;
  loop i {{
    initial .cur = start;
    initial .acc = 0;
    while i < {steps};
    next = cur + {seed};
    d = if (i mod 3) == 0 then 0 else (i mod 3);
    q = (next mod 1000) div d else #divByZero -> -5;
    cur' = next;
    acc' = acc + q;
  }}.acc
}}
"#
    )
}

fn build_arr_set_and_push_len_cse_prog(rng: &mut SeedRng) -> String {
    let init_len = rng.range_usize(4, 7);
    let init = fmt_int_arr(&rng.int_vec(init_len, 1, 20));
    let add_n = rng.range_usize(3, 7);
    let bump = rng.range_i64(5, 25);
    format!(
        r#"main() -> int {{
  loop i {{
    initial .xs: [int] = {init};
    initial .acc = 0;
    while i < {add_n};
    l_before = xs.len;
    head_before = xs[0] else #outOfBounds -> 0;
    xs1 = xs.set(0, head_before + {bump} + i) else #outOfBounds -> xs;
    xs2: [int] = if (i mod 2) == 0 then xs1.push(i * 3 + 1) else xs1;
    l_after = xs2.len;
    head_after = xs2[0] else #outOfBounds -> 0;
    xs' = xs2;
    acc' = acc + (l_after - l_before) * 100 + (head_after - head_before);
  }}.acc
}}
"#
    )
}

fn build_record_update_branch_cse_prog(rng: &mut SeedRng) -> String {
    let a0 = rng.range_i64(1, 20);
    let b0 = rng.range_i64(1, 20);
    let steps = rng.range_usize(5, 11);
    format!(
        r#"type Pair = {{ a: int, b: int }};

main() -> int {{
  loop i {{
    initial .p: Pair = {{ .a = {a0}; .b = {b0}; }};
    initial .acc = 0;
    while i < {steps};
    old_a = p.a;
    old_b = p.b;
    p1 = if (i mod 2) == 0 then (p with {{ a = old_a + 3 }}) else (p with {{ b = old_b + 5 }});
    new_a = p1.a;
    new_b = p1.b;
    p' = p1;
    acc' = acc + (new_a - old_a) * 10 + (new_b - old_b);
  }}.acc
}}
"#
    )
}

fn build_loop_interleaved_rec_arr_cse_prog(rng: &mut SeedRng) -> String {
    let init = fmt_int_arr(&rng.int_vec(4, 2, 15));
    let n = rng.range_usize(4, 9);
    format!(
        r#"type Boxed = {{ tag: int, buf: [int] }};

main() -> int {{
  loop i {{
    initial .st: Boxed = {{ .tag = 1; .buf = {init}; }};
    initial .sum = 0;
    while i < {n};
    len0 = st.buf.len;
    tag0 = st.tag;
    b1 = st.buf.push(tag0 + i);
    st1 = st with {{ tag = tag0 + 2, buf = b1 }};
    len1 = st1.buf.len;
    tag1 = st1.tag;
    st' = st1;
    sum' = sum + (len1 - len0) * 50 + (tag1 - tag0) + (st1.buf[len0] else #outOfBounds -> 0);
  }}.sum
}}
"#
    )
}

fn build_nested_record_len_aliasing_cse_prog(rng: &mut SeedRng) -> String {
    let v0 = rng.range_i64(3, 18);
    let k = rng.range_usize(4, 8);
    format!(
        r#"type Inner = {{ v: int, xs: [int] }};
type Outer = {{ inner: Inner, c: int }};

main() -> int {{
  loop i {{
    initial .o: Outer = {{ .inner = {{ .v = {v0}; .xs = [1, 2]; }}; .c = 0; }};
    initial .acc = 0;
    while i < {k};
    l0 = o.inner.xs.len;
    v0 = o.inner.v;
    nx = o.inner.xs.push(v0 + i);
    ni = o.inner with {{ v = v0 + 1, xs = nx }};
    o1 = o with {{ inner = ni, c = o.c + 1 }};
    l1 = o1.inner.xs.len;
    v1 = o1.inner.v;
    o' = o1;
    acc' = acc + l0 + l1 * 10 + (v1 - v0) * 100 + o1.c;
  }}.acc
}}
"#
    )
}
