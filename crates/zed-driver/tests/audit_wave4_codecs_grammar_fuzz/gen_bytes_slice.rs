//! Categories 3 & 4 (40 programs):
//! - Cat 3 (20): `SmallBytes` `0..=32` exhaustive lengths & `14 -> 15` inline-to-heap boundary
//!   (literal construction, concat crossing `14 -> 15`, heap->inline slice shrink, OOB `else`).
//! - Cat 4 (20): `BytesSlice` zero-copy slicing, nested sub-slicing, empty/reversed/clamped
//!   bounds, slicing across `RopeConcat` `++`, range slices `lo..<hi` and `lo..=hi`.

use super::prng::{FuzzProgram, SeedRng, fmt_bytes_lit};

pub fn generate_smallbytes_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    // Cover every exact length 0..=32 across the 20 seeded programs, with explicit focus on 13, 14, 15, 16.
    let pairs: [(usize, usize); 20] = [
        (0, 14),
        (1, 15),
        (2, 13),
        (3, 16),
        (4, 17),
        (5, 18),
        (6, 19),
        (7, 20),
        (8, 21),
        (9, 22),
        (10, 23),
        (11, 24),
        (12, 25),
        (13, 26),
        (14, 27),
        (15, 28),
        (16, 29),
        (14, 30),
        (15, 31),
        (14, 32),
    ];
    for (idx, &(len_a, len_b)) in pairs.iter().enumerate() {
        let tag = format!("w4_c3_smallbytes_{idx:02}_l{len_a}_{len_b}");
        let src = match idx % 4 {
            0 => gen_sb_exact_lengths(rng, len_a, len_b),
            1 => gen_sb_cross_14_15_concat(rng, len_a, len_b),
            2 => gen_sb_shrink_heap_to_inline(rng, len_b),
            _ => gen_sb_loop_grow_0_to_32(rng, len_a, len_b),
        };
        out.push(FuzzProgram {
            tag,
            category: "smallbytes_boundary",
            source: src,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_sb_exact_lengths(rng: &mut SeedRng, len_a: usize, len_b: usize) -> String {
    let ba = rng.bytes_vec(len_a);
    let bb = rng.bytes_vec(len_b);
    let lit_a = fmt_bytes_lit(&ba);
    let lit_b = fmt_bytes_lit(&bb);
    let last_a = len_a.saturating_sub(1);
    let last_b = len_b.saturating_sub(1);
    format!(
        r#"
main() -> (int, int, int, int, int, int) {{
  a = {lit_a};
  b = {lit_b};
  a_first = a[0] else #outOfBounds -> -1;
  a_last = a[{last_a}] else #outOfBounds -> -2;
  a_oob = a[{len_a}] else #outOfBounds -> -3;
  b_last = b[{last_b}] else #outOfBounds -> -4;
  b_neg = b[-1] else #outOfBounds -> -5;
  (a.len, b.len, a_first, a_last, a_oob + b_neg, b_last)
}}
"#
    )
}

fn gen_sb_cross_14_15_concat(rng: &mut SeedRng, len_a: usize, len_b: usize) -> String {
    let left_len = (len_a % 14).max(1);
    let to_14 = 14 - left_len;
    let to_15 = 15 - left_len;
    let p_left = fmt_bytes_lit(&rng.bytes_vec(left_len));
    let p_14 = fmt_bytes_lit(&rng.bytes_vec(to_14));
    let p_15 = fmt_bytes_lit(&rng.bytes_vec(to_15));
    let p_big = fmt_bytes_lit(&rng.bytes_vec(len_b));
    format!(
        r#"
main() -> (int, int, int, bool, int) {{
  l = {p_left};
  exact14 = l ++ {p_14};
  cross15 = l ++ {p_15};
  big = {p_big};
  zero_add = exact14 ++ Bytes();
  one_add = exact14 ++ Bytes(0x5A);
  ok = zero_add == exact14 && one_add.len == 15 && cross15.len == 15 && exact14.len == 14;
  b14 = one_add[14] else #outOfBounds -> -1;
  (exact14.len, cross15.len, big.len, ok, b14)
}}
"#
    )
}

fn gen_sb_shrink_heap_to_inline(rng: &mut SeedRng, len_b: usize) -> String {
    let big_bytes = rng.bytes_vec(len_b);
    let lit_big = fmt_bytes_lit(&big_bytes);
    let expected_14 = fmt_bytes_lit(&big_bytes[1..15.min(len_b)]);
    let hi = 15.min(len_b);
    format!(
        r#"
main() -> (int, int, bool, int) {{
  heap_b = {lit_big};
  inline_sl = heap_b.slice(1, {hi});
  ref14 = {expected_14};
  re_heap = inline_sl ++ Bytes(7, 8);
  ok = inline_sl == ref14 && inline_sl.len <= 14 && re_heap.len == inline_sl.len + 2;
  v0 = inline_sl[0] else #outOfBounds -> -1;
  (heap_b.len, inline_sl.len, ok, v0)
}}
"#
    )
}

fn gen_sb_loop_grow_0_to_32(rng: &mut SeedRng, len_a: usize, len_b: usize) -> String {
    let seed_b = rng.range_u64(1, 200);
    let target = len_b.clamp(15, 32);
    format!(
        r#"
main() -> (int, int, int, bool) {{
  grown = loop i {{
    initial .buf = Bytes();
    while i < {target};
    b = (i * 17 + {seed_b}) mod 256;
    buf' = buf ++ Bytes(b);
  }}.buf;
  at13 = grown[13] else #outOfBounds -> -1;
  at14 = grown[14] else #outOfBounds -> -1;
  at_end = grown[{target} - 1] else #outOfBounds -> -1;
  sl14 = grown.slice(0, 14);
  sl_a = grown.slice(0, {len_a});
  ok = grown.len == {target} && sl14.len == 14 && sl_a.len == {len_a};
  (grown.len, at13 + at14, at_end, ok)
}}
"#
    )
}

pub fn generate_bytes_slice_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w4_c4_bytesslice_{idx:02}");
        let src = match idx % 4 {
            0 => gen_slice_nested_subslice(rng),
            1 => gen_slice_clamped_empty_rev(rng),
            2 => gen_slice_across_rope_concat(rng),
            _ => gen_slice_range_syntax(rng),
        };
        out.push(FuzzProgram {
            tag,
            category: "bytes_slice",
            source: src,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_slice_nested_subslice(rng: &mut SeedRng) -> String {
    let len = rng.range_usize(18, 40);
    let raw = rng.bytes_vec(len);
    let lo1 = rng.range_usize(1, 5);
    let hi1 = rng.range_usize(lo1 + 8, len - 1);
    let lo2 = rng.range_usize(1, 3);
    let hi2 = rng.range_usize(lo2 + 2, hi1 - lo1);
    let raw_lit = fmt_bytes_lit(&raw);
    let exp_lit = fmt_bytes_lit(&raw[lo1 + lo2..lo1 + hi2]);
    format!(
        r#"
main() -> (int, bool, int, int) {{
  raw = {raw_lit};
  s1 = raw.slice({lo1}, {hi1});
  s2 = s1.slice({lo2}, {hi2});
  exp = {exp_lit};
  oob_hi = s2[s2.len] else #outOfBounds -> -9;
  oob_lo = s2[-1] else #outOfBounds -> -8;
  (s2.len, s2 == exp, oob_hi, oob_lo)
}}
"#
    )
}

fn gen_slice_clamped_empty_rev(rng: &mut SeedRng) -> String {
    let len = rng.range_usize(6, 22);
    let raw = rng.bytes_vec(len);
    let raw_lit = fmt_bytes_lit(&raw);
    let mid = len / 2;
    format!(
        r#"
main() -> (int, int, int, bool, int) {{
  b = {raw_lit};
  empty_eq = b.slice({mid}, {mid});
  empty_rev = b.slice({mid} + 2, {mid});
  clamped = b.slice(-7, 999);
  ok = empty_eq.len == 0 && empty_rev.len == 0 && clamped == b;
  e0 = empty_eq[0] else #outOfBounds -> -77;
  (empty_eq.len, empty_rev.len, clamped.len, ok, e0)
}}
"#
    )
}

fn gen_slice_across_rope_concat(rng: &mut SeedRng) -> String {
    let a = rng.bytes_vec_range(6, 14);
    let b = rng.bytes_vec_range(6, 14);
    let c = rng.bytes_vec_range(6, 14);
    let mut all = Vec::new();
    all.extend_from_slice(&a);
    all.extend_from_slice(&b);
    all.extend_from_slice(&c);
    let lo = a.len().saturating_sub(2);
    let hi = a.len() + b.len() + 2;
    let la = fmt_bytes_lit(&a);
    let lb = fmt_bytes_lit(&b);
    let lc = fmt_bytes_lit(&c);
    let exp = fmt_bytes_lit(&all[lo..hi]);
    format!(
        r#"
main() -> (int, bool, int) {{
  joined = ({la} ++ {lb}) ++ {lc};
  sl = joined.slice({lo}, {hi});
  exp = {exp};
  sum = loop i {{
    initial .acc = 0;
    while i < sl.len;
    acc' = acc + (sl[i] else #outOfBounds -> 0);
  }}.acc;
  (sl.len, sl == exp, sum)
}}
"#
    )
}

fn gen_slice_range_syntax(rng: &mut SeedRng) -> String {
    let len = rng.range_usize(16, 28);
    let raw = rng.bytes_vec(len);
    let lo = rng.range_usize(1, 4);
    let hi = rng.range_usize(lo + 5, len - 2);
    let raw_lit = fmt_bytes_lit(&raw);
    let exp_excl = fmt_bytes_lit(&raw[lo..hi]);
    let exp_incl = fmt_bytes_lit(&raw[lo..=hi]);
    format!(
        r#"
main() -> (int, int, bool) {{
  b = {raw_lit};
  s_excl = b.slice({lo}..<{hi});
  s_incl = b.slice({lo}..={hi});
  s_pos = b.slice({lo}, {hi});
  ok = s_excl == {exp_excl} && s_incl == {exp_incl} && s_excl == s_pos;
  (s_excl.len, s_incl.len, ok)
}}
"#
    )
}
