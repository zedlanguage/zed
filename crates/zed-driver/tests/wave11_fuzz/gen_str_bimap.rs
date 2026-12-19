//! Categories 5 & 6 (40 programs):
//! - Cat 5 (20): Direct-array `StrJoin` (`[Utf8String].concat(sep)`) and streaming `rope_split_inner`.
//! - Cat 6 (20): `BiMap` (`K <-> V`) `.inv` involution, UFCS non-shadowing, constant-folding, and `Map.inverse`.

use super::prng::{FuzzProgram, SeedRng};

/// Category 5 (20 programs): Direct-array `StrJoin` and streaming `rope_split_inner`.
pub fn generate_str_join_split_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 5 {
            0 => gen_str_split_join_edge_program(rng, idx),
            1 => gen_str_utf8_empty_sep_program(rng, idx),
            2 => gen_str_large_rope_stream_program(rng, idx),
            3 => gen_str_consecutive_delims_program(rng, idx),
            _ => gen_str_sum_type_and_where_join_program(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w11_c5_str_join_{idx:02}"),
            category: "cat5_str_join_split_stream",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_str_split_join_edge_program(rng: &mut SeedRng, idx: usize) -> String {
    let _rlen = rng.range_usize(1, 10);
    let a = rng.ascii_word(_rlen);
    let _rlen = rng.range_usize(1, 10);
    let b = rng.ascii_word(_rlen);
    let _rlen = rng.range_usize(1, 10);
    let c = rng.ascii_word(_rlen);
    let sep = [",", "::", "&&&", "--"][idx % 4];
    let rep = ["|", "/", "&&", ":"][idx % 4];
    format!(
        r#"main() -> (int, Utf8String, int) {{
  e0 = "".split("{sep}").concat("{rep}").byte_len;
  empty_arr: [Utf8String] = [];
  e1 = empty_arr.concat("{sep}").byte_len;
  e2 = ["{a}"].concat("{sep}").byte_len;
  joined = "{a}{sep}{b}{sep}{c}".split("{sep}").concat("{rep}");
  (e0 + e1 + e2, joined, joined.byte_len)
}}
"#
    )
}

fn gen_str_utf8_empty_sep_program(rng: &mut SeedRng, idx: usize) -> String {
    let _rlen = rng.range_usize(2, 8);
    let w = rng.ascii_word(_rlen);
    let rep = ["|", "::", "-"][idx % 3];
    format!(
        r#"main() -> (Utf8String, Utf8String, int) {{
  s1 = "{w}é🚀".split("").concat("{rep}");
  s2 = "α—β—{w}—🚀".split("—").concat("{rep}");
  s3 = "".split("").concat("{rep}");
  (s1, s2, s1.byte_len + s2.byte_len + s3.byte_len)
}}
"#
    )
}

fn gen_str_large_rope_stream_program(rng: &mut SeedRng, idx: usize) -> String {
    let count = rng.range_usize(35, 110);
    let _rlen = rng.range_usize(3, 9);
    let chunk = rng.ascii_word(_rlen);
    let sep = ["&&&", ":::", "||"][idx % 3];
    let rep = ["&&", ":", "!"][idx % 3];
    format!(
        r#"main() -> (int, int) {{
  big = loop i {{
    initial .ps: [Utf8String] = [];
    while i < {count};
    ps' = ps.push("{chunk}");
  }}.ps.concat("{sep}");
  out = big.split("{sep}").concat("{rep}");
  back = out.split("{rep}").concat("{sep}");
  (out.byte_len, if back == big then 1 else 0)
}}
"#
    )
}

fn gen_str_consecutive_delims_program(rng: &mut SeedRng, idx: usize) -> String {
    let _rlen = rng.range_usize(1, 7);
    let w1 = rng.ascii_word(_rlen);
    let _rlen = rng.range_usize(1, 7);
    let w2 = rng.ascii_word(_rlen);
    let sep = [",", "ab", "=="][idx % 3];
    let rep = ["_", ".", "+"][idx % 3];
    format!(
        r#"main() -> (Utf8String, Utf8String, Utf8String) {{
  s1 = "{sep}{sep}{w1}{sep}{sep}{w2}{sep}".split("{sep}").concat("{rep}");
  s2 = "{sep}{sep}{sep}".split("{sep}").concat("{rep}");
  s3 = "{w1}{w2}".split("{sep}").concat("{rep}");
  (s1, s2, s3)
}}
"#
    )
}

fn gen_str_sum_type_and_where_join_program(rng: &mut SeedRng, idx: usize) -> String {
    let _rlen = rng.range_usize(2, 8);
    let a = rng.ascii_word(_rlen);
    let _rlen = rng.range_usize(2, 8);
    let b = rng.ascii_word(_rlen);
    let fail = if idx % 2 == 0 { "true" } else { "false" };
    format!(
        r#"maybe_parts(fail: bool) -> [Utf8String] | #boom =
  if fail then #boom else ["{a}", "", "{b}", "z{idx}"];

main() -> (int, Utf8String) {{
  r1 = match maybe_parts({fail}) {{ #boom -> 42, xs -> xs.concat(",").byte_len }};
  r2 = match maybe_parts(false) {{ #boom -> "", xs -> xs.where(s -> s.byte_len > 0).concat("-") }};
  (r1, r2)
}}
"#
    )
}

/// Category 6 (20 programs): `BiMap` `.inv` UFCS non-shadowing, constant-folding, involution, and `Map.inverse`.
pub fn generate_bimap_inv_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 5 {
            0 => gen_bimap_total_const_fold_program(rng, idx),
            1 => gen_bimap_involution_chain_program(rng, idx),
            2 => gen_bimap_ufcs_shadowing_program(rng, idx),
            3 => gen_bimap_string_int_program(rng, idx),
            _ => gen_map_inverse_collision_program(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w11_c6_bimap_inv_{idx:02}"),
            category: "cat6_bimap_inv_ufcs_fold",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_bimap_total_const_fold_program(rng: &mut SeedRng, idx: usize) -> String {
    let v0 = rng.range_i64(1, 50);
    let v1 = v0 + rng.range_i64(1, 30);
    let v2 = v1 + rng.range_i64(1, 30);
    let v3 = v2 + rng.range_i64(1, 30);
    format!(
        r#"local TOK = {{ #a <-> {v0}, #b <-> {v1}, #c <-> {v2}, #d <-> {v3} }};

pick(t: #a | #b | #c | #d) -> int = TOK[t];

main() -> int {{
  fwd = pick(#a) + pick(#b) + pick(#c) + pick(#d);
  inv0 = TOK.inv[{v0}] else #notFound -> #d;
  inv1 = TOK.inv[{v2}] else #notFound -> #a;
  miss = TOK.inv[{v3} + 99] else #notFound -> #b;
  fwd + TOK[inv0] + TOK[inv1] + TOK[miss] + TOK.len + TOK.inv.count + {idx}
}}
"#
    )
}

fn gen_bimap_involution_chain_program(rng: &mut SeedRng, idx: usize) -> String {
    let a = rng.range_i64(10, 40);
    let b = a + 7;
    let c = b + 11;
    format!(
        r#"local BM = {{ #x <-> {a}, #y <-> {b}, #z <-> {c} }};

main() -> int {{
  m1 = BM.inv;
  m2 = BM.inv.inv;
  m3 = BM.inv.inv.inv;
  k_x = m1[{a}] else #notFound -> #z;
  k_y = m3[{b}] else #notFound -> #z;
  v_x = m2[k_x];
  v_y = m2[k_y];
  eq_len = if BM.len == m1.len && m2.len == m3.len then 1 else 0;
  v_x + v_y + BM.keys.len + m1.values.len + eq_len + {idx}
}}
"#
    )
}

fn gen_bimap_ufcs_shadowing_program(rng: &mut SeedRng, idx: usize) -> String {
    let k0 = rng.range_i64(1, 20);
    let k1 = k0 + 5;
    let k2 = k1 + 5;
    let wv = rng.range_i64(2, 15);
    format!(
        r#"struct Wrapper {{ v: int }}
inv(w: Wrapper) -> int = w.v * 10 + {idx};

CODES = {{ #ok <-> {k0}, #warn <-> {k1}, #err <-> {k2} }};

main() -> int {{
  f = CODES[#ok];
  r = match CODES.inv[{k1}] {{ #ok -> 100, #warn -> 200, #err -> 300 }};
  d = CODES.inv.inv[#err];
  c1 = if CODES.contains(#warn) then 1 else 0;
  c2 = if CODES.inv.contains({k0}) then 1 else 0;
  w = Wrapper(v: {wv}).inv;
  f + r + d + c1 + c2 + w + CODES.len + CODES.inv.count
}}
"#
    )
}

fn gen_bimap_string_int_program(rng: &mut SeedRng, idx: usize) -> String {
    let _rlen = rng.range_usize(3, 8);
    let s0 = rng.ascii_word(_rlen);
    let s1 = format!("{s0}_1");
    let s2 = format!("{s0}_2");
    format!(
        r#"local NAMES = {{ "{s0}" <-> 10, "{s1}" <-> 20, "{s2}" <-> 30 }};

main() -> (int, Utf8String, int) {{
  v0 = NAMES["{s0}"] else #notFound -> -1;
  v1 = NAMES["{s1}"] else #notFound -> -1;
  v_miss = NAMES["missing_{idx}"] else #notFound -> -7;
  k1 = NAMES.inv[20] else #notFound -> "none";
  k_miss = NAMES.inv[999] else #notFound -> "miss";
  (v0 + v1 + v_miss, k1 ++ ":" ++ k_miss, NAMES.inv.len)
}}
"#
    )
}

fn gen_map_inverse_collision_program(rng: &mut SeedRng, idx: usize) -> String {
    let base = rng.range_i64(1, 25);
    format!(
        r#"main() -> (int, int) {{
  m_bij = Map((1, {base}), (2, {base} + 10), (3, {base} + 20));
  inv_ok = m_bij.inverse else #collision -> Map();
  v = inv_ok[{base} + 10] else #notFound -> -1;
  m_col = Map((1, 7), (2, 7), (3, 9));
  col_hit = match m_col.inverse {{ #collision -> 100 + {idx}, _ -> 0 }};
  (v + inv_ok.len, col_hit)
}}
"#
    )
}
