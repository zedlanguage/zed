//! Categories 5 & 6 (40 programs): Total singleton-key constant maps (`guarantee = K`
//! across `#atom`, `int`, and `Utf8String` keys) vs dynamic/wider-key `#notFound`
//! fallback paths.

use super::prng::{FuzzProgram, SeedRng};

/// Category 5 (20 programs): Total singleton-key constant maps where the key type
/// is proven covered by the map domain (`A64_LOGIC[op]` without `else #notFound`).
pub fn generate_total_singleton_map_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w13_c5_total_singleton_map_{idx:02}");
        let source = match idx % 4 {
            0 => build_atom_total_const_map(rng),
            1 => build_int_range_total_const_map(rng),
            2 => build_string_literal_total_const_map(rng),
            _ => build_combined_total_maps_loop(rng),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat5_total_singleton_maps",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

/// Category 6 (20 programs): Wider-key and dynamic-map lookups exercising `#notFound`
/// fallback branches alongside total hits on the same constant maps.
pub fn generate_wider_key_fallback_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w13_c6_wider_key_fallback_{idx:02}");
        let source = match idx % 4 {
            0 => build_wider_atom_union_fallback(rng),
            1 => build_wider_int_key_fallback(rng),
            2 => build_dynamic_string_map_fallback(rng),
            _ => build_mixed_total_and_fallback_loop(rng),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat6_wider_key_notfound_fallback",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn build_atom_total_const_map(rng: &mut SeedRng) -> String {
    let c0 = rng.range_i64(1, 30);
    let c1 = rng.range_i64(31, 60);
    let c2 = rng.range_i64(61, 90);
    let c3 = rng.range_i64(91, 120);
    let n = rng.range_usize(8, 24);
    format!(
        r#"local OP_COST = {{
  #add -> {c0},
  #sub -> {c1},
  #mul -> {c2},
  #xor -> {c3},
}};

type AluOp = #add | #sub | #mul | #xor;

pick_op(i: int) -> AluOp = match i mod 4 {{
  0 -> #add,
  1 -> #sub,
  2 -> #mul,
  _ -> #xor,
}};

main() -> int {{
  loop {{
    initial i = 0;
    initial .acc = 0;
    while i < {n};
    op = pick_op(i);
    acc' = acc + OP_COST[op];
    i' = i + 1;
  }}.acc
}}
"#
    )
}

fn build_int_range_total_const_map(rng: &mut SeedRng) -> String {
    let v0 = rng.range_i64(10, 50);
    let v1 = rng.range_i64(51, 99);
    let v2 = rng.range_i64(100, 150);
    let v3 = rng.range_i64(151, 200);
    let n = rng.range_usize(8, 20);
    format!(
        r#"local LUT = {{
  0 -> {v0},
  1 -> {v1},
  2 -> {v2},
  3 -> {v3},
}};

main() -> int {{
  loop {{
    initial i = 0;
    initial .acc = LUT[0] + LUT[3];
    while i < {n};
    k = i mod 4;
    acc' = acc + LUT[k];
    i' = i + 1;
  }}.acc
}}
"#
    )
}

fn build_string_literal_total_const_map(rng: &mut SeedRng) -> String {
    let a = rng.range_i64(1, 20);
    let b = rng.range_i64(21, 40);
    let c = rng.range_i64(41, 60);
    let d = rng.range_i64(61, 80);
    format!(
        r#"local HTTP_WEIGHT = {{
  "GET" -> {a},
  "POST" -> {b},
  "PUT" -> {c},
  "HEAD" -> {d},
}};

main() -> int = HTTP_WEIGHT["GET"] + HTTP_WEIGHT["POST"] * 2 + HTTP_WEIGHT["PUT"] * 3 + HTTP_WEIGHT["HEAD"];
"#
    )
}

fn build_combined_total_maps_loop(rng: &mut SeedRng) -> String {
    let a0 = rng.range_i64(1, 15);
    let a1 = rng.range_i64(16, 30);
    let a2 = rng.range_i64(31, 45);
    let n = rng.range_usize(10, 24);
    format!(
        r#"local MODE_VAL = {{
  #fast -> {a0},
  #safe -> {a1},
  #strict -> {a2},
}};
local IDX_VAL = {{
  0 -> 10,
  1 -> 20,
  2 -> 30,
}};

type Mode = #fast | #safe | #strict;

pick_mode(i: int) -> Mode = match i mod 3 {{
  0 -> #fast,
  1 -> #safe,
  _ -> #strict,
}};

main() -> int {{
  m_mode = MODE_VAL;
  m_idx = IDX_VAL;
  loop {{
    initial i = 0;
    initial .acc = 0;
    while i < {n};
    acc' = acc + m_mode[pick_mode(i)] + m_idx[i mod 3];
    i' = i + 1;
  }}.acc
}}
"#
    )
}

fn build_wider_atom_union_fallback(rng: &mut SeedRng) -> String {
    let miss = rng.range_i64(-19, -1);
    let n = rng.range_usize(10, 24);
    format!(
        r#"local KNOWN = {{
  #bic -> 11,
  #orn -> 22,
  #eon -> 33,
}};

type MaybeOp = #bic | #orn | #eon | #nop | #brk;

pick_maybe(i: int) -> MaybeOp = match i mod 5 {{
  0 -> #bic,
  1 -> #orn,
  2 -> #eon,
  3 -> #nop,
  _ -> #brk,
}};

main() -> int {{
  loop {{
    initial i = 0;
    initial .acc = 0;
    while i < {n};
    op = pick_maybe(i);
    v = KNOWN[op] else #notFound -> ({miss});
    acc' = acc + v;
    i' = i + 1;
  }}.acc
}}
"#
    )
}

fn build_wider_int_key_fallback(rng: &mut SeedRng) -> String {
    let def_val = rng.range_i64(5, 25);
    let n = rng.range_usize(10, 22);
    format!(
        r#"local SMALL_CODES = {{
  10 -> 100,
  20 -> 200,
  30 -> 300,
}};

main() -> int {{
  loop {{
    initial i = 0;
    initial .acc = 0;
    while i < {n};
    k = ((i mod 6) - 1) * 10;
    v = SMALL_CODES[k] else #notFound -> {def_val};
    acc' = acc + v;
    i' = i + 1;
  }}.acc
}}
"#
    )
}

fn build_dynamic_string_map_fallback(rng: &mut SeedRng) -> String {
    let w1 = rng.ascii_word(4);
    let w2 = rng.ascii_word(4);
    let miss_val = rng.range_i64(7, 37);
    format!(
        r#"local ROUTES = {{
  "GET" -> 10,
  "POST" -> 20,
}};

main() -> int {{
  h1 = ROUTES["GET"];
  h2 = ROUTES["POST"];
  m1 = ROUTES["{w1}"] else #notFound -> {miss_val};
  m2 = ROUTES["{w2}"] else #notFound -> {miss_val} + 3;
  m3 = ROUTES["DELETE"] else #notFound -> 99;
  h1 + h2 + m1 + m2 + m3
}}
"#
    )
}

fn build_mixed_total_and_fallback_loop(rng: &mut SeedRng) -> String {
    let fallback = rng.range_i64(3, 19);
    let n = rng.range_usize(10, 22);
    format!(
        r#"local CORE = {{
  #r0 -> 1,
  #r1 -> 4,
  #r2 -> 9,
}};

type CoreReg = #r0 | #r1 | #r2;
type AnyReg = CoreReg | #sp | #lr;

pick_core(i: int) -> CoreReg = match i mod 3 {{
  0 -> #r0,
  1 -> #r1,
  _ -> #r2,
}};

pick_any(i: int) -> AnyReg = match i mod 5 {{
  0 -> #r0,
  1 -> #r1,
  2 -> #r2,
  3 -> #sp,
  _ -> #lr,
}};

main() -> int {{
  loop {{
    initial i = 0;
    initial .acc = 0;
    while i < {n};
    total_v = CORE[pick_core(i)];
    wide_v = CORE[pick_any(i)] else #notFound -> {fallback};
    acc' = acc + total_v + wide_v;
    i' = i + 1;
  }}.acc
}}
"#
    )
}
