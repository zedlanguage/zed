//! Categories 3 & 4 (40 programs, `#143` & `#145`):
//! - Cat 3 (20): `BiMap` `.inv` UFCS non-shadowing, `m.inv.inv`, constant-folding vs dynamic
//!   `BiMap`, `.contains`/`.inv.contains`, and atom-union `BiMap | #none`.
//! - Cat 4 (20): `zed-resolve` O(1) undo-trail `ScopeStack`, nested shadowing, local helpers,
//!   and multi-function resolution interacting with `BiMap` and collections.

use super::prng::{FuzzProgram, SeedRng};

/// Category 3 (20 programs): `BiMap` `.inv` UFCS non-shadowing, const-fold vs dynamic, `BiMap | #none`.
pub fn generate_bimap_inv_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 5 {
            0 => gen_bimap_ufcs_shadowing_const_fold(rng, idx),
            1 => gen_bimap_dynamic_loop_inv(rng, idx),
            2 => gen_bimap_atom_union_none(rng, idx),
            3 => gen_bimap_involution_and_morph(rng, idx),
            _ => gen_bimap_string_and_map_inverse(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w12_c3_bimap_inv_{idx:02}"),
            category: "cat3_bimap_inv_ufcs_union",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_bimap_ufcs_shadowing_const_fold(rng: &mut SeedRng, idx: usize) -> String {
    let v0 = rng.range_i64(1, 20);
    let v1 = v0 + 7;
    let v2 = v1 + 11;
    let v3 = v2 + 13;
    let wv = rng.range_i64(2, 19);
    format!(
        r#"struct Wrapper {{ v: int }}
inv(w: Wrapper) -> int = w.v * 10 + {idx};

OPS = {{ #add <-> {v0}, #sub <-> {v1}, #mul <-> {v2}, #div <-> {v3} }};

main() -> int {{
  f = OPS[#add];
  r = match OPS.inv[{v1}] {{ #add -> 10, #sub -> 20, #mul -> 30, #div -> 40 }};
  d = OPS.inv.inv[#div];
  c1 = if OPS.contains(#mul) then 1 else 0;
  c2 = if OPS.inv.contains({v2}) then 1 else 0;
  c3 = if OPS.inv.contains(9999) then 1 else 0;
  w = Wrapper(v: {wv}).inv;
  f + r + d + c1 + c2 + c3 + w + OPS.len + OPS.count + OPS.keys.len + OPS.values.len
}}
"#
    )
}

fn gen_bimap_dynamic_loop_inv(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(6, 18);
    let stride = rng.range_i64(2, 5);
    format!(
        r#"dyn_bimap_sum(n: int) -> int = loop i {{
  initial .acc = 0;
  while i < n;
  k0 = i * {stride} + 1;
  k1 = i * {stride} + 2;
  k2 = i * {stride} + 3;
  m = {{ #a <-> k0, #b <-> k1, #c <-> k2 }};
  hit = match m.inv[k1] {{ #a -> 1, #b -> 2, #c -> 3, #notFound -> 0 }};
  miss = match m.inv[k2 + 100] {{ #a -> 1, #b -> 2, #c -> 3, #notFound -> 7 }};
  fwd = m.inv.inv[#c] else #notFound -> 0;
  acc' = acc + hit + miss + fwd;
}}.acc;

main() -> int = dyn_bimap_sum({n}) + {idx};
"#
    )
}

fn gen_bimap_atom_union_none(rng: &mut SeedRng, idx: usize) -> String {
    let a = rng.range_i64(10, 30);
    let b = a + 5;
    let flag = if idx % 2 == 0 { "true" } else { "false" };
    format!(
        r#"maybe_bimap(ok: bool) -> ((#p | #q) <-> ({a} | {b})) | #none =
  if ok then {{ #p <-> {a}, #q <-> {b} }} else #none;

probe(ok: bool) -> int = match maybe_bimap(ok) {{
  #none -> 77 + {idx},
  bm -> {{
    v = bm[#p];
    back = bm.inv[{b}] else #notFound -> #p;
    v + bm[back] + bm.inv.len
  }},
}};

main() -> int = probe({flag}) + probe(!{flag});
"#
    )
}

fn gen_bimap_involution_and_morph(rng: &mut SeedRng, idx: usize) -> String {
    let v0 = rng.range_i64(1, 15);
    let v1 = v0 + 3;
    let v2 = v1 + 3;
    format!(
        r#"BM = {{ #x <-> {v0}, #y <-> {v1}, #z <-> {v2} }};

take_map(m: Map(#x | #y | #z, {v0} | {v1} | {v2})) -> {v0} | {v1} | {v2} | #notFound = m[#y];

main() -> int {{
  m1 = BM.inv;
  m2 = BM.inv.inv;
  m3 = BM.inv.inv.inv;
  k = match m3[{v2}] {{ #x -> 1, #y -> 2, #z -> 3 }};
  v = m2[#x];
  mv = take_map(BM) else #notFound -> 0;
  k + v + mv + m1.len + m2.count + {idx}
}}
"#
    )
}

fn gen_bimap_string_and_map_inverse(rng: &mut SeedRng, idx: usize) -> String {
    let len = rng.range_usize(3, 7);
    let s0 = rng.ascii_word(len);
    let s1 = format!("{s0}_b");
    format!(
        r#"local STR_BM = {{ "{s0}" <-> 10, "{s1}" <-> 20 }};

main() -> (int, Utf8String, int) {{
  v0 = STR_BM["{s0}"] else #notFound -> -1;
  k1 = STR_BM.inv[20] else #notFound -> "none";
  m_bij = Map((1, 100 + {idx}), (2, 200 + {idx}));
  inv_m = m_bij.inverse else #collision -> Map();
  hit = inv_m[200 + {idx}] else #notFound -> -1;
  (v0 + hit, k1, STR_BM.inv.len + inv_m.len)
}}
"#
    )
}

/// Category 4 (20 programs): `zed-resolve` nested scope shadowing, undo-trail, and local helpers.
pub fn generate_resolve_scope_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 4 {
            0 => gen_deep_nested_scope_shadowing(rng, idx),
            1 => gen_multi_fn_shadow_and_closure(rng, idx),
            2 => gen_match_arm_pattern_scope_undo(rng, idx),
            _ => gen_loop_and_block_shadow_with_bimap(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w12_c4_resolve_{idx:02}"),
            category: "cat4_resolve_scopes_shadowing",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_deep_nested_scope_shadowing(rng: &mut SeedRng, idx: usize) -> String {
    let a = rng.range_i64(1, 20);
    let b = rng.range_i64(2, 25);
    let c = rng.range_i64(3, 30);
    format!(
        r#"main() -> int {{
  x = {a};
  y = {b};
  r1 = {{
    x = x + {c};
    r2 = {{
      y = x + y + {idx};
      r3 = {{
        x = y * 2;
        x + y
      }};
      r3 + y
    }};
    r2 + x
  }};
  r1 + x + y
}}
"#
    )
}

fn gen_multi_fn_shadow_and_closure(rng: &mut SeedRng, idx: usize) -> String {
    let k = rng.range_i64(2, 9);
    format!(
        r#"local helper_a(x: int) -> int = x * {k} + 1;
local helper_b(x: int) -> int = helper_a(x) + {idx};

apply_twice(x: int, f: (int) -> int) -> int = f(f(x));

main() -> int {{
  base = 5;
  r1 = apply_twice(base, v -> {{
    base = v + 3;
    helper_b(base)
  }});
  r2 = helper_a(base);
  r1 + r2
}}
"#
    )
}

fn gen_match_arm_pattern_scope_undo(rng: &mut SeedRng, idx: usize) -> String {
    let v = rng.range_i64(10, 50);
    format!(
        r#"type Res = #ok(int) | #err(int);

eval_res(r: Res, fallback: int) -> int = match r {{
  #ok(x) -> {{
    fallback = x + 10;
    fallback + x
  }},
  #err(x) -> fallback - x,
}};

main() -> int {{
  fallback = {v};
  a = eval_res(#ok({idx} + 3), fallback);
  b = eval_res(#err(4), fallback);
  a + b + fallback
}}
"#
    )
}

fn gen_loop_and_block_shadow_with_bimap(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(4, 10);
    format!(
        r#"local CODE = {{ #a <-> 11, #b <-> 22 }};

main() -> int {{
  acc = 100;
  s = loop i {{
    initial .acc = 0;
    while i < {n};
    t = if (i mod 2) == 0 then #a else #b;
    v = {{
      i = CODE[t];
      i + {idx}
    }};
    acc' = acc + v + i;
  }}.acc;
  s + acc
}}
"#
    )
}
