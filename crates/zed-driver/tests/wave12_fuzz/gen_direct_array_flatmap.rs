//! Categories 5 & 6 (40 programs, `#144`):
//! - Cat 5 (20): Direct-array `first`/`last`/`sum`/`fold`/`foldr`/`reduce`/`min`/`max`/`minMax`/
//!   `find`/`findLast`/`topK`/`only`/`toArray` vs `Set`/`Map` `SeqOrderedValues` fallback.
//! - Cat 6 (20): Pure `[T]` `O(N)` `flatMap` (`ArrayPush`) vs fallible `[T] | #err` vs
//!   `Set`-returning `flatMap`.

use super::prng::{FuzzProgram, SeedRng, fmt_int_arr};

/// Category 5 (20 programs): Direct-array ops vs `Set`/`Map` fallback.
pub fn generate_direct_array_ops_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 5 {
            0 => gen_direct_array_all_reducers(rng, idx),
            1 => gen_direct_array_extrema_and_topk(rng, idx),
            2 => gen_direct_array_search_and_only(rng, idx),
            3 => gen_direct_array_empty_and_union(rng, idx),
            _ => gen_set_map_fallback_parity(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w12_c5_direct_arr_{idx:02}"),
            category: "cat5_direct_array_ops_vs_fallback",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_direct_array_all_reducers(rng: &mut SeedRng, idx: usize) -> String {
    let len = rng.range_usize(4, 12);
    let arr = fmt_int_arr(&rng.int_vec(len, -20, 40));
    format!(
        r#"main() -> int {{
  xs = {arr};
  a0 = xs.first else #none -> -1;
  a1 = xs.last else #none -> -1;
  a2 = xs.sum;
  a3 = xs.fold(0, (a, x) -> a + x);
  a4 = xs.foldr(0, (x, a) -> a - x);
  a5 = xs.reduce((a, x) -> a + x) else #empty -> 0;
  a6 = xs.reduce((a, x) -> a + x, 100);
  a7 = xs.toArray.sum;
  a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + {idx}
}}
"#
    )
}

fn gen_direct_array_extrema_and_topk(rng: &mut SeedRng, idx: usize) -> String {
    let len = rng.range_usize(5, 14);
    let arr = fmt_int_arr(&rng.int_vec(len, -50, 50));
    let k = (idx % 3) + 1;
    format!(
        r#"main() -> int {{
  xs = {arr};
  lo = xs.min else #empty -> 0;
  hi = xs.max else #empty -> 0;
  (mm_lo, mm_hi) = xs.minMax else #empty -> (0, 0);
  tk = xs.topK({k}, by: x -> x);
  tk_nat = xs.topK({k});
  tk0 = xs.topK(0, by: x -> x);
  lo + hi + mm_lo + mm_hi + tk.sum + tk_nat.sum + tk0.len + {idx}
}}
"#
    )
}

fn gen_direct_array_search_and_only(rng: &mut SeedRng, idx: usize) -> String {
    let len = rng.range_usize(5, 12);
    let arr = fmt_int_arr(&rng.int_vec(len, 1, 30));
    let thresh = rng.range_i64(5, 25);
    format!(
        r#"main() -> int {{
  xs = {arr};
  f1 = xs.find(x -> x > {thresh}) else #none -> -1;
  fl = xs.findLast(x -> x < {thresh}) else #none -> -2;
  o1 = [42 + {idx}].only else #empty -> -1, #multiple -> -2;
  o2 = xs.only else #empty -> -1, #multiple -> 99;
  f1 + fl + o1 + o2
}}
"#
    )
}

fn gen_direct_array_empty_and_union(rng: &mut SeedRng, idx: usize) -> String {
    let len = rng.range_usize(3, 8);
    let arr = fmt_int_arr(&rng.int_vec(len, 1, 20));
    let fail = if idx % 2 == 0 { "true" } else { "false" };
    format!(
        r#"maybe_arr(fail: bool) -> [int] | #none = if fail then #none else {arr};

main() -> int {{
  emp: [int] = [];
  e0 = emp.first else #none -> 5;
  e1 = emp.last else #none -> 6;
  e2 = emp.reduce((a, x) -> a + x) else #empty -> 7;
  e3 = emp.min else #empty -> 8;
  e4 = emp.max else #empty -> 9;
  e5 = emp.only else #empty -> 10, #multiple -> 0;
  u1 = match maybe_arr({fail}) {{ #none -> 11, xs -> xs.sum + (xs.first else #none -> 0) }};
  u2 = match maybe_arr(!{fail}) {{ #none -> 12, xs -> xs.last else #none -> 0 }};
  e0 + e1 + e2 + e3 + e4 + e5 + u1 + u2 + emp.sum
}}
"#
    )
}

fn gen_set_map_fallback_parity(rng: &mut SeedRng, idx: usize) -> String {
    let a = rng.range_i64(1, 15);
    let b = a + 4;
    let c = b + 5;
    format!(
        r#"main() -> int {{
  s = Set({a}, {b}, {c});
  m = Map((1, {a} * 10), (2, {b} * 10), (3, {c} * 10));
  sf = s.fold(0, (acc, x) -> acc + x);
  sa = s.toArray.sum;
  mf = m.fold(0, (acc, x) -> acc + x);
  m1 = m.first else #none -> 0;
  s1 = s.first else #none -> 0;
  sf + sa + mf + m1 + s1 + {idx}
}}
"#
    )
}

/// Category 6 (20 programs): Pure `[T]` `O(N)` `flatMap` vs fallible `[T] | #err` vs `Set`-returning `flatMap`.
pub fn generate_flatmap_variants_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 5 {
            0 => gen_flatmap_pure_array_linear(rng, idx),
            1 => gen_flatmap_empty_and_nested(rng, idx),
            2 => gen_flatmap_fallible_err_union(rng, idx),
            3 => gen_flatmap_set_returning(rng, idx),
            _ => gen_flatmap_strings_and_records(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w12_c6_flatmap_{idx:02}"),
            category: "cat6_flatmap_pure_fallible_set",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_flatmap_pure_array_linear(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(12, 48);
    let k = rng.range_i64(2, 7);
    format!(
        r#"main() -> int {{
  xs = loop i {{
    initial .v: [int] = [];
    while i < {n};
    v' = v.push(i + 1);
  }}.v;
  ys = xs.flatMap(x -> [x, x * {k}, x + {idx}]);
  ys.sum + ys.len + (ys.first else #none -> 0) + (ys.last else #none -> 0)
}}
"#
    )
}

fn gen_flatmap_empty_and_nested(rng: &mut SeedRng, idx: usize) -> String {
    let len = rng.range_usize(4, 10);
    let arr = fmt_int_arr(&rng.int_vec(len, 0, 12));
    format!(
        r#"main() -> int {{
  xs = {arr};
  emp: [int] = [];
  e_res = emp.flatMap(x -> [x, x + 1]);
  sparse = xs.flatMap(x -> if (x mod 2) == 0 then [x, x * 2] else []);
  nested = sparse.flatMap(y -> [y + 1, y + {idx}]);
  e_res.len + sparse.sum + nested.sum + nested.len
}}
"#
    )
}

fn gen_flatmap_fallible_err_union(rng: &mut SeedRng, idx: usize) -> String {
    let len = rng.range_usize(4, 9);
    let arr = fmt_int_arr(&rng.int_vec(len, 1, 10));
    let bad_val = rng.range_i64(1, 10);
    format!(
        r#"expand(x: int) -> [int] | #bad =
  if x == {bad_val} then #bad else [x, x + 10];

main() -> int {{
  xs = {arr};
  r1 = xs.flatMap(x -> expand(x));
  v1 = match r1 {{ #bad -> 500 + {idx}, ys -> ys.sum + ys.len }};
  r2 = [1, 2, 3].flatMap(x -> expand(x + 10));
  v2 = match r2 {{ #bad -> -1, ys -> ys.sum }};
  v1 + v2
}}
"#
    )
}

fn gen_flatmap_set_returning(rng: &mut SeedRng, idx: usize) -> String {
    let a = rng.range_i64(1, 10);
    let b = a + 3;
    let c = b + 4;
    format!(
        r#"main() -> int {{
  s = Set({a}, {b}, {c});
  s2 = s.flatMap(x -> Set(x, x + 10));
  xs = [{a}, {b}, {a}];
  arr_from_set = xs.flatMap(x -> Set(x, x + 1));
  s2.len + s2.fold(0, (acc, x) -> acc + x) + arr_from_set.len + {idx}
}}
"#
    )
}

fn gen_flatmap_strings_and_records(rng: &mut SeedRng, idx: usize) -> String {
    let len = rng.range_usize(2, 6);
    let w = rng.ascii_word(len);
    format!(
        r#"main() -> (int, Utf8String) {{
  parts = ["{w}", "ab", "z{idx}"].flatMap(s -> [s, s ++ "!"]);
  joined = parts.concat(",");
  (parts.len + joined.byte_len, joined)
}}
"#
    )
}
