//! Categories 3 & 4 (40 programs): `RemapReducerKind::CustomFn` (`as`/`into` custom
//! function and capturing-closure reducers `><`) and block-local `Decl::Method`
//! declarations with `this` receiver, lexical captures, and iterative state transitions.

use super::prng::{FuzzProgram, SeedRng};

/// Category 3 (20 programs): `RemapReducerKind::CustomFn` using top-level functions,
/// capturing closures, modulo key folding, and `#empty` fallback paths.
pub fn generate_custom_fn_remap_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w13_c3_custom_fn_remap_{idx:02}");
        let source = match idx % 4 {
            0 => build_top_level_custom_fn_remap(rng),
            1 => build_capturing_closure_remap(rng),
            2 => build_chained_remap_and_fallback(rng),
            _ => build_loop_remap_custom_reducer(rng),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat3_custom_fn_remaps",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

/// Category 4 (20 programs): Block-local `Decl::Method` with `this` receiver,
/// lexical captures, multiple methods per block, and loop-carried state updates.
pub fn generate_block_local_method_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w13_c4_block_local_method_{idx:02}");
        let source = match idx % 4 {
            0 => build_single_block_method(rng),
            1 => build_multi_block_methods_with_captures(rng),
            2 => build_loop_state_block_method(rng),
            _ => build_nested_block_method_shadowing(rng),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat4_block_local_methods",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn build_top_level_custom_fn_remap(rng: &mut SeedRng) -> String {
    let mult = rng.range_i64(3, 13);
    let bias = rng.range_i64(-5, 9);
    let v1 = rng.range_i64(1, 20);
    let v2 = rng.range_i64(1, 20);
    let v3 = rng.range_i64(1, 20);
    let v4 = rng.range_i64(1, 20);
    let buckets = rng.range_i64(2, 3);
    format!(
        r#"comb(a: int, b: int) -> int = a * {mult} + b + ({bias});

main() -> int {{
  m = {{ 1 -> {v1}, 2 -> {v2}, 3 -> {v3}, 4 -> {v4}, 5 -> {v1} + {v2} }};
  grouped = (m as k -> v into (k mod {buckets}) -> v >< comb) else #empty -> m;
  g0 = grouped[0] else #notFound -> 0;
  g1 = grouped[1] else #notFound -> 0;
  g2 = grouped[2] else #notFound -> 0;
  g0 + g1 * 3 + g2 * 5
}}
"#
    )
}

fn build_capturing_closure_remap(rng: &mut SeedRng) -> String {
    let mult = rng.range_i64(2, 11);
    let shift = rng.range_i64(1, 7);
    let base = rng.range_i64(1, 15);
    format!(
        r#"run_closure(mult: int, shift: int) -> int {{
  m = {{ 0 -> {base}, 1 -> {base} + 3, 2 -> {base} + 7, 3 -> {base} + 11, 4 -> {base} + 15 }};
  clos = (a: int, b: int) -> a * mult + b + shift;
  grouped = (m as k -> v into (k mod 2) -> v >< clos) else #empty -> m;
  even_sum = grouped[0] else #notFound -> 0;
  odd_sum = grouped[1] else #notFound -> 0;
  even_sum + odd_sum
}}

main() -> int = run_closure({mult}, {shift});
"#
    )
}

fn build_chained_remap_and_fallback(rng: &mut SeedRng) -> String {
    let k1 = rng.range_i64(2, 7);
    let k2 = rng.range_i64(2, 7);
    let seed = rng.range_i64(1, 12);
    format!(
        r#"mix_a(x: int, y: int) -> int = x * {k1} + y;
mix_b(x: int, y: int) -> int = x + y * {k2};

main() -> int {{
  m = {{ 10 -> {seed}, 11 -> {seed} + 2, 12 -> {seed} + 4, 13 -> {seed} + 6, 14 -> {seed} + 8 }};
  r1 = (m as k -> v into (k mod 3) -> v >< mix_a) else #empty -> m;
  r2 = (r1 as k -> v into (k mod 2) -> v >< mix_b) else #empty -> r1;
  a0 = r2[0] else #notFound -> 1;
  a1 = r2[1] else #notFound -> 2;
  a0 * 7 + a1
}}
"#
    )
}

fn build_loop_remap_custom_reducer(rng: &mut SeedRng) -> String {
    let steps = rng.range_usize(3, 7);
    let weight = rng.range_i64(2, 6);
    format!(
        r#"fold_step(a: int, b: int) -> int = a * {weight} + b;

main() -> int {{
  loop {{
    initial i = 1;
    initial .acc = 0;
    while i <= {steps};
    m = {{ 1 -> i, 2 -> i + 1, 3 -> i + 2, 4 -> i + 3 }};
    g = (m as k -> v into (k mod 2) -> v >< fold_step) else #empty -> m;
    v0 = g[0] else #notFound -> 0;
    v1 = g[1] else #notFound -> 0;
    acc' = acc + v0 + v1;
    i' = i + 1;
  }}.acc
}}
"#
    )
}

fn build_single_block_method(rng: &mut SeedRng) -> String {
    let scale = rng.range_i64(2, 12);
    let base = rng.range_i64(-15, 25);
    let d1 = rng.range_i64(1, 19);
    let d2 = rng.range_i64(1, 19);
    format!(
        r#"compute(base: int, scale: int) -> int {{
  int.affine(delta: int) -> int = this * scale + delta;
  a = base.affine({d1});
  b = a.affine({d2});
  a + b
}}

main() -> int = compute({base}, {scale});
"#
    )
}

fn build_multi_block_methods_with_captures(rng: &mut SeedRng) -> String {
    let factor = rng.range_i64(2, 9);
    let offset = rng.range_i64(-10, 15);
    let start = rng.range_i64(1, 20);
    format!(
        r#"pipeline(start: int, factor: int, offset: int) -> int {{
  int.step_mul(k: int) -> int = this * factor + k;
  int.step_bias(b: int) -> int = this + offset - b;
  x = start.step_mul(3);
  y = x.step_bias(2);
  z = y.step_mul(5);
  x + y + z
}}

main() -> int = pipeline({start}, {factor}, {offset});
"#
    )
}

fn build_loop_state_block_method(rng: &mut SeedRng) -> String {
    let scale = rng.range_i64(2, 5);
    let bias = rng.range_i64(1, 11);
    let n = rng.range_usize(6, 18);
    format!(
        r#"run_loop(scale: int, bias: int, n: int) -> int {{
  int.advance(i: int) -> int = (this + i * scale + bias) mod 100003;
  loop {{
    initial i = 0;
    initial .state = 7;
    while i < n;
    state' = state.advance(i);
    i' = i + 1;
  }}.state
}}

main() -> int = run_loop({scale}, {bias}, {n});
"#
    )
}

fn build_nested_block_method_shadowing(rng: &mut SeedRng) -> String {
    let s1 = rng.range_i64(2, 8);
    let s2 = rng.range_i64(3, 9);
    let x = rng.range_i64(1, 14);
    format!(
        r#"outer(x: int, s1: int, s2: int) -> int {{
  int.bump(d: int) -> int = this * s1 + d;
  first = x.bump(4);
  second = {{
    int.bump2(d: int) -> int = this * s2 - d;
    first.bump2(3)
  }};
  first + second + x.bump(1)
}}

main() -> int = outer({x}, {s1}, {s2});
"#
    )
}
