//! Categories 3 & 4 (40 programs):
//! - Cat 3 (20): Inner-loop LICM + affine IV strength reduction + 2D vector/SLP + RC rollback guard.
//! - Cat 4 (20): Multi-level `Theta` state unpacking + LICM + `@cryptosafe`/`@fuel`/`else` barriers.

use super::prng::{FuzzProgram, SeedRng};

/// Category 3 (20 programs): Inner-loop LICM, affine IV SR, 2D vector/SLP, and RC rollback guard.
pub fn generate_inner_licm_iv_sr_slp_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 5 {
            0 => gen_matmul_ijk_ikj_program(rng, idx),
            1 => gen_stencil_and_nbody_program(rng, idx),
            2 => gen_slp_4wide_pack_program(rng, idx),
            3 => gen_affine_stride_and_cryptosafe_program(rng, idx),
            _ => gen_cross_iter_and_rc_rollback_program(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w11_c3_licm_slp_{idx:02}"),
            category: "cat3_inner_licm_iv_sr_slp",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_matmul_ijk_ikj_program(rng: &mut SeedRng, idx: usize) -> String {
    let n = [3, 4, 5, 6][idx % 4];
    let s1 = (rng.range_usize(1, 5) as f64) * 0.25;
    let s2 = (rng.range_usize(1, 4) as f64) * 0.125;
    format!(
        r#"make_mat(n: int, scale: f64, bias: f64) -> [f64] = loop idx {{
  initial .xs: [f64] = [];
  while idx < n * n;
  v = if (idx mod 3) == 0 then bias + scale else bias - scale * 0.5;
  xs' = xs.push(v);
}}.xs;

matmul_ijk(a: [f64], b: [f64], n: int) -> f64 = loop i {{
  initial .acc = 0.0;
  while i < n;
  row = loop j {{
    initial .rj = 0.0;
    while j < n;
    cell = loop k {{
      initial .s = 0.0;
      while k < n;
      aik = a[i * n + k] else #outOfBounds -> 0.0;
      bkj = b[k * n + j] else #outOfBounds -> 0.0;
      s' = s + aik * bkj;
    }}.s;
    rj' = rj + cell;
  }}.rj;
  acc' = acc + row;
}}.acc;

matmul_ikj(a: [f64], b: [f64], c0: [f64], n: int) -> [f64] = loop i {{
  initial .ci = c0;
  while i < n;
  ci' = loop k {{
    initial .ck = ci;
    while k < n;
    ck' = loop j {{
      initial .cj = ck;
      while j < n;
      aik = a[i * n + k] else #outOfBounds -> 0.0;
      bkj = b[k * n + j] else #outOfBounds -> 0.0;
      cur = cj[i * n + j] else #outOfBounds -> 0.0;
      cj' = cj.set(i * n + j, cur + aik * bkj) else #outOfBounds -> cj;
    }}.cj;
  }}.ck;
}}.ci;

main() -> f64 {{
  a = make_mat({n}, {s1:.3}, 1.0);
  b = make_mat({n}, {s2:.3}, 0.5);
  z = make_mat({n}, 0.0, 0.0);
  c = matmul_ikj(a, b, z, {n});
  s = loop i {{ initial .t = 0.0; while i < {n} * {n}; t' = t + (c[i] else #outOfBounds -> 0.0); }}.t;
  matmul_ijk(a, b, {n}) + s
}}
"#
    )
}

fn gen_stencil_and_nbody_program(rng: &mut SeedRng, idx: usize) -> String {
    let n = [4, 5, 6, 7][idx % 4];
    let bias = (rng.range_usize(1, 6) as f64) * 0.5;
    format!(
        r#"make_grid(len: int, bias: f64) -> [f64] = loop i {{
  initial .g: [f64] = [];
  while i < len;
  g' = g.push(bias + (if (i mod 2) == 0 then 0.25 else -0.125));
}}.g;

stencil_2d(grid: [f64], n: int) -> f64 = loop i {{
  initial .acc = 0.0;
  while i < n - 1;
  ra = loop j {{
    initial .rs = 0.0;
    while j < n - 1;
    c0 = grid[i * n + j] else #outOfBounds -> 0.0;
    c1 = grid[i * n + j + 1] else #outOfBounds -> 0.0;
    c2 = grid[(i + 1) * n + j] else #outOfBounds -> 0.0;
    rs' = rs + 0.5 * c0 + 0.25 * c1 + 0.25 * c2;
  }}.rs;
  acc' = acc + ra;
}}.acc;

nbody_2d(pos: [f64], n: int) -> f64 = loop i {{
  initial .e = 0.0;
  while i < n;
  ei = loop j {{
    initial .s = 0.0;
    while j < n;
    xi = pos[i * 3] else #outOfBounds -> 0.0;
    xj = pos[j * 3] else #outOfBounds -> 0.0;
    dx = xi - xj;
    s' = s + dx * dx;
  }}.s;
  e' = e + ei;
}}.e;

main() -> f64 {{
  g = make_grid({n} * {n}, {bias:.3});
  p = make_grid({n} * 3, 1.0);
  stencil_2d(g, {n}) + nbody_2d(p, {n})
}}
"#
    )
}

fn gen_slp_4wide_pack_program(rng: &mut SeedRng, idx: usize) -> String {
    let rows = [3, 4, 5][idx % 3];
    let cols = [8, 12, 16][idx % 3];
    let k = rng.range_i64(2, 9);
    format!(
        r#"make_arr(len: int) -> [int] = loop i {{
  initial .xs: [int] = [];
  while i < len;
  xs' = xs.push((i * {k} + 7) mod 97);
}}.xs;

slp_pack_sum(a: [int], b: [int], rows: int, cols: int) -> int = loop i {{
  initial .acc = 0;
  while i < rows;
  base = i * cols;
  row_s = loop j {{
    initial .rs = 0;
    while j + 3 < cols;
    p0 = (a[base + j] else #outOfBounds -> 0) + (b[base + j] else #outOfBounds -> 0);
    p1 = (a[base + j + 1] else #outOfBounds -> 0) + (b[base + j + 1] else #outOfBounds -> 0);
    p2 = (a[base + j + 2] else #outOfBounds -> 0) + (b[base + j + 2] else #outOfBounds -> 0);
    p3 = (a[base + j + 3] else #outOfBounds -> 0) + (b[base + j + 3] else #outOfBounds -> 0);
    rs' = rs + p0 + p1 + p2 + p3;
  }}.rs;
  acc' = acc + row_s;
}}.acc;

main() -> int {{
  a = make_arr({rows} * {cols});
  b = make_arr({rows} * {cols});
  slp_pack_sum(a, b, {rows}, {cols})
}}
"#
    )
}

fn gen_affine_stride_and_cryptosafe_program(rng: &mut SeedRng, idx: usize) -> String {
    let stride = [3, 4, 5, 7][idx % 4];
    let n = rng.range_usize(6, 14);
    format!(
        r#"@cryptosafe
cs_strided(a: [int], n: int[1..=32]) -> int = loop i {{
  initial .s = 0;
  while i < n;
  v = a[i * {stride}] else #outOfBounds -> 0;
  s' = s + v;
}}.s;

fast_strided(a: [int], n: int) -> int = loop i {{
  initial .s = 0;
  while i < n;
  v = a[i * {stride} + 1] else #outOfBounds -> 0;
  s' = s + v * 2;
}}.s;

main() -> int {{
  a = loop i {{ initial .xs: [int] = []; while i < {n} * {stride} + 2; xs' = xs.push(i + 3); }}.xs;
  cs_strided(a, {n}) + fast_strided(a, {n})
}}
"#
    )
}

fn gen_cross_iter_and_rc_rollback_program(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(6, 14);
    let bump = rng.range_i64(1, 5);
    format!(
        r#"cross_iter_mut(c0: [int], n: int) -> [int] = loop i {{
  initial .c = c0;
  while i < n;
  prev = c[i - 1] else #outOfBounds -> {bump};
  c' = c.set(i, prev + {idx} + 1) else #outOfBounds -> c;
}}.c;

rollback_oob_mut(c0: [int], n: int) -> [int] = loop i {{
  initial .c = c0;
  while i < n + 4;
  cur = c[i] else #outOfBounds -> 99;
  c' = c.set(i, cur + 3) else #outOfBounds -> c;
}}.c;

main() -> int {{
  base = loop i {{ initial .xs: [int] = []; while i < {n}; xs' = xs.push(i * 2); }}.xs;
  a = cross_iter_mut(base, {n});
  b = rollback_oob_mut(a, {n});
  loop i {{ initial .s = 0; while i < {n}; s' = s + (b[i] else #outOfBounds -> 0); }}.s
}}
"#
    )
}

/// Category 4 (20 programs): Multi-level `Theta` state unpacking + LICM + barriers.
pub fn generate_multilevel_theta_unpack_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 5 {
            0 => gen_nested_tuple_theta_program(rng, idx),
            1 => gen_nested_record_with_licm_program(rng, idx),
            2 => gen_two_level_nested_loops_unpack_program(rng, idx),
            3 => gen_theta_cryptosafe_and_fuel_barrier_program(rng, idx),
            _ => gen_theta_trap_order_else_barrier_program(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w11_c4_theta_unpack_{idx:02}"),
            category: "cat4_multilevel_theta_unpack",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_nested_tuple_theta_program(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(8, 25);
    let step = rng.range_i64(1, 7);
    let bias = rng.range_i64(2, 11);
    format!(
        r#"run_nested_tup(n: int) -> int {{
  res = loop i {{
    initial .st: ((int, int), (int, int)) = ((0, {step}), ({bias}, {idx} + 1));
    while i < n;
    (p1, p2) = st;
    (a, b) = p1;
    (c, d) = p2;
    st' = ((a + b + c, b + d), (c, d));
  }}.st;
  (r1, r2) = res;
  (x, y) = r1;
  (z, w) = r2;
  x + y + z + w
}}

main() -> int = run_nested_tup({n});
"#
    )
}

fn gen_nested_record_with_licm_program(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(10, 30);
    let step = rng.range_i64(2, 6);
    let bias = rng.range_i64(3, 9);
    format!(
        r#"type Inner = {{ acc: int, vel: int }};
type Frame = {{ inner: Inner, step: int, bias: int }};

run_rec_licm(n: int, xs: [int], cfg: (int, int)) -> int {{
  (c0, c1) = cfg;
  res = loop i {{
    initial .st: Frame = {{ .inner = {{ .acc = 0; .vel = 1; }}; .step = {step}; .bias = {bias}; }};
    while i < n;
    k = xs.len + (st.step * 4 + st.bias) + c0 + c1;
    st' = st with {{ inner = {{ .acc = st.inner.acc + st.inner.vel + k; .vel = st.inner.vel + 1; }} }};
  }}.st;
  res.inner.acc + res.inner.vel
}}

main() -> int = run_rec_licm({n}, [10, 20, 30, {idx} + 1], (5, 7));
"#
    )
}

fn gen_two_level_nested_loops_unpack_program(rng: &mut SeedRng, idx: usize) -> String {
    let outer_n = rng.range_usize(4, 8);
    let inner_n = rng.range_usize(4, 9);
    let stride = rng.range_i64(1, 5);
    format!(
        r#"type GenFrame = {{ pair: (int, int), stride: int }};

run_2d_frame(on: int, inn: int) -> int {{
  res = loop i {{
    initial .g: GenFrame = {{ .pair = (0, 2); .stride = {stride}; }};
    while i < on;
    g' = loop j {{
      initial .cur: GenFrame = g;
      while j < inn;
      (p0, p1) = cur.pair;
      cur' = {{ .pair = (p0 + p1 + i + {idx}, p1 + cur.stride); .stride = cur.stride; }};
    }}.cur;
  }}.g;
  (a, b) = res.pair;
  a + b
}}

main() -> int = run_2d_frame({outer_n}, {inner_n});
"#
    )
}

fn gen_theta_cryptosafe_and_fuel_barrier_program(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(5, 16);
    let fuel = [4, 6, 8, 10][idx % 4];
    format!(
        r#"@cryptosafe
cs_tup_loop(n: int[1..=32]) -> int {{
  res = loop i {{
    initial st: (int, int) = (0, {idx} + 3);
    while i < n;
    (a, b) = st;
    st' = (a + b, b);
    st'
  }};
  (out, _) = res;
  out
}}

@fuel({fuel})
fuel_tup_loop(n: int) -> int | #fuelExhausted {{
  res = loop i {{
    initial st: (int, int) = (1, 5);
    while i < n;
    (a, b) = st;
    st' = (a + b, b);
    st'
  }};
  (out, _) = res;
  out
}}

main() -> int {{
  a = cs_tup_loop({n});
  b = fuel_tup_loop(100) else #fuelExhausted -> 900 + {fuel};
  c = fuel_tup_loop(2) else #fuelExhausted -> -1;
  a + b + c
}}
"#
    )
}

fn gen_theta_trap_order_else_barrier_program(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(8, 16);
    let zero_at = (idx % 6) + 2;
    format!(
        r#"trap_order_theta(n: int, xs: [int]) -> int {{
  res = loop i {{
    initial st: (int, int) = (0, 5);
    while i < n;
    (a, b) = st;
    q = (100 div (i - {zero_at})) else #divByZero -> 777;
    el = xs[i] else #outOfBounds -> 33;
    st' = (a + q + el + b, b);
    st'
  }};
  (out, _) = res;
  out
}}

main() -> int = trap_order_theta({n}, [1, 2, 3, 4, 5]);
"#
    )
}
