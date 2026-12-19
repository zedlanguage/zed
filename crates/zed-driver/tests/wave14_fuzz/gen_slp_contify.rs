//! Families 7 & 8 (40 programs):
//! - Family 7 (`slp_vec` IEEE-754 edge cases): 3D/4D `f64` lane packs with `-0.0`,
//!   subnormals, `Inf`, `-Inf`, `NaN`, verifying exact bit-level 4-way parity.
//! - Family 8 (`closure_defunc` & `contify_scc`): Escaping vs non-escaping closures,
//!   mutually recursive state machines, and failure propagation out of continuations.

use super::prng::{FuzzProgram, SeedRng};

/// Family 7 (20 programs): `slp_vec` IEEE-754 vector math edge cases.
pub fn generate_slp_vec_ieee754_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w14_f7_slp_ieee754_{idx:02}");
        let source = match idx % 4 {
            0 => build_slp_4d_neg_zero_pack(rng),
            1 => build_slp_3d_subnormal_pack(rng),
            2 => build_slp_4d_inf_nan_pack(rng),
            _ => build_slp_nbody_mixed_specials_pack(rng),
        };
        out.push(FuzzProgram {
            tag,
            family: "fam7_slp_vec_ieee754",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

/// Family 8 (20 programs): `closure_defunc` & `contify_scc` capturing continuations.
pub fn generate_closure_defunc_contify_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w14_f8_closure_contify_{idx:02}");
        let source = match idx % 4 {
            0 => build_nonescaping_capturing_closures(rng),
            1 => build_escaping_closure_array_dispatch(rng),
            2 => build_mutual_tco_state_machine_contify(rng),
            _ => build_continuation_failure_propagation(rng),
        };
        out.push(FuzzProgram {
            tag,
            family: "fam8_closure_defunc_contify",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn build_slp_4d_neg_zero_pack(rng: &mut SeedRng) -> String {
    let k = rng.range_i64(1, 9);
    format!(
        r#"vec4_negzero(
  a0: f64, a1: f64, a2: f64, a3: f64,
  b0: f64, b1: f64, b2: f64, b3: f64,
) -> f64 {{
  c0 = (a0 + b0) * 1.0;
  c1 = (a1 + b1) * (-1.0);
  c2 = (a2 - b2) * 0.5;
  c3 = (a3 * b3) + (-0.0);
  (c0 + c1) + (c2 + c3)
}}

main() -> f64 = vec4_negzero(-0.0, 0.0, -0.0, {k}.0, -0.0, -0.0, 0.0, -0.0);
"#
    )
}

fn build_slp_3d_subnormal_pack(rng: &mut SeedRng) -> String {
    let m = *rng.pick(&["0.5", "0.25", "2.0", "1.5"]);
    format!(
        r#"vec3_subnormal(
  x0: f64, y0: f64, z0: f64,
  x1: f64, y1: f64, z1: f64,
) -> f64 {{
  dx = (x0 + x1) * {m};
  dy = (y0 - y1) * {m};
  dz = (z0 + z1) * {m};
  (dx * 1.0e308) + (dy * 1.0e308) + (dz * 1.0e308)
}}

main() -> f64 = vec3_subnormal(
  5.0e-324, 2.2250738585072014e-308, -5.0e-324,
  5.0e-324, 1.1125369292536007e-308, -5.0e-324,
);
"#
    )
}

fn build_slp_4d_inf_nan_pack(rng: &mut SeedRng) -> String {
    let sel = rng.range_usize(0, 2);
    let expr = match sel {
        0 => "if (r0 == r0) then 1 else 0",
        1 => "if (r1 > 1.0e300) then 2 else 0",
        _ => "if (r2 < -1.0e300) then 3 else 0",
    };
    format!(
        r#"vec4_special(z: f64, one: f64, neg: f64, two: f64) -> int {{
  r0 = z / z;
  r1 = one / z;
  r2 = neg / z;
  r3 = (two * 1.0e308) * 2.0;
  p0 = {expr};
  p1 = if (r3 > 1.0e300) then 10 else 0;
  p2 = if (r0 != r0) then 100 else 0;
  p0 + p1 + p2
}}

main() -> int = vec4_special(0.0, 1.0, -1.0, 2.0);
"#
    )
}

fn build_slp_nbody_mixed_specials_pack(rng: &mut SeedRng) -> String {
    let dt = *rng.pick(&["0.01", "0.025", "0.05"]);
    format!(
        r#"step_4lane(
  x0: f64, y0: f64, z0: f64, w0: f64,
  x1: f64, y1: f64, z1: f64, w1: f64,
  dt: f64,
) -> f64 {{
  dx = x0 - x1;
  dy = y0 - y1;
  dz = z0 - z1;
  dw = w0 - w1;
  nx = x0 + dx * dt;
  ny = y0 + dy * dt;
  nz = z0 + dz * dt;
  nw = w0 + dw * dt;
  (nx + ny) + (nz + nw)
}}

main() -> f64 = step_4lane(-0.0, 1.5, 5.0e-324, -2.25, 0.0, -0.5, -5.0e-324, 1.25, {dt});
"#
    )
}

fn build_nonescaping_capturing_closures(rng: &mut SeedRng) -> String {
    let a1 = rng.range_i64(2, 7);
    let b1 = rng.range_i64(1, 13);
    let a2 = rng.range_i64(3, 9);
    let b2 = rng.range_i64(2, 11);
    let n = rng.range_usize(10, 24);
    format!(
        r#"local make_affine(a: int, b: int) -> int -> int = x -> (a * x + b) mod 1000003;

main() -> int {{
  f1 = make_affine({a1}, {b1});
  f2 = make_affine({a2}, {b2});
  loop i {{
    initial .acc = 0;
    while i < {n};
    y = if (i mod 2) == 0 then f2(f1(i)) else f1(f2(i));
    acc' = (acc + y) mod 1000003;
  }}.acc
}}
"#
    )
}

fn build_escaping_closure_array_dispatch(rng: &mut SeedRng) -> String {
    let k1 = rng.range_i64(2, 6);
    let k2 = rng.range_i64(3, 8);
    let k3 = rng.range_i64(4, 9);
    let n = rng.range_usize(6, 14);
    format!(
        r#"local mk_op(k: int, bias: int) -> int -> int = x -> x * k + bias;

main() -> int {{
  ops: [int -> int] = [mk_op({k1}, 1), mk_op({k2}, 2), mk_op({k3}, 3)];
  loop i {{
    initial .acc = 0;
    while i < {n};
    f: int -> int = ops[i mod 3] else #outOfBounds -> ((x: int) -> x);
    acc' = acc + f(i);
  }}.acc
}}
"#
    )
}

fn build_mutual_tco_state_machine_contify(rng: &mut SeedRng) -> String {
    let n = rng.range_i64(12, 30);
    let s0 = rng.range_i64(1, 9);
    format!(
        r#"local st_a(n: int, acc: int) -> int =
  if n <= 0 then acc
  else if (n mod 3) == 0 then st_b(n - 1, acc + n)
  else st_c(n - 1, acc + 2);

local st_b(n: int, acc: int) -> int =
  if n <= 0 then acc
  else st_c(n - 1, acc * 2 - 1);

local st_c(n: int, acc: int) -> int =
  if n <= 0 then acc
  else st_a(n - 1, (acc + n * 3) mod 100003);

main() -> int = st_a({n}, {s0});
"#
    )
}

fn build_continuation_failure_propagation(rng: &mut SeedRng) -> String {
    let lim = rng.range_i64(6, 14);
    let bad_at = rng.range_i64(2, 5);
    format!(
        r#"local step_a(k: int, acc: int) -> int | #badState =
  if k <= 0 then acc
  else if k == {bad_at} then #badState
  else step_b(k - 1, acc + k);

local step_b(k: int, acc: int) -> int | #badState =
  if k <= 0 then acc
  else step_a(k - 1, acc + 3);

local apply_div(f: int -> int | #divByZero, x: int) -> int | #divByZero = f(x);

main() -> int {{
  m1 = step_a({lim}, 0) else #badState -> -77;
  m2 = step_a(1, 5) else #badState -> -88;
  d_ok = apply_div(x -> 120 div x, 4) else #divByZero -> -99;
  d_err = apply_div(x -> 120 div x, 0) else #divByZero -> -111;
  m1 + m2 + d_ok + d_err
}}
"#
    )
}
