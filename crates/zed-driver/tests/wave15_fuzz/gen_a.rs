//! Deterministic adversarial pure-Zed generators for Wave 15 Families 1-4:
//! - Family 1 (`#158`): `f64` NaN canonicalization sinking, `-0.0` vs `+0.0`, boxed/unboxed NaNs.
//! - Family 2 (`#159`): Form-2 & Form-3 loop bounds-check elim (`len = 0,1,2,n-1,n`) + negative controls.
//! - Family 3 (`#160`): Caller-growth-bounded inliner + cold `else` recovery arms.
//! - Family 4 (`#161`): `i64::MAX`/`i64::MIN` overflow-to-`BigInt` boundary ops + masked shifts/neg/abs.

use std::fmt::Write as _;

use super::Rng;

fn gen_f1_boxed_and_zero(variant: usize, idx: usize, c1: f64, c2: f64, iters: usize) -> String {
    if variant == 0 {
        let nan_expr = match (idx / 4) % 4 {
            0 => "-(x / x)",
            1 => "(1.0 / x) - (1.0 / x)",
            2 => "x * (1.0 / x)",
            _ => "sqrt(-1.0 - x)",
        };
        format!(
            r#"
boxed_nan(x: f64 | #none) -> f64 | #none {{
  match x {{
    #none -> #none,
    _ -> {{
      t1 = {nan_expr};
      t2 = (t1 * {c1:.3} + {c2:.3}) - t1 * 0.5;
      -t2
    }}
  }}
}}
main() -> f64 | #none = boxed_nan(0.0);
"#
        )
    } else {
        format!(
            r#"
check_signed_zero(k: int) -> int {{
  zp = 0.0;
  zn = -0.0;
  z_add = zn + zp;
  z_neg = zn + zn;
  z_mul = zn * {c1:.3};
  n1 = 0.0 / 0.0;
  n2 = -(0.0 / 0.0);
  n3 = sqrt(-1.0);
  arr = [n1, n2, n3, zp, zn];
  ok_z = (zp == zn)
    && ((1.0 / zp) > 0.0)
    && ((1.0 / zn) < 0.0)
    && ((1.0 / z_add) > 0.0)
    && ((1.0 / z_neg) < 0.0)
    && ((1.0 / z_mul) < 0.0);
  ok_n = (arr[0] else #_ -> 0.0) != (arr[0] else #_ -> 0.0)
    && (arr[2] else #_ -> 0.0) != (arr[2] else #_ -> 0.0);
  if ok_z && ok_n {{ 100 + k }} else {{ -1 }}
}}
main() -> int = check_signed_zero({iters});
"#
        )
    }
}

/// Family 1 (`#158`): Demand-driven `f64` NaN canonicalization sinking,
/// `-0.0` vs `+0.0` sign bit preservation, and boxed/unboxed NaN propagation.
pub fn gen_f1_nan_sink(idx: usize, rng: &mut Rng) -> String {
    let variant = idx % 4;
    let c1 = (rng.range(9) as f64) * 0.25 + 0.5;
    let c2 = (rng.range(7) as f64) * 0.125 + 0.25;
    let iters = 4 + rng.range(10);
    if variant < 2 {
        return gen_f1_boxed_and_zero(variant, idx, c1, c2, iters);
    }
    if variant == 2 {
        let seed_lit = if idx % 8 == 2 { "0.0 / 0.0" } else { "1.25" };
        format!(
            r#"
horner(x: f64) -> f64 = ((({c1:.3} * x - {c2:.3}) * x + 1.5) * x - 0.75) * x + 1.0;
boxed_loop(n: int, seed: f64 | #none) -> f64 | #none = loop i {{
  initial .acc = seed;
  while i < n;
  acc' = match acc {{
    #none -> #none,
    _ -> {{
      v = horner(acc * 0.01 + f64(i) * 0.02 + 0.1);
      acc + v * 0.125
    }}
  }};
}}.acc;
main() -> int {{
  r = boxed_loop({iters}, {seed_lit});
  match r {{
    #none -> -2,
    _ -> if r != r {{ 777 }} else {{ if r > 0.0 {{ 1 }} else {{ 0 }} }}
  }}
}}
"#
        )
    } else {
        let arg = if idx % 8 == 7 { "#none" } else { "0.0 / 0.0" };
        format!(
            r#"
mix_nan(a: f64 | #none, b: f64) -> f64 | #none {{
  match a {{
    #none -> #none,
    _ -> {{
      p = a * b + {c1:.3};
      q = p - a / (b * b + 1.0);
      -(q * {c2:.3} + p)
    }}
  }}
}}
main() -> int {{
  out = mix_nan({arg}, {c1:.3});
  match out {{
    #none -> 42,
    _ -> if out != out {{ 99 }} else {{ 0 }}
  }}
}}
"#
        )
    }
}

fn gen_f2_safe_forms(mode: usize, n: usize, seed: usize) -> String {
    if mode == 0 {
        format!(
            r#"
mk(n: int) -> [int] = loop i {{
  initial out: [int] = [];
  while i < n;
  out' = out.push(i * 3 + {seed});
  out'
}};
sum_form3(xs: [int]) -> int = loop i {{
  initial acc = 0;
  while i < xs.len;
  cur = xs[i] else #outOfBounds -> -999;
  prv = xs[i - 1] else #outOfBounds -> 7;
  nxt = xs[i + 1] else #outOfBounds -> 11;
  acc' = acc + cur * 2 + prv + nxt;
  acc'
}};
main() -> int = sum_form3(mk({n}));
"#
        )
    } else {
        format!(
            r#"
mk(n: int) -> [f64] = loop i {{
  initial out: [f64] = [];
  while i < n;
  out' = out.push(f64(i + {seed}) * 0.5);
  out'
}};
dot_form2(xs: [f64], ys: [f64]) -> f64 = {{
  res = loop {{
    initial i = 0;
    initial .acc = 0.0;
    if i >= xs.len {{ break; }};
    a = xs[i] else #outOfBounds -> -100.0;
    b = ys[i] else #outOfBounds -> -100.0;
    acc' = acc + a * b;
    i' = i + 1;
  }};
  res.acc
}};
main() -> int {{
  xs = mk({n});
  ys = mk({n});
  d = dot_form2(xs, ys);
  if d >= 0.0 {{ 10 + xs.len }} else {{ -1 }}
}}
"#
        )
    }
}

fn gen_f2_negative_controls(n: usize, seed: usize) -> String {
    format!(
        r#"
mk(n: int) -> [int] = loop i {{
  initial out: [int] = [];
  while i < n;
  out' = out.push(i * 5 + {seed});
  out'
}};
neg_start(xs: [int]) -> int = {{
  res = loop {{
    initial i = -1;
    initial .acc = 0;
    if i >= xs.len {{ break; }};
    v = xs[i] else #outOfBounds -> -100;
    acc' = acc + v;
    i' = i + 1;
  }};
  res.acc
}};
oob_at_len(xs: [int]) -> int = {{
  res = loop {{
    initial i = 0;
    initial .acc = 0;
    if i > xs.len {{ break; }};
    v = xs[i] else #outOfBounds -> -200;
    acc' = acc + v;
    i' = i + 1;
  }};
  res.acc
}};
mutated_len(xs: [int]) -> int = {{
  res = loop {{
    initial i = 0;
    initial a = xs;
    initial .acc = 0;
    if i >= xs.len {{ break; }};
    v = a[i] else #outOfBounds -> -50;
    acc' = acc + v;
    a' = if i == 0 {{ [] }} else {{ a }};
    i' = i + 1;
  }};
  res.acc
}};
main() -> int {{
  xs = mk({n});
  neg_start(xs) + oob_at_len(xs) + mutated_len(xs)
}}
"#
    )
}

/// Family 2 (`#159`): Form-2 and Form-3 loop bounds-check & `ElseHandle` elimination
/// across `len = 0, 1, 2, n-1, n` plus mutated-length & OOB fail-closed negative controls.
pub fn gen_f2_bounds_elim(idx: usize, rng: &mut Rng) -> String {
    let lens = [0usize, 1, 2, 7, 16];
    let n = lens[idx % lens.len()];
    let mode = (idx / lens.len()) % 4;
    let seed = 1 + rng.range(13);
    if mode < 2 {
        return gen_f2_safe_forms(mode, n, seed);
    }
    if mode == 2 {
        gen_f2_negative_controls(n, seed)
    } else {
        format!(
            r#"
mk(n: int) -> [int] = loop i {{
  initial out: [int] = [];
  while i < n;
  out' = out.push(i * 7 + {seed});
  out'
}};
@cryptosafe
cs_sum(xs: [int]) -> int = loop i {{
  initial acc = 0;
  while i < xs.len;
  v = xs[i] else #outOfBounds -> -33;
  acc' = acc + v;
  acc'
}};
tail_probe(xs: [int]) -> int {{
  a = xs[xs.len - 1] else #outOfBounds -> -11;
  b = xs[xs.len] else #outOfBounds -> -22;
  a + b
}}
main() -> int {{
  xs = mk({n});
  cs_sum(xs) + tail_probe(xs)
}}
"#
        )
    }
}

/// Family 3 (`#160`): Caller-growth-bounded inliner + cold `ElseHandle` recovery arms
/// (both taken and not-taken) + hot `Theta` leaf SROA helpers.
pub fn gen_f3_inliner_cold_else(idx: usize, rng: &mut Rng) -> String {
    let calls = 4 + (idx % 4) * 3;
    let take_cold = idx % 2 == 0;
    let seed = 2 + rng.range(15);
    let divisor_expr = if take_cold { "0" } else { "(seed + 1)" };
    let mut chain = String::new();
    let _ = writeln!(chain, "  s0 = med_step(seed, seed + 1, 3);");
    for k in 1..calls {
        let prev = k - 1;
        let m = [3usize, 5, 7][k % 3];
        let _ = writeln!(chain, "  s{k} = med_step(s{prev}, seed + {k}, {m});");
    }
    let last = calls - 1;
    let iters = 6 + rng.range(10);
    format!(
        r#"
type Body = {{ px: int, vx: int, bias: int }};

cold_recover(x: int, k: int) -> int {{
  a = (x * 3 + k) + 7;
  b = (a * 5 - x) + 11;
  c = (b + a * 2) - k;
  d = (c * 3 + b) - 13;
  e = (d + c - a) + 17;
  (e * 2 + d) - b
}}

med_step(p: int, v: int, m: int) -> int {{
  t0 = (p * 3 + v * 5) - m;
  t1 = (t0 + p * 2) - (v * 3) + 7;
  t2 = (t1 * 2 + t0) - (m * 4) + 11;
  t3 = (t2 - t1 + p) + (v * 2) - 5;
  (t3 + t2 - t0) mod 997
}}

leaf_advance(b: Body) -> Body = {{
  .px = b.px + b.vx + b.bias;
  .vx = b.vx + 1;
  .bias = b.bias;
}};

solver(seed: int) -> int {{
{chain}  q = (s{last} / {divisor_expr}) else #divByZero -> cold_recover(s{last}, seed);
  arr = [s0, s{last}];
  e = arr[{calls}] else #outOfBounds -> cold_recover(q, 5);
  (q + e) mod 10000
}}

hot_sroa(n: int) -> int {{
  loop i {{
    initial .b: Body = {{ .px = 0; .vx = 2; .bias = {seed}; }};
    while i < n;
    b' = leaf_advance(b);
  }}.b.px
}}

main() -> int = solver({seed}) + hot_sroa({iters});
"#
    )
}

/// Family 4 (`#161`): `i64::MAX`/`i64::MIN` overflow-to-`BigInt` boundary arithmetic,
/// shifts by `0, 1, 62, 63, 64`, `-min64`, `abs(min64)`, and `IntDomain`-bounded fast loops.
pub fn gen_f4_int64_overflow(idx: usize, rng: &mut Rng) -> String {
    let variant = idx % 4;
    let delta = (rng.range(5) as i64) + 1;
    let n = 16 + rng.range(32);
    if variant == 0 {
        format!(
            r#"
dyn_max(z: int) -> int = 9223372036854775807 + z;
dyn_min(z: int) -> int = (-9223372036854775807 - 1) + z;
main() -> int {{
  mx = dyn_max(0);
  mn = dyn_min(0);
  a = mx + {delta};
  b = mn - {delta};
  c = a + b;
  d = (-mn) - mx;
  e = abs(mn) - mx;
  c + d + e
}}
"#
        )
    } else if variant == 1 {
        let sh = [0usize, 1, 62, 63, 64][(idx / 4) % 5];
        format!(
            r#"
dyn_one(z: int) -> int = 1 + z;
dyn_min(z: int) -> int = (-9223372036854775807 - 1) + z;
main() -> int {{
  x = shl(dyn_one(0), {sh});
  y = shr(dyn_min(0), 1);
  z = shr(dyn_min(0), 63);
  (x mod 1000003) + (y mod 1000003) + z
}}
"#
        )
    } else if variant == 2 {
        format!(
            r#"
bounded_loop(n: int) -> int {{
  loop i {{
    initial .acc = 0;
    while i < n;
    lo = bitAnd(i, 1023);
    hi = bitAnd(shr(i, 4), 255);
    d = lo * 3 - hi + bitAnd(acc, 65535);
    acc' = d + abs(-hi);
  }}.acc
}}
dyn_min(z: int) -> int = (-9223372036854775807 - 1) + z;
main() -> int {{
  m = dyn_min(0);
  ov = (m * -1) - 9223372036854775807;
  bounded_loop({n}) + ov
}}
"#
        )
    } else {
        format!(
            r#"
dyn_val(x: int, z: int) -> int = x + z;
main() -> int {{
  mn = dyn_val(-9223372036854775807 - 1, 0);
  q = (mn / -1) else #divByZero -> -99;
  big = dyn_val(3037000500, 0) * dyn_val(3037000500, {delta});
  (q - 9223372036854775807) + (big mod 999983)
}}
"#
        )
    }
}
