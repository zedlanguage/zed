//! Families 5 & 6 (40 seeded programs):
//! - Family 5 (`rc_reuse_tree_sroa_parfork`): `rc_reuse` algebraic-union `Tree`
//!   unique (`rc == 1`, `DismantleTake` + `TryReuse`) and aliased (`rc == 2`,
//!   CoW fallback) interacting with `#82` SROA, `#79` recursion, `#78` ParFork.
//! - Family 6 (`rc_borrow_struct_soa_bce`): `rc_borrow` struct/tuple-projected
//!   mutated containers (unique + aliased CoW) interacting with `#72` SoA BCE,
//!   `#73` `ElseHandle` `+1` offset, and `#81` HW math.

use super::{FuzzCase, Rng};

/// Family 5: 20 programs attacking `rc_reuse` tree reuse + aliasing (`rc == 1`
/// vs `rc == 2`) + `#82` SROA + `#78` ParFork + `#81` HW math.
pub fn generate_rc_reuse_tree_sroa_parfork(seed: u64, count: usize) -> Vec<FuzzCase> {
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(count);
    for idx in 0..count {
        let case_seed = rng.next_u64();
        let depth = rng.usize_range(2, 5);
        let iters = rng.usize_range(3, 11);
        let delta_mul = rng.range(3, 13);
        let shared_alias = rng.coin();
        let use_parfork = rng.coin();

        let alias_expr = if shared_alias {
            r#"orig = make_tree(depth, 1);
  rebuilt = rebuild_tree(orig, k);
  sum_tree(orig) * 1009 + sum_tree(rebuilt)"#
        } else {
            r#"t = loop i {
    initial cur = make_tree(depth, 1);
    while i < iters;
    cur' = rebuild_tree(cur, (i * k + 3) mod 997);
    cur'
  };
  sum_tree(t)"#
        };

        let main_body = if use_parfork {
            format!(
                r#"  a = run_tree({depth}, {iters}, {delta_mul});
  b = run_sroa_tree({iters});
  ok = (a > 0) &&& (b > 0);
  if ok {{ a + b }} else {{ a - b }}"#
            )
        } else {
            format!(
                r#"  a = run_tree({depth}, {iters}, {delta_mul});
  b = run_sroa_tree({iters});
  a + b"#
            )
        };

        let source = format!(
            r#"type Tree = #leaf | (int, Tree, Tree);
type TreeAcc = {{ total: int, steps: int, weight: f64 }};

local make_tree(depth: int[0..=8], seed: int) -> Tree =
  if depth == 0 {{ #leaf }} else {{
    (seed, make_tree(depth - 1, seed * 2 + 1), make_tree(depth - 1, seed * 2 + 2))
  }};

local rebuild_tree(t: Tree, delta: int) -> Tree = match t {{
  #leaf -> #leaf,
  (val, left, right) -> (
    (val + delta) mod 100003,
    rebuild_tree(left, delta),
    rebuild_tree(right, delta),
  ),
}};

local sum_tree(t: Tree) -> int = match t {{
  #leaf -> 0,
  (val, left, right) -> val + sum_tree(left) + sum_tree(right),
}};

local run_tree(depth: int[0..=8], iters: int, k: int) -> int {{
  {alias_expr}
}}

local run_sroa_tree(n: int) -> int {{
  st = loop i {{
    initial .a: TreeAcc = {{ .total = 0; .steps = 0; .weight = 0.5; }};
    while i < n;
    a' = a with {{
      total = a.total + i * {delta_mul},
      steps = a.steps + 1,
      weight = a.weight + sqrt(f64(i + 2))
    }};
  }}.a;
  st.total + st.steps + floor(st.weight)
}}

main() -> int {{
{main_body}
}}
"#
        );

        cases.push(FuzzCase {
            seed: case_seed,
            family: "rc_reuse_tree_sroa_parfork",
            name: format!("f5_rc_reuse_tree_{idx:02}"),
            source,
        });
    }
    cases
}

/// Family 6: 20 programs attacking `rc_borrow` struct/tuple-projected mutated
/// containers (unique + aliased CoW) + `#72` SoA BCE + `#73` `ElseHandle` `+1`
/// + `#81` HW math.
pub fn generate_rc_borrow_struct_soa_bce(seed: u64, count: usize) -> Vec<FuzzCase> {
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(count);
    for idx in 0..count {
        let case_seed = rng.next_u64();
        let len = rng.usize_range(4, 20);
        let alias_keep_orig = rng.coin();
        let cond_flag = rng.coin();
        let scale = rng.range(1, 5);

        let alias_tail = if alias_keep_orig {
            r#"  b1 = bump_gamma(bump_box(b0), true);
  s0 = sum_box_plus1(b0);
  s1 = sum_box_plus1(b1);
  t1 = bump_tuple((b1.n, b1.xs));
  s2 = read_tuple(t1);
  trunc((s0 + s1 + s2) * 10.0)"#
                .to_string()
        } else {
            format!(
                r#"  flag = {cond_flag};
  b1 = bump_box(b0);
  b2 = bump_gamma(b1, flag);
  s1 = sum_box_plus1(b2);
  t1 = bump_tuple((b2.n, b2.xs));
  s2 = read_tuple(t1);
  trunc((s1 + s2) * 10.0)"#
            )
        };

        let source = format!(
            r#"struct BoxArr {{ n: int, xs: [f64], ys: [f64] }}

local make_box(n: int) -> BoxArr {{
  xs = loop i {{
    initial .arr: [f64] = [];
    while i < n;
    arr' = arr.push(f64(i) * 0.5 + 1.0);
  }}.arr;
  ys = loop i {{
    initial .arr: [f64] = [];
    while i < n;
    arr' = arr.push(f64(i) * 0.25 - 0.5);
  }}.arr;
  BoxArr(n: n, xs: xs, ys: ys)
}}

local bump_box(b: BoxArr) -> BoxArr {{
  res = loop i {{
    initial .xs = b.xs;
    initial .ys = b.ys;
    while i < b.n;
    vx = xs[i] else #outOfBounds -> 0.0;
    vy = ys[i] else #outOfBounds -> 0.0;
    nx = vx + sqrt(vx * vx + 1.0) * 0.{scale};
    ny = f64(floor(vy + 1.25)) + 0.5;
    xs' = xs.set(i, nx) else #outOfBounds -> xs;
    ys' = ys.set(i, ny) else #outOfBounds -> ys;
  }};
  BoxArr(n: b.n, xs: res.xs, ys: res.ys)
}}

local sum_box_plus1(b: BoxArr) -> f64 = loop i {{
  initial .acc = 0.0;
  while i < b.n;
  v0 = b.xs[i] else #outOfBounds -> 0.0;
  v1 = b.xs[i + 1] else #outOfBounds -> 0.25;
  v2 = b.ys[i] else #outOfBounds -> 0.0;
  acc' = acc + v0 + v1 + f64(ceil(v2));
}}.acc;

local bump_gamma(b: BoxArr, flag: bool) -> BoxArr {{
  xs2 = if flag {{ b.xs.set(0, 7.5) else #outOfBounds -> b.xs }} else {{ b.xs }};
  BoxArr(n: b.n, xs: xs2, ys: b.ys)
}}

local bump_tuple(t: (int, [f64])) -> (int, [f64]) {{
  (n, xs) = t;
  xs2 = xs.set(0, 3.25) else #outOfBounds -> xs;
  (n, xs2)
}}

local read_tuple(t: (int, [f64])) -> f64 {{
  (_, xs) = t;
  xs[0] else #outOfBounds -> 0.0
}}

main() -> int {{
  b0 = make_box({len});
{alias_tail}
}}
"#
        );

        cases.push(FuzzCase {
            seed: case_seed,
            family: "rc_borrow_struct_soa_bce",
            name: format!("f6_rc_borrow_soa_{idx:02}"),
            source,
        });
    }
    cases
}
