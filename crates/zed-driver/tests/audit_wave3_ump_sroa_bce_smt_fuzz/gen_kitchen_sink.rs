//! Families 7 & 8 (40 seeded programs):
//! - Family 7 (`all_waves_simultaneous_int`): Full 7-wave simultaneous attack
//!   combining `#72` SoA BCE + `#73` Symbolic Loop BCE/4x-unroll/`ElseHandle` `+1`
//!   + `#78` ParFork + `#79` Tarjan depth 15/16/17 + `#81` HW math + `#82` SROA
//!   + `rc_reuse`/`rc_borrow` aliasing.
//! - Family 8 (`all_waves_ieee754_cryptosafe`): Full 7-wave simultaneous attack
//!   with edge IEEE-754 inputs (`+0.0`, `-0.0`, `-1.0`, `±Inf`, `NaN`, subnormal,
//!   huge, half-integers) and `@cryptosafe` barrier functions.

use super::gen_parfork_tarjan::build_acyclic_chain;
use super::{FuzzCase, Rng};

const DEPTHS: [usize; 3] = [15, 16, 17];
const EDGE_IEEE_INPUTS: [&str; 10] = [
    "0.0",
    "-0.0",
    "-1.0",
    "1.0 / 0.0",
    "-1.0 / 0.0",
    "0.0 / 0.0",
    "1.0e-310",
    "1.0e300",
    "-2.5",
    "2.5",
];

/// Family 7: 20 full 7-wave simultaneous adversarial programs.
pub fn generate_all_waves_simultaneous_int(seed: u64, count: usize) -> Vec<FuzzCase> {
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(count);
    for idx in 0..count {
        let case_seed = rng.next_u64();
        let depth = DEPTHS[idx % DEPTHS.len()];
        let n = rng.usize_range(5, 19);
        let tree_depth = rng.usize_range(2, 4);
        let salt = rng.range(1, 11);
        let hole = rng.range(1, (n as i64).max(2));
        let alias_box = rng.coin();
        let chain = build_acyclic_chain(depth, salt);

        let box_use = if alias_box {
            "b1 = mutate_box(b0); sum_box(b0) + sum_box(b1)"
        } else {
            "b1 = mutate_box(b0); sum_box(b1)"
        };

        let source = format!(
            r#"type Tree = #leaf | (int, Tree, Tree);
type Acc = {{ x: int, y: int, z: f64 }};
struct Box2 {{ n: int, xs: [f64], ys: [int] }}

{chain}

local rec_scc(d: int) -> int = if d <= 0 {{ 1 }} else {{ rec_scc(d - 1) + (d mod 3) }};

local mk_tree(d: int[0..=6], s: int) -> Tree =
  if d == 0 {{ #leaf }} else {{ (s, mk_tree(d - 1, s + 1), mk_tree(d - 1, s + 2)) }};

local reb_tree(t: Tree, k: int) -> Tree = match t {{
  #leaf -> #leaf,
  (v, l, r) -> ((v + k) mod 997, reb_tree(l, k), reb_tree(r, k)),
}};

local sum_tree(t: Tree) -> int = match t {{
  #leaf -> 0,
  (v, l, r) -> v + sum_tree(l) + sum_tree(r),
}};

local mk_box(n: int) -> Box2 {{
  xs = loop i {{ initial .a: [f64] = []; while i < n; a' = a.push(f64(i) + 0.5); }}.a;
  ys = loop i {{ initial .a: [int] = []; while i < n; a' = a.push((i * 7 + 1) mod 41); }}.a;
  Box2(n: n, xs: xs, ys: ys)
}}

local mutate_box(b: Box2) -> Box2 {{
  res = loop i {{
    initial .xs = b.xs;
    initial .ys = b.ys;
    while i < b.n;
    vx = xs[i] else #outOfBounds -> 0.0;
    vy = ys[i] else #outOfBounds -> 0;
    nxt = ys[i + 1] else #outOfBounds -> 3;
    xs' = xs.set(i, sqrt(vx * vx + 1.0) + f64(floor(vx * 0.5))) else #outOfBounds -> xs;
    ys' = ys.set(i, vy + nxt) else #outOfBounds -> ys;
  }};
  Box2(n: b.n, xs: res.xs, ys: res.ys)
}}

local sum_box(b: Box2) -> int {{
  st = loop i {{
    initial .a: Acc = {{ .x = 0; .y = 0; .z = 0.0; }};
    while i < b.n;
    vx = b.xs[i] else #outOfBounds -> 0.0;
    vy = b.ys[i] else #outOfBounds -> 0;
    q = (60 / (i - {hole})) else #divByZero -> 19;
    a' = a with {{ x = a.x + vy + q, y = a.y + 1, z = a.z + f64(ceil(vx)) }};
  }}.a;
  st.x + st.y + trunc(st.z)
}}

main() -> int {{
  b0 = mk_box({n});
  bv = {{ {box_use} }};
  t0 = mk_tree({tree_depth}, {salt});
  t1 = reb_tree(t0, {salt});
  tv = sum_tree(t0) + sum_tree(t1);
  ok = (c{depth}({salt}) > 0) &&& (rec_scc({depth}) > 0);
  if ok {{ bv + tv + c{depth}(2) }} else {{ bv - tv }}
}}
"#
        );

        cases.push(FuzzCase {
            seed: case_seed,
            family: "all_waves_simultaneous_int",
            name: format!("f7_all_waves_int_{idx:02}"),
            source,
        });
    }
    cases
}

/// Family 8: 20 full 7-wave simultaneous adversarial programs with IEEE-754
/// edge inputs (`±0.0`, `-1.0`, `±Inf`, `NaN`, subnormal, huge, half-ints)
/// and `@cryptosafe` barrier functions.
pub fn generate_all_waves_ieee754_cryptosafe(seed: u64, count: usize) -> Vec<FuzzCase> {
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(count);
    for idx in 0..count {
        let case_seed = rng.next_u64();
        let e0 = EDGE_IEEE_INPUTS[idx % EDGE_IEEE_INPUTS.len()];
        let e1 = EDGE_IEEE_INPUTS[(idx * 3 + 1) % EDGE_IEEE_INPUTS.len()];
        let e2 = EDGE_IEEE_INPUTS[(idx * 5 + 2) % EDGE_IEEE_INPUTS.len()];
        let n = rng.usize_range(4, 17);
        let cs_n = rng.usize_range(2, 16);

        let source = format!(
            r#"type CsRec = {{ x: int, y: int, f: f64 }};

@cryptosafe
local cs_sroa(n: int[1..=32]) -> int {{
  r = loop i {{
    initial .b: CsRec = {{ .x = 1; .y = 2; .f = 0.5; }};
    while i < n;
    b' = {{ .x = b.x + i; .y = b.y + 3; .f = b.f + 0.25; }};
  }}.b;
  r.x + r.y
}}

local classify_ieee(v: f64) -> int {{
  s = sqrt(v);
  c_s = if s != s {{ 1 }} else if s == 0.0 {{ if (1.0 / s) < 0.0 {{ 2 }} else {{ 3 }} }}
    else if s == (1.0 / 0.0) {{ 4 }} else if s > 1.0e12 {{ 5 }} else {{ trunc(s) }};
  fin = v == v && v > -1.0e12 && v < 1.0e12;
  c_f = if fin {{ floor(v) }} else {{ 5 }};
  c_c = if fin {{ ceil(v) }} else {{ 6 }};
  c_t = if fin {{ trunc(v) }} else {{ 7 }};
  c_s * 17 + c_f * 5 + c_c * 3 + c_t
}}

local loop_edges(n: int) -> int {{
  arr = [{e0}, {e1}, {e2}, -0.5, 0.5, 1.5, -1.5, 4.0];
  st = loop i {{
    initial .r: CsRec = {{ .x = 0; .y = 0; .f = 0.0; }};
    while i < n;
    k = i mod arr.len;
    v = arr[k];
    nxt = arr[k + 1] else #outOfBounds -> -0.0;
    r' = r with {{
      x = r.x + classify_ieee(v),
      y = r.y + classify_ieee(nxt),
      f = r.f + 0.25
    }};
  }}.r;
  st.x + st.y
}}

main() -> int {{
  a = loop_edges({n});
  b = cs_sroa({cs_n});
  ok = (a != 0) ||| (b > 0);
  if ok {{ a + b }} else {{ b }}
}}
"#
        );

        cases.push(FuzzCase {
            seed: case_seed,
            family: "all_waves_ieee754_cryptosafe",
            name: format!("f8_ieee_cs_{idx:02}"),
            source,
        });
    }
    cases
}
