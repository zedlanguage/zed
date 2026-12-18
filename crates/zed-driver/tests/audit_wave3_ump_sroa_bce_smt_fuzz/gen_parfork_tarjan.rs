//! Families 3 & 4 (40 seeded programs):
//! - Family 3 (`parfork_sroa_math_bce`): `#78` `ParFork` (`&&&` / `|||`) scalar
//!   elision interacting with `#82` SROA loops, `#73` Symbolic Loop BCE +
//!   `ElseHandle` `+1`, and `#81` HW `sqrt`/`floor`/`ceil`/`trunc`.
//! - Family 4 (`tarjan_depth_15_16_17_sroa`): `#79` Tarjan SCC stack-guard
//!   unboxing (acyclic chains & mutual/self-recursive SCCs at depths `15`, `16`,
//!   `17`) interacting with `#82` SROA, `#81` HW math, and `#78` `ParFork`.

use super::{FuzzCase, Rng};

const DEPTHS_15_16_17: [usize; 3] = [15, 16, 17];

/// Family 3: 20 programs attacking `#78` ParFork scalar elision + `#82` SROA +
/// `#73` BCE/ElseHandle + `#81` HW math.
pub fn generate_parfork_sroa_math_bce(seed: u64, count: usize) -> Vec<FuzzCase> {
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(count);
    for idx in 0..count {
        let case_seed = rng.next_u64();
        let n1 = rng.usize_range(5, 21);
        let n2 = rng.usize_range(5, 21);
        let thresh_a = rng.range(10, 80);
        let thresh_b = rng.range(10, 80);
        let use_and = rng.coin();
        let op = if use_and { "&&&" } else { "|||" };
        let hole = rng.range(1, 10);

        let source = format!(
            r#"type PairState = {{ a: int, b: int, f: f64 }};

local mk_arr(n: int) -> [int] = loop i {{
  initial .out: [int] = [];
  while i < n;
  out' = out.push((i * 13 + 3) mod 97);
}}.out;

local branch_left(n: int) -> int {{
  arr = mk_arr(n);
  st = loop i {{
    initial .s: PairState = {{ .a = 1; .b = 2; .f = 0.5; }};
    while i < arr.len;
    v = arr[i] else #outOfBounds -> 0;
    nxt = arr[i + 1] else #outOfBounds -> 7;
    s' = {{
      .a = s.a + v + nxt;
      .b = s.b + ((50 / (i - {hole})) else #divByZero -> 11);
      .f = s.f + sqrt(f64(v + 1));
    }};
  }}.s;
  st.a + st.b + floor(st.f)
}}

local branch_right(n: int) -> int {{
  st = loop i {{
    initial .s: PairState = {{ .a = 0; .b = 5; .f = 1.25; }};
    while i < n;
    x = f64(i) * 0.375 - 1.5;
    s' = {{
      .a = s.a + ceil(x);
      .b = s.b + trunc(x);
      .f = s.f + sqrt(x * x + 1.0);
    }};
  }}.s;
  st.a + st.b + trunc(st.f * 4.0)
}}

main() -> (bool, int) {{
  ok = (branch_left({n1}) > {thresh_a}) {op} (branch_right({n2}) > {thresh_b});
  v = if ok {{ branch_left({n1}) - branch_right({n2}) }} else {{ branch_right({n2}) + 17 }};
  (ok, v)
}}
"#
        );

        cases.push(FuzzCase {
            seed: case_seed,
            family: "parfork_sroa_math_bce",
            name: format!("f3_parfork_sroa_bce_{idx:02}"),
            source,
        });
    }
    cases
}

/// Builds an acyclic call chain `c0 -> c1 -> ... -> c{depth}` where each frame
/// runs a tiny SROA/math expression to stress `#79` Tarjan SCC acyclic depth
/// boundaries (`15`, `16`, `17`).
pub fn build_acyclic_chain(depth: usize, salt: i64) -> String {
    let mut s = format!(
        "local c0(x: int) -> int = x * 3 + {salt} + \
         floor(sqrt(f64(x * x + 4)));\n"
    );
    for d in 1..=depth {
        let p = d - 1;
        s.push_str(&format!(
            "local c{d}(x: int) -> int {{ u = c{p}(x + 1); \
             if u mod 2 == 0 {{ u + {d} }} else {{ u - 1 }} }}\n"
        ));
    }
    s
}

/// Family 4: 20 programs attacking `#79` Tarjan SCC stack-guard unboxing at
/// exact depths `15`, `16`, `17` (both acyclic chains and self/mutual recursion)
/// interacting with `#82` SROA, `#81` HW math, and `#78` ParFork.
pub fn generate_tarjan_depth_15_16_17_sroa(seed: u64, count: usize) -> Vec<FuzzCase> {
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(count);
    for idx in 0..count {
        let case_seed = rng.next_u64();
        let depth = DEPTHS_15_16_17[idx % DEPTHS_15_16_17.len()];
        let salt = rng.range(1, 13);
        let init_x = rng.range(1, 7);
        let loop_n = rng.usize_range(4, 14);
        let use_mutual = rng.coin();
        let chain = build_acyclic_chain(depth, salt);

        let rec_block = if use_mutual {
            format!(
                r#"local scc_a(d: int, acc: int) -> int =
  if d <= 0 {{ acc + {salt} }} else {{ scc_b(d - 1, acc + d) + 1 }};

local scc_b(d: int, acc: int) -> int =
  if d <= 0 {{ acc - 1 }} else {{ scc_a(d - 1, acc + (d mod 3)) + 2 }};"#
            )
        } else {
            format!(
                r#"local scc_a(d: int, acc: int) -> int =
  if d <= 0 {{ acc + {salt} }} else {{ scc_a(d - 1, acc + d * 2) + 1 }};"#
            )
        };

        let source = format!(
            r#"type StepRec = {{ acc: int, bias: f64 }};

{chain}
{rec_block}

local combine(n: int) -> int {{
  st = loop i {{
    initial .r: StepRec = {{ .acc = 0; .bias = 0.5; }};
    while i < n;
    a_val = c{depth}(i + {init_x});
    r' = r with {{ acc = r.acc + a_val, bias = r.bias + sqrt(f64(i + 1)) }};
  }}.r;
  st.acc + trunc(st.bias)
}}

main() -> int {{
  ok = (c{depth}({init_x}) > 0) &&& (scc_a({depth}, {init_x}) > 0);
  base = combine({loop_n});
  if ok {{ base + scc_a({depth}, 3) }} else {{ base }}
}}
"#
        );

        cases.push(FuzzCase {
            seed: case_seed,
            family: "tarjan_depth_15_16_17_sroa",
            name: format!("f4_tarjan_d{depth}_{idx:02}"),
            source,
        });
    }
    cases
}
