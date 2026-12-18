//! Families 1 & 2 (40 seeded programs):
//! - Family 1 (`soa_bce_sroa_math`): `#72` SoA BCE (forward, reverse, strided,
//!   conditional flat-mut) + `#82` UMP-3A loop-carried record SROA (`with` +
//!   multi-stage helpers) + `#81` HW `sqrt`/`floor`/`ceil`/`trunc`.
//! - Family 2 (`sym_bce_unroll4_else_sroa`): `#73` Symbolic Loop BCE + 4x
//!   unroll boundary lengths (`0..=21`) + `ElseHandle` `+1` offset & `#divByZero`
//!   + `#82` UMP-3A loop-carried record SROA.

use super::{FuzzCase, Rng};

const HW_MATH_OPS: [&str; 4] = ["sqrt", "floor", "ceil", "trunc"];
const UNROLL4_LENS: [usize; 12] = [0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17];

/// Family 1: 20 programs combining `#72` SoA BCE (forward/reverse/strided/cond)
/// + `#82` UMP-3A loop-carried record SROA + `#81` HW math.
pub fn generate_soa_bce_sroa_math(seed: u64, count: usize) -> Vec<FuzzCase> {
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(count);
    for idx in 0..count {
        let case_seed = rng.next_u64();
        let n = rng.usize_range(4, 24);
        let stride = rng.usize_range(1, 3);
        let reverse = rng.coin();
        let conditional = rng.coin();
        let op_a = *rng.choose(&HW_MATH_OPS);
        let op_b = *rng.choose(&HW_MATH_OPS);
        let bias = rng.range(1, 9);
        let dt_num = rng.range(1, 5);
        let sroa_steps = rng.usize_range(5, 19);

        let math_expr_a = if op_a == "sqrt" {
            format!("sqrt(v0 * v0 + {bias}.25)")
        } else {
            format!("f64({op_a}(v0 * 1.375 - {bias}.5))")
        };
        let math_expr_b = if op_b == "sqrt" {
            "sqrt(v1 * v1 + 0.5)".to_string()
        } else {
            format!("f64({op_b}(v1 * 0.75 + 0.25))")
        };

        let soa_loop = if reverse {
            format!(
                r#"local soa_pass(n: int[1..=64], px: [f64], py: [f64], vx: [f64]) -> int {{
  res = loop {{
    initial i = n - 1;
    initial .a = px;
    initial .b = py;
    initial .c = vx;
    if i < 0 {{ break; }};
    v0 = a[i] else #outOfBounds -> 0.0;
    v1 = b[i] else #outOfBounds -> 0.0;
    v2 = c[i] else #outOfBounds -> 0.0;
    m0 = {math_expr_a};
    m1 = {math_expr_b};
    upd = if {cond_check} {{ v0 + m0 * 0.125 + v2 * 0.{dt_num} }} else {{ v0 }};
    a' = a.set(i, upd) else #outOfBounds -> a;
    b' = b.set(i, v1 + m1 * 0.25) else #outOfBounds -> b;
    c' = c.set(i, v2 + 0.05) else #outOfBounds -> c;
    i' = i - {stride};
  }};
  x0 = res.a[0] else #outOfBounds -> 0.0;
  y0 = res.b[n - 1] else #outOfBounds -> 0.0;
  trunc((x0 + y0) * 100.0)
}}"#,
                cond_check = if conditional { "i mod 2 == 0" } else { "true" }
            )
        } else {
            format!(
                r#"local soa_pass(n: int[1..=64], px: [f64], py: [f64], vx: [f64]) -> int {{
  res = loop {{
    initial i = 0;
    initial .a = px;
    initial .b = py;
    initial .c = vx;
    if i >= n {{ break; }};
    v0 = a[i] else #outOfBounds -> 0.0;
    v1 = b[i] else #outOfBounds -> 0.0;
    v2 = c[i] else #outOfBounds -> 0.0;
    m0 = {math_expr_a};
    m1 = {math_expr_b};
    upd = if {cond_check} {{ v0 + m0 * 0.125 + v2 * 0.{dt_num} }} else {{ v0 - 0.125 }};
    a' = a.set(i, upd) else #outOfBounds -> a;
    b' = b.set(i, v1 + m1 * 0.25) else #outOfBounds -> b;
    c' = c.set(i, v2 + 0.05) else #outOfBounds -> c;
    i' = i + {stride};
  }};
  x0 = res.a[0] else #outOfBounds -> 0.0;
  y0 = res.b[n - 1] else #outOfBounds -> 0.0;
  trunc((x0 + y0) * 100.0)
}}"#,
                cond_check = if conditional { "i mod 2 == 1" } else { "true" }
            )
        };

        let source = format!(
            r#"type AccRec = {{ x: int, y: int, z: f64, flag: bool }};

local mk_f64(n: int, off: f64) -> [f64] = loop i {{
  initial .out: [f64] = [];
  while i < n;
  out' = out.push(off + f64(i) * 0.5);
}}.out;

local sroa_stage1(r: AccRec, k: int) -> AccRec = {{
  .x = r.x + k + {bias};
  .y = r.y;
  .z = r.z + sqrt(f64(k * k + 1));
  .flag = r.flag;
}};

local sroa_stage2(r: AccRec) -> AccRec = {{
  .x = r.x + (if r.flag {{ 3 }} else {{ -2 }});
  .y = r.y + r.x;
  .z = f64(floor(r.z)) + 0.5;
  .flag = !r.flag;
}};

local run_sroa(n: int) -> int {{
  st = loop i {{
    initial .r: AccRec = {{ .x = {bias}; .y = 0; .z = 1.25; .flag = true; }};
    while i < n;
    r' = sroa_stage2(sroa_stage1(r, i));
  }}.r;
  st.x + st.y + ceil(st.z)
}}

{soa_loop}

main() -> int {{
  px = mk_f64({n}, 1.5);
  py = mk_f64({n}, -2.25);
  vx = mk_f64({n}, 0.75);
  soa_pass({n}, px, py, vx) + run_sroa({sroa_steps})
}}
"#
        );

        cases.push(FuzzCase {
            seed: case_seed,
            family: "soa_bce_sroa_math",
            name: format!("f1_soa_sroa_math_{idx:02}"),
            source,
        });
    }
    cases
}

/// Family 2: 20 programs combining `#73` Symbolic Loop BCE + 4x unroll
/// boundaries + `ElseHandle` `+1` offset / `#divByZero` + `#82` record SROA.
pub fn generate_sym_bce_unroll4_else_sroa(seed: u64, count: usize) -> Vec<FuzzCase> {
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(count);
    for idx in 0..count {
        let case_seed = rng.next_u64();
        let len = UNROLL4_LENS[idx % UNROLL4_LENS.len()];
        let sub_k = if len == 0 { 0 } else { rng.usize_range(0, len) };
        let base = if len <= 1 {
            0
        } else {
            rng.usize_range(0, len - 1)
        };
        let span = len.saturating_sub(base);
        let div_hole = rng.range(0, (len as i64).max(1));
        let rows = rng.usize_range(1, 4);
        let cols = rng.usize_range(1, 5);
        let oob_fallback = rng.range(-77, 99);
        let div_fallback = rng.range(101, 777);

        let source = format!(
            r#"type ScanState = {{ sum: int, hits: int, last: int }};

local mk_tbl(n: int) -> [int] = loop i {{
  initial .out: [int] = [];
  while i < n;
  out' = out.push((i * 19 + 7) mod 251);
}}.out;

local scan_plus_one(tbl: [int]) -> int {{
  st = loop i {{
    initial .s: ScanState = {{ .sum = 0; .hits = 0; .last = 0; }};
    while i < tbl.len;
    cur = tbl[i] else #outOfBounds -> {oob_fallback};
    nxt = tbl[i + 1] else #outOfBounds -> {oob_fallback};
    q = (120 / (i - {div_hole})) else #divByZero -> {div_fallback};
    s' = {{ .sum = s.sum + cur + nxt + q; .hits = s.hits + 1; .last = nxt; }};
  }}.s;
  st.sum + st.hits * 3 + st.last
}}

local scan_base_span(tbl: [int], base: int, k: int) -> int =
  if base >= 0 && k >= 0 && base + k <= tbl.len {{
    loop i {{
      initial .acc = 0;
      while i < k;
      v = tbl[base + i] else #_ -> 0;
      acc' = acc + v;
    }}.acc
  }} else {{
    -1
  }};

local scan_2d(grid: [int], rows: int, cols: int) -> int =
  if rows >= 0 && cols >= 0 && rows * cols <= grid.len {{
    loop r {{
      initial .tot = 0;
      while r < rows;
      row_base = r * cols;
      rs = loop c {{
        initial .acc = 0;
        while c < cols;
        v = grid[row_base + c] else #_ -> 0;
        acc' = acc + v;
      }}.acc;
      tot' = tot + rs;
    }}.tot
  }} else {{
    -2
  }};

main() -> int {{
  t = mk_tbl({len});
  g = mk_tbl({grid_len});
  s1 = scan_plus_one(t);
  s2 = scan_base_span(t, {base}, {span});
  s3 = scan_base_span(t, 0, {sub_k});
  s4 = scan_2d(g, {rows}, {cols});
  s1 + s2 + s3 + s4
}}
"#,
            grid_len = rows * cols
        );

        cases.push(FuzzCase {
            seed: case_seed,
            family: "sym_bce_unroll4_else_sroa",
            name: format!("f2_sym_bce_u4_else_{idx:02}"),
            source,
        });
    }
    cases
}
