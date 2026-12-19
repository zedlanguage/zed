//! Families 3 & 4 of Wave 6 SMT Differential Fuzzer:
//! - Family 3 (20 programs): Iterative Tarjan SCC Stack-Guard & Return-ABI Unboxing
//!   (`#79`, `370bb2f20`) — mutually recursive 2-, 3-, and 4-node SCCs returning scalars,
//!   tuples, records, and sum types; mixed tail/non-tail cycles; deep recursion near
//!   boundary depths.
//! - Family 4 (24 programs): Hardware `vsqrtsd`/`fsqrt` & Prelude `floor`/`ceil`/`trunc`
//!   (`#81`, `d1369b205`) — adversarial float matrix (`-0.0`, `+0.0`, subnormals, exact
//!   integers, half-integers, `1e-9`, `1e12`, `floor(log10)` patterns, chained ops).

use std::error::Error;

use super::prng::{FamilySummary, SeededRng, assert_4way_program, assert_elf_and_zero_leaks};

fn gen_tarjan_2node_tuple(depth: usize, seed: usize) -> String {
    format!(
        r#"
local even_step(n: int, acc: int) -> (int, int) = if n <= 0 {{
  (acc, 1)
}} else {{
  (v, c) = odd_step(n - 1, (acc + n * 3) mod 1000003);
  (v + 1, c + 1)
}};

local odd_step(n: int, acc: int) -> (int, int) = if n <= 0 {{
  (acc, 0)
}} else {{
  even_step(n - 1, (acc + n * 5 + {seed}) mod 1000003)
}};

main() -> int {{
  (a, b) = even_step({depth}, {seed});
  a * 31 + b
}}
"#
    )
}

fn gen_tarjan_3node_record(depth: usize, seed: usize) -> String {
    format!(
        r#"
type Pair = {{ a: int, b: int }};

local mk_pair(a: int, b: int) -> Pair = {{ .a = a; .b = b; }};

local scc_a(n: int, x: int) -> Pair = if n <= 0 {{
  mk_pair(x, {seed})
}} else {{
  r = scc_b(n - 1, (x + n) mod 999983);
  mk_pair(r.a + 2, r.b + 1)
}};

local scc_b(n: int, x: int) -> Pair = if n <= 0 {{
  mk_pair(x + 1, 2)
}} else {{
  scc_c(n - 1, (x * 3 + 1) mod 999983)
}};

local scc_c(n: int, x: int) -> Pair = if n <= 0 {{
  mk_pair(x + 3, 4)
}} else {{
  r = scc_a(n - 1, (x + 7) mod 999983);
  mk_pair(r.a, r.b + 3)
}};

main() -> int {{
  r = scc_a({depth}, {seed});
  r.a * 17 + r.b
}}
"#
    )
}

fn gen_tarjan_4node_sum(depth: usize, seed: usize) -> String {
    format!(
        r#"
type Res = #ok(int) | #err(int);

local n0(k: int, v: int) -> Res = if k <= 0 {{
  if v mod 2 == 0 {{ #ok(v) }} else {{ #err(v) }}
}} else {{
  n1(k - 1, (v + k + 1) mod 100003)
}};

local n1(k: int, v: int) -> Res = if k <= 0 {{
  #ok(v + 10)
}} else {{
  match n2(k - 1, (v + 3) mod 100003) {{
    #ok(x) -> #ok((x + 1) mod 100003),
    #err(e) -> #err((e + 2) mod 100003),
  }}
}};

local n2(k: int, v: int) -> Res = if k <= 0 {{
  #err(v + 20)
}} else {{
  n3(k - 1, (v + k * 2) mod 100003)
}};

local n3(k: int, v: int) -> Res = if k <= 0 {{
  #ok(v + 30)
}} else {{
  n0(k - 1, (v + {seed}) mod 100003)
}};

main() -> int {{
  match n0({depth}, {seed}) {{
    #ok(x) -> x * 2,
    #err(e) -> e * 2 + 1,
  }}
}}
"#
    )
}

fn gen_tarjan_acyclic_wrapper(depth: usize, seed: usize) -> String {
    format!(
        r#"
local leaf_mix(a: int, b: int) -> int = (a * 7 + b * 11) mod 1000003;

local ping(n: int, x: int) -> int = if n <= 0 {{
  leaf_mix(x, {seed})
}} else {{
  pong(n - 1, (x + n) mod 1000003) + 1
}};

local pong(n: int, x: int) -> int = if n <= 0 {{
  leaf_mix({seed}, x)
}} else {{
  ping(n - 1, (x + 2 * n) mod 1000003)
}};

main() -> int {{
  ping({depth}, {seed}) + pong({depth}, {seed} + 3)
}}
"#
    )
}

fn gen_tarjan_scc_case(rng: &mut SeededRng, idx: usize) -> String {
    let depth = *rng.pick(&[0usize, 1, 8, 24, 64, 140]);
    let seed = 1 + rng.gen_range(29);
    match idx % 4 {
        0 => gen_tarjan_2node_tuple(depth, seed),
        1 => gen_tarjan_3node_record(depth, seed),
        2 => gen_tarjan_4node_sum(depth, seed),
        _ => gen_tarjan_acyclic_wrapper(depth, seed),
    }
}

/// Family 3: 20 deterministic Tarjan SCC stack-guard & return-ABI unboxing programs.
pub fn run_family_3_tarjan_scc() -> Result<FamilySummary, Box<dyn Error>> {
    let mut rng = SeededRng::new(0x5761_7665_3603_5CC3);
    let mut summary = FamilySummary::default();
    for idx in 0..20 {
        let src = gen_tarjan_scc_case(&mut rng, idx);
        let tag = format!("wave6_f3_tarjan_{idx:02}");
        let rep = assert_4way_program(&tag, &src)?;
        summary.record(rep.aot_size_bytes);
        if idx % 5 == 0 {
            let _ = assert_elf_and_zero_leaks(&format!("{tag}_elf"), &src)?;
        }
    }
    Ok(summary)
}

const ADVERSARIAL_FLOATS: &[&str] = &[
    "-0.0",
    "0.0",
    "5e-324",
    "1e-310",
    "-10.0",
    "-2.5",
    "-1.5",
    "-0.5",
    "0.5",
    "1.5",
    "2.5",
    "10.0",
    "1e-9",
    "1e12",
    "0.31",
    "97.0",
    "100.0",
    "0.001",
    "2.0",
    "9.0",
    "16.25",
    "-3.9999999",
    "42.0000001",
    "1024.5",
];

fn gen_math_hw_case(rng: &mut SeededRng, idx: usize) -> String {
    let x0 = ADVERSARIAL_FLOATS[idx % ADVERSARIAL_FLOATS.len()];
    let x1 = *rng.pick(ADVERSARIAL_FLOATS);
    let x2 = *rng.pick(ADVERSARIAL_FLOATS);
    let mode = idx % 3;
    match mode {
        0 => format!(
            // Direct floor / ceil / trunc + non-negative sqrt on adversarial values.
            r#"
local safe_sqrt(x: f64) -> f64 = if x < 0.0 {{ sqrt(-x) }} else {{ sqrt(x) }};

local eval_one(x: f64) -> int {{
  a = floor(x);
  b = ceil(x);
  c = trunc(x);
  d = safe_sqrt(x);
  a + b + c + floor(d) + ceil(d) + trunc(d)
}}

main() -> int {{
  eval_one({x0}) + eval_one({x1}) + eval_one({x2})
}}
"#
        ),
        1 => format!(
            // Chained sqrt / floor / ceil / trunc inside a Theta loop (0 B heap).
            r#"
main() -> int {{
  xs = [{x0}, {x1}, {x2}, -0.0, 0.0, -2.5, 2.5, 0.001, 97.0, 100.0];
  loop i {{
    initial .acc = 0;
    while i < xs.len;
    v = xs[i] else #outOfBounds -> 0.0;
    mag = if v < 0.0 {{ -v }} else {{ v }};
    r = sqrt(mag + 1.0);
    acc' = acc + floor(v) - ceil(v) + trunc(r) + floor(sqrt(r));
  }}.acc
}}
"#
        ),
        _ => format!(
            // Log10-style magnitude bucketing via repeated *10 / /10 + floor/ceil/trunc/sqrt.
            r#"
local mag_floor(r: f64) -> int {{
  x = if r <= 0.0 {{ 1.0 }} else {{ r }};
  e_up = loop {{
    initial .v = x;
    initial .e = 0;
    if v < 10.0 {{ break; }};
    v' = v / 10.0;
    e' = e + 1;
  }};
  e_dn = loop {{
    initial .v = e_up.v;
    initial .e = e_up.e;
    if v >= 1.0 {{ break; }};
    v' = v * 10.0;
    e' = e - 1;
  }};
  e_dn.e
}}

main() -> (int, f64) {{
  a = mag_floor(0.31) + mag_floor(97.0) + mag_floor(100.0) + mag_floor(0.001)
    + floor({x0}) + ceil({x1}) + trunc({x2});
  f = sqrt(if {x0} < 0.0 {{ -({x0}) }} else {{ {x0} }});
  (a, f)
}}
"#
        ),
    }
}

/// Family 4: 24 deterministic Hardware `vsqrtsd`/`fsqrt` & Prelude `floor`/`ceil`/`trunc` programs.
pub fn run_family_4_math_hw() -> Result<FamilySummary, Box<dyn Error>> {
    let mut rng = SeededRng::new(0x5761_7665_3604_F640);
    let mut summary = FamilySummary::default();
    for idx in 0..24 {
        let src = gen_math_hw_case(&mut rng, idx);
        let tag = format!("wave6_f4_math_{idx:02}");
        let rep = assert_4way_program(&tag, &src)?;
        summary.record(rep.aot_size_bytes);
        if idx % 6 == 0 {
            let _ = assert_elf_and_zero_leaks(&format!("{tag}_elf"), &src)?;
        }
    }
    Ok(summary)
}
