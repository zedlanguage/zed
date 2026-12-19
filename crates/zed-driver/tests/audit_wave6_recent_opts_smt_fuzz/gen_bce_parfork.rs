//! Families 1 & 2 of Wave 6 SMT Differential Fuzzer:
//! - Family 1 (24 programs): Symbolic Loop BCE (`#73`, `90b7d4a71`) — `Gamma`-guarded
//!   bounds, `ElseHandle` (`+1 caught_atom` handler param) bounds inside loops, 4x-unrolled
//!   `Theta` loops, invariant `Theta` output aliasing, and adversarial boundary traps
//!   (`i == len`, `i == -1`, `len == 0`, mutated length inside loop).
//! - Family 2 (20 programs): Scalar `ParFork::All` / `DagSchedule` elision (`#78`,
//!   `679ff077a`) — pure short-circuiting `|||` / `&&&` and `.any` / `.all` / `.none` /
//!   `.find` across empty, 1-elem, small, and large collections nested in `Theta`/`Gamma`.

use std::error::Error;

use super::prng::{FamilySummary, SeededRng, assert_4way_program, assert_elf_and_zero_leaks};

fn gen_bce_gamma_else_case(rng: &mut SeededRng, idx: usize) -> String {
    let n = *rng.pick(&[1usize, 4, 8, 17, 32, 65]);
    let stride = *rng.pick(&[1usize, 2, 3, 4]);
    let base_off = rng.gen_range(4);
    let mul = 3 + rng.gen_range(19);
    let add = 1 + rng.gen_range(11);
    let fallback = 700 + idx;
    format!(
        r#"
local build_arr(n: int) -> [int] = loop i {{
  initial .out: [int] = [];
  while i < n;
  out' = out.push((i * {mul} + {add}) mod 257);
}}.out;

local scan_gamma_else(xs: [int], lim: int) -> int {{
  if lim <= xs.len {{
    loop i {{
      initial .acc = 0;
      while i < lim;
      v = if i + {base_off} < xs.len {{
        xs[i + {base_off}] else #outOfBounds -> {fallback}
      }} else {{
        xs[i] else #outOfBounds -> {fallback}
      }};
      acc' = acc + v * ((i mod {stride}) + 1);
    }}.acc
  }} else {{
    -1
  }}
}}

local scan_unroll4(xs: [int]) -> int {{
  n = xs.len;
  s0 = loop i {{
    initial .acc = 0;
    while i < n;
    a = xs[i] else #outOfBounds -> 0;
    acc' = acc + a;
  }}.acc;
  s1 = loop {{
    initial .j = 0;
    initial .tot = 0;
    if j + 3 >= n {{ break; }};
    v0 = xs[j] else #outOfBounds -> 0;
    v1 = xs[j + 1] else #outOfBounds -> 0;
    v2 = xs[j + 2] else #outOfBounds -> 0;
    v3 = xs[j + 3] else #outOfBounds -> 0;
    tot' = tot + v0 + v1 + v2 + v3;
    j' = j + 4;
  }}.tot;
  s0 + s1
}}

main() -> int {{
  xs = build_arr({n});
  scan_gamma_else(xs, xs.len) + scan_unroll4(xs)
}}
"#
    )
}

fn gen_bce_trap_oob_hi(n: usize, sentinel: usize) -> String {
    format!(
        r#"
local build_arr(n: int) -> [int] = loop i {{
  initial .out: [int] = [];
  while i < n;
  out' = out.push(i * 5 + 3);
}}.out;

main() -> int {{
  xs = build_arr({n});
  loop i {{
    initial .acc = 0;
    while i <= xs.len;
    v = xs[i] else #outOfBounds -> {sentinel};
    acc' = acc + v;
  }}.acc
}}
"#
    )
}

fn gen_bce_trap_oob_lo(n: usize, sentinel: usize) -> String {
    format!(
        r#"
local build_arr(n: int) -> [int] = loop i {{
  initial .out: [int] = [];
  while i < n;
  out' = out.push(i * 7 + 1);
}}.out;

main() -> int {{
  xs = build_arr({n});
  loop i {{
    initial .acc = 0;
    while i < {n} + 2;
    idx = i - 1;
    v = xs[idx] else #outOfBounds -> {sentinel};
    acc' = acc + v;
  }}.acc
}}
"#
    )
}

fn gen_bce_trap_shrink(n: usize, sentinel: usize) -> String {
    format!(
        r#"
local build_arr(n: int) -> [int] = loop i {{
  initial .out: [int] = [];
  while i < n;
  out' = out.push(i * 11 + 2);
}}.out;

main() -> int {{
  xs0 = build_arr({n} + 4);
  orig_len = xs0.len;
  loop i {{
    initial .cur = xs0;
    initial .acc = 0;
    while i < orig_len;
    v = cur[i] else #outOfBounds -> {sentinel};
    next_cur = if i mod 2 == 0 && cur.len > 1 {{
      cur.slice(0, cur.len - 1)
    }} else {{
      cur
    }};
    cur' = next_cur;
    acc' = acc + v;
  }}.acc
}}
"#
    )
}

fn gen_bce_trap_alias(n: usize, sentinel: usize, extra: usize) -> String {
    format!(
        r#"
local build_arr(n: int) -> [int] = loop i {{
  initial .out: [int] = [];
  while i < n;
  out' = out.push(i * 3 + {extra});
}}.out;

main() -> int {{
  xs = build_arr({n});
  res = loop i {{
    initial .buf = xs;
    initial .sum = 0;
    while i < xs.len + 1;
    v = (buf[i] + 1) else {{
      #outOfBounds -> {sentinel},
      #_ -> -1,
    }};
    buf' = buf;
    sum' = sum + v;
  }};
  res.sum + res.buf.len
}}
"#
    )
}

fn gen_bce_adversarial_trap_case(rng: &mut SeededRng, idx: usize) -> String {
    let kind = idx % 4;
    let n = *rng.pick(&[0usize, 1, 5, 12]);
    let sentinel = 9001 + idx * 13;
    let extra = 1 + rng.gen_range(5);
    match kind {
        0 => gen_bce_trap_oob_hi(n, sentinel),
        1 => gen_bce_trap_oob_lo(n, sentinel),
        2 => gen_bce_trap_shrink(n, sentinel),
        _ => gen_bce_trap_alias(n, sentinel, extra),
    }
}

/// Family 1: 24 deterministic Symbolic Loop BCE programs (12 guarded/unroll + 12 trap edge).
pub fn run_family_1_bce() -> Result<FamilySummary, Box<dyn Error>> {
    let mut rng = SeededRng::new(0x5761_7665_3601_BCE1);
    let mut summary = FamilySummary::default();
    for idx in 0..24 {
        let src = if idx < 12 {
            gen_bce_gamma_else_case(&mut rng, idx)
        } else {
            gen_bce_adversarial_trap_case(&mut rng, idx - 12)
        };
        let tag = format!("wave6_f1_bce_{idx:02}");
        let rep = assert_4way_program(&tag, &src)?;
        summary.record(rep.aot_size_bytes);
        if idx % 6 == 0 {
            let _ = assert_elf_and_zero_leaks(&format!("{tag}_elf"), &src)?;
        }
    }
    Ok(summary)
}

fn gen_parfork_case(rng: &mut SeededRng, idx: usize) -> String {
    let n = *rng.pick(&[0usize, 1, 2, 7, 16, 48]);
    let target = rng.gen_range(n.max(1) + 3);
    let mod_v = 2 + rng.gen_range(9);
    let thresh = 3 + rng.gen_range(15);
    let use_nested = idx % 2 == 0;
    let nested_expr = if use_nested {
        format!(
            r#"
  loop k {{
    initial .acc = 0;
    while k < 4;
    a = (k == 0) ||| (xs.any((x) -> x == {target} + k));
    b = (k >= 0) &&& (xs.all((x) -> x >= 0));
    c = xs.none((x) -> x < -100);
    d = match xs.find((x) -> (x mod {mod_v}) == (k mod {mod_v})) {{
      #none -> 0,
      v -> v + 1,
    }};
    step = (if a {{ 10 }} else {{ 0 }}) + (if b {{ 20 }} else {{ 0 }})
      + (if c {{ 30 }} else {{ 0 }}) + d;
    acc' = acc + step;
  }}.acc
"#
        )
    } else {
        format!(
            r#"
  p1 = (xs.len > 0) &&& (xs.any((x) -> x >= {thresh}) ||| xs.all((x) -> x < {thresh}));
  p2 = (xs.len == 0) ||| (xs.none((x) -> x == 999999) &&& xs.any((x) -> x >= 0));
  f1 = match xs.find((x) -> x == {target}) {{
    #none -> -7,
    v -> v * 3 + 1,
  }};
  (if p1 {{ 100 }} else {{ 0 }}) + (if p2 {{ 200 }} else {{ 0 }}) + f1
"#
        )
    };
    format!(
        r#"
local make_seq(n: int) -> [int] = loop i {{
  initial .out: [int] = [];
  while i < n;
  out' = out.push((i * 5 + {idx}) mod 31);
}}.out;

main() -> int {{
  xs = make_seq({n});
{nested_expr}
}}
"#
    )
}

/// Family 2: 20 deterministic Scalar `ParFork::All` / `DagSchedule` elision programs.
pub fn run_family_2_parfork() -> Result<FamilySummary, Box<dyn Error>> {
    let mut rng = SeededRng::new(0x5761_7665_3602_CAF2);
    let mut summary = FamilySummary::default();
    for idx in 0..20 {
        let src = gen_parfork_case(&mut rng, idx);
        let tag = format!("wave6_f2_parfork_{idx:02}");
        let rep = assert_4way_program(&tag, &src)?;
        summary.record(rep.aot_size_bytes);
        if idx % 5 == 0 {
            let _ = assert_elf_and_zero_leaks(&format!("{tag}_elf"), &src)?;
        }
    }
    Ok(summary)
}
