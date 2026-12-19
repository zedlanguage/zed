//! Family 1 — Multi-stage `stream_fuse` push-pull & short-circuit early exit.
//!
//! Generates 20 deterministic seeded programs chaining `map`, `where`, `whereMap`,
//! `take`, `drop`, `takeWhile`, `flatMap`, `fold`, `find`, `any`, and `all` with
//! failure-bearing predicates (`div` / `else #divByZero`), empty/singleton/prime
//! lengths, and short-circuit boundaries.

use std::error::Error;
use std::fmt::Write;

use super::harness::{
    FamilySummary, SeededRng, assert_4way_program, assert_elf_unique_and_zero_leaks,
};

pub const FAMILY_COUNT: usize = 20;

const BOUNDARY_LENS: &[usize] = &[0, 1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];

struct StreamParams {
    n: usize,
    take_k: usize,
    drop_k: usize,
    mod_k: usize,
    mult: usize,
    bias: usize,
    target: usize,
    cap: usize,
}

fn emit_stream_v01(s: &mut String, variant: usize, p: &StreamParams) {
    if variant == 0 {
        let _ = writeln!(
            s,
            "  s1 = base.drop({}).take({}).fold(0, (acc, v) -> (acc + v) mod 1000003);",
            p.drop_k, p.take_k
        );
        let _ = writeln!(
            s,
            "  s2 = (0..<{}).takeWhile(x -> x < {}).map(x -> safe_step(x)).fold(0, (a, b) -> a + b);",
            p.n, p.cap
        );
        let _ = writeln!(
            s,
            "  hit = (0..<{}).find(x -> x >= {} && (x mod {}) == 0) else #none -> -1;",
            p.n, p.drop_k, p.mod_k
        );
        let _ = writeln!(s, "  s1 + s2 + hit");
    } else {
        let _ = writeln!(
            s,
            "  wm = (0..<{}).whereMap(x -> if (x mod {}) == 0 {{ #none }} else {{ safe_step(x) }});",
            p.n, p.mod_k
        );
        let _ = writeln!(
            s,
            "  f1 = wm.take({}).fold({}, (a, v) -> (a * 3 + v) mod 1000003);",
            p.take_k, p.bias
        );
        let _ = writeln!(
            s,
            "  h_any = if (0..<{}).any(x -> x == {}) {{ 101 }} else {{ 7 }};",
            p.n, p.target
        );
        let _ = writeln!(
            s,
            "  h_all = if (0..<{}).all(x -> x < {} + 1) {{ 19 }} else {{ 3 }};",
            p.n, p.n
        );
        let _ = writeln!(s, "  f1 + h_any + h_all");
    }
}

fn emit_stream_v23(s: &mut String, variant: usize, p: &StreamParams) {
    if variant == 2 {
        let _ = writeln!(s, "  fm = (0..<{}).take({}).flatMap(x ->", p.n, p.take_k);
        let _ = writeln!(
            s,
            "    if (x mod 2) == 0 {{ [] }} else {{ [x, x + {}] }});",
            p.bias
        );
        let _ = writeln!(
            s,
            "  s1 = fm.drop({}).where(v -> v > 0).fold(0, (a, v) -> (a + v) mod 1000003);",
            p.drop_k
        );
        let _ = writeln!(
            s,
            "  fnd = fm.find(v -> (v mod {}) == 1) else #none -> -9;",
            p.mod_k
        );
        let _ = writeln!(s, "  s1 + fnd + base.len");
    } else {
        let _ = writeln!(
            s,
            "  tw = (0..<{}).takeWhile(x -> safe_step(x) > 0 && x < {});",
            p.n, p.cap
        );
        let _ = writeln!(
            s,
            "  s1 = tw.map(x -> x * {}).fold(1, (acc, v) -> (acc + v) mod 1000003);",
            p.mult
        );
        let _ = writeln!(
            s,
            "  s2 = base.take({}).drop({}).fold(0, (a, v) -> a + v);",
            p.take_k, p.drop_k
        );
        let _ = writeln!(
            s,
            "  chk = if tw.any(x -> x == {}) || !tw.all(x -> x >= 0) {{ 13 }} else {{ 5 }};",
            p.target
        );
        let _ = writeln!(s, "  s1 + s2 + chk");
    }
}

fn build_stream_program(idx: usize, rng: &mut SeededRng) -> String {
    let n = *rng.pick(BOUNDARY_LENS);
    let p = StreamParams {
        n,
        take_k: rng.gen_range(n + 3),
        drop_k: rng.gen_range((n / 2) + 2),
        mod_k: 2 + rng.gen_range(6),
        mult: 2 + rng.gen_range(9),
        bias: 1 + rng.gen_range(17),
        target: rng.gen_range(n + 4),
        cap: 1 + rng.gen_range(19),
    };
    let variant = idx % 4;

    let mut s = String::with_capacity(1400);
    let _ = writeln!(
        s,
        "// Wave 13 Family 1 case {idx} (n={n}, variant={variant})"
    );
    if variant != 2 {
        let _ = writeln!(
            s,
            "local safe_step(x: int) -> int = (1000 div (x - {})) else #divByZero -> {};",
            p.target, p.bias
        );
    }
    let _ = writeln!(s, "main() -> int {{");
    let _ = writeln!(
        s,
        "  base = (0..<{}).where(x -> (x mod {}) != 0).map(x -> x * {} + {});",
        p.n, p.mod_k, p.mult, p.bias
    );
    if variant < 2 {
        emit_stream_v01(&mut s, variant, &p);
    } else {
        emit_stream_v23(&mut s, variant, &p);
    }
    let _ = writeln!(s, "}}");
    s
}

/// Generates all 20 deterministic Family 1 programs.
pub fn generate_family_1(rng: &mut SeededRng) -> Vec<(String, String)> {
    (0..FAMILY_COUNT)
        .map(|i| {
            (
                format!("w13_f1_stream_{i:02}"),
                build_stream_program(i, rng),
            )
        })
        .collect()
}

/// Executes 4-way differential parity + stripped ELF & `ZED_RT_ASSERT_UNIQUE=1` audit.
pub fn run_family_1(rng: &mut SeededRng) -> Result<FamilySummary, Box<dyn Error>> {
    let mut summary = FamilySummary::default();
    for (idx, (tag, src)) in generate_family_1(rng).iter().enumerate() {
        let rep = assert_4way_program(tag, src)?;
        let elf = if idx % 4 == 0 {
            assert_elf_unique_and_zero_leaks(tag, src)?
        } else {
            rep.aot_size_bytes
        };
        summary.record(elf);
    }
    Ok(summary)
}
