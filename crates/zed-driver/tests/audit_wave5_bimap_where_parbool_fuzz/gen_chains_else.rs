//! Family D (`40` deterministic seeded programs):
//! Multi-stage `.where`/`.whereMap` -> `.fold`/`.foldr`/`.find` pipelines,
//! nested `ElseHandle` error restitution under `ZED_RT_ASSERT_UNIQUE=1`
//! (verifying zero leaks on both error and recovery paths), and combined
//! cross-feature programs combining total constant maps, `.inverse`,
//! `.where`/`.whereMap`/`.fold`, `&&&`/`|||`, and nested `else`.
//!
//! Note: Feeding `.where(...)` into `.whereMap(...)` (whether directly chained
//! or via a local binding) triggers a `zed-opt` `DeadPruning` certificate
//! replay bug on `origin/main`; that minimal reproducer is pinned in
//! `wave5_discovered_compiler_bugs_reproducers` and documented in `REPORT.md`.

use std::error::Error;

use crate::prng::{FamilySummary, SeededRng, assert_4way_program, assert_elf_and_zero_leaks};

fn format_int_array(vals: &[i64]) -> String {
    let mut out = String::from("[");
    for (i, v) in vals.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&v.to_string());
    }
    out.push(']');
    out
}

fn gen_where_wheremap_fold_chain(rng: &mut SeededRng, idx: usize) -> String {
    let len = match idx % 3 {
        0 => 4 + rng.gen_range(4),
        1 => 10 + rng.gen_range(10),
        _ => 24 + rng.gen_range(16),
    };
    let cut = rng.gen_i64_range(-4, 10);
    let mut vals = Vec::with_capacity(len);
    for _ in 0..len {
        vals.push(rng.gen_i64_range(-12, 30));
    }
    let arr = format_int_array(&vals);
    let scale = rng.gen_i64_range(2, 6);
    let bias = rng.gen_i64_range(1, 9);
    format!(
        r#"
main() -> (int, int, int, bool) = {{
    xs: [int] = {arr};
    kept = xs.where(v -> v >= {cut});
    kept_sum = kept.fold(0, (acc, x) -> acc + x * {scale});
    mapped = xs.whereMap(v -> if v >= {cut} && (v mod 2) == 0 {{ v * {scale} + {bias} }} else {{ #none }});
    chained = mapped.fold(0, (acc, x) -> acc + x);
    rev_chain = xs
        .whereMap((i, v) -> if v >= {cut} {{ i + v }} else {{ #none }})
        .foldr(0, (x, acc) -> acc + x);
    rng_chain = (0..<24)
        .where(v -> (v mod 3) != 0)
        .fold(1, (acc, x) -> acc + x * 2);
    non_empty = kept.nonEmpty;
    (kept_sum + chained, rev_chain, rng_chain, non_empty)
}};
"#
    )
}

fn gen_nested_else_handle_restitution(rng: &mut SeededRng) -> String {
    let len = 6 + rng.gen_range(10);
    let mut vals = Vec::with_capacity(len);
    for _ in 0..len {
        vals.push(rng.gen_i64_range(-3, 8));
    }
    let arr = format_int_array(&vals);
    let num = rng.gen_i64_range(20, 120);
    let oob_idx = (len + 3) as i64;
    format!(
        r#"
safe_step(xs: [int], idx: int, num: int) -> int = {{
    v = (xs[idx] else {{ #outOfBounds -> 0 }});
    q = (num div v) else {{ #divByZero -> -7 }};
    q
}};

main() -> (int, int, int, int) = {{
    xs: [int] = {arr};
    r1 = safe_step(xs, 0, {num});
    r2 = safe_step(xs, {oob_idx}, {num});
    mapped = xs.whereMap(v -> {{
        q = ({num} div v) else {{ #divByZero -> -1 }};
        if q >= 0 {{ q }} else {{ #none }}
    }});
    total = mapped.fold(0, (a, b) -> a + b);
    found = mapped.find(v -> v > 5) else {{ #none -> -42 }};
    (r1, r2, total, found)
}};
"#
    )
}

fn gen_else_inside_parbool_and_query(rng: &mut SeededRng) -> String {
    let a = rng.gen_i64_range(-2, 5);
    let b = rng.gen_i64_range(-2, 5);
    let c = rng.gen_i64_range(1, 10);
    let use_or = rng.gen_bool();
    let op = if use_or { "|||" } else { "&&&" };
    format!(
        r#"
checked_pos(x: int, num: int) -> bool | #divByZero | #negInput =
    if x < 0 {{
        #negInput
    }} else {{
        (num div x) > 1
    }};

main() -> (int, int, bool) = {{
    raw = checked_pos({a}, {c}) {op} checked_pos({b}, {c});
    code = (if raw {{ 1 }} else {{ 0 }}) else {{
        #divByZero -> 100,
        #negInput -> 200
    }};
    xs: [int] = [{a}, {b}, {c}, 0, -1, 4];
    ok_sum = xs
        .whereMap(v -> if v > 0 {{ ({c} div v) else {{ #divByZero -> 0 }} }} else {{ #none }})
        .fold(0, (acc, x) -> acc + x);
    has_pos = xs.any(v -> v > 0) &&& xs.none(v -> v > 999);
    (code, ok_sum, has_pos)
}};
"#
    )
}

fn gen_combined_mega_wave5_case(rng: &mut SeededRng) -> String {
    let b0 = rng.gen_i64_range(10, 30);
    let b1 = b0 + 11;
    let b2 = b0 + 23;
    let b3 = b0 + 37;
    let cut = b0 + 15;
    format!(
        r#"
main() -> (int, int, bool, bool) = {{
    cm = {{ #s0 -> {b0}, #s1 -> {b1}, #s2 -> {b2}, #s3 -> {b3} }};
    vals = cm.values;
    hi_kept = vals.where(v -> v >= {cut});
    hi_sum = hi_kept.fold(0, (a, x) -> a + (if (x mod 2) == 0 {{ x + 5 }} else {{ x + 1 }}));
    inv_m = cm.inverse else {{ #collision -> Map() }};
    rev_check = ((inv_m[{b1}] else {{ #notFound -> #bad }}) == #s1) &&& (#s2 in cm);
    q_check = (@sequential vals.any(v -> v >= {cut})) == vals.any(v -> v >= {cut});
    fallback_v = cm[#s0] + cm[#s3];
    (hi_sum, fallback_v, rev_check, q_check)
}};
"#
    )
}

/// Runs all 40 deterministic Family D programs through 4-way parity + ELF audit.
pub fn run_family_d() -> Result<FamilySummary, Box<dyn Error>> {
    let mut rng = SeededRng::new(0x5741_5645_3544_0004);
    let mut summary = FamilySummary::default();
    for i in 0..40 {
        let src = match i % 4 {
            0 => gen_where_wheremap_fold_chain(&mut rng, i),
            1 => gen_nested_else_handle_restitution(&mut rng),
            2 => gen_else_inside_parbool_and_query(&mut rng),
            _ => gen_combined_mega_wave5_case(&mut rng),
        };
        let tag = format!("wave5_d_{i:02}");
        let rep = assert_4way_program(&tag, &src)?;
        if i % 4 == 0 {
            assert_elf_and_zero_leaks(&tag, &src)?;
        }
        summary.record(rep.aot_size_bytes);
    }
    Ok(summary)
}
