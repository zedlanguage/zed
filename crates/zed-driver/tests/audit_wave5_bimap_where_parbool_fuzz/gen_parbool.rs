//! Family B (`40` deterministic seeded programs):
//! Temporal short-circuiting `&&&` and `|||`, pure vs fallible branches
//! (`else` atoms), lowest-index error precedence, parallel reductions
//! `>< (&&&)` / `>< (|||) `, `@cryptosafe` isolation, and `O(1)` short-circuit.

use std::error::Error;

use crate::prng::{FamilySummary, SeededRng, assert_4way_program, assert_elf_and_zero_leaks};

fn gen_pure_parbool_tree(rng: &mut SeededRng) -> String {
    let a = rng.gen_bool();
    let b = rng.gen_bool();
    let c = rng.gen_bool();
    let d = rng.gen_bool();
    let e = rng.gen_bool();
    let f = rng.gen_bool();
    format!(
        r#"
main() -> (bool, bool, bool, bool, bool) = {{
    r1 = ({a} &&& {b}) &&& ({c} &&& {d});
    r2 = ({a} ||| {b}) ||| ({c} ||| {d});
    r3 = ({a} &&& {b}) ||| ({c} &&& {d});
    r4 = ({a} ||| {b}) &&& ({e} ||| {f});
    r5 = !({a} &&& {e}) ||| ({b} &&& {f});
    (r1, r2, r3, r4, r5)
}};
"#
    )
}

fn gen_fallible_precedence_case(rng: &mut SeededRng) -> String {
    let mode0 = rng.gen_range(3);
    let mode1 = rng.gen_range(3);
    let mode2 = rng.gen_range(3);
    let use_or = rng.gen_bool();
    let op = if use_or { "|||" } else { "&&&" };
    format!(
        r#"
probe(mode: int, tag: int) -> bool | #errA | #errB | #errC =
    if mode == 0 {{
        false
    }} else {{
        if mode == 1 {{
            true
        }} else {{
            if tag == 0 {{ #errA }} else {{ if tag == 1 {{ #errB }} else {{ #errC }} }}
        }}
    }};

eval_code(x: bool | #errA | #errB | #errC) -> int =
    (if x {{ 1 }} else {{ 0 }}) else {{
        #errA -> 10,
        #errB -> 20,
        #errC -> 30
    }};

main() -> (int, int, int) = {{
    v1 = probe({mode0}, 0) {op} probe({mode1}, 1);
    v2 = probe({mode0}, 0) {op} probe({mode1}, 1) {op} probe({mode2}, 2);
    v3 = probe(2, 0) {op} probe(2, 1);
    (eval_code(v1), eval_code(v2), eval_code(v3))
}};
"#
    )
}

fn gen_par_reduce_case(rng: &mut SeededRng, idx: usize) -> String {
    let len = match idx % 4 {
        0 => 0,
        1 => 1,
        _ => 4 + rng.gen_range(12),
    };
    let mut items = String::from("[");
    for i in 0..len {
        if i > 0 {
            items.push_str(", ");
        }
        let b = if idx % 3 == 0 {
            true
        } else if idx % 3 == 1 {
            false
        } else {
            rng.gen_bool()
        };
        items.push_str(if b { "true" } else { "false" });
    }
    items.push(']');
    format!(
        r#"
main() -> (bool, bool, bool, bool) = {{
    bs: [bool] = {items};
    r_and = (bs >< (&&&)) else {{ #empty -> true }};
    r_or = (bs >< (|||)) else {{ #empty -> false }};
    q_all = bs.all;
    q_any = bs.any;
    (r_and, r_or, r_and == q_all, r_or == q_any)
}};
"#
    )
}

fn gen_cryptosafe_parbool_case(rng: &mut SeededRng) -> String {
    let x = rng.gen_i64_range(0, 64);
    let y = rng.gen_i64_range(0, 64);
    let z = rng.gen_i64_range(0, 64);
    let k = rng.gen_i64_range(10, 50);
    format!(
        r#"
@cryptosafe
ct_and(a: int, b: int, c: int, lim: int) -> bool =
    ((a < lim) &&& (b < lim)) &&& (c < lim);

@cryptosafe
ct_or(a: int, b: int, c: int, lim: int) -> bool =
    ((a == lim) ||| (b == lim)) ||| (c == lim);

main() -> (bool, bool, bool, bool) = {{
    c1 = ct_and({x}, {y}, {z}, {k});
    c2 = ct_or({x}, {y}, {z}, {k});
    p1 = (({x} < {k}) &&& ({y} < {k})) &&& ({z} < {k});
    p2 = (({x} == {k}) ||| ({y} == {k})) ||| ({z} == {k});
    (c1, c2, c1 == p1, c2 == p2)
}};
"#
    )
}

fn gen_early_short_circuit_case(rng: &mut SeededRng) -> String {
    let n = 40 + rng.gen_range(80);
    let thresh = rng.gen_i64_range(1, 20);
    let lhs_false = rng.gen_bool();
    let lhs_true = rng.gen_bool();
    format!(
        r#"
heavy_check(n: int, lim: int) -> bool = {{
    total = loop i {{
        initial .acc = 0;
        while i < n;
        acc' = acc + (i mod 7);
    }}.acc;
    total > lim
}};

main() -> (bool, bool, bool, bool) = {{
    a1 = false &&& heavy_check({n}, {thresh});
    a2 = true ||| heavy_check({n}, {thresh});
    a3 = {lhs_false} &&& heavy_check({n}, {thresh});
    a4 = {lhs_true} ||| heavy_check({n}, {thresh});
    (a1, a2, a3, a4)
}};
"#
    )
}

/// Runs all 40 deterministic Family B programs through 4-way parity + ELF audit.
pub fn run_family_b() -> Result<FamilySummary, Box<dyn Error>> {
    let mut rng = SeededRng::new(0x5741_5645_3542_0002);
    let mut summary = FamilySummary::default();
    for i in 0..40 {
        let src = match i % 5 {
            0 => gen_pure_parbool_tree(&mut rng),
            1 => gen_fallible_precedence_case(&mut rng),
            2 => gen_par_reduce_case(&mut rng, i),
            3 => gen_cryptosafe_parbool_case(&mut rng),
            _ => gen_early_short_circuit_case(&mut rng),
        };
        let tag = format!("wave5_b_{i:02}");
        let rep = assert_4way_program(&tag, &src)?;
        if i % 4 == 0 {
            assert_elf_and_zero_leaks(&tag, &src)?;
        }
        summary.record(rep.aot_size_bytes);
    }
    Ok(summary)
}
