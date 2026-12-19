//! Cat 1 & Cat 2 generators:
//! - Cat 1: `xs.set(i, v) else #outOfBounds -> xs` and `xs.set(i, v) else _ -> xs` inside tight
//!   tail-recursive loops, `loop {}` blocks, refcounted elements, and record-nested `state with`.
//! - Cat 2: Wildcard default arms (`else _ -> xs`, `else _ -> fallback`, `else _ -> xs.push(...)`)
//!   and `ArrayPop` / `PMap` wildcard restitution.

use super::prng::{FuzzProgram, SeedRng, fmt_int_arr};

/// Cat 1: 20 programs exercising `xs.set(i, v) else #outOfBounds -> xs` and
/// `xs.set(i, v) else _ -> xs` inside tight loops with varied index patterns and element types.
pub fn generate_tight_loop_else_set_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20usize {
        let len = rng.range_usize(1, 7);
        let init = fmt_int_arr(&rng.int_vec(len, -40, 40));
        let steps = rng.range_i64(8, 28);
        let stride = rng.range_i64(3, 11);
        let bias = rng.range_i64(-3, 2);
        let tag = format!("w26_cat1_loop_else_{idx:02}");
        let source = match idx % 4 {
            0 => gen_tail_loop_wildcard_set(&init, steps, stride, bias),
            1 => gen_tail_loop_oob_vs_wildcard(&init, steps, stride, bias),
            2 => gen_record_v2_wildcard_loop(&init, steps, stride, bias),
            _ => gen_refcounted_str_elem_wildcard_loop(rng, steps, stride, bias),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat1_tight_loop_else_set_wildcard",
            source,
            min_restitute: 1,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_tail_loop_wildcard_set(init: &str, steps: i64, stride: i64, bias: i64) -> String {
    format!(
        r#"
step_wild(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {{
        xs
    }} else {{
        idx = (n mod {stride}) + {bias};
        xs2 = xs.set(idx, n * 7 + idx) else _ -> xs;
        step_wild(n - 1, xs2)
    }};

sum_vec(i: int, xs: Vec(int), acc: int) -> int =
    if i >= len(xs) {{
        acc
    }} else {{
        v = xs[i] else _ -> 0;
        sum_vec(i + 1, xs, acc + v)
    }};

main() -> int = {{
    u = step_wild({steps}, {init});
    e = step_wild(5, []);
    sum_vec(0, u, 0) + len(u) * 13 + len(e)
}};
"#
    )
}

fn gen_tail_loop_oob_vs_wildcard(init: &str, steps: i64, stride: i64, bias: i64) -> String {
    format!(
        r#"
loop_oob(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {{
        xs
    }} else {{
        idx = (n mod {stride}) + {bias};
        xs2 = xs.set(idx, n * 5 - 3) else #outOfBounds -> xs;
        loop_oob(n - 1, xs2)
    }};

loop_wild(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {{
        xs
    }} else {{
        idx = (n mod {stride}) + {bias};
        xs2 = xs.set(idx, n * 5 - 3) else _ -> xs;
        loop_wild(n - 1, xs2)
    }};

main() -> int = {{
    a = loop_oob({steps}, {init});
    b = loop_wild({steps}, {init});
    a0 = a[0] else _ -> -99;
    b0 = b[0] else #outOfBounds -> -99;
    al = a[len(a) - 1] else _ -> -77;
    bl = b[len(b) - 1] else #outOfBounds -> -77;
    (a0 - b0) * 1000 + (al - bl) * 100 + a0 + al + len(a)
}};
"#
    )
}

fn gen_record_v2_wildcard_loop(init: &str, steps: i64, stride: i64, bias: i64) -> String {
    format!(
        r#"
loop_rec_wild(n: int, st: {{ xs: Vec(int), hits: int }}) -> {{ xs: Vec(int), hits: int }} =
    if n <= 0 {{
        st
    }} else {{
        idx = (n mod {stride}) + {bias};
        loop_rec_wild(
            n - 1,
            st with {{
                xs = st.xs.set(idx, n * 3 + 1) else _ -> st.xs,
                hits = st.hits + 1
            }}
        )
    }};

main() -> int = {{
    s = loop_rec_wild({steps}, {{ xs: {init}, hits: 0 }});
    x0 = s.xs[0] else _ -> -1;
    x1 = s.xs[len(s.xs) - 1] else _ -> -1;
    s.hits * 10 + x0 + x1
}};
"#
    )
}

fn gen_refcounted_str_elem_wildcard_loop(
    rng: &mut SeedRng,
    steps: i64,
    stride: i64,
    bias: i64,
) -> String {
    let w0 = rng.ascii_word_range(2, 6);
    let w1 = rng.ascii_word_range(3, 8);
    let w2 = rng.ascii_word_range(2, 7);
    let w3 = rng.ascii_word_range(4, 9);
    format!(
        r#"
pick_word(k: int) -> Utf8String =
    match k mod 3 {{
        0 -> "{w0}",
        1 -> "{w1}",
        _ -> "{w2}"
    }};

loop_strs(n: int, xs: Vec(Utf8String)) -> Vec(Utf8String) =
    if n <= 0 {{
        xs
    }} else {{
        idx = (n mod {stride}) + {bias};
        xs2 = xs.set(idx, pick_word(n)) else _ -> xs;
        loop_strs(n - 1, xs2)
    }};

main() -> int = {{
    res = loop_strs({steps}, ["{w0}", "{w3}", "{w1}"]);
    s0 = res[0] else _ -> "";
    s1 = res[1] else _ -> "";
    s2 = res[2] else _ -> "";
    s0.len * 100 + s1.len * 10 + s2.len + len(res)
}};
"#
    )
}

/// Cat 2: 20 programs exercising wildcard default arms (`else _ -> xs`, `else _ -> fallback`,
/// `else _ -> xs.push(...)`), `ArrayPop`, and multi-tag `PMap` wildcard restitution.
pub fn generate_wildcard_default_and_pop_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20usize {
        let len = rng.range_usize(2, 6);
        let init = fmt_int_arr(&rng.int_vec(len, -25, 25));
        let steps = rng.range_i64(6, 22);
        let k_mod = rng.range_i64(4, 9);
        let tag = format!("w26_cat2_wild_pop_{idx:02}");
        let (source, min_restitute) = match idx % 4 {
            0 => (gen_wildcard_multi_untouched_vec(&init, steps, k_mod), 1),
            1 => (gen_wildcard_push_recovery(&init, steps, k_mod), 1),
            2 => (gen_pop_and_set_wildcard_combo(&init, steps, k_mod), 1),
            _ => (gen_pmap_wildcard_default_loop(rng, steps, k_mod), 1),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat2_wildcard_default_arms_and_pop",
            source,
            min_restitute,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_wildcard_multi_untouched_vec(init: &str, steps: i64, k_mod: i64) -> String {
    format!(
        r#"
checked_set(xs: Vec(int), idx: int, val: int) -> Vec(int) | #negIdx | #tooBig | #badVal =
    if val < -500 {{
        #badVal
    }} else if idx < 0 {{
        #negIdx
    }} else if idx >= len(xs) {{
        #tooBig
    }} else {{
        xs.set(idx, val) else _ -> xs
    }};

run_loop(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {{
        xs
    }} else {{
        idx = (n mod {k_mod}) - 2;
        val = if n mod 7 == 0 {{ -999 }} else {{ n * 4 }};
        xs2 = checked_set(xs, idx, val) else _ -> xs;
        run_loop(n - 1, xs2)
    }};

main() -> int = {{
    u = run_loop({steps}, {init});
    u0 = u[0] else _ -> -1;
    u1 = u[len(u) - 1] else _ -> -1;
    u0 + u1 + len(u) * 7
}};
"#
    )
}

fn gen_wildcard_push_recovery(init: &str, steps: i64, k_mod: i64) -> String {
    format!(
        r#"
grow_on_oob(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {{
        xs
    }} else {{
        idx = n mod {k_mod};
        xs2 = xs.set(idx, n * 2) else _ -> xs.push(n);
        grow_on_oob(n - 1, xs2)
    }};

main() -> int = {{
    u = grow_on_oob({steps}, {init});
    first = u[0] else _ -> 0;
    last = u[len(u) - 1] else _ -> 0;
    first + last + len(u) * 11
}};
"#
    )
}

fn gen_pop_and_set_wildcard_combo(init: &str, steps: i64, k_mod: i64) -> String {
    format!(
        r#"
pop_or_keep(xs: Vec(int)) -> Vec(int) =
    match xs.pop() {{
        #empty -> xs,
        (rest, _) -> rest
    }};

alt_loop(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {{
        xs
    }} else if n mod 4 == 0 {{
        alt_loop(n - 1, pop_or_keep(xs))
    }} else {{
        idx = (n mod {k_mod}) - 1;
        xs2 = xs.set(idx, n + 5) else _ -> xs;
        alt_loop(n - 1, xs2)
    }};

main() -> int = {{
    u = alt_loop({steps}, {init});
    v0 = u[0] else _ -> -5;
    len(u) * 19 + v0
}};
"#
    )
}

fn gen_pmap_wildcard_default_loop(rng: &mut SeedRng, steps: i64, k_mod: i64) -> String {
    let a = rng.range_i64(1, 50);
    let b = rng.range_i64(1, 50);
    let c = rng.range_i64(1, 50);
    format!(
        r#"
update_pmap(m: Map(int, int), k: int, v: int) -> Map(int, int) | #negKey | #missing | #oddSkip =
    if k < 0 {{
        #negKey
    }} else if v mod 5 == 0 {{
        #oddSkip
    }} else if k in m {{
        m.set(k, v)
    }} else {{
        #missing
    }};

loop_pmap(n: int, m: Map(int, int)) -> Map(int, int) =
    if n <= 0 {{
        m
    }} else {{
        k = (n mod {k_mod}) - 1;
        m2 = update_pmap(m, k, n * 3 + 1) else _ -> m;
        loop_pmap(n - 1, m2)
    }};

main() -> int = {{
    m = loop_pmap({steps}, Map((0, {a}), (1, {b}), (2, {c})));
    v0 = m[0] else _ -> -1;
    v1 = m[1] else _ -> -1;
    v2 = m[2] else _ -> -1;
    v0 + v1 + v2 + m.len
}};
"#
    )
}
