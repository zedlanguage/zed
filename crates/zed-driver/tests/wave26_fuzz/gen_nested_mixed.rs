//! Cat 3 & Cat 4 generators:
//! - Cat 3: Nested `else` arms with mixed touched/untouched error atoms (explicitly catching
//!   touched atoms while wildcard catches untouched, wildcard catching mixed touched+untouched
//!   which MUST NOT restitute/UAF, and nested `else` re-emitting atoms through `join_else_present`).
//! - Cat 4: Multi-parameter `else _ -> ...`, duplicate arguments `f(xs, xs) else _ -> xs`,
//!   transitive wrapper chains, and outer-capture adversarial edge cases.

use super::prng::{FuzzProgram, SeedRng, fmt_int_arr};

/// Cat 3: 20 programs stressing nested `else` arms and mixed touched/untouched error atoms.
pub fn generate_nested_mixed_error_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20usize {
        let len = rng.range_usize(2, 6);
        let init = fmt_int_arr(&rng.int_vec(len, -30, 30));
        let steps = rng.range_i64(8, 24);
        let tag = format!("w26_cat3_nested_mixed_{idx:02}");
        let (source, min_restitute) = match idx % 4 {
            // Explicit arm catches touched #eTouched -> [0], wildcard catches untouched #e1 | #e2 -> xs
            0 => (gen_explicit_touched_wild_untouched(&init, steps), 1),
            // Wildcard catches BOTH untouched #e2 and touched #eTouched -> MUST NOT UAF/double-free!
            1 => (gen_wild_mixed_touched_untouched_no_uaf(&init, steps), 0),
            // All untouched (#e1, #e2) explicitly caught -> xs; wildcard catches touched #eTouched -> [0]
            2 => (gen_explicit_untouched_wild_dead(&init, steps), 1),
            // Nested `else` where inner `else` wildcard re-emits #outerErr with xs untouched
            _ => (gen_nested_else_reemit_wildcard(&init, steps), 1),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat3_nested_else_mixed_touched_untouched",
            source,
            min_restitute,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_explicit_touched_wild_untouched(init: &str, steps: i64) -> String {
    format!(
        r#"
// #eNeg and #eBig leave xs untouched; #eTouched consumes xs via push before returning #eTouched.
mixed_op(xs: Vec(int), k: int) -> Vec(int) | #eNeg | #eBig | #eTouched =
    if k < 0 {{
        #eNeg
    }} else if k >= len(xs) + 2 {{
        #eBig
    }} else if k == len(xs) + 1 {{
        tmp = xs.push(k);
        if len(tmp) > 0 {{ #eTouched }} else {{ tmp }}
    }} else {{
        xs.set(k, k * 11 + 1) else _ -> xs
    }};

loop_safe(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {{
        xs
    }} else {{
        k = (n mod 9) - 2;
        xs2 = mixed_op(xs, k) else #eTouched -> [n, n + 1], _ -> xs;
        loop_safe(n - 1, xs2)
    }};

main() -> int = {{
    u = loop_safe({steps}, {init});
    v0 = u[0] else _ -> -1;
    vl = u[len(u) - 1] else _ -> -1;
    v0 + vl + len(u) * 17
}};
"#
    )
}

fn gen_wild_mixed_touched_untouched_no_uaf(init: &str, steps: i64) -> String {
    format!(
        r#"
// #eNeg and #eBig leave xs untouched; #eTouched consumes xs before failing.
// Wildcard `_ -> xs` catches BOTH #eBig (untouched) and #eTouched (touched):
// compiler MUST NOT restitute on wildcard (must dup/keep safe), zero UAF/double-free!
mixed_op(xs: Vec(int), k: int) -> Vec(int) | #eNeg | #eBig | #eTouched =
    if k < 0 {{
        #eNeg
    }} else if k >= len(xs) + 2 {{
        #eBig
    }} else if k == len(xs) + 1 {{
        tmp = xs.push(999);
        if len(tmp) > 0 {{ #eTouched }} else {{ tmp }}
    }} else {{
        xs.set(k, k * 9 + 3) else _ -> xs
    }};

loop_mixed_wild(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {{
        xs
    }} else {{
        k = (n mod 9) - 2;
        xs2 = mixed_op(xs, k) else #eNeg -> xs, _ -> xs;
        loop_mixed_wild(n - 1, xs2)
    }};

loop_mixed_wild_drop(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {{
        xs
    }} else {{
        k = (n mod 9) - 2;
        xs2 = mixed_op(xs, k) else #eNeg -> xs, _ -> [k];
        loop_mixed_wild_drop(n - 1, xs2)
    }};

main() -> int = {{
    a = loop_mixed_wild({steps}, {init});
    b = loop_mixed_wild_drop({steps}, {init});
    a0 = a[0] else _ -> -1;
    b0 = b[0] else _ -> -1;
    a0 + b0 + len(a) * 5 + len(b) * 7
}};
"#
    )
}

fn gen_explicit_untouched_wild_dead(init: &str, steps: i64) -> String {
    format!(
        r#"
mixed_op(xs: Vec(int), k: int) -> Vec(int) | #eNeg | #eBig | #eTouched =
    if k < 0 {{
        #eNeg
    }} else if k >= len(xs) + 2 {{
        #eBig
    }} else if k == len(xs) + 1 {{
        tmp = xs.push(77);
        if len(tmp) > 0 {{ #eTouched }} else {{ tmp }}
    }} else {{
        xs.set(k, k * 5 + 2) else _ -> xs
    }};

// Explicit arms cover all untouched atoms (#eNeg, #eBig); wildcard covers #eTouched without using xs.
loop_dead_wild(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {{
        xs
    }} else {{
        k = (n mod 9) - 2;
        xs2 = mixed_op(xs, k) else #eNeg -> xs, #eBig -> xs, _ -> [1, 2, 3];
        loop_dead_wild(n - 1, xs2)
    }};

main() -> int = {{
    u = loop_dead_wild({steps}, {init});
    u0 = u[0] else _ -> -1;
    u1 = u[len(u) - 1] else _ -> -1;
    u0 + u1 + len(u) * 13
}};
"#
    )
}

fn gen_nested_else_reemit_wildcard(init: &str, steps: i64) -> String {
    format!(
        r#"
inner_op(xs: Vec(int), k: int) -> Vec(int) | #eA | #eB | #eC =
    if k < 0 {{
        #eA
    }} else if k == 99 {{
        #eB
    }} else if k >= len(xs) {{
        #eC
    }} else {{
        xs.set(k, k * 4 + 7) else _ -> xs
    }};

// Nested else: inner else catches #eA -> #outerA, wildcard _ -> #outerWild (preserving xs untouched!).
mid_wrap(xs: Vec(int), k: int) -> Vec(int) | #outerA | #outerWild =
    inner_op(xs, k) else #eA -> #outerA, _ -> #outerWild;

loop_nested(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {{
        xs
    }} else {{
        k = if n mod 6 == 0 {{ 99 }} else {{ (n mod 8) - 2 }};
        xs2 = mid_wrap(xs, k) else _ -> xs;
        loop_nested(n - 1, xs2)
    }};

main() -> int = {{
    u = loop_nested({steps}, {init});
    v0 = u[0] else _ -> -1;
    vl = u[len(u) - 1] else _ -> -1;
    v0 + vl + len(u) * 23
}};
"#
    )
}

/// Cat 4: 20 programs stressing multi-parameter `else _ -> ...`, duplicate arguments
/// `f(xs, xs) else _ -> xs`, transitive wrappers, and outer-capture edge cases.
pub fn generate_multi_param_edge_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20usize {
        let len_a = rng.range_usize(2, 5);
        let len_b = rng.range_usize(2, 5);
        let init_a = fmt_int_arr(&rng.int_vec(len_a, -20, 20));
        let init_b = fmt_int_arr(&rng.int_vec(len_b, -20, 20));
        let steps = rng.range_i64(6, 18);
        let tag = format!("w26_cat4_multiparam_{idx:02}");
        let (source, min_restitute) = match idx % 4 {
            0 => (gen_two_param_disjoint_else(&init_a, &init_b, steps), 1),
            1 => (gen_duplicate_arg_no_restitute(&init_a, steps), 0),
            2 => (gen_transitive_3hop_wildcard(&init_a, steps), 1),
            _ => (gen_outer_capture_and_post_use(&init_a, &init_b, steps), 0),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat4_multi_param_and_adversarial_edges",
            source,
            min_restitute,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_two_param_disjoint_else(init_a: &str, init_b: &str, steps: i64) -> String {
    format!(
        r#"
merge_step(xs: Vec(int), ys: Vec(int), k: int) -> (Vec(int), Vec(int)) | #badX | #badY =
    if k < 0 {{
        #badX
    }} else if k >= len(xs) || k >= len(ys) {{
        #badY
    }} else {{
        v = ys[k] else _ -> 0;
        xs2 = xs.set(k, v + k) else _ -> xs;
        (xs2, ys)
    }};

loop_pair(n: int, xs: Vec(int), ys: Vec(int)) -> (Vec(int), Vec(int)) =
    if n <= 0 {{
        (xs, ys)
    }} else {{
        k = (n mod 7) - 1;
        pair = merge_step(xs, ys, k) else _ -> (xs, ys);
        match pair {{ (a, b) -> loop_pair(n - 1, a, b) }}
    }};

main() -> int = {{
    res = loop_pair({steps}, {init_a}, {init_b});
    match res {{
        (a, b) -> (a[0] else _ -> 0) + (b[0] else _ -> 0) + len(a) * 10 + len(b)
    }}
}};
"#
    )
}

fn gen_duplicate_arg_no_restitute(init_a: &str, steps: i64) -> String {
    format!(
        r#"
// Passing the same binding twice `dup_call(xs, xs, k) else _ -> xs` must NEVER UAF/double-free!
dup_call(a: Vec(int), b: Vec(int), k: int) -> Vec(int) | #oob =
    if k < 0 || k >= len(a) {{
        #oob
    }} else {{
        vb = b[k] else _ -> 0;
        a.set(k, vb + k) else _ -> a
    }};

loop_dup(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {{
        xs
    }} else {{
        k = (n mod 7) - 1;
        xs2 = dup_call(xs, xs, k) else _ -> xs;
        loop_dup(n - 1, xs2)
    }};

main() -> int = {{
    u = loop_dup({steps}, {init_a});
    (u[0] else _ -> -1) + (u[len(u) - 1] else _ -> -1) + len(u) * 7
}};
"#
    )
}

fn gen_transitive_3hop_wildcard(init_a: &str, steps: i64) -> String {
    format!(
        r#"
hop3(xs: Vec(int), k: int) -> Vec(int) | #e1 | #e2 =
    if k < 0 {{ #e1 }}
    else if k >= len(xs) {{ #e2 }}
    else {{ xs.set(k, k * 6 + 1) else _ -> xs }};

hop2(xs: Vec(int), k: int) -> Vec(int) | #e1 | #e2 | #e3 =
    if k == 42 {{ #e3 }} else {{ hop3(xs, k) }};

hop1(xs: Vec(int), k: int) -> Vec(int) | #e1 | #e2 | #e3 =
    hop2(xs, k);

loop_3hop(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {{
        xs
    }} else {{
        k = if n mod 5 == 0 {{ 42 }} else {{ (n mod 7) - 1 }};
        xs2 = hop1(xs, k) else _ -> xs;
        loop_3hop(n - 1, xs2)
    }};

main() -> int = {{
    u = loop_3hop({steps}, {init_a});
    (u[0] else _ -> -1) + (u[len(u) - 1] else _ -> -1) + len(u) * 11
}};
"#
    )
}

fn gen_outer_capture_and_post_use(init_a: &str, init_b: &str, steps: i64) -> String {
    format!(
        r#"
// Exercises outer-capture live-after-else (xs used after else expression) and non-tail body.
try_one(xs: Vec(int), k: int) -> Vec(int) | #oob =
    if k < 0 || k >= len(xs) {{ #oob }} else {{ xs.set(k, k + 10) else _ -> xs }};

step_with_post_use(n: int, xs: Vec(int), backup: Vec(int)) -> int =
    if n <= 0 {{
        (xs[0] else _ -> 0) + len(xs) + len(backup)
    }} else {{
        k = (n mod 6) - 1;
        xs2 = try_one(xs, k) else _ -> backup;
        keep = len(xs);
        step_with_post_use(n - 1, xs2, backup) + (keep mod 3)
    }};

main() -> int = step_with_post_use({steps}, {init_a}, {init_b});
"#
    )
}
