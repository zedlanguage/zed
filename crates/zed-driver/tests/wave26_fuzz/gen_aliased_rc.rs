//! Cat 5 & Cat 6 generators:
//! - Cat 5: Aliased outer bindings (`RC == 2` and `RC == 3`) across `else _ -> xs`,
//!   `else #outOfBounds -> xs`, record-nested `state with`, and `PMap` — proving zero UAF,
//!   zero double-free, zero corruption of originals, `unique_poison_trips() == 0`, `live_objects() == 0`.
//! - Cat 6: Mixed unique (`RC == 1`) & shared (`RC == 2`) iterations plus refcounted elements
//!   (`Vec(Utf8String)`, `Vec(Vec(int))`) inside `else _ -> xs` loops.

use super::prng::{FuzzProgram, SeedRng, fmt_int_arr};

/// Cat 5: 20 programs stressing aliased outer bindings (`RC == 2` and `RC == 3`).
pub fn generate_aliased_rc2_outer_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20usize {
        let len = rng.range_usize(3, 7);
        let init = fmt_int_arr(&rng.int_vec(len, 10, 90));
        let steps = rng.range_i64(8, 24);
        let tag = format!("w26_cat5_aliased_rc2_{idx:02}");
        let source = match idx % 4 {
            0 => gen_rc2_pvec_wildcard_persistence(&init, steps),
            1 => gen_rc3_multi_branch_wildcard(&init, steps),
            2 => gen_rc2_record_v2_wildcard_persistence(&init, steps),
            _ => gen_rc2_pmap_mixed_error_persistence(rng, steps),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat5_aliased_rc2_outer_bindings",
            source,
            min_restitute: 1,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_rc2_pvec_wildcard_persistence(init: &str, steps: i64) -> String {
    format!(
        r#"
mutate_wild(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {{
        xs
    }} else {{
        idx = (n mod 9) - 2;
        xs2 = xs.set(idx, n * 100 + idx) else _ -> xs;
        mutate_wild(n - 1, xs2)
    }};

sum_all(i: int, xs: Vec(int), acc: int) -> int =
    if i >= len(xs) {{ acc }} else {{ sum_all(i + 1, xs, acc + (xs[i] else _ -> 0)) }};

main() -> int = {{
    orig = {init};
    orig_sum_before = sum_all(0, orig, 0);
    // orig is aliased (RC == 2) across mutate_wild: must COW once, never mutate orig, never UAF!
    upd = mutate_wild({steps}, orig);
    orig_sum_after = sum_all(0, orig, 0);
    upd_sum = sum_all(0, upd, 0);
    diff = orig_sum_after - orig_sum_before;
    diff * 100000 + orig_sum_after + upd_sum
}};
"#
    )
}

fn gen_rc3_multi_branch_wildcard(init: &str, steps: i64) -> String {
    format!(
        r#"
loop_a(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {{ xs }} else {{
        xs2 = xs.set((n mod 8) - 1, n * 3) else _ -> xs;
        loop_a(n - 1, xs2)
    }};

loop_b(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {{ xs }} else {{
        xs2 = xs.set((n mod 6) - 2, n * 7) else #outOfBounds -> xs;
        loop_b(n - 1, xs2)
    }};

main() -> int = {{
    base = {init};
    // RC == 3: base used by loop_a, loop_b, and retained in main!
    r1 = loop_a({steps}, base);
    r2 = loop_b({steps}, base);
    b0 = base[0];
    b1 = base[1];
    a0 = r1[0] else _ -> -1;
    c0 = r2[0] else _ -> -1;
    b0 * 1000 + b1 * 100 + a0 * 10 + c0
}};
"#
    )
}

fn gen_rc2_record_v2_wildcard_persistence(init: &str, steps: i64) -> String {
    format!(
        r#"
loop_rec(n: int, st: {{ xs: Vec(int), count: int }}) -> {{ xs: Vec(int), count: int }} =
    if n <= 0 {{
        st
    }} else {{
        loop_rec(
            n - 1,
            st with {{
                xs = st.xs.set((n mod 8) - 2, n * 5) else _ -> st.xs,
                count = st.count + 1
            }}
        )
    }};

main() -> int = {{
    orig = {{ xs: {init}, count: 7 }};
    upd = loop_rec({steps}, orig);
    o0 = orig.xs[0];
    o1 = orig.xs[1];
    u0 = upd.xs[0] else _ -> -1;
    u1 = upd.xs[1] else _ -> -1;
    orig.count * 1000 + upd.count * 100 + o0 + o1 + u0 + u1
}};
"#
    )
}

fn gen_rc2_pmap_mixed_error_persistence(rng: &mut SeedRng, steps: i64) -> String {
    let a = rng.range_i64(10, 99);
    let b = rng.range_i64(10, 99);
    let c = rng.range_i64(10, 99);
    format!(
        r#"
checked_map(m: Map(int, int), k: int, v: int) -> Map(int, int) | #neg | #miss | #touch =
    if k < 0 {{ #neg }}
    else if k == 7 {{
        t = m.set(99, v);
        if t.len > 0 {{ #touch }} else {{ t }}
    }} else if k in m {{
        m.set(k, v)
    }} else {{
        #miss
    }};

loop_m(n: int, m: Map(int, int)) -> Map(int, int) =
    if n <= 0 {{ m }} else {{
        k = (n mod 9) - 1;
        m2 = checked_map(m, k, n * 4) else #touch -> Map((0, n)), _ -> m;
        loop_m(n - 1, m2)
    }};

get_or(m: Map(int, int), k: int) -> int = m[k] else _ -> -1;

main() -> int = {{
    orig = Map((0, {a}), (1, {b}), (2, {c}));
    upd = loop_m({steps}, orig);
    o0 = get_or(orig, 0);
    o1 = get_or(orig, 1);
    o2 = get_or(orig, 2);
    u0 = get_or(upd, 0);
    o0 + o1 + o2 + u0 + orig.len * 10 + upd.len
}};
"#
    )
}

/// Cat 6: 20 programs mixing unique (`RC == 1`) & shared (`RC == 2`) paths with
/// refcounted elements (`Vec(Utf8String)`, `Vec(Vec(int))`) inside `else _ -> xs` loops.
pub fn generate_mixed_unique_shared_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20usize {
        let steps = rng.range_i64(6, 18);
        let tag = format!("w26_cat6_mixed_rc_elems_{idx:02}");
        let source = match idx % 4 {
            0 => gen_nested_vec_of_vec_wildcard(rng, steps),
            1 => gen_aliased_str_vec_wildcard(rng, steps),
            2 => gen_conditional_alias_snapshot_loop(rng, steps),
            _ => gen_nested_vec_mixed_touched_aliased(rng, steps),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat6_mixed_unique_shared_refcounted_elems",
            source,
            min_restitute: 1,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_nested_vec_of_vec_wildcard(rng: &mut SeedRng, steps: i64) -> String {
    let r0 = fmt_int_arr(&rng.int_vec(3, 1, 20));
    let r1 = fmt_int_arr(&rng.int_vec(3, 21, 40));
    let r2 = fmt_int_arr(&rng.int_vec(3, 41, 60));
    format!(
        r#"
loop_mat(n: int, mat: Vec(Vec(int))) -> Vec(Vec(int)) =
    if n <= 0 {{
        mat
    }} else {{
        idx = (n mod 6) - 1;
        row = [n, n + 1, n + 2];
        mat2 = mat.set(idx, row) else _ -> mat;
        loop_mat(n - 1, mat2)
    }};

first_int(row: Vec(int)) -> int = row[0] else _ -> -1;

first_cell(mat: Vec(Vec(int))) -> int =
    match mat[0] {{
        #outOfBounds -> -1,
        row -> first_int(row)
    }};

main() -> int = {{
    orig = [{r0}, {r1}, {r2}];
    u = loop_mat({steps}, [{r0}, {r1}, {r2}]);
    sh = loop_mat({steps}, orig);
    o0 = first_cell(orig);
    u0 = first_cell(u);
    s0 = first_cell(sh);
    o0 * 100 + u0 * 10 + s0 + len(orig) + len(u) + len(sh)
}};
"#
    )
}

fn gen_aliased_str_vec_wildcard(rng: &mut SeedRng, steps: i64) -> String {
    let s0 = rng.ascii_word_range(3, 7);
    let s1 = rng.ascii_word_range(4, 8);
    let s2 = rng.ascii_word_range(2, 6);
    format!(
        r#"
loop_s(n: int, xs: Vec(Utf8String)) -> Vec(Utf8String) =
    if n <= 0 {{ xs }} else {{
        idx = (n mod 6) - 1;
        w = if n mod 2 == 0 {{ "{s0}" }} else {{ "{s1}" }};
        xs2 = xs.set(idx, w) else _ -> xs;
        loop_s(n - 1, xs2)
    }};

main() -> int = {{
    orig = ["{s2}", "{s0}", "{s1}"];
    upd = loop_s({steps}, orig);
    lo = orig[0].len;
    lu = (upd[0] else _ -> "").len;
    lo * 100 + lu * 10 + len(orig) + len(upd)
}};
"#
    )
}

fn gen_conditional_alias_snapshot_loop(rng: &mut SeedRng, steps: i64) -> String {
    let init = fmt_int_arr(&rng.int_vec(4, 5, 50));
    format!(
        r#"
// Periodically snapshots xs into `snap` (raising RC from 1 -> 2, then back to 1 on next copy!).
loop_snap(n: int, xs: Vec(int), snap: Vec(int)) -> (Vec(int), Vec(int)) =
    if n <= 0 {{
        (xs, snap)
    }} else {{
        idx = (n mod 7) - 1;
        xs2 = xs.set(idx, n * 2) else _ -> xs;
        snap2 = if n mod 4 == 0 {{ xs2 }} else {{ snap }};
        loop_snap(n - 1, xs2, snap2)
    }};

main() -> int = {{
    res = loop_snap({steps}, {init}, [0]);
    match res {{
        (a, b) -> (a[0] else _ -> -1) + (b[0] else _ -> -1) + len(a) * 10 + len(b)
    }}
}};
"#
    )
}

fn gen_nested_vec_mixed_touched_aliased(rng: &mut SeedRng, steps: i64) -> String {
    let r0 = fmt_int_arr(&rng.int_vec(2, 1, 15));
    let r1 = fmt_int_arr(&rng.int_vec(2, 16, 30));
    format!(
        r#"
step_mat(m: Vec(Vec(int)), k: int) -> Vec(Vec(int)) | #neg | #oob | #consumed =
    if k < 0 {{ #neg }}
    else if k == 5 {{
        t = m.push([99]);
        if len(t) > 0 {{ #consumed }} else {{ t }}
    }} else if k >= len(m) {{
        #oob
    }} else {{
        m.set(k, [k, k + 1]) else _ -> m
    }};

run_mat(n: int, m: Vec(Vec(int))) -> Vec(Vec(int)) =
    if n <= 0 {{ m }} else {{
        k = (n mod 7) - 1;
        m2 = step_mat(m, k) else #consumed -> [[n]], _ -> m;
        run_mat(n - 1, m2)
    }};

first_int(row: Vec(int)) -> int = row[0] else _ -> -1;

first_cell(mat: Vec(Vec(int))) -> int =
    match mat[0] {{
        #outOfBounds -> -1,
        row -> first_int(row)
    }};

main() -> int = {{
    orig = [{r0}, {r1}];
    u = run_mat({steps}, [{r0}, {r1}]);
    sh = run_mat({steps}, orig);
    o0 = first_cell(orig);
    u0 = first_cell(u);
    s0 = first_cell(sh);
    o0 + u0 + s0 + len(orig) + len(u) + len(sh)
}};
"#
    )
}
