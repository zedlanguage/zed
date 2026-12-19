//! Wave 6 adversarial 4-way SMT differential generators for:
//! - Family 5: UMP-3A Loop-Carried Record SROA (`#82`, `286bda3da`) — 20 programs
//! - Family 6: Algebraic-Union Record-Tree Reuse Pool (`#83`, `1d0276ad4`) — 20 programs
//! - Family 7: Dual-Layer `OWN`/`DEMAND` CSR CoW Perceus `rc_borrow` (`#84`, `97f3511db`) — 20 programs

use std::error::Error;

use super::prng::{FamilySummary, SeededRng, assert_4way_program, assert_elf_and_zero_leaks};

fn build_sroa_2field(rng: &mut SeededRng) -> String {
    let n = 12 + rng.gen_range(24);
    let a0 = 1 + rng.gen_range(9);
    let b0 = 2 + rng.gen_range(9);
    let mul = 2 + rng.gen_range(5);
    let escape = rng.gen_range(2) == 1;
    let body = if escape {
        format!(
            "run(n: int) -> Rec2 {{\n\
             \x20 loop i {{\n\
             \x20   initial .r: Rec2 = {{ .a = {a0}; .b = {b0}; }};\n\
             \x20   while i < n;\n\
             \x20   na = (r.a + i * {mul} + r.b) mod 10007;\n\
             \x20   nb = if (i mod 3) == 0 then (r.b + 1) mod 10007 else (r.b + na) mod 10007;\n\
             \x20   r' = r with {{ a = na, b = nb }};\n\
             \x20 }}.r\n\
             }}\n\
             main() -> int {{\n\
             \x20 res = run({n});\n\
             \x20 res.a * 17 + res.b\n\
             }}"
        )
    } else {
        format!(
            "run(n: int) -> int {{\n\
             \x20 res = loop i {{\n\
             \x20   initial .r: Rec2 = {{ .a = {a0}; .b = {b0}; }};\n\
             \x20   while i < n;\n\
             \x20   na = (r.a + i * {mul}) mod 10007;\n\
             \x20   nb = (r.b + na + 1) mod 10007;\n\
             \x20   r' = r with {{ a = na, b = nb }};\n\
             \x20 }}.r;\n\
             \x20 res.a * 13 + res.b\n\
             }}\n\
             main() -> int = run({n});"
        )
    };
    format!("type Rec2 = {{ a: int, b: int }};\n{body}\n")
}

fn build_sroa_4field(rng: &mut SeededRng) -> String {
    let n = 10 + rng.gen_range(20);
    let stop = 4 + rng.gen_range(n);
    let early = rng.gen_range(2) == 1;
    let k = 1 + rng.gen_range(7);
    let cond = if early {
        format!("i < n && r.x < {}", stop * 9 + 15)
    } else {
        "i < n".to_string()
    };
    format!(
        "type Rec4 = {{ x: int, y: int, z: int, w: int }};\n\
         run(n: int) -> int {{\n\
         \x20 out = loop i {{\n\
         \x20   initial .r: Rec4 = {{ .x = 1; .y = 2; .z = 3; .w = 4; }};\n\
         \x20   while {cond};\n\
         \x20   r' = if (i mod 2) == 0 {{\n\
         \x20     r with {{ x = r.x + {k}, z = (r.z + r.y + i) mod 9973 }}\n\
         \x20   }} else {{\n\
         \x20     r with {{ y = (r.y + r.x) mod 9973, w = (r.w + r.z + 1) mod 9973 }}\n\
         \x20   }};\n\
         \x20 }}.r;\n\
         \x20 out.x + out.y * 3 + out.z * 5 + out.w * 7\n\
         }}\n\
         main() -> int = run({n});\n"
    )
}

fn build_sroa_8field(rng: &mut SeededRng) -> String {
    let n = 8 + rng.gen_range(16);
    let step = 1 + rng.gen_range(5);
    format!(
        "type Rec8 = {{\n\
         \x20 f0: int, f1: int, f2: int, f3: int,\n\
         \x20 f4: int, f5: int, f6: int, f7: int,\n\
         }};\n\
         run(n: int) -> int {{\n\
         \x20 st = loop i {{\n\
         \x20   initial .r: Rec8 = {{\n\
         \x20     .f0 = 1; .f1 = 2; .f2 = 3; .f3 = 4;\n\
         \x20     .f4 = 5; .f5 = 6; .f6 = 7; .f7 = 8;\n\
         \x20   }};\n\
         \x20   while i < n;\n\
         \x20   m = i mod 4;\n\
         \x20   r' = if m == 0 {{\n\
         \x20     r with {{ f0 = (r.f0 + {step}) mod 1009, f4 = (r.f4 + r.f0) mod 1009 }}\n\
         \x20   }} else if m == 1 {{\n\
         \x20     r with {{ f1 = (r.f1 + r.f2) mod 1009, f5 = (r.f5 + i) mod 1009 }}\n\
         \x20   }} else if m == 2 {{\n\
         \x20     r with {{ f2 = (r.f2 + r.f3) mod 1009, f6 = (r.f6 + r.f1) mod 1009 }}\n\
         \x20   }} else {{\n\
         \x20     r with {{ f3 = (r.f3 + r.f7) mod 1009, f7 = (r.f7 + {step}) mod 1009 }}\n\
         \x20   }};\n\
         \x20 }}.r;\n\
         \x20 st.f0 + st.f1 + st.f2 + st.f3 + st.f4 + st.f5 + st.f6 + st.f7\n\
         }}\n\
         main() -> int = run({n});\n"
    )
}

/// Family 5: 20 UMP-3A loop-carried record SROA programs.
pub fn run_family_5_sroa() -> Result<FamilySummary, Box<dyn Error>> {
    let mut rng = SeededRng::new(0x5A0A_5005_0005);
    let mut summary = FamilySummary::default();
    for idx in 0..20usize {
        let src = match idx % 3 {
            0 => build_sroa_2field(&mut rng),
            1 => build_sroa_4field(&mut rng),
            _ => build_sroa_8field(&mut rng),
        };
        let tag = format!("w6_f5_sroa_{idx:02}");
        let rep = assert_4way_program(&tag, &src)?;
        summary.record(rep.aot_size_bytes);
        if idx % 7 == 0 {
            let _ = assert_elf_and_zero_leaks(&format!("{tag}_elf"), &src)?;
        }
    }
    Ok(summary)
}

fn build_tree_unique(rng: &mut SeededRng) -> String {
    let depth = 2 + rng.gen_range(4);
    let reps = 3 + rng.gen_range(8);
    let mult = 3 + rng.gen_range(9);
    format!(
        "type Tree = #leaf | (int, Tree, Tree);\n\
         local make_tree(d: int[0..=8], seed: int) -> Tree = if d == 0 {{ #leaf }} else {{\n\
         \x20 (seed, make_tree(d - 1, seed * 2 + 1), make_tree(d - 1, seed * 2 + 2))\n\
         }};\n\
         local rebuild(t: Tree, delta: int) -> Tree = match t {{\n\
         \x20 #leaf -> #leaf,\n\
         \x20 (v, l, r) -> ((v + delta) mod 100003, rebuild(l, delta), rebuild(r, delta)),\n\
         }};\n\
         local sum_tree(t: Tree) -> int = match t {{\n\
         \x20 #leaf -> 0,\n\
         \x20 (v, l, r) -> v + sum_tree(l) + sum_tree(r),\n\
         }};\n\
         main() -> int {{\n\
         \x20 t = loop i {{\n\
         \x20   initial .cur = make_tree({depth}, 1);\n\
         \x20   while i < {reps};\n\
         \x20   cur' = rebuild(cur, (i * {mult} + 1) mod 997);\n\
         \x20 }}.cur;\n\
         \x20 sum_tree(t)\n\
         }}\n"
    )
}

fn build_tree_shared_cow(rng: &mut SeededRng) -> String {
    let depth = 2 + rng.gen_range(3);
    let d1 = 1 + rng.gen_range(19);
    let d2 = 2 + rng.gen_range(19);
    format!(
        "type Tree = #leaf | (int, Tree, Tree);\n\
         local make_tree(d: int[0..=8], seed: int) -> Tree = if d == 0 {{ #leaf }} else {{\n\
         \x20 (seed, make_tree(d - 1, seed * 2 + 1), make_tree(d - 1, seed * 2 + 2))\n\
         }};\n\
         local rebuild(t: Tree, delta: int) -> Tree = match t {{\n\
         \x20 #leaf -> #leaf,\n\
         \x20 (v, l, r) -> ((v + delta) mod 100003, rebuild(l, delta), rebuild(r, delta)),\n\
         }};\n\
         local sum_tree(t: Tree) -> int = match t {{\n\
         \x20 #leaf -> 0,\n\
         \x20 (v, l, r) -> v + sum_tree(l) + sum_tree(r),\n\
         }};\n\
         main() -> int {{\n\
         \x20 orig = make_tree({depth}, 3);\n\
         \x20 a = rebuild(orig, {d1});\n\
         \x20 b = rebuild(orig, {d2});\n\
         \x20 sum_tree(orig) * 10000 + sum_tree(a) * 100 + sum_tree(b)\n\
         }}\n"
    )
}

fn build_tree_multishape(rng: &mut SeededRng) -> String {
    let depth = 2 + rng.gen_range(3);
    let delta = 1 + rng.gen_range(13);
    let shared = rng.gen_range(2) == 1;
    let main_body = if shared {
        format!(
            "orig = make_expr({depth}, 2);\n\
             \x20 t1 = bump_expr(orig, {delta});\n\
             \x20 eval_expr(orig) * 1000 + eval_expr(t1)"
        )
    } else {
        format!(
            "t0 = make_expr({depth}, 2);\n\
             \x20 t1 = bump_expr(t0, {delta});\n\
             \x20 t2 = bump_expr(t1, {});\n\
             \x20 eval_expr(t2)",
            delta + 3
        )
    };
    format!(
        "type Expr = #zero | #unary(int, Expr) | #binary(int, Expr, Expr);\n\
         local make_expr(d: int[0..=6], s: int) -> Expr = if d == 0 {{ #zero }}\n\
         \x20 else if (d mod 2) == 1 {{ #unary(s, make_expr(d - 1, s + 3)) }}\n\
         \x20 else {{ #binary(s, make_expr(d - 1, s + 1), make_expr(d - 1, s + 2)) }};\n\
         local bump_expr(e: Expr, k: int) -> Expr = match e {{\n\
         \x20 #zero -> #zero,\n\
         \x20 #unary(v, c) -> #unary((v + k) mod 10007, bump_expr(c, k)),\n\
         \x20 #binary(v, l, r) -> #binary((v + k * 2) mod 10007, bump_expr(l, k), bump_expr(r, k)),\n\
         }};\n\
         local eval_expr(e: Expr) -> int = match e {{\n\
         \x20 #zero -> 1,\n\
         \x20 #unary(v, c) -> v + eval_expr(c),\n\
         \x20 #binary(v, l, r) -> v + eval_expr(l) + eval_expr(r),\n\
         }};\n\
         main() -> int {{\n\
         \x20 {main_body}\n\
         }}\n"
    )
}

/// Family 6: 20 algebraic-union record-tree reuse pool programs (unique + shared CoW).
pub fn run_family_6_tree_reuse() -> Result<FamilySummary, Box<dyn Error>> {
    let mut rng = SeededRng::new(0x7BEE_6006_0006);
    let mut summary = FamilySummary::default();
    for idx in 0..20usize {
        let src = match idx % 3 {
            0 => build_tree_unique(&mut rng),
            1 => build_tree_shared_cow(&mut rng),
            _ => build_tree_multishape(&mut rng),
        };
        let tag = format!("w6_f6_tree_{idx:02}");
        let rep = assert_4way_program(&tag, &src)?;
        summary.record(rep.aot_size_bytes);
        if idx % 7 == 0 {
            let _ = assert_elf_and_zero_leaks(&format!("{tag}_elf"), &src)?;
        }
    }
    Ok(summary)
}

fn build_rc_borrow_struct_loop(rng: &mut SeededRng) -> String {
    let n = 4 + rng.gen_range(8);
    let reps = 2 + rng.gen_range(5);
    let inc = 1 + rng.gen_range(4);
    let aliased = rng.gen_range(2) == 1;
    let main_body = if aliased {
        format!(
            "b0 = make_box({n});\n\
             \x20 b1 = run_reps(b0, {reps});\n\
             \x20 sum_box(b0) * 1000 + sum_box(b1)"
        )
    } else {
        format!(
            "b0 = make_box({n});\n\
             \x20 b1 = run_reps(b0, {reps});\n\
             \x20 sum_box(b1)"
        )
    };
    format!(
        "struct BoxInt {{ n: int, xs: [int] }}\n\
         make_box(n: int) -> BoxInt {{\n\
         \x20 xs = loop i {{\n\
         \x20   initial .arr: [int] = [];\n\
         \x20   while i < n;\n\
         \x20   arr' = arr.push(i * 3 + 1);\n\
         \x20 }}.arr;\n\
         \x20 BoxInt(n: n, xs: xs)\n\
         }}\n\
         bump_box(b: BoxInt) -> BoxInt {{\n\
         \x20 xs = loop i {{\n\
         \x20   initial .arr = b.xs;\n\
         \x20   while i < b.n;\n\
         \x20   v = arr[i] else #outOfBounds -> 0;\n\
         \x20   arr' = arr.set(i, v + {inc}) else #outOfBounds -> arr;\n\
         \x20 }}.arr;\n\
         \x20 BoxInt(n: b.n, xs: xs)\n\
         }}\n\
         sum_box(b: BoxInt) -> int = loop i {{\n\
         \x20 initial .acc = 0;\n\
         \x20 while i < b.n;\n\
         \x20 acc' = acc + (b.xs[i] else #outOfBounds -> 0);\n\
         }}.acc;\n\
         run_reps(b0: BoxInt, reps: int) -> BoxInt = loop r {{\n\
         \x20 initial .cur = b0;\n\
         \x20 while r < reps;\n\
         \x20 cur' = bump_box(cur);\n\
         }}.cur;\n\
         main() -> int {{\n\
         \x20 {main_body}\n\
         }}\n"
    )
}

fn build_rc_borrow_cond_helper(rng: &mut SeededRng) -> String {
    let flag = if rng.gen_range(2) == 0 {
        "true"
    } else {
        "false"
    };
    let val = 10 + rng.gen_range(40);
    let idx = rng.gen_range(4);
    format!(
        "struct Wrap {{ tag: int, xs: [int] }}\n\
         read_at(xs: [int], k: int) -> int = xs[k] else #outOfBounds -> -1;\n\
         mut_at(xs: [int], k: int, v: int) -> [int] = xs.set(k, v) else #outOfBounds -> xs;\n\
         maybe_update(w: Wrap, do_mut: bool) -> Wrap {{\n\
         \x20 xs2 = if do_mut {{ mut_at(w.xs, {idx}, {val}) }} else {{ w.xs }};\n\
         \x20 Wrap(tag: w.tag + 1, xs: xs2)\n\
         }}\n\
         main() -> int {{\n\
         \x20 orig = Wrap(tag: 1, xs: [2, 4, 6, 8]);\n\
         \x20 r0 = read_at(orig.xs, {idx});\n\
         \x20 updated = maybe_update(orig, {flag});\n\
         \x20 r1 = read_at(orig.xs, {idx});\n\
         \x20 r2 = read_at(updated.xs, {idx});\n\
         \x20 r0 * 10000 + r1 * 100 + r2 + updated.tag\n\
         }}\n"
    )
}

/// Family 7: 20 dual-layer OWN/DEMAND CSR CoW Perceus `rc_borrow` programs.
pub fn run_family_7_rc_borrow() -> Result<FamilySummary, Box<dyn Error>> {
    let mut rng = SeededRng::new(0xB0BB_7007_0007);
    let mut summary = FamilySummary::default();
    for idx in 0..20usize {
        let src = if idx % 2 == 0 {
            build_rc_borrow_struct_loop(&mut rng)
        } else {
            build_rc_borrow_cond_helper(&mut rng)
        };
        let tag = format!("w6_f7_borrow_{idx:02}");
        let rep = assert_4way_program(&tag, &src)?;
        summary.record(rep.aot_size_bytes);
        if idx % 7 == 0 {
            let _ = assert_elf_and_zero_leaks(&format!("{tag}_elf"), &src)?;
        }
    }
    Ok(summary)
}
