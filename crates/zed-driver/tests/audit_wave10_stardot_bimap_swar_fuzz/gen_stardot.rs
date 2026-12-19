//! Families 1 & 2 (40 programs): `inst*.method()` state-only `-> S` & value-returning
//! `-> (S, R)` in loops (`0..=17` iters), nested field/index paths (`a.b*.m()`,
//! `xs[i]*.m()`), Form 2 dot-exposed (`initial .x` / top-level `.x' =`) vs Form 3 bare
//! tail (`x'` vs `x` penultimate), and `W_UNUSED_VALUE` checks.

use super::harness::{TestRes, assert_diagnostic_code, assert_no_diagnostic_code};
use super::prng::{FuzzProgram, Rng};

/// Family 1 (20 programs): `inst*.method()` state-only `-> S` & value-returning `-> (S, R)`
/// across loop iteration counts `0..=17` (+ 2 extra edge counts), comparing Form 2 dot-exposed
/// vs Form 3 bare tail (`x'` final vs bare `x` penultimate).
pub fn gen_family1_stardot_loops(rng: &mut Rng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20usize {
        let iters = if idx <= 17 { idx } else { idx + 3 };
        let step = rng.gen_i64_range(1, 9);
        let init_n = rng.gen_i64_range(-10, 15);
        let bonus = rng.gen_i64_range(1, 7);
        let use_cond = rng.gen_bool();
        let src = format!(
            r#"struct Acc {{ n: int, step: int }}

Acc.bump(d: int) -> Acc = this with {{ n = this.n + d }};

Acc.take(d: int) -> (Acc, int) = (this with {{ n = this.n + d }}, this.n);

run_form3_final(k: int) -> int {{
  res = loop i {{
    initial a = Acc(n: {init_n}, step: {step});
    while i < k;
    a*.bump(a.step + (i mod 3));
    a'
  }};
  res.n
}}

run_form3_penult(k: int) -> int {{
  res = loop i {{
    initial a = Acc(n: {init_n}, step: {step});
    while i < k;
    a*.bump(a.step + (i mod 3));
    a
  }};
  res.n
}}

run_form2_frame(k: int) -> int {{
  r = loop i {{
    initial .a = Acc(n: {init_n}, step: {step});
    initial seen = 0;
    while i < k;
    old = a*.take(a.step + (i mod 3));
    .seen' = if {use_cond} && i mod 2 == 0 {{ seen + old + {bonus} }} else {{ seen + old }};
  }};
  r.a.n + r.seen'
}}

main() -> (int, int, int) = (
  run_form3_final({iters}),
  run_form3_penult({iters}),
  run_form2_frame({iters})
);
"#
        );
        out.push(FuzzProgram {
            tag: format!("w10_f1_stardot_loop_{idx:02}"),
            category: "f1_stardot_loops",
            source: src,
            audit_elf_deep: idx % 5 == 0,
            expected_canonical: None,
        });
    }
    out
}

/// Family 2 (20 programs): nested field/index `*.` paths (`a.b*.m()`, `a.b.c*.m()`,
/// `xs[i]*.m()`) combining state-only `-> S` and value-returning `-> (S, R)` in loops.
pub fn gen_family2_stardot_nested(rng: &mut Rng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20usize {
        let iters = idx % 18;
        let d0 = rng.gen_i64_range(1, 7);
        let d1 = rng.gen_i64_range(1, 5);
        let arr_len = 2 + (idx % 4);
        let mut init_elems = Vec::with_capacity(arr_len);
        for j in 0..arr_len {
            let v = rng.gen_i64_range(0, 12);
            init_elems.push(format!("Leaf(v: {v}, k: {})", j + 1));
        }
        let arr_lit = format!("[{}]", init_elems.join(", "));
        let src = format!(
            r#"struct Leaf {{ v: int, k: int }}
struct Mid {{ leaf: Leaf, tag: int }}
struct Outer {{ mid: Mid, bias: int }}

Leaf.add_val(d: int) -> Leaf = this with {{ v = this.v + d }};

Leaf.swap_add(d: int) -> (Leaf, int) = (this with {{ v = this.v + d }}, this.v * this.k);

run_nested_field(n: int) -> int {{
  r = loop i {{
    initial .o = Outer(mid: Mid(leaf: Leaf(v: {d0}, k: {d1}), tag: 1), bias: 3);
    initial sum = 0;
    while i < n;
    prev = o.mid.leaf*.swap_add(i + {d0});
    .sum' = sum + prev;
  }};
  r.o.mid.leaf.v + r.sum'
}}

run_indexed_path(n: int) -> int {{
  r = loop i {{
    initial .xs = {arr_lit};
    initial acc = 0;
    while i < n;
    slot = i mod {arr_len};
    old = xs[slot]*.swap_add(i + {d1});
    .acc' = acc + old;
  }};
  s = loop j {{
    initial .tot = 0;
    while j < r.xs.len;
    elem = r.xs[j] else #outOfBounds -> Leaf(v: 0, k: 0);
    tot' = tot + elem.v;
  }}.tot;
  s + r.acc'
}}

main() -> (int, int) = (run_nested_field({iters}), run_indexed_path({iters}));
"#
        );
        out.push(FuzzProgram {
            tag: format!("w10_f2_stardot_nested_{idx:02}"),
            category: "f2_stardot_nested",
            source: src,
            audit_elf_deep: idx % 5 == 0,
            expected_canonical: None,
        });
    }
    out
}

/// Verifies `W_UNUSED_VALUE` diagnostic behavior:
/// - Primed Form 3 tail `acc'` and `inst*.method()` produce ZERO `W_UNUSED_VALUE`.
/// - Unused local binding in a block emits `W_UNUSED_VALUE`.
pub fn verify_stardot_unused_value_diagnostics() -> TestRes {
    let clean_primed_tail = r#"
struct Counter { n: int }
Counter.bump(d: int) -> Counter = this with { n = this.n + d };
main() -> int {
  final_c = loop i {
    initial c = Counter(n: 0);
    while i < 5;
    c*.bump(2);
    c'
  };
  final_c.n
}
"#;
    assert_no_diagnostic_code("w10_clean_primed_tail", clean_primed_tail, "W_UNUSED_VALUE")?;

    let unused_local = r#"
main() -> int {
  dead = 1 + 2;
  42
}
"#;
    assert_diagnostic_code("w10_neg_unused_local", unused_local, "W_UNUSED_VALUE")?;
    Ok(())
}
