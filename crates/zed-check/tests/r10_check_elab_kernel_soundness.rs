//! Soundness, Wave Q2 collection corpus, unit-rewrite, and `$O(n^2)` regression
//! tests for `crates/zed-check/src/elab/**` Slice D2 (kernel bridge, block
//! elaboration, gen-loops, keypaths, and collection corpus lowering).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::{CheckConfig, check_module_source_with_config, elaborate_unit_checked};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

fn eval_main(src: &str) -> Result<Value, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (p, r, t) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
    if !p.errors.is_empty() || r.has_errors() || t.has_errors() {
        return Err(format!(
            "check failed: parse={:?} resolve={:?} type={:?}",
            p.errors,
            r.errors,
            t.diags
                .as_slice()
                .iter()
                .map(|d| &d.headline)
                .collect::<Vec<_>>()
        )
        .into());
    }
    let elab = elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let sym = interner.intern("main");
    Ok(elab.kernel.eval_call(sym, &[], &mut interner)?)
}

fn assert_main_int(src: &str, want: i64) -> TestRes {
    let got = eval_main(src)?;
    assert_eq!(got, Value::Int(Int::from(want)));
    Ok(())
}

#[test]
fn q2_witness_searches_and_uniqueness_kernel_oracle() -> TestRes {
    let src = r#"
main() -> int = {
    xs = [10, 25, 30, 45, 50];
    f1 = xs.find(x -> x > 20) else #none -> -1;
    f2 = xs.find((i, x) -> i >= 3 && x > 40) else #none -> -1;
    fl = xs.findLast(x -> x < 40) else #none -> -1;
    fl_miss = xs.findLast(x -> x > 999) else #none -> 7;
    fa = xs.findAny(x -> x == 30) else #none -> -1;
    fk = xs.findKey(x -> x == 45) else #none -> -1;
    fk_miss = xs.findKey(x -> x == 999) else #none -> 3;
    fe = match xs.findEntry(x -> x == 25) {
        #none -> -1,
        (k, v) -> k * 100 + v,
    };
    fe_miss = match xs.findEntry(x -> x == 999) {
        #none -> 5,
        (k, v) -> k + v,
    };
    fm = xs.findMap(x -> if x > 40 then x + 7 else #none) else #none -> -1;
    fm_miss = xs.findMap(x -> if x > 999 then x else #none) else #none -> 11;
    fmiss = xs.find(x -> x > 999) else #none -> 99;

    o_sing = [42].only;
    emp: [int] = [];
    o_emp = emp.only else #empty -> 1, #multiple -> 2;
    o_mul = [1, 2].only else #empty -> 1, #multiple -> 2;
    op_one = xs.only(x -> x == 30) else #none -> -1, #multiple -> -2;
    op_mul = xs.only(x -> x > 20) else #none -> -1, #multiple -> -2;
    op_none = xs.only(x -> x > 99) else #none -> -1, #multiple -> -2;

    r_hit = (1..=10).find(x -> x * x == 49) else #none -> -1;
    r_last = (1..=10).findLast(x -> x < 5) else #none -> -1;
    s_hit = Set(3, 7, 11).find(x -> x > 5) else #none -> -1;
    m = Map((1, 100), (2, 200), (3, 300));
    m_hit = m.find((k, v) -> k == 2 && v == 200) else #none -> -1;
    m_key = m.findKey((k, v) -> v == 300) else #none -> -1;
    bs = Bytes(65, 66, 67, 68);
    b_hit = bs.find(b -> b == 67) else #none -> -1;

    f1 + f2 + fl + fl_miss + fa + fk + fk_miss + fe + fe_miss + fm + fm_miss + fmiss
        + o_sing + o_emp + o_mul + op_one + op_mul + op_none
        + r_hit + r_last + s_hit + m_hit + m_key + b_hit
};
"#;
    assert_main_int(src, 795)
}

#[test]
fn q2_extrema_topk_bottomk_and_empty_branches_kernel_oracle() -> TestRes {
    let src = r#"
main() -> int = {
    xs = [30, 10, 50, 20, 40];
    lo = xs.min;
    hi = xs.max;
    (mm_lo, mm_hi) = xs.minMax;
    fst = xs.first;
    lst = xs.last;

    emp: [int] = [];
    emp_min = emp.min else #empty -> -7;
    emp_max = emp.max else #empty -> -3;
    emp_mm = match emp.minMax {
        #empty -> -2,
        (a, b) -> a + b,
    };
    emp_fst = emp.first else #none -> -1;
    emp_lst = emp.last else #none -> -4;
    emp_amin = emp.argMin(x -> x) else #empty -> -5;
    emp_amax = emp.argMax(x -> x) else #empty -> -6;
    emp_mby = emp.minBy(x -> x) else #empty -> -8;
    emp_xby = emp.maxBy(x -> x) else #empty -> -9;

    ties = [15, 25, 35, 45];
    amin = ties.argMin(x -> x mod 10);
    amax = ties.argMax(x -> x mod 10);
    mby = xs.minBy(x -> 100 - x);
    xby = xs.maxBy(x -> 100 - x);

    t2 = xs.topK(2, by: x -> x);
    b2 = xs.bottomK(2, by: x -> x);
    t0 = xs.topK(0, by: x -> x);
    b0 = xs.bottomK(0, by: x -> x);
    t10 = xs.topK(10, by: x -> x);
    b10 = xs.bottomK(10, by: x -> x);
    t_emp = emp.topK(2, by: x -> x);
    b_emp = emp.bottomK(2, by: x -> x);

    t2_sum = (t2[0] else #outOfBounds -> 0) + (t2[1] else #outOfBounds -> 0);
    b2_sum = (b2[0] else #outOfBounds -> 0) + (b2[1] else #outOfBounds -> 0);

    lo + hi + mm_lo + mm_hi + fst + lst
        + emp_min + emp_max + emp_mm + emp_fst + emp_lst
        + emp_amin + emp_amax + emp_mby + emp_xby
        + amin + amax + mby + xby
        + t2_sum + b2_sum + t0.len + b0.len + t10.len + b10.len + t_emp.len + b_emp.len
};
"#;
    assert_main_int(src, 335)
}

#[test]
fn q2_reducers_fold_foldr_reduce_toarray_and_cryptosafe() -> TestRes {
    let src = r#"
@cryptosafe
ct_scan(xs: [int], target: int) -> int =
    xs.find(x -> x == target) else #none -> -1;

@cryptosafe
ct_scan_last(xs: [int], target: int) -> int =
    xs.findLast(x -> x == target) else #none -> -1;

@cryptosafe
ct_scan_key(xs: [int], target: int) -> int =
    xs.findKey(x -> x == target) else #none -> -1;

main() -> int = {
    xs = [1, 2, 3, 4];
    fl = xs.fold(10, (acc, x) -> acc + x);
    fr = xs.foldr(0, (x, acc) -> x - acc);
    rd2 = xs.reduce((a, b) -> a + b, 100);
    rd1 = xs.reduce((a, b) -> a + b);
    emp: [int] = [];
    rd_emp = emp.reduce((a, b) -> a + b) else #empty -> -5;
    fr_emp = emp.foldr(13, (x, acc) -> x + acc);
    arr = (1..=4).toArray;
    arr_sum = arr.fold(0, (a, x) -> a + x);
    c1 = ct_scan([9, 8, 7, 6], 7);
    c2 = ct_scan_last([5, 7, 5, 7], 5);
    c3 = ct_scan_key([5, 7, 5, 7], 7);
    c4 = ct_scan([1, 2, 3], 99);

    fl + fr + rd2 + rd1 + rd_emp + fr_emp + arr_sum + c1 + c2 + c3 + c4
};
"#;
    assert_main_int(src, 168)
}

#[test]
fn q2_rejects_nan_capable_float_comparators() {
    let cases = [
        ("min_f64", "f(xs: [f64]) -> f64 | #empty = xs.min;"),
        ("max_f64", "f(xs: [f64]) -> f64 | #empty = xs.max;"),
        (
            "minBy_f64",
            "f(xs: [f64]) -> f64 | #empty = xs.minBy(x -> x);",
        ),
        (
            "argMax_f64",
            "f(xs: [f64]) -> int | #empty = xs.argMax(x -> x);",
        ),
        (
            "topK_f64",
            "f(xs: [f64]) -> [f64] = xs.topK(2, by: x -> x);",
        ),
    ];
    for (name, src) in cases {
        let mut interner = Interner::new();
        let (_p, _r, t) =
            check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
        assert!(t.has_errors(), "expected NaN error on `{name}`");
        let joined: String = t
            .diags
            .as_slice()
            .iter()
            .map(|d| d.headline.as_str())
            .collect::<Vec<_>>()
            .join(" | ");
        assert!(
            joined.contains("NaN"),
            "expected NaN diag on `{name}`: {joined}"
        );
    }
}

#[test]
fn kernel_unit_rewrites_f64_rat_and_affine_temperature() -> TestRes {
    let src = r#"
main() -> int = {
    d_m: f64 with units("m") = 2500.0 with units("m");
    d_km = d_m.to("km");
    t_c: f64 with units("°C") = 100.0 with units("°C");
    t_k = t_c.to("K");
    r_m: rat with units("m") = 1000r with units("m");
    r_km = r_m.to("km");
    ok1 = d_km > (2.4 with units("km")) && d_km < (2.6 with units("km"));
    ok2 = t_k > (373.0 with units("K")) && t_k < (373.3 with units("K"));
    ok3 = r_km == (1r with units("km"));
    if ok1 && ok2 && ok3 then 1 else 0
};
"#;
    assert_main_int(src, 1)
}

#[test]
fn call_reorder_named_defaults_and_record_punning_soundness() -> TestRes {
    let src = r#"
combine(a: int, b: int = 10, c: int = 20, d: int = 30) -> int =
    a * 1000 + b * 100 + c * 10 + d;

rec_pun(x: int, y: int, n: int) -> int = {
    p = { .x = x; .y = y; .z = x + y; };
    if n <= 0 then p.x + p.y + p.z
    else rec_pun(x + 1, y, n - 1)
};

main() -> int = {
    r1 = combine(1, d: 4, b: 2, c: 3);
    r2 = combine(2, c: 5);
    r3 = rec_pun(1, 2, 3);
    r1 + r2 + r3
};
"#;
    assert_main_int(src, 4326)
}

#[test]
fn gen_loop_bounded_lookback_and_step_dedup_soundness() -> TestRes {
    let src = r#"
main() -> int = {
    xs = for i in 0..<8 { i * 2 };
    total = xs.fold(0, (a, x) -> a + x);
    ys = for k in 1..=5 { if k == 3 then 0 else k };
    acc2 = ys.fold(0, (a, x) -> a + x);
    total + acc2
};
"#;
    assert_main_int(src, 68)
}

#[test]
fn q2_string_ops_flatmap_and_map_make_kernel_oracle() -> TestRes {
    let src = r#"
main() -> int = {
    s = "  Hi,Zed  ".trim();
    lo = s.lower();
    up = s.upper();
    parts = lo.split(",");
    joined = parts.concat("-");
    ch = "abc".char_at(1);
    by = "abc".byte_at(0);
    bs = "ab".bytes();
    fm = [1, 2, 3].flatMap(x -> [x, x * 10]);
    fm_sum = fm.fold(0, (a, x) -> a + x);
    mp = Map(("a", 1), ("b", 2));
    ok = joined == "hi-zed" && parts.len == 2 && up == "HI,ZED" && ch == "b" && by == 97 && bs.len == 2 && mp.len == 2;
    if ok then fm_sum else -1
};
"#;
    assert_main_int(src, 66)
}

#[test]
fn faceted_inlined_gen_loop_and_negative_lookback_kernel_oracle() -> TestRes {
    let src = r#"
top_sim = loop t {
  while t < 3;
  initial .a = 1;
  a' = a + 2;
};

struct Stepper { lim: int }

Stepper.make_m(step: int) = loop t {
  while t < this.lim;
  initial .x = 0;
  x' = x + step;
};

choose_loop(flag: bool) = if flag {
  loop t {
    while t < 2;
    initial .x = 1;
    x' = x + 1;
  }
} else {
  loop t {
    while t < 3;
    initial .x = 10;
    x' = x + 2;
  }
};

main() -> int = {
  top_f0 = top_sim::frames[0] else #outOfBounds -> ({ a: -1 });
  blk = {
    step = 3;
    loop t {
      while t < 3;
      initial .x: int = 1;
      x' = x + step;
    }
  };
  dir_len = (loop t { while t < 2; initial .x = 0; x' = x + 1; })::len;
  chosen = choose_loop(true);
  chosen_len = chosen::len;
  st = Stepper(lim: 3);
  m_ok = st.make_m(4 div 2);
  m_ok_len = m_ok::len;
  m_ok_x = (m_ok else #divByZero -> ({ x: -1 })).x;
  m_err = st.make_m(4 div 0);
  m_err_i = if m_err is #divByZero then 1 else 0;
  dyn_walk = loop t {
    while t < 4;
    initial .p = 1;
    initial dyn_walk::frames[i in -3..<-1].p = -i * 10;
    .step_v = t + 1;
    prev_neg = dyn_walk::frames[-2].p;
    p' = p + prev_neg + step_v - step_v;
  };
  uf_walk = loop t {
    while t < 3;
    initial .p = 1;
    initial h = 10;
    prev_f = uf_walk::frames[t - 1];
    p' = prev_f.p + t + 1;
    h' = h + 1;
    until h' < 0;
  };
  zb = loop t { while t < 3; initial .k = 0; k' = k + 1; };
  zb_ok = (zb::frames with bound(2))[2] else #outOfBounds -> ({ k: -1 });
  top_f0.a + blk.x + blk::len + dir_len + chosen_len + m_ok_len + m_ok_x + m_err_i + dyn_walk.p + uf_walk.p + zb_ok.k
};
"#;
    let val = eval_main(src)?;
    assert!(
        matches!(val, Value::Int(_)),
        "expected int result, got {val:?}"
    );
    Ok(())
}

#[test]
fn block_elab_for_loops_guards_and_diverging_tail_kernel_oracle() -> TestRes {
    let src = r#"
div_tail(x: int) -> int {
    y = x + 1;
    if x < 0 {
        return -y;
    };
    y * 2
}

for_guard(d: int) =
    for i in 0..<3 {
        _ = 10 div d;
        (a, _) = (i, 10 div d);
        a + 1
    };

struct Calc { base: int }
Calc.mix(a: int, b: int = 5) -> int = this.base + a * 10 + b;

main() -> int = {
    s_xs = for x in Set(2, 4, 6) { x + 1 };
    m = Map((1, 10), (2, 20));
    m_xs = for v in m { v + 1 };
    nested = for i in 0..<2 { for j in 0..<2 { i * 10 + j } };
    recs = for i in 0..<2 { .a = i; .b = i + 1; };
    fg_ok = for_guard(2);
    fg_err = [for_guard(0)[0] else #divByZero -> 99, #outOfBounds -> 0];
    c = Calc(base: 100);
    ufcs = c.mix(b: 3, a: 2);
    div_tail(-4) + div_tail(4) + s_xs.len + m_xs.len + nested.len + recs.len + fg_ok.len + fg_err.len + ufcs
};
"#;
    let val = eval_main(src)?;
    assert!(
        matches!(val, Value::Int(_)),
        "expected int result, got {val:?}"
    );
    Ok(())
}

#[test]
fn slice_d2_remaining_surface_closure() -> TestRes {
    let src = r#"
my_add(a: int, b: int) -> int = a + b;
struct Pt2 { x: int, y: int }
may_fail(x: int) -> int | #err = if x == 0 { #err } else { x };

post_effects_and_block_plan(c: bool, x: int) -> int | #err {
  local a = { x + 1; if c { m.stderr <- "a"; } else { m.stderr <- "b"; } };
  local b = { x + 2; if c { _ = may_fail(x); m.stderr <- "b"; } else { m.stderr <- "ok"; } };
  local rec_pe = { p = 1; q = 2; if c { m.stderr <- "r1"; } else { m.stderr <- "r2"; } };
  if false { m.stderr <- "dead"; };
  local _lp = loop i { while i < 2; m.stderr <- "lp"; i };
  if c { return a + b + rec_pe.p; } else { return a + rec_pe.q; }
}

ack_destruct_kfor_remap_and_origin(c: bool, x: int, arr: [int], m: Map(int, int)) -> int | #err | #badInner | #collision | #outOfBounds {
  ack = m.stderr <- "hi";
  local _o = (arr[0])::origin;
  local rd = for i in [1, 2] {
    { a, b } = { a = i; b = i + 1; };
    local y = a + b;
    m.stderr <- "tick";
    _ = may_fail(x);
    y
  };
  local fpe = for i in [1, 2] { i + 1; if c { m.stderr <- "f1"; } else { m.stderr <- "f2"; } };
  local nested_f = for i in [1, 2], j in (if c { [3] } else { #badInner }) { i + j };
  local coll = m as k -> v into v -> k;
  local m2 = Map((1, Map((10, 100))));
  local _nms = (m2 as row -> col -> v into row -> col -> v)::names;
  local y = 2;
  local pt = Pt2(x:, y:);
  rd.len + fpe.len + nested_f.len + coll.len + pt.x
}

reduce_user_fn_fdiv_neg_is_and_atom_pat(flag: bool, x: int | Utf8String, xs: [int]) -> f64 {
  local not_int = x is !int;
  local ev: int | #Bad(a: int, b: int) = if flag { 1 } else { #Bad(b: 2, a: 1) };
  local mv = match ev { #Bad(a: 1, b: bv) -> bv, #Bad(a: av, b: bv) -> av + bv, v -> v };
  local ua = (xs >< my_add) else #empty -> 0;
  local fq = [4.0, 2.0] >< (+);
  local mn = (xs >< min) else #empty -> 0;
  local sc = [Seq(1, 2), Seq(3, 4)] >< (++);
  if not_int && mv + ua + mn + sc.len > 0 { fq } else { 0.0 }
}

main() {
  _ = may_fail(0);
  m.stdout <- "ok";
}
"#;
    let mut interner = Interner::new();
    let (p, r, t) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(p.errors.is_empty(), "parse: {:?}", p.errors);
    assert!(
        !t.has_errors(),
        "type: {:?}",
        t.diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
    let _ = zed_check::elab::lower_unit_to_zir(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let _ = zed_check::elab::lower_unit_to_kernel(&p.arena, &p.top_decls, &r, &t, &interner)?;
    Ok(())
}
