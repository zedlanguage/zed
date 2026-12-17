//! Targeted coverage closure and soundness tests for `crates/zed-check/src/elab/**`
//! Slice D2: uniform-blocks 4-form elaboration (`block_elab/*`), `stdio_push`,
//! collection `IntervalSet` / `Bytes` / `Map` / `Set`, `zir_to_kernel_ops`,
//! `call_reorder`, `kernel_bridge_reduce`, `reduce_par_lower`, `reduce_plan`, and `reach_walk`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::{
    CheckConfig, check_module_source_with_config,
    elab::{lower_unit_to_kernel, lower_unit_to_zir, zir_to_kernel::zir_module_to_kernel_oracle},
    elaborate_unit_checked,
};
use zed_intern::Interner;
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

fn check_and_elab(src: &str, cfg: CheckConfig) -> TestRes {
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source_with_config(FileId(0), src, &mut interner, cfg);
    if !p.errors.is_empty() || t.has_errors() {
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
    let zir = lower_unit_to_zir(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let _z2k = zir_module_to_kernel_oracle(&zir.0, &interner);
    let _kern = lower_unit_to_kernel(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let _elab = elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    Ok(())
}

#[test]
fn uniform_blocks_four_forms_for_loops_stdio_and_main_exit0_elab() -> TestRes {
    let src = r#"
log_msg(s: Utf8String) { m.stdout <- s; }

notify(c: bool) {
  if c { log_msg("yes"); } else { log_msg("no"); };
}

form1(c: bool) -> int {
  if c { 5 } else { 10 }
}

both_ret(c: bool, x: int) -> int {
  if c { return x + 1; } else { return x - 1; }
}

form2_single() { a = 1 }

form2_coexist(c: bool) {
  local x = if c {
    local step = 1;
    a = step;
    b = step + 1;
  } else {
    a = 2;
    b = 10;
  };
  x.a + x.b
}

nested_collapse(c1: bool, c2: bool) -> Utf8String {
  local x = if c1 {
    if c2 {
      a = 1;
      b = "one";
    } else {
      a = 2;
      b = "two";
    }
  } else {
    local tmp = 3;
    a = tmp;
    b = "three";
  };
  if x.a == 1 { x.b } else { "other" }
}

form3_masked(c: bool) -> int {
  if c { local tmp = 2; tmp + 3 } else { local tmp = 4; tmp + 6 }
}

form2_match(n: int) -> int {
  local r = match n {
    0 -> { local k = 10; a = k; b = 1; },
    _ -> { a = n; b = 2; },
  };
  r.a + r.b
}

post_effect_diverge(c: bool, d: int) -> int | #divByZero {
  local v = 10 div d;
  if c { return v; };
  m.stdout <- "after";
  v + 1
}

post_effect_else_diverge(c: bool, x: int) -> int {
  if c { m.stdout <- "ok"; } else { return -x; };
  x + 2
}

post_effect_after_bare(c: bool, x: int) -> int {
  x + 1;
  if c { return x; };
  m.stdout <- "post";
}

form0_for(xs: [int]) {
  for x in xs {
    m.stdout <- x;
  };
}

form2_for(xs: [int]) {
  for x in xs {
    local d = x * 2;
    orig = x;
    doubled = d;
  }
}

form2_loop() -> int {
  local r = loop t {
    while t < 3;
    initial s = 0;
    local delta = t + 1;
    s' = s + delta;
    last = delta;
  };
  r.s + r.last
}

form3_loop() -> int {
  loop t {
    while t < 3;
    initial s = 0;
    local s' = s + t;
    local tmp = s + 1;
    tmp * 2
  }
}

form0_loop_with_until_and_break(xs: [int]) {
  loop i {
    while i < 3;
    until i == 2;
    if xs[i] < 0 { break; };
    m.stdout <- xs[i];
  };
}

empty_loop_form() {
  loop i {
    while i < 2;
  };
}

main() {
  m.stdout <- "ready";
}
"#;
    check_and_elab(src, CheckConfig::UNIFORM_BLOCKS)
}

#[test]
fn bytes_str_map_set_interval_and_kernel_coll_corpus_elab() -> TestRes {
    let src = r#"
main() -> int = {
    a1 = [1, 2, 3];
    a2 = a1 ++ [4, 5];
    a3 = a2.set(0, 9);
    (a_rest, a_last) = a3.pop() else #empty -> (a3, 0);
    a_sl = a3.slice(1, 3);
    m1 = Map((1, 10), (2, 20));
    m2 = m1.set(3, 30);
    m3 = m2.remove(1);
    mh = m3.contains(2);
    mk = m3.keys();
    mv = m3.values();
    s1 = Set(1, 2, 3);
    s2 = s1.insert(4).remove(1);
    su = s1.union(s2);
    si = s1.inter(s2);
    sd = s1.diff(s2);
    sh = su.contains(2);
    b1 = Bytes(65, 66, 67);
    b2 = Bytes(68, 69);
    b3 = b1 ++ b2;
    b_el = b3[1] else #outOfBounds -> 0;
    b_sl = b3.slice(1, 3);
    ch = "abc".char_at(0);
    by = "abc".byte_at(1);
    ss = "abcdef".slice(1, 4);
    iv = IntervalSet.fromRange(0..=10);
    m0 = Map();
    ok = mh && sh && ch == "a" && by == 98 && ss == "bcd" && !iv.is_empty() && m0.len == 0;
    if ok then b_el + b_sl.len + a_rest.len + a_last + a_sl.len + mk.len + mv.len + si.len + sd.len else -1
};
"#;
    check_and_elab(src, CheckConfig::default())
}

#[test]
fn for_loops_destruct_and_map_set_kernel_elab() -> TestRes {
    let src = r#"
sum_pairs(ps: [(int, int)]) -> int = {
    res = for p in ps {
        (a, b) = p;
        _ = b;
        a + b
    };
    res.len
};

iter_collections(m: Map(int, int), s: Set(int)) -> int = {
    r1 = for v in m { v + 1 };
    r2 = for x in s { x * 2 };
    r1.len + r2.len
};

destruct_tuple_and_wild(t: (int, int, int)) -> int = {
    (a, _, c) = t;
    a + c
};

main() -> int = {
    p = sum_pairs([(1, 2), (3, 4)]);
    c = iter_collections(Map((1, 10)), Set(5, 6));
    d = destruct_tuple_and_wild((7, 8, 9));
    p + c + d
};
"#;
    check_and_elab(src, CheckConfig::default())
}

#[test]
fn par_fold_policies_fallible_reduce_and_dead_branches_elab() -> TestRes {
    let src = r#"
type Tag = #ok | #bad;

fallible_arr(d: int) -> [int] | #divByZero = if d == 0 then #divByZero else [10, 20];

par_sum(d: int) -> int | #divByZero | #empty = {
    xs = fallible_arr(d);
    @canonicalTree (xs >< (+))
};

dead_branch_ops(a: Tag) -> int = {
    not_ok = !(a is #ok);
    d1 = if false {
        t = (1, 2);
        arr = [3, 4];
        !(t[0] == 0) && arr.len > 0
    } else {
        not_ok
    };
    d2 = if true {
        d1
    } else {
        neg = -5;
        arr2 = [neg, 1];
        arr2.len > 0
    };
    if d2 then 1 else 0
};

main() -> int = {
    s = par_sum(2) else #divByZero -> -1, #empty -> -2;
    f_comp = @compensated ([1.5, 2.5] >< (+)) else #empty -> 0.0;
    f_exact = @exact ([1.5, 2.5] >< (+)) else #empty -> 0.0;
    b_and = ([true, true, false] >< (&&)) else #empty -> false;
    b_or = ([false, true, false] >< (||)) else #empty -> false;
    e_sum = ([] >< (+)) else #empty -> 0;
    f_red = [1.5, 2.5].reduce((a, b) -> a + b);
    r_red = [1r, 2r].reduce((a, b) -> a + b);
    s_red = ["hi", "!"].reduce((a, b) -> a ++ b);
    sl = [10, 20, 30, 40].slice(end: 3, start: 1);
    ok = f_comp > 3.5 && f_exact > 3.5 && f_red > 3.5 && r_red == 3r && s_red == "hi!" && !b_and && b_or;
    if ok then s + e_sum + sl.len + dead_branch_ops(#bad) else -1
};
"#;
    check_and_elab(src, CheckConfig::default())
}

#[test]
fn reduce_plan_rejects_fold_policy_with_argument() {
    let src = r#"
f(xs: [int]) -> int | #empty = @compensated(1) (xs >< (+));
"#;
    let mut interner = Interner::new();
    let (_p, _r, t) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
    assert!(
        t.has_errors(),
        "expected error on @compensated(1) fold policy"
    );
}

#[test]
fn keypath_domain_range_summary_and_reduce_combiners_elab() -> TestRes {
    let src = r#"
main() -> int = {
    s = Set(1, 2, 3);
    m = Map((1, 10), (2, 20));
    a = [10, 20, 30];
    ds = s::domain;
    dm = m::domain;
    da = a::domain;
    rs = Seq(1, 2, 3).rangeSummary(0, 2);
    rec = { .a = 1; .b = 2; };
    ns = rec::names;
    o = (rec.a)::origin;
    okp = o.keypath;
    os = o.show;
    ks = a::keypaths;
    lo = [3, 1, 2] >< min;
    hi = [3, 1, 2] >< max;
    cat = ["hi", "!"] >< (++);
    fsum = [1.5, 2.5] >< (+);
    _ = (ns, okp, rs);
    ok = fsum > 3.5 && cat == "hi!" && os.len > 0 && ks.len > 0;
    if ok then ds.len + dm.len + da.len + lo + hi else -1
};
"#;
    check_and_elab(src, CheckConfig::default())
}

#[test]
fn nested_for_record_destruct_diverge_and_stdio_elab() -> TestRes {
    let src = r#"
nested_and_decls(xs: [int], ys: [int]) -> int {
  local grid = for x in xs {
    local a = x + 1;
    _ = a;
    local (u, v) = (a, x);
    local (p, _) = (u, v);
    local inner = for y in ys { p + y };
    inner.len
  };
  grid.len
}

destruct_rec_and_for() -> int {
  local rec = { x = 1; y = 2; };
  local (rx, ry) = (rec.x, rec.y);
  local rs = for r in [{ x = 3; y = 4; }, { x = 5; y = 6; }] {
    local (a, b) = (r.x, r.y);
    a + b
  };
  rx + ry + rs.len
}

stdio_in_if_and_loop(c: bool) {
  if c { m.stderr <- "a"; } else { m.stderr <- "b"; };
  loop i {
    while i < 2;
    m.stderr <- "step";
  };
}

fallible_body_with_post_effect(d: int) -> int | #divByZero {
  local v = 10 div d;
  v + 1;
  m.stdout <- "done";
}

main() {
  m.stdout <- "ok";
}
"#;
    check_and_elab(src, CheckConfig::UNIFORM_BLOCKS)
}

#[test]
fn record_destruct_kfor_remap_and_main_kernel_elab() -> TestRes {
    let src = r#"
rec_destruct_all() -> int {
  local r = { a = 10; b = 20; };
  { a, b: y } = r;
  local lp = loop i {
    initial acc = 0;
    while i < 2;
    { p, q } = { p = i; q = i + 1; };
    acc' = acc + p + q;
  };
  a + y + lp.acc
}

kfor_nested_map_guards_and_break(c: bool, d: int) -> int {
  local m = Map((1, 10), (2, 20));
  local pairs = for k -> v in m { k + v };
  local nested = for x in [1, 2], y in [3, 4] {
    local z = x + y;
    _ = z + 1;
    z
  };
  local brk = for x in [1, 2, 3, 4] {
    while x < 4;
    if x == 3 { break; };
    x * 2
  };
  local fi = (for x in (if c { [1, 2] } else { #badIter }) { x + 1 }) else #badIter -> [0];
  local fg = (for x in [1, 2, 3] {
    while (if x > d { true } else { #badGuard });
    x
  }) else #badGuard -> [0];
  pairs.len + nested.len + brk.len + fi.len + fg.len
}

remap_array_and_nested_2d_kernel() -> int {
  local arr = [10, 20, 30] as i -> v into i -> v + 1;
  local m2 = Map((1, Map((10, 100), (20, 200))), (2, Map((30, 300))));
  local r1 = m2 as r -> c -> v into r -> c -> v + 1;
  local r2 = m2 as r -> c -> v into r -> v >< (+);
  local r3 = m2 as r -> c -> v into c -> r -> v;
  arr.len + r1.len + r2.len + r3.len
}

main() -> int | #fail {
  if true { 0 } else { #fail }
}
"#;
    check_and_elab(src, CheckConfig::UNIFORM_BLOCKS)
}

#[test]
fn keypath_names_atom_fields_kernel_reduce_and_loop_match_elab() -> TestRes {
    let src = r#"
struct Pt { x: int, y: int }
Pt.sum() -> int = this.x + this.y;
add_named(a: int, b: int) -> int = a + b;

keypath_and_records_kernel() -> int {
  local r = { alpha = 1; beta = 2; };
  local _nms = r::names;
  local p = Pt(x: 3, y: 4);
  local p2 = p with { x = 9 };
  local a = 5;
  local b = 6;
  p.sum() + p2.x + add_named(a:, b:)
}

atom_fields_neg_is_and_float_reduce(flag: bool, x: int | Utf8String, fs: [f64]) -> f64 {
  local not_int = !(x is int);
  local err_val: int | #Bad(a: int, b: int) = if flag { 1 } else { #Bad(b: 2, a: 1) };
  local mv = match err_val {
    #Bad(a: av, b: bv) -> av + bv,
    v -> v,
  };
  local s1 = (fs >< (+)) else #empty -> 0.0;
  local s2 = (@compensated (fs >< (+))) else #empty -> 0.0;
  local s3 = (@exact (fs >< (+))) else #empty -> 0.0;
  local s4 = (@canonicalTree (fs >< (+))) else #empty -> 0.0;
  local sc = (flag && not_int) || (!flag && mv > 0);
  if sc { s1 + s2 + s3 + s4 } else { s1 }
}

loop_match_and_post_effect_kernel(n: int) -> int {
  local lp = loop i {
    initial acc = 0;
    while i < n;
    (match i {
      0 -> { acc' = acc + 1; },
      _ -> { acc' = acc + i; },
    });
  };
  local xs = for x in [1, 2] {
    x + 1;
    m.stderr <- "step";
  };
  lp.acc + xs.len
}
"#;
    check_and_elab(src, CheckConfig::UNIFORM_BLOCKS)
}
