//! Round-3 runtime parity & codec round-trip verification tests covering:
//! 1. Binary/text codec & `alpha_hash_module` round-trips + cross-function
//!    `mk(n)::len` and internal facet-bundle field collision immunity,
//! 2. `sim::frames with bound(n)` sliding-window retention, `bound(0)`,
//!    per-site slicing, dynamic bounds, and broken-step `n > bound` parity,
//! 3. Lazy next-step `while` evaluation guarded by `until` termination,
//! 4. Source pre-order `break_idx`, branch-local bindings inside `if`/`match`
//!    breaks and primed updates in both `loop` and `for`, and lazy block
//!    short-circuiting,
//! 5. Multi-generator `Expr::For` inner `break`/`while`/`until` stop
//!    propagation (while `where` and empty inner ranges continue).

#![forbid(unsafe_code)]

mod gen_zir_vm;

use std::collections::BTreeMap;
use std::error::Error;

use gen_zir_vm::{RVal, eval_zir_func, find_func_id, lower_source};
use zed_zir::{alpha_hash_module, decode_binary, decode_text, encode_binary, encode_text};

type TestResult = Result<(), Box<dyn Error>>;

#[test]
fn defect1_codec_binary_text_alpha_hash_cross_fn_and_collision_parity() -> TestResult {
    let src = r#"
mk(n: int) = loop t {
  while t < n;
  initial x = 10;
  x' = x + t;
};

call_mk(n: int) = {
  local s = mk(n);
  (s.x, s::len)
};

collide_bundle(n: int) = {
  local s = loop t {
    while t < n;
    initial emptyLevelDropped = 77;
    emptyLevelDropped' = emptyLevelDropped + 1;
  };
  (s.emptyLevelDropped, s::len, s::frames)
};
"#;
    let (unit, mut interner) = lower_source(src)?;
    // Full binary codec round-trip (must NOT OOM or drop interned symbols!).
    let bin = encode_binary(&unit.module, &interner)?;
    let dec_bin = decode_binary(&bin, &mut interner)?;
    assert_eq!(
        alpha_hash_module(&unit.module, &interner)?,
        alpha_hash_module(&dec_bin, &interner)?
    );

    // Full text codec round-trip!
    let txt = encode_text(&unit.module, &interner)?;
    let dec_txt = decode_text(&txt, &mut interner)?;
    assert_eq!(
        alpha_hash_module(&unit.module, &interner)?,
        alpha_hash_module(&dec_txt, &interner)?
    );

    // Cross-function `mk(n)::len` parity on both original and binary-decoded modules!
    for m in [&unit.module, &dec_bin] {
        let fid = find_func_id(m, &interner, "call_mk")?;
        assert_eq!(
            eval_zir_func(m, fid, &[RVal::Int(0)], &interner)?,
            RVal::Tuple(vec![RVal::Int(10), RVal::Int(0)])
        );
        assert_eq!(
            eval_zir_func(m, fid, &[RVal::Int(5)], &interner)?,
            RVal::Tuple(vec![RVal::Int(20), RVal::Int(5)])
        );
    }

    // Internal bundle-slot name collision immunity!
    let col_id = find_func_id(&unit.module, &interner, "collide_bundle")?;
    let col_res = eval_zir_func(&unit.module, col_id, &[RVal::Int(3)], &interner)?;
    let RVal::Tuple(cp) = col_res else {
        return Err("expected tuple".into());
    };
    assert_eq!(cp[0], RVal::Int(80));
    assert_eq!(cp[1], RVal::Int(3));
    let RVal::Map(cframes) = &cp[2] else {
        return Err("expected frames".into());
    };
    assert_eq!(cframes.keys().copied().collect::<Vec<_>>(), vec![0, 1, 2]);
    Ok(())
}

#[test]
fn defect2_frames_with_bound_sliding_window_zero_per_site_and_broken_step() -> TestResult {
    let src = r#"
bounded_sites(n: int) = {
  local sim = loop t {
    while t < n;
    initial x = 0;
    x' = x + 1;
  };
  local f4 = sim::frames with bound(4);
  local f2 = sim::frames with bound(2);
  (f4, f2, sim::len)
};

bound_zero(n: int) = {
  local sim = loop t {
    while t < n;
    initial x = 0;
    x' = x + 1;
  };
  (sim::frames with bound(0), sim::len)
};

big_bound(n: int) = {
  local sim = loop t {
    while t < n;
    initial x = 0;
    x' = x + 1;
  };
  sim::frames with bound(20)
};

broken_bounded(n: int, stop_at: int) = {
  local sim = loop t {
    while t < n;
    initial x = 0;
    if t == stop_at { break; };
    post = t * 10;
    x' = x + 1;
  };
  (sim::frames with bound(4), sim::len)
};
"#;
    let (unit, interner) = lower_source(src)?;
    let x_sym = interner.get("x").ok_or("x")?;
    let post_sym = interner.get("post").ok_or("post")?;
    let skipped = interner.get("skippedByBreak").ok_or("skippedByBreak")?;

    // 1. n=10 with bound(4) -> last 4 frames (x=7,8,9,10) AND per-site bound(2) -> (x=9,10)!
    let bs_id = find_func_id(&unit.module, &interner, "bounded_sites")?;
    let RVal::Tuple(bp) = eval_zir_func(&unit.module, bs_id, &[RVal::Int(10)], &interner)? else {
        return Err("expected tuple".into());
    };
    let RVal::Map(f4) = &bp[0] else {
        return Err("expected f4".into());
    };
    let RVal::Map(f2) = &bp[1] else {
        return Err("expected f2".into());
    };
    assert_eq!(f4.keys().copied().collect::<Vec<_>>(), vec![6, 7, 8, 9]);
    assert_eq!(f4.get(&6).ok_or("6")?.field(x_sym)?, &RVal::Int(7));
    assert_eq!(f4.get(&9).ok_or("9")?.field(x_sym)?, &RVal::Int(10));
    assert_eq!(f2.keys().copied().collect::<Vec<_>>(), vec![8, 9]);
    assert_eq!(f2.get(&8).ok_or("8")?.field(x_sym)?, &RVal::Int(9));
    assert_eq!(f2.get(&9).ok_or("9")?.field(x_sym)?, &RVal::Int(10));
    assert_eq!(bp[2], RVal::Int(10));

    let bz_id = find_func_id(&unit.module, &interner, "bound_zero")?;
    assert_eq!(
        eval_zir_func(&unit.module, bz_id, &[RVal::Int(5)], &interner)?,
        RVal::Tuple(vec![RVal::Map(BTreeMap::new()), RVal::Int(5)])
    );

    let db_id = find_func_id(&unit.module, &interner, "big_bound")?;
    let RVal::Map(d5) = eval_zir_func(&unit.module, db_id, &[RVal::Int(5)], &interner)? else {
        return Err("expected d5".into());
    };
    assert_eq!(d5.keys().copied().collect::<Vec<_>>(), vec![0, 1, 2, 3, 4]);
    assert_eq!(d5.get(&0).ok_or("0")?.field(x_sym)?, &RVal::Int(1));
    assert_eq!(d5.get(&4).ok_or("4")?.field(x_sym)?, &RVal::Int(5));

    let bb_id = find_func_id(&unit.module, &interner, "broken_bounded")?;
    let RVal::Tuple(nb) = eval_zir_func(
        &unit.module,
        bb_id,
        &[RVal::Int(10), RVal::Int(99)],
        &interner,
    )?
    else {
        return Err("expected nb".into());
    };
    let RVal::Map(nb_f) = &nb[0] else {
        return Err("expected nb_f".into());
    };
    assert_eq!(nb_f.keys().copied().collect::<Vec<_>>(), vec![6, 7, 8, 9]);
    assert_eq!(nb_f.get(&6).ok_or("6")?.field(x_sym)?, &RVal::Int(7));
    assert_eq!(nb_f.get(&9).ok_or("9")?.field(x_sym)?, &RVal::Int(10));
    assert_eq!(nb_f.get(&9).ok_or("9")?.field(post_sym)?, &RVal::Int(90));
    assert_eq!(nb[1], RVal::Int(10));

    let RVal::Tuple(yb) = eval_zir_func(
        &unit.module,
        bb_id,
        &[RVal::Int(10), RVal::Int(6)],
        &interner,
    )?
    else {
        return Err("expected yb".into());
    };
    let RVal::Map(yb_f) = &yb[0] else {
        return Err("expected yb_f".into());
    };
    assert_eq!(yb_f.keys().copied().collect::<Vec<_>>(), vec![3, 4, 5, 6]);
    assert_eq!(yb_f.get(&3).ok_or("3")?.field(x_sym)?, &RVal::Int(4));
    assert_eq!(yb_f.get(&5).ok_or("5")?.field(x_sym)?, &RVal::Int(6));
    assert_eq!(yb_f.get(&5).ok_or("5")?.field(post_sym)?, &RVal::Int(50));
    assert_eq!(yb_f.get(&6).ok_or("6")?.field(x_sym)?, &RVal::Int(6));
    assert_eq!(
        yb_f.get(&6).ok_or("6")?.field(post_sym)?,
        &RVal::Atom(skipped)
    );
    assert_eq!(yb[1], RVal::Int(7));
    Ok(())
}

#[test]
fn defect3_lazy_next_while_guarded_by_until_never_divides_by_zero() -> TestResult {
    let src = r#"
guarded(init_x: int) = {
  local sim = loop t {
    initial x = init_x;
    while (100 div x) > 0;
    x' = x - 10;
    until x' == 0;
  };
  (sim.x, sim::len)
};
"#;
    let (unit, interner) = lower_source(src)?;
    let fid = find_func_id(&unit.module, &interner, "guarded")?;
    assert_eq!(
        eval_zir_func(&unit.module, fid, &[RVal::Int(10)], &interner)?,
        RVal::Tuple(vec![RVal::Int(0), RVal::Int(1)])
    );
    assert_eq!(
        eval_zir_func(&unit.module, fid, &[RVal::Int(20)], &interner)?,
        RVal::Tuple(vec![RVal::Int(0), RVal::Int(2)])
    );
    Ok(())
}

#[test]
fn defect4_preorder_breaks_branch_locals_nested_if_and_match_in_loop_and_for() -> TestResult {
    let src = r#"
branch_local_break(n: int) = {
  local sim = loop t {
    while t < n;
    initial x = 0;
    if t > 1 {
      local k = t - 2;
      if k == 1 { break; };
    };
    x' = x + 10;
  };
  (sim.x, sim::len)
};

branch_local_and_nested_primed(n: int) = {
  local sim = loop t {
    while t < n;
    initial x = 0;
    initial y = 0;
    if t > 0 {
      local d = t * 2;
      x' = x + d;
    } else {
      x' = 1;
    };
    if t >= 1 {
      if t == 2 {
        y' = y + 100;
      } else {
        y' = y + 10;
      };
    } else {
      y' = 1;
    };
  };
  (sim.x, sim.y)
};

seq_lazy_breaks(n: int) = {
  local sim = loop t {
    while t < n;
    initial x = 0;
    if t >= 1 {
      local k = t - 1;
      if k == 0 { break; };
      local m = 100 div k;
      if m == 50 { break; };
    };
    x' = x + 1;
  };
  (sim.x, sim::len)
};

match_loop_primed_and_break(n: int, stop_on_guard: int) = {
  local sim = loop t {
    while t < n;
    initial x = 0;
    match t {
      0 -> { if false { break; }; },
      k where k == stop_on_guard -> { break; },
      _ -> { if false { break; }; },
    };
    match t {
      0 -> { x' = 5; },
      k where k > 2 -> { x' = x + k * 10; },
      k -> { x' = x + k; },
    };
  };
  (sim.x, sim::len)
};

for_branch_local_and_match(n: int) = {
  local a = for x in 0..<n {
    if x > 1 {
      local k = x - 2;
      if k == 1 { break; };
    };
    x * 10
  };
  local b = for x in 0..<n {
    match x {
      k where k == 3 -> { break; },
      _ -> { if false { break; }; },
    };
    x + 1
  };
  (a, b)
};

multi_level_nested(n: int, a: int, b: int) = {
  local sim = loop t {
    while t < n;
    initial x = 0;
    u = t + a;
    c = u == 3;
    if c {
      if b == 1 { break; };
      break;
    };
    v = if c { 0 } else { u * 2 };
    if v == 10 { break; };
    w = v + 1;
    x' = x + w;
  };
  (sim.x, sim.u, sim.v, sim.w, sim::len)
};
"#;
    let (unit, interner) = lower_source(src)?;
    let skipped = interner.get("skippedByBreak").ok_or("skippedByBreak")?;

    // 1. Branch-local break in `loop`: t=0,1,2 run (`x=30`), t=3 has `k=1` -> breaks (`len=4`).
    let blb_id = find_func_id(&unit.module, &interner, "branch_local_break")?;
    assert_eq!(
        eval_zir_func(&unit.module, blb_id, &[RVal::Int(6)], &interner)?,
        RVal::Tuple(vec![RVal::Int(30), RVal::Int(4)])
    );

    // 2. Branch-local primed update + nested `if` primed update:
    //    t=0: x=1, y=1; t=1: x=3, y=11; t=2: x=7, y=111; t=3: x=13, y=121!
    let bnp_id = find_func_id(&unit.module, &interner, "branch_local_and_nested_primed")?;
    assert_eq!(
        eval_zir_func(&unit.module, bnp_id, &[RVal::Int(4)], &interner)?,
        RVal::Tuple(vec![RVal::Int(13), RVal::Int(121)])
    );

    // 3. Sequential lazy breaks inside one block: t=0 runs (`x=1`), t=1 has `k=0` -> breaks
    //    WITHOUT evaluating `100 div k`!
    let slb_id = find_func_id(&unit.module, &interner, "seq_lazy_breaks")?;
    assert_eq!(
        eval_zir_func(&unit.module, slb_id, &[RVal::Int(5)], &interner)?,
        RVal::Tuple(vec![RVal::Int(1), RVal::Int(2)])
    );

    // 4. `match` arms with pattern bindings + `where` guards for BOTH breaks and primed updates!
    //    No break (`stop_on_guard = 99`), n=5:
    //    t=0 -> 5, t=1 -> 6, t=2 -> 8, t=3 -> 38, t=4 -> 78!
    let ml_id = find_func_id(&unit.module, &interner, "match_loop_primed_and_break")?;
    assert_eq!(
        eval_zir_func(
            &unit.module,
            ml_id,
            &[RVal::Int(5), RVal::Int(99)],
            &interner
        )?,
        RVal::Tuple(vec![RVal::Int(78), RVal::Int(5)])
    );
    //    Break at t=3 (`stop_on_guard = 3`): t=0..2 ran (`x=8`), t=3 broke (`len=4`)!
    assert_eq!(
        eval_zir_func(
            &unit.module,
            ml_id,
            &[RVal::Int(5), RVal::Int(3)],
            &interner
        )?,
        RVal::Tuple(vec![RVal::Int(8), RVal::Int(4)])
    );

    // 5. Branch-local `if` break AND `match` guarded break inside `for`!
    let fb_id = find_func_id(&unit.module, &interner, "for_branch_local_and_match")?;
    let ints = |xs: &[i64]| RVal::Array(xs.iter().copied().map(RVal::Int).collect());
    assert_eq!(
        eval_zir_func(&unit.module, fb_id, &[RVal::Int(6)], &interner)?,
        RVal::Tuple(vec![ints(&[0, 10, 20]), ints(&[1, 2, 3])])
    );

    // 6. Multi-level pre-order `break_idx` across nested `if` breaks at level 1 & level 2!
    let mln_id = find_func_id(&unit.module, &interner, "multi_level_nested")?;
    assert_eq!(
        eval_zir_func(
            &unit.module,
            mln_id,
            &[RVal::Int(5), RVal::Int(1), RVal::Int(0)],
            &interner
        )?,
        RVal::Tuple(vec![
            RVal::Int(8),
            RVal::Int(3),
            RVal::Atom(skipped),
            RVal::Atom(skipped),
            RVal::Int(3)
        ])
    );
    assert_eq!(
        eval_zir_func(
            &unit.module,
            mln_id,
            &[RVal::Int(5), RVal::Int(4), RVal::Int(0)],
            &interner
        )?,
        RVal::Tuple(vec![
            RVal::Int(9),
            RVal::Int(5),
            RVal::Int(10),
            RVal::Atom(skipped),
            RVal::Int(2)
        ])
    );
    Ok(())
}

#[test]
fn defect5_multigen_for_inner_break_while_until_stops_outer_generators() -> TestResult {
    let src = r#"
mg_stops() = {
  local brk = for x in 0..<3, y in 0..<3 {
    if x == 1 && y == 1 { break; };
    x * 10 + y
  };
  local wh = for x in 0..<3, y in 0..<3 {
    while !(x == 1 && y == 2);
    x * 10 + y
  };
  local un = for x in 0..<3, y in 0..<3 {
    until x == 1 && y == 1;
    x * 10 + y
  };
  local fl = for x in 0..<3, y in 0..<3 where y != 1 {
    x * 10 + y
  };
  local emp = for x in 0..<3, y in 0..<0 {
    x * 10 + y
  };
  local d3 = for x in 0..<2, y in 0..<2, z in 0..<2 {
    if x == 0 && y == 1 && z == 1 { break; };
    x * 100 + y * 10 + z
  };
  (brk, wh, un, fl, emp, d3)
};
"#;
    let (unit, interner) = lower_source(src)?;
    let fid = find_func_id(&unit.module, &interner, "mg_stops")?;
    let ints = |xs: &[i64]| RVal::Array(xs.iter().copied().map(RVal::Int).collect());
    assert_eq!(
        eval_zir_func(&unit.module, fid, &[], &interner)?,
        RVal::Tuple(vec![
            ints(&[0, 1, 2, 10]),
            ints(&[0, 1, 2, 10, 11]),
            ints(&[0, 1, 2, 10, 11]),
            ints(&[0, 2, 10, 12, 20, 22]),
            ints(&[]),
            ints(&[0, 1, 10]),
        ])
    );
    Ok(())
}

#[test]
fn defect4_tree_edge_forms_blocks_tails_decls_and_guarded_match() -> TestResult {
    let src = r#"
edge_trees(n: int) = {
  local sim = loop t {
    while t < n;
    initial x = 0 with carryForward;
    initial y = 0 with carryForward;
    initial z = 1 with carryForward;
    { local k = t - 1; if k == 4 { break; }; };
    if t > 0 { local k = t - 1; if k == 3 { break; } };
    match t {
      k where k == 0 -> { if false { break; }; },
      k where k > 0 -> if k == 3 { break; },
      _ -> { if false { break; }; },
    };
    if t >= 0 {
      local d = t + 1;
      _ = 0;
      if t == 9 { break; };
      z' = z + d;
      if t == 0 { x' = d; } else { x' = x + d; }
    };
    if t >= 0 {
      match t {
        0 -> { y' = 10; },
        _ -> { _ = 0; y' = y + 1; },
      };
    };
  };
  local f_blk = for i in 0..<n {
    { local k = i - 1; _ = 0; if k == 2 { break; }; };
    i * 2
  };
  (sim.x, sim.y, sim.z, sim::len, f_blk)
};

edge_decls(n: int) = {
  local sim = loop t {
    while t < n;
    initial x = 0 with carryForward;
    inner = loop s { while s < 2; initial a = t; a' = a + 1; };
    local _f = inner::frames with bound(1);
    if t >= 0 {
      bump(v: int) -> int = v + 1;
      local p, q = (t, t + 1);
      local rec = { x: };
      x' = bump(rec.x) + p + q;
    };
  };
  sim.x
};
"#;
    let (unit, interner) = lower_source(src)?;
    let fid = find_func_id(&unit.module, &interner, "edge_trees")?;
    let ints = |xs: &[i64]| RVal::Array(xs.iter().copied().map(RVal::Int).collect());
    // t=0: x=1, y=10, z=2; t=1: x=3, y=11, z=4; t=2: x=6, y=12, z=7; t=3: breaks -> len=4!
    assert_eq!(
        eval_zir_func(&unit.module, fid, &[RVal::Int(6)], &interner)?,
        RVal::Tuple(vec![
            RVal::Int(6),
            RVal::Int(12),
            RVal::Int(7),
            RVal::Int(4),
            ints(&[0, 2, 4]),
        ])
    );
    Ok(())
}
