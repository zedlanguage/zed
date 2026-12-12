//! End-to-end `zed-check` -> `zed-zir` RVSDG `NodeKind::Theta` elaboration
//! and direct RVSDG ZIR runtime parity tests verifying checked `loop`s,
//! `::len`/`::frames` facet bundles (including user-field collision safety),
//! lazy `with carryForward` & `if`/`else if`/`else` primed updates,
//! multi-level `U_k` / `else { break; }` / nested lazy break paths,
//! multi-generator & key-value `Expr::For` with source-ordered breaks,
//! `ThetaLoopPlan` validation, and Perceus RC balance (`R4-01a/gen-zir`).

#![forbid(unsafe_code)]

mod gen_zir_vm;

use std::collections::BTreeMap;
use std::error::Error;

use gen_zir_vm::{RVal, count_theta_nodes, eval_zir_func, find_func_id, lower_source};
use zed_check::check_module_source;
use zed_check::elab::{ElabError, lower_gen_checked};
use zed_intern::Interner;
use zed_span::FileId;
use zed_zir::{
    ThetaEvalInput, ThetaLoopKind, ThetaRetentionSpec, ZirModule, eval_lowered_theta_zir,
    eval_theta_plan_ref, lower_theta_plan_to_zir, validate_theta_plan,
};

type TestResult = Result<(), Box<dyn Error>>;

#[test]
fn lower_gen_loops_while_until_carry_forward_and_facets_runtime_parity() -> TestResult {
    // 1. Presburger `while t < n`, zero-step (`n=0`), `sim::len`, `sim::frames with bound(4)`,
    //    AND user field named `len` colliding with `sim::len` facet!
    let src = r#"
f(n: int) = {
  sim = loop t {
    while t < n;
    initial .a, .b = (0, 1);
    initial .c: int = 2;
    .k = t * 2;
    tmp = a + b + k;
    a' = a + 1;
    b' = b + a;
    c' = c + tmp;
  };
  recent = sim::frames with bound(4);
  (recent, sim.a, sim.c, sim::len, sim.k)
};

collide(n: int) = {
  sim = loop t {
    while t < n;
    initial .len = 100;
    len' = len + 1;
  };
  (sim.len, sim::len)
};
"#;
    let (unit, mut interner) = lower_source(src)?;
    assert_eq!(count_theta_nodes(&unit.module), 3);
    let plan = &unit.theta_plans[0].1;
    assert_eq!(plan.kind, ThetaLoopKind::GenLoop);
    assert_eq!(plan.demanded_bound, Some(4));
    assert!(plan.key_only_split.enabled);
    assert_eq!(
        plan.gen_vars[0].retention,
        ThetaRetentionSpec::BoundedHistory(4)
    );
    assert_eq!(validate_theta_plan(plan), Ok(()));

    // Direct runtime execution of `LoweredGenUnit.module` for n=0 and n=4!
    let f_id = find_func_id(&unit.module, &interner, "f")?;
    let oob = interner.get("outOfBounds").ok_or("missing outOfBounds")?;
    let r0 = eval_zir_func(&unit.module, f_id, &[RVal::Int(0)], &interner)?;
    assert_eq!(
        r0,
        RVal::Tuple(vec![
            RVal::Map(BTreeMap::new()),
            RVal::Int(0),
            RVal::Int(2),
            RVal::Int(0),
            RVal::Atom(oob),
        ])
    );

    let r4 = eval_zir_func(&unit.module, f_id, &[RVal::Int(4)], &interner)?;
    let RVal::Tuple(parts) = r4 else {
        return Err("expected tuple".into());
    };
    assert_eq!(parts[1], RVal::Int(4));
    assert_eq!(parts[2], RVal::Int(28));
    assert_eq!(parts[3], RVal::Int(4));
    assert_eq!(parts[4], RVal::Int(6));
    let RVal::Map(frames) = &parts[0] else {
        return Err("expected frames map".into());
    };
    assert_eq!(frames.len(), 4);
    let (a_sym, c_sym) = (interner.get("a").ok_or("a")?, interner.get("c").ok_or("c")?);
    assert_eq!(frames.get(&0).ok_or("k0")?.field(a_sym)?, &RVal::Int(1));
    assert_eq!(frames.get(&3).ok_or("k3")?.field(c_sym)?, &RVal::Int(28));

    // User field `sim.len` vs facet `sim::len` MUST NEVER collide!
    let col_id = find_func_id(&unit.module, &interner, "collide")?;
    assert_eq!(
        eval_zir_func(&unit.module, col_id, &[RVal::Int(0)], &interner)?,
        RVal::Tuple(vec![RVal::Int(100), RVal::Int(0)])
    );
    assert_eq!(
        eval_zir_func(&unit.module, col_id, &[RVal::Int(3)], &interner)?,
        RVal::Tuple(vec![RVal::Int(103), RVal::Int(3)])
    );

    // Standalone zed-zir parity check!
    let mut standalone = ZirModule::new();
    let low = lower_theta_plan_to_zir(&mut standalone, plan, &mut interner)?;
    let inp = ThetaEvalInput::for_plan(plan, 6);
    let r_ref = eval_theta_plan_ref(plan, &inp)?;
    let r_zir = eval_lowered_theta_zir(&standalone, &low, &inp)?;
    assert_eq!(r_ref.steps_executed, r_zir.steps_executed);
    assert_eq!(r_ref.final_gen_vars, r_zir.final_gen_vars);
    assert_eq!(r_ref.final_step_locals, r_zir.final_step_locals);
    assert_eq!(r_ref.key_only_fam_outputs, r_zir.key_only_fam_outputs);

    // 2. `until`-only + LAZY `with carryForward` (proving `100 div t` NEVER runs at `t == 0`!)
    //    + `if / else if / else` primed updates!
    let src_until = r#"
g(limit: int) = {
  sim = loop t {
    initial .x = 0;
    initial .keep = 5 with carryForward;
    initial .alt = 0;
    x' = x + t + 1;
    if t > 0 { keep' = keep + (100 div t); };
    if t == 0 {
      alt' = 10;
    } else if t == 1 {
      alt' = 20;
    } else {
      alt' = alt + 1;
    };
    until x' >= limit;
  };
  (sim.x, sim.keep, sim.alt, sim::len)
};
"#;
    let (u2, i2) = lower_source(src_until)?;
    assert_eq!(count_theta_nodes(&u2.module), 1);
    let p2 = &u2.theta_plans[0].1;
    assert!(!p2.has_while_guards());
    assert!(p2.has_until_guards());
    assert!(!p2.may_run_zero_steps());
    assert!(p2.gen_vars[1].carry_forward);

    let (g_id, col_id) = (find_func_id(&u2.module, &i2, "g")?, col_id);
    let _ = col_id;
    assert_eq!(
        eval_zir_func(&u2.module, g_id, &[RVal::Int(-5)], &i2)?,
        RVal::Tuple(vec![
            RVal::Int(1),
            RVal::Int(5),
            RVal::Int(10),
            RVal::Int(1)
        ])
    );
    assert_eq!(
        eval_zir_func(&u2.module, g_id, &[RVal::Int(10)], &i2)?,
        RVal::Tuple(vec![
            RVal::Int(10),
            RVal::Int(188),
            RVal::Int(22),
            RVal::Int(4)
        ])
    );
    Ok(())
}

#[test]
fn lower_gen_multilevel_else_nested_breaks_heap_rc_and_nested_loops_parity() -> TestResult {
    // 1. Multi-level dependent breaks `U_1 -> U_2` + post-break `#skippedByBreak` + HeapRc string.
    let src = r#"
f(n: int, xs: [int], tag: Utf8String) = {
  r = loop i {
    while i < n;
    initial .s = 0;
    initial .label = tag;
    .a = xs[i] else #outOfBounds -> -1;
    neg = a < 0;
    if neg { break; };
    .q = if neg { 0 } else { a - 5 };
    if q < 0 { break; };
    .post = a * 2;
    s' = s + post;
    label' = label;
  };
  (r.s, r.a, r.q, r.post, r::len)
};
"#;
    let (unit, interner) = lower_source(src)?;
    assert_eq!(count_theta_nodes(&unit.module), 1);
    let plan = &unit.theta_plans[0].1;
    assert_eq!(plan.checkpoints.len(), 2);
    assert!(!plan.key_only_split.enabled);

    let f_id = find_func_id(&unit.module, &interner, "f")?;
    let skipped = interner.get("skippedByBreak").ok_or("skippedByBreak")?;
    let r_u1 = eval_zir_func(
        &unit.module,
        f_id,
        &[
            RVal::Int(4),
            RVal::Array(vec![
                RVal::Int(10),
                RVal::Int(20),
                RVal::Int(-1),
                RVal::Int(30),
            ]),
            RVal::Str("ok".to_owned()),
        ],
        &interner,
    )?;
    assert_eq!(
        r_u1,
        RVal::Tuple(vec![
            RVal::Int(60),
            RVal::Int(-1),
            RVal::Atom(skipped),
            RVal::Atom(skipped),
            RVal::Int(3),
        ])
    );
    let r_u2 = eval_zir_func(
        &unit.module,
        f_id,
        &[
            RVal::Int(3),
            RVal::Array(vec![RVal::Int(10), RVal::Int(3), RVal::Int(20)]),
            RVal::Str("ok".to_owned()),
        ],
        &interner,
    )?;
    assert_eq!(
        r_u2,
        RVal::Tuple(vec![
            RVal::Int(20),
            RVal::Int(3),
            RVal::Int(-2),
            RVal::Atom(skipped),
            RVal::Int(2),
        ])
    );

    // 2. `else { break; }` + nested lazy `if c1 { if c2 { break; }; };` + broken-step `::frames`!
    let src_else_brk = r#"
eb(n: int) = {
  sim = loop t {
    while t < n;
    initial .x = 0;
    if t > 0 {
      if (100 div t) == 50 {
        break;
      };
    };
    if t < 4 {
      x' = x + 10;
    } else {
      break;
    };
  };
  (sim.x, sim::len)
};

eb_only(n: int) = {
  sim = loop t {
    while t < 5;
    initial .x = 0;
    if t < n {
      x' = x + 10;
    } else {
      break;
    };
  };
  (sim.x, sim::len, sim::frames)
};
"#;
    let (u_eb, i_eb) = lower_source(src_else_brk)?;
    let eb_id = find_func_id(&u_eb.module, &i_eb, "eb")?;
    // At t=0: `t > 0` false (no div by zero!), x'=10; t=1: 100/1!=50, x'=20; t=2: 100/2==50 -> break!
    assert_eq!(
        eval_zir_func(&u_eb.module, eb_id, &[RVal::Int(6)], &i_eb)?,
        RVal::Tuple(vec![RVal::Int(20), RVal::Int(3)])
    );
    let eb_only_id = find_func_id(&u_eb.module, &i_eb, "eb_only")?;
    let r_ebo = eval_zir_func(&u_eb.module, eb_only_id, &[RVal::Int(2)], &i_eb)?;
    let RVal::Tuple(ebo_parts) = r_ebo else {
        return Err("expected tuple".into());
    };
    assert_eq!(ebo_parts[0], RVal::Int(20));
    assert_eq!(ebo_parts[1], RVal::Int(3));
    let RVal::Map(ebo_frames) = &ebo_parts[2] else {
        return Err("expected frames".into());
    };
    assert_eq!(
        ebo_frames.keys().copied().collect::<Vec<_>>(),
        vec![0, 1, 2]
    );

    // 3. Nested `loop` inside `loop` + combined `while` + `until`.
    let src_nested = r#"
nested(n: int) = {
  outer = loop t {
    while t < n;
    initial .acc = 0;
    inner = loop s {
      while s < 3;
      initial .k = acc;
      k' = k + s + 1;
    };
    acc' = inner.k;
  };
  outer.acc
};
both() = {
  r = loop t {
    while t < 4;
    initial .x = 0;
    x' = x + 1;
    until x' >= 3;
  };
  (r.x, r::len)
};
"#;
    let mut i_n = Interner::new();
    let (p_n, r_n, t_n) = check_module_source(FileId(0), src_nested, &mut i_n);
    let u_n = lower_gen_checked(&p_n.arena, &r_n, &t_n, &i_n)?;
    assert_eq!(count_theta_nodes(&u_n.module), 3);
    let nest_id = find_func_id(&u_n.module, &i_n, "nested")?;
    assert_eq!(
        eval_zir_func(&u_n.module, nest_id, &[RVal::Int(2)], &i_n)?,
        RVal::Int(12)
    );
    let both_id = find_func_id(&u_n.module, &i_n, "both")?;
    assert_eq!(
        eval_zir_func(&u_n.module, both_id, &[], &i_n)?,
        RVal::Tuple(vec![RVal::Int(3), RVal::Int(3)])
    );
    Ok(())
}

#[test]
fn lower_for_loops_order_bare_break_kv_multigen_and_negative_controls() -> TestResult {
    // 1. `for` with post-break statement order (100 div (d - 10) MUST NOT run when d == 10!),
    //    bare `break;`, key-value `for i -> v in xs`, multi-generator `for x in ..., y in ... where ...`,
    //    and combined `while`/`break`/`until`!
    let src = r#"
f(n: int, xs: [int]) = {
  a = for i in 0..<n { i * 2 };
  b = for x in xs where x > 0 { x + 1 };
  c = for i in 0..<n {
    while i < 10;
    d = i * 2;
    if d == 10 { break; };
    q = 100 div (d - 10);
    until i == 8;
    q
  };
  bare = for i in 0..<n {
    break;
    i
  };
  kv = for i -> v in xs { i * 100 + v };
  mg = for x in 0..<2, y in 0..<3 where (x + y) > 0 { x * 10 + y };
  mg_empty = for x in 0..<2, y in 0..<0 { x + y };
  (a, b, c, bare, kv, mg, mg_empty)
};
"#;
    let (unit, interner) = lower_source(src)?;
    assert_eq!(count_theta_nodes(&unit.module), 9);
    let kinds: Vec<_> = unit.theta_plans.iter().map(|(_, p)| p.kind).collect();
    assert!(kinds.contains(&ThetaLoopKind::ForParallelFam));
    assert!(kinds.contains(&ThetaLoopKind::ForWithStops));

    let f_id = find_func_id(&unit.module, &interner, "f")?;
    let res = eval_zir_func(
        &unit.module,
        f_id,
        &[
            RVal::Int(7),
            RVal::Array(vec![RVal::Int(-5), RVal::Int(20), RVal::Int(30)]),
        ],
        &interner,
    )?;
    let RVal::Tuple(parts) = res else {
        return Err("expected 7-tuple".into());
    };
    let ints = |xs: &[i64]| RVal::Array(xs.iter().copied().map(RVal::Int).collect());
    assert_eq!(parts[0], ints(&[0, 2, 4, 6, 8, 10, 12]));
    assert_eq!(parts[1], ints(&[21, 31]));
    assert_eq!(parts[2], ints(&[-10, -12, -16, -25, -50]));
    assert_eq!(parts[3], ints(&[]));
    assert_eq!(parts[4], ints(&[-5, 120, 230]));
    assert_eq!(parts[5], ints(&[1, 2, 10, 11, 12]));
    assert_eq!(parts[6], ints(&[]));

    // 2. Negative controls: type error and unresolved name refused; unused local warns under DotAssign
    //    (and blocks lowering under explicit Legacy mode).
    for bad_src in [
        "bad() = loop t { while 123; initial .x = 0; x' = x + 1; };",
        "bad() = loop t { while t < unknown_bound; initial .x = 0; x' = x + 1; };",
    ] {
        let mut bi = Interner::new();
        let (p, r, t) = check_module_source(FileId(0), bad_src, &mut bi);
        assert!(matches!(
            lower_gen_checked(&p.arena, &r, &t, &bi),
            Err(ElabError::UntypecheckedInput { .. })
        ));
    }
    {
        let mut bi = Interner::new();
        let dead_src = "bad(n: int) = { r = loop t { while t < n; initial .x = 0; dead = 7; x' = x + 1; }; r.x };";
        let (_, r, t) = check_module_source(FileId(0), dead_src, &mut bi);
        assert!(
            !r.errors.is_empty()
                || t.diags
                    .as_slice()
                    .iter()
                    .any(|d| d.code == "W_UNUSED_VALUE")
        );
    }

    // 3. Multiple `while`/`until` + `match` + `if/else` + plain unit + builtin empty prelude.
    let src_multi = r#"
h(n: int) = {
  ys = for k in 0..<n { k + 1 };
  sim = loop t {
    while t < n;
    while t < 20;
    initial .x = 0;
    initial .y = 1 with carryForward;
    step = {
      d = if t > 0 { 1 } else { 2 };
      m = match d {
        1 -> 3,
        _ -> 4,
      };
      m + d
    };
    if t > 1 { y' = y + 1; };
    x' = x + step;
    until x' >= 50;
    until t >= 10;
  };
  (sim.x + sim.y, ys)
};
"#;
    let (u_multi, _) = lower_source(src_multi)?;
    assert_eq!(count_theta_nodes(&u_multi.module), 2);

    let (u_plain, _) = lower_source("plain(a: int) -> int = a + 1;\n")?;
    assert_eq!(count_theta_nodes(&u_plain.module), 0);

    let src_extra = r#"
id_p(b: int) -> int = b;
extra(n: int, xs: [int], tag: Utf8String) = {
  rev = xs.reverse();
  bag = Set(1, 2);
  sim = loop t {
    while t < n;
    initial .x = 1;
    initial sim::frames[-2].x = 0;
    b = x;
    r0 = { a: t, b: };
    r1 = r0 with { a = id_p(b:) };
    mp = { t -> 1 };
    msg = "v=${tag}";
    rng = 0..<3;
    ys = for j in 0..<2 where j >= 0 { j };
    if t > 5 { break; };
    _ = { _t = (r1, mp, msg, rng, ys); _t };
    _ = match t { 0 -> 1, _ -> 2 };
    _ = 0;
    x' = x + 1;
  };
  (sim.x, sim::shape, rev, bag)
};
"#;
    let (u_extra, i_ex) = lower_source(src_extra)?;
    assert_eq!(count_theta_nodes(&u_extra.module), 2);
    let id_p_id = find_func_id(&u_extra.module, &i_ex, "id_p")?;
    assert_eq!(
        eval_zir_func(&u_extra.module, id_p_id, &[RVal::Int(4)], &i_ex)?,
        RVal::Int(4)
    );
    // Runtime parity: `if c { break; } else { x' = ...; }`, bare `break;` in `loop`, and 0-gen-var `loop`.
    let (u_rt, i_rt) = lower_source(
        r#"rt() = {
  bt = loop t { while t < 5; initial .x = 0; if t == 2 { break; } else { x' = x + 10; }; };
  bl = loop t { while t < 5; initial .x = 7; break; x' = x + 1; };
  ng = loop t { while t < 3; .a = t + 1; };
  (bt.x, bt::len, bl.x, bl::len, ng.a, ng::len)
};"#,
    )?;
    let a_id = find_func_id(&u_rt.module, &i_rt, "rt")?;
    assert_eq!(
        eval_zir_func(&u_rt.module, a_id, &[], &i_rt)?,
        RVal::Tuple(vec![
            RVal::Int(20),
            RVal::Int(3),
            RVal::Int(7),
            RVal::Int(1),
            RVal::Int(3),
            RVal::Int(3)
        ])
    );

    let mut i_bi = Interner::new();
    let p_bi = zed_syntax::parse_module(FileId(0), "bi() = Set(1, 2);\n", &mut i_bi);
    assert!(p_bi.errors.is_empty());
    let r_bi = zed_resolve::resolve_unit(
        &p_bi.arena,
        &p_bi.top_decls,
        &i_bi,
        &zed_resolve::PreludeConfig::default(),
    );
    let t_bi = zed_check::check_unit(&p_bi.arena, &p_bi.top_decls, &r_bi, &mut i_bi, None);
    let u_bi = lower_gen_checked(&p_bi.arena, &r_bi, &t_bi, &i_bi)?;
    assert_eq!(count_theta_nodes(&u_bi.module), 0);
    Ok(())
}

#[test]
fn loop_match_or_pattern_binders_and_r2_patterns_preserve_kernel_bindings()
-> Result<(), Box<dyn std::error::Error>> {
    let eval_main = |src: &str,
                     cfg: zed_check::CheckConfig|
     -> Result<zed_kernel::Value, Box<dyn std::error::Error>> {
        let mut interner = Interner::new();
        let (p, r, t) =
            zed_check::check_module_source_with_config(FileId(0), src, &mut interner, cfg);
        assert!(p.errors.is_empty(), "parse: {:?}", p.errors);
        assert!(r.errors.is_empty(), "resolve: {:?}", r.errors);
        assert!(!t.has_errors(), "type: {:?}", t.diags.as_slice());
        let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
        let main_sym = interner.intern("main");
        Ok(elab.kernel.eval_call(main_sym, &[], &mut interner)?)
    };
    let dot_src = r#"
type Node = #leaf(int) | #arr(int) | #set(int) | #rng(int) | #stop(int);
run_items(xs: [Node]) -> int = loop i {
  initial .acc = 0;
  while i < xs.len;
  cur = xs[i] else #outOfBounds -> #leaf(0);
  match cur {
    (#arr(v) | #set(v) | #rng(v)) where v > 5 -> { acc' = acc + v * 2; },
    (#arr(v) | #set(v) | #rng(v)) -> { acc' = acc + v; },
    (#stop(k) | #leaf(k)) where k >= 50 -> { break; },
    #stop(k) -> { acc' = acc + k; },
    #leaf(x) -> { acc' = acc + x; },
  };
}.acc;
run_r2(rs: [{ tag: #a, x: int } | { tag: #b, x: int }], ns: [int | #skip]) -> int {
  dflt = { .tag = #a; .x = 0; };
  res = loop i {
    initial .sr = 0;
    initial .sn = 0;
    while i < rs.len;
    r = rs[i] else #outOfBounds -> dflt;
    match r { ({ tag: #a, x: } | { tag: #b, x: }) -> { sr' = sr + x; } };
    n = ns[i] else #outOfBounds -> #skip;
    match n { (0..=3) -> { sn' = sn + 100; }, (k is int) -> { sn' = sn + k; }, #skip -> { sn' = sn + 1; } };
  };
  res.sr + res.sn
}
main() -> int = run_items([#arr(2), #set(10), #rng(3), #leaf(4), #stop(5), #stop(50), #arr(999)])
  + run_r2([{ tag: #a, x: 7 }, { tag: #b, x: 8 }, { tag: #a, x: 9 }], [2, 11, #skip]);
"#;
    assert_eq!(
        eval_main(dot_src, zed_check::CheckConfig::DOT_ASSIGN)?,
        zed_kernel::Value::Int(zed_num::Int::from(170))
    );
    let legacy_src = r#"
main() -> int = loop i {
  initial acc = 0;
  while i < 3;
  local cur: (#a(int) | #b(int) | #c) = if i == 0 { #a(10) } else if i == 1 { #b(20) } else { #c };
  match cur { (#a(v) | #b(v)) -> { acc' = acc + v; }, #c -> { acc' = acc + 1; } };
}.acc;
"#;
    assert_eq!(
        eval_main(legacy_src, zed_check::CheckConfig::UNIFORM_BLOCKS)?,
        zed_kernel::Value::Int(zed_num::Int::from(31))
    );
    // Error propagation inside loop conditional trees fails closed with UnsupportedExpr.
    for bad_loop in [
        "f(x: f64) -> int = loop i { initial .a = 0; while i < 1; if round(x) > 0 { a' = 1; }; }.a;",
        "f(x: f64) -> int = loop i { initial .a = 0; while i < 1; if i == 0 { a' = round(x); }; }.a;",
        "f(x: f64) -> int = loop i { initial .a = 0; while i < 1; match round(x) { k where k > 0 -> { a' = k; }, _ -> { a' = a; } }; }.a;",
        "f(x: f64) -> int = loop i { initial .a = 0; while i < 1; match i { k where round(x) > 0 -> { a' = k; }, _ -> { a' = a; } }; }.a;",
    ] {
        let mut bi = Interner::new();
        let (bp, br, bt) = zed_check::check_module_source_with_config(
            FileId(0),
            bad_loop,
            &mut bi,
            zed_check::CheckConfig::DOT_ASSIGN,
        );
        assert!(matches!(
            zed_check::elab::lower_unit_to_kernel(&bp.arena, &bp.top_decls, &br, &bt, &bi),
            Err(zed_check::elab::ElabError::UnsupportedExpr { .. })
        ));
    }
    Ok(())
}
