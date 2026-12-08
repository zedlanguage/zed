//! Extended edge-case 4-way differential parity suite for `R6-00/block-elab`
//! covering Form 0/1/2/3 trailing sinks, overloaded Form 0 callees, Form 0
//! methods, fallible `main` atom passthrough, Form 2 `IndexedDef`, semicoloned
//! and zero-step `loop`s, port-push `loop`s, and rich `for` edges (`until`,
//! bare `break`, fallible guards, fallible iterables, tuple/wildcard binds,
//! and Form 2 `for` trailing effects).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_check::{CheckConfig, check_module_source_with_config, elaborate_unit_checked};
use zed_codegen::{AtomTable, OptLevel};
use zed_driver::{RunConfig, format_word_canonical, kernel_to_word, run_zir_jit};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, EvalConfig, MemoryPorts, eval_with_ports_and_interner};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_stage::build_residual_zir;

type TestRes = Result<(), Box<dyn Error>>;

fn verify_uniform_three_way(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        parsed.errors.is_empty(),
        "[{tag}] parse errors: {:?}",
        parsed.errors
    );
    assert!(
        !typed.has_errors(),
        "[{tag}] type errors: {:?}",
        typed.diags
    );
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )
    .map_err(|err| {
        format!(
            "[{tag}] elab failed: {err:?}; resolved.errors={:?}",
            resolved.errors
        )
    })?;
    let residual = build_residual_zir(&elab.module, &FastHashMap::default(), &interner)?;
    let entry = elab
        .kernel
        .entry
        .ok_or_else(|| format!("[{tag}] missing kernel entry"))?;
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::default();
    let k_atoms = BuiltinAtoms::from_interner(&mut interner);
    let k_val = eval_with_ports_and_interner(
        &elab.kernel.arena,
        entry,
        &mut env,
        &mut ports,
        k_atoms,
        EvalConfig::default(),
        &interner,
    )?;
    let mut k_rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let k_word = kernel_to_word(&mut k_rt, &k_val)?;
    let k_canon = format_word_canonical(&k_rt, k_word.as_ref(&k_rt.heap)?);
    k_rt.heap.release(k_word)?;
    assert_eq!(k_rt.heap.live_objects(), 0);

    let atoms = AtomTable::from_interner(&mut interner);
    let pre = run_zir_jit(
        &elab.module,
        &elab.rc_plan,
        atoms,
        &interner,
        &RunConfig {
            opt_level: OptLevel::Speed,
            use_residual: false,
            ..RunConfig::default()
        },
        None,
    )?;
    let post = run_zir_jit(
        &residual.residual_module,
        &residual.residual_rc_plan,
        atoms,
        &interner,
        &RunConfig {
            opt_level: OptLevel::Speed,
            use_residual: true,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(pre.canonical, post.canonical, "[{tag}] Pre-PE vs Post-PE");
    assert_eq!(k_canon, post.canonical, "[{tag}] kernel vs Post-PE");
    Ok(post.canonical)
}

#[test]
fn form2_trailing_sinks_overloads_methods_indexed_def_and_return_blocks() -> TestRes {
    // Overloaded Form 0 callees + Form 0 method + trailing Form 0 call on Form 2 + early return Form 3.
    let src = "\
struct Boxed { v: int }
Boxed.log_me() {
  log <- this.v;
}
log_v(x: int) {
  log <- x;
}
log_v(s: Utf8String) {
  log <- s;
}
with_return(x: int) -> int {
  local doubled = x * 2;
  return doubled + 1;
}
main() -> int {
  local b = Boxed(v: 4);
  local r1 = {
    a = 10;
    log_v(a)
  };
  local r2 = {
    a = 20;
    log_v(\"ok\")
  };
  local r3 = {
    a = 30;
    b.log_me()
  };
  local r4 = {
    a = 40;
    log_v(a)
  };
  r1.a + r2.a + r3.a + r4.a + with_return(5)
}
";
    assert_eq!(
        verify_uniform_three_way("form2_trailing_sinks_all", src)?,
        "int:111"
    );

    // Form 0 `main()` with fallible discard actually returning `#fail` (atom passthrough).
    let fail_main_src = "\
check_ok(fail: bool) -> int | #fail {
  if fail { #fail } else { 1 }
}
main() {
  _ = check_ok(true);
  log <- \"unreachable\";
}
";
    let fail_out = verify_uniform_three_way("form0_main_fallible_err", fail_main_src)?;
    assert!(
        fail_out.starts_with("atom:"),
        "expected atom output for fallible main, got {fail_out}"
    );

    // Form 2 block exporting a `for`-computed array + `lower_gen_checked` on a Form 3 loop.
    let arr_src = "\
main() -> int {
  local r = {
    arr = for i in 0..<3 { (i + 1) * 10 };
  };
  local v2 = r.arr[2] else #outOfBounds -> 0;
  v2
}
";
    assert_eq!(
        verify_uniform_three_way("form2_for_array_field", arr_src)?,
        "int:30"
    );

    let gen_src = "\
main() -> int {
  loop t {
    while t < 4;
    initial s = 0;
    local s' = s + t;
    s + t
  }
}
";
    let mut i_gen = Interner::new();
    let (p_gen, r_gen, t_gen) = check_module_source_with_config(
        FileId(0),
        gen_src,
        &mut i_gen,
        CheckConfig::UNIFORM_BLOCKS,
    );
    let lowered = zed_check::elab::lower_gen_checked(&p_gen.arena, &r_gen, &t_gen, &i_gen)?;
    assert!(!lowered.theta_plans.is_empty());

    // Legacy `for` with empty `{}` body (`emit_zir_for_body_val` Unit fallback) + Form 2 `loop` with `print`.
    let legacy_empty_for = "main() -> int { xs = for _ in 0..<2 { }; xs.len() }\n";
    let mut i_leg = Interner::new();
    let (p_leg, r_leg, t_leg) = check_module_source_with_config(
        FileId(0),
        legacy_empty_for,
        &mut i_leg,
        CheckConfig::LEGACY_BLOCKS,
    );
    assert!(p_leg.errors.is_empty() && !t_leg.has_errors());
    let (mut leg_mod, _) =
        zed_check::elab::lower_unit_to_zir(&p_leg.arena, &p_leg.top_decls, &r_leg, &t_leg, &i_leg)?;
    zed_zir::validate_module(&leg_mod)?;
    let leg_rc = zed_zir::plan_module_rc(&leg_mod)?;
    zed_zir::apply_alias_facts(&mut leg_mod, &leg_rc);
    zed_zir::verify_rc_balance(&leg_mod, &leg_rc)?;
    let leg_atoms = AtomTable::from_interner(&mut i_leg);
    let leg_out = run_zir_jit(
        &leg_mod,
        &leg_rc,
        leg_atoms,
        &i_leg,
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(leg_out.canonical, "int:2");
    Ok(())
}

#[test]
fn loop_semicoloned_bare_zero_step_and_port_push_edges() -> TestRes {
    // Form 1 loop with semicoloned bare expression + Form 1 zero-step `#outOfBounds` + Form 0 port-push loop.
    let src = "\
emit_stream() {
  loop i {
    while i < 3;
    stdout <- i;
  }
}
main() -> int {
  emit_stream();
  local r_semi = loop t {
    while t < 3;
    t * 10;
    log <- t;
  };
  local f_semi = for x in 0..<3 {
    local k = x + 1;
    k * 2;
  };
  local r_zero = loop t {
    while t < 0;
    t + 1
  };
  local z_val = r_zero else #outOfBounds -> 77;
  local r_until = loop t {
    initial s = 0;
    local s' = s + t;
    until t == 3;
    s + t
  };
  local r_loc_gv = loop t {
    while t < 3;
    initial h = 1;
    initial s = 0;
    local h' = h + 1;
    s' = s + h;
  };
  local r_brk = loop t {
    while t < 5;
    if t == 1 { break; };
    t * 5
  };
  local brk_v = r_brk else #skippedByBreak -> 42 else #outOfBounds -> 0;
  r_semi + f_semi.len() + z_val + r_until + r_loc_gv.s + brk_v
}
";
    // r_semi=20, f_semi.len()=3, z_val=77,
    // r_until=9 (post-commit s' at t=3 is 6, so s + t = 6 + 3 = 9),
    // r_loc_gv.s=6 (1+2+3), brk_v=42 -> 157
    assert_eq!(
        verify_uniform_three_way("loop_semi_zero_push", src)?,
        "int:157"
    );

    // Form 3 `loop` with fallible `while` guard + Form 2 `loop` with `print` effect.
    let fallible_loop_src = "\
maybe_lt(t: int, fail: bool) -> bool | #stop {
  if fail && t == 2 { #stop } else { t < 3 }
}
run_f3(fail: bool) -> int | #stop | #outOfBounds {
  loop t {
    while maybe_lt(t, fail);
    local k = t * 10;
    k + 1
  }
}
main() -> int {
  local a = run_f3(true) else #stop -> 50 else #outOfBounds -> 0;
  local b = run_f3(false) else #stop -> 0 else #outOfBounds -> 0;
  local c = loop t {
    while t < 2;
    initial s = 0;
    log <- s;
    s' = s + t + 1;
  };
  a + b + c.s
}
";
    // a=50, b=21, c.s=3 -> 74
    assert_eq!(
        verify_uniform_three_way("loop_fallible_guard_and_effect", fallible_loop_src)?,
        "int:74"
    );
    Ok(())
}

#[test]
fn for_until_bare_break_tuple_binds_post_effect_and_fallible_guards_and_iters() -> TestRes {
    // Form 2 `for` with trailing Form 0 post_effect, wildcard & tuple binds, `until`, bare `break`.
    let body_edges_src = "\
main() -> int {
  local rows = for x in 0..<5 {
    until x == 2;
    _ = x + 1;
    local p, q = (x, x * 3);
    val = p + q;
    if x == 1 { log <- x; }
  };
  local r2 = rows[2] else #outOfBounds -> { val = 0; };

  local empty_brk = for x in 0..<4 {
    break;
    x
  };

  r2.val * 10 + empty_brk.len()
}
";
    // x=0: val=0, x=1: val=4, x=2: val=8 (stops after until x==2) -> r2.val=8, empty_brk.len()=0 -> 80
    assert_eq!(
        verify_uniform_three_way("for_body_edges", body_edges_src)?,
        "int:80"
    );

    // Fallible iterable (both top-level and nested multi-generator) + fallible `while` guard.
    let fallible_for_src = "\
maybe_arr(fail: bool) -> [int] | #empty {
  if fail { #empty } else { [1, 2] }
}
maybe_cond(x: int, fail: bool) -> bool | #stop {
  if fail && x == 2 { #stop } else { x < 4 }
}
run_top(fail: bool) -> int | #empty {
  local xs = for x in maybe_arr(fail) {
    x * 10
  };
  xs.len()
}
run_nested(fail: bool) -> int | #empty {
  local xs = for i in 0..<2, x in maybe_arr(fail) {
    i * 100 + x
  };
  xs.len()
}
run_guard(fail: bool) -> int | #stop {
  local xs = for x in 0..<5 {
    while maybe_cond(x, fail);
    x + 1
  };
  xs.len()
}
main() -> int {
  local a = run_top(true) else #empty -> 9;
  local b = run_nested(true) else #empty -> 8;
  local c = run_nested(false) else #empty -> 0;
  local d = run_guard(true) else #stop -> 7;
  local e = run_guard(false) else #stop -> 0;
  a * 10000 + b * 1000 + c * 100 + d * 10 + e
}
";
    // a=9, b=8, c=4, d=7, e=4 -> 98474
    assert_eq!(
        verify_uniform_three_way("for_fallible_iter_and_guard", fallible_for_src)?,
        "int:98474"
    );
    Ok(())
}

#[test]
fn collapsed_form2_semicolon_trailing_effect_and_for_parity() -> TestRes {
    // Regression: collapsed Form 2 blocks (`if`/`match`/nested `{ ... }`) with
    // trailing `;`, trailing Form 0 effects, and inside `for` bodies must return
    // the collapsed record directly rather than `{ f: () }`.
    let src = "\
emit_log(v: int | Utf8String) { log <- v; }
mk_if_semi(c: bool) {
  if c { a = 1; b = 2; } else { a = 3; b = 4; };
}
mk_if_eff(c: bool) {
  if c { a = 1; b = 2; } else { a = 3; b = 4; };
  emit_log(\"x\")
}
mk_nested_semi(t0: int) {
  local t = t0 + 1;
  { a = t; b = 2; };
}
mk_match_eff(k: int) {
  match k { 1 -> { a = 5; b = 6; }, _ -> { a = 7; b = 8; } };
  log <- \"m\";
}
main() -> int {
  local r1 = mk_if_semi(true);
  local r2 = mk_if_eff(false);
  local r3 = mk_nested_semi(9);
  local r4 = mk_match_eff(2);
  local f1 = for x in [1, 2] {
    if x == 1 { a = 10; b = 1; } else { a = 20; b = 2; };
  };
  local f2 = for x in [1, 2] {
    if x == 1 { a = 4; } else { a = 6; };
    emit_log(\"f\")
  };
  local f1_0 = f1[0] else #outOfBounds -> { a = 0; b = 0; };
  local f1_1 = f1[1] else #outOfBounds -> { a = 0; b = 0; };
  local f2_0 = f2[0] else #outOfBounds -> { a = 0; };
  local f2_1 = f2[1] else #outOfBounds -> { a = 0; };
  (r1.a * 10 + r1.b)
    + (r2.a * 10 + r2.b)
    + (r3.a * 10 + r3.b)
    + (r4.a * 10 + r4.b)
    + (f1_0.a + f1_0.b + f1_1.a + f1_1.b)
    + (f2_0.a + f2_1.a)
}
";
    // 12 + 34 + 102 + 78 + 33 + 10 = 269
    assert_eq!(
        verify_uniform_three_way("collapsed_form2_semi_eff_for", src)?,
        "int:269"
    );
    Ok(())
}

#[test]
fn bare_value_followed_by_effects_locals_and_ufcs_println_parity() -> TestRes {
    // Regression: Form 1/3 blocks and `for` bodies whose bare value precedes
    // statement-only effects (`println`, UFCS `"hi".println()`) or `local`
    // statements must evaluate trailing effects and still return the bare value.
    let src = "\
emit_log(v: int | Utf8String) { log <- v; }
ok_or_err(fail: bool) -> int | #err {
  if fail { #err } else { 5 }
}
b_tail_eff() -> int {
  42;
  emit_log(\"after\")
}
b_semi_eff() -> int {
  42;
  log <- \"after\";
}
b_trailing_local() -> int {
  42;
  local y = 1;
  log <- y;
}
b_ufcs_print() -> int {
  local x = 10;
  x + 5;
  \"hi\".emit_log()
}
b_prefix_guard_then_bare_and_post(fail: bool) -> int | #err {
  _ = ok_or_err(fail);
  99;
  local y = 2;
  log <- y;
}
b_prefix_if_return(early: bool) -> int {
  if early { return 7; } else { 11; log <- \"late\"; }
}
main() -> int {
  local xs = for x in [1, 2, 3] {
    x * 10;
    log <- \"step\";
  };
  local ys = for x in [1, 2, 3] {
    x * 2;
    local k = x + 1;
    emit_log(k)
  };
  local x0 = xs[0] else #outOfBounds -> 0;
  local x1 = xs[1] else #outOfBounds -> 0;
  local x2 = xs[2] else #outOfBounds -> 0;
  local y2 = ys[2] else #outOfBounds -> 0;
  local g_ok = b_prefix_guard_then_bare_and_post(false) else #err -> 0;
  local g_err = b_prefix_guard_then_bare_and_post(true) else #err -> 3;
  b_tail_eff()
    + b_semi_eff()
    + b_trailing_local()
    + b_ufcs_print()
    + x0 + x1 + x2 + y2
    + g_ok + g_err
    + b_prefix_if_return(true)
    + b_prefix_if_return(false)
}
";
    // 42 + 42 + 42 + 15 + 10 + 20 + 30 + 6 + 99 + 3 + 7 + 11 = 327
    assert_eq!(
        verify_uniform_three_way("bare_before_effects_locals_ufcs", src)?,
        "int:327"
    );
    Ok(())
}

#[test]
fn iterative_kfor_deep_nested_for_multi_gen_and_many_breaks() -> TestRes {
    // Regression: `kfor` must lower deeply nested `for` loops, multi-generator
    // clauses, and long chains of `BreakExpr` checkpoints strictly iteratively
    // without Rust call-stack recursion.
    use std::fmt::Write as _;

    let depth = 80usize;
    let mut src = String::from("main() -> int {\n  local deep = ");
    for i in 0..depth {
        let _ = write!(src, "for i{i} in [1] {{ ");
    }
    src.push('1');
    for _ in 0..depth {
        src.push_str(" }");
    }
    src.push_str(";\n  local multi = for a in [1], b in [1], c in [1], d in [1], e in [1], f in [1], g in [1], h in [1] { a + b + c + d + e + f + g + h };\n  local brks = for x in 0..<3 {\n");
    for k in 0..40usize {
        let _ = writeln!(src, "    if x == {} {{ break; }};", 100 + k);
    }
    src.push_str("    x + 1\n  };\n  local m0 = multi[0] else #outOfBounds -> 0;\n  deep.len() * 100 + m0 * 10 + brks.len()\n}\n");
    // deep.len()=1, m0=8, brks.len()=3 -> 183
    let handle = std::thread::Builder::new()
        .name("r6_iter_kfor_stack".to_string())
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            verify_uniform_three_way("iterative_kfor_deep", &src).map_err(|e| e.to_string())
        })?;
    let canon = handle
        .join()
        .map_err(|_| "iterative kfor thread panicked")?
        .map_err(std::io::Error::other)?;
    assert_eq!(canon, "int:183");
    Ok(())
}

#[test]
fn kfor_local_decl_and_fallible_post_effect_and_for_discards_parity() -> TestRes {
    // Regression: `Stmt::Decl` (local functions & binds) inside `for` bodies,
    // plus fallible trailing Form 0 `post_effect` in blocks & `for` bodies and
    // fallible discarded statements inside `for` bodies across ZIR & `zed-kernel`.
    let src = "\
err_int(fail: bool) -> int | #boom {
  if fail { #boom } else { 7 }
}
err_pair(fail: bool) -> (int, int | #boom) {
  if fail { (5, #boom) } else { (5, 2) }
}
form0_fail(fail: bool) {
  log <- 0;
  if fail {
    log <- 1;
    _ = err_int(true);
  };
}
f2_post_fail(fail: bool) -> { a: int, b: int } | #boom {
  a = 1;
  b = 2;
  form0_fail(fail)
}
f1_post_tail_fail(fail: bool) -> int | #boom {
  42;
  form0_fail(fail)
}
f1_post_stmts_fail(fail: bool) -> int | #boom {
  42;
  form0_fail(false);
  _ = err_int(fail);
  local z = 1;
  log <- z;
}
f1_post_tuple_wild_fail(fail: bool) -> int | #boom {
  42;
  local p, _ = err_pair(fail);
  log <- p;
}
for_local_fn() -> int {
  local xs = for x in [1, 2, 3] {
    helper(v: int) -> int = v * 2;
    helper(x)
  };
  local x0 = xs[0] else #outOfBounds -> 0;
  local x1 = xs[1] else #outOfBounds -> 0;
  local x2 = xs[2] else #outOfBounds -> 0;
  x0 + x1 + x2
}
for_f2_post_fail(fail: bool) -> int | #boom {
  local rows = for x in [1, 2] {
    a = x;
    form0_fail(fail && x == 2)
  };
  rows.len()
}
for_f1_post_fail(fail: bool) -> int | #boom {
  local xs = for x in [1, 2] {
    x * 10;
    form0_fail(fail && x == 2);
  };
  xs.len()
}
for_wild_discard_fail(fail: bool) -> int | #boom {
  local xs = for x in [1, 2] {
    _ = err_int(fail && x == 2);
    x + 1
  };
  xs.len()
}
for_tuple_wild_fail(fail: bool) -> int | #boom {
  local xs = for x in [1, 2] {
    local p, _ = err_pair(fail && x == 2);
    p + x
  };
  xs.len()
}
for_stmt_expr_fail(fail: bool) -> int | #boom {
  local xs = for x in [1, 2] {
    form0_fail(fail && x == 2);
    x
  };
  xs.len()
}
for_multi_gen_discard_fail(fail: bool) -> int | #boom {
  local xs = for i in [0, 1], x in [1, 2] {
    _ = err_int(fail && i == 1 && x == 2);
    i + x
  };
  xs.len()
}
main() -> int {
  local c1 = (f2_post_fail(true) else #boom -> { a = 9; b = 0; }).a;
  local c2 = (f2_post_fail(false) else #boom -> { a = 0; b = 0; }).b;
  local c3 = f1_post_tail_fail(true) else #boom -> 11;
  local c4 = f1_post_tail_fail(false) else #boom -> 0;
  local c5 = f1_post_stmts_fail(true) else #boom -> 13;
  local c6 = f1_post_stmts_fail(false) else #boom -> 0;
  local c7 = f1_post_tuple_wild_fail(true) else #boom -> 17;
  local c8 = f1_post_tuple_wild_fail(false) else #boom -> 0;
  local c9 = for_local_fn();
  local d1 = for_f2_post_fail(true) else #boom -> 19;
  local d2 = for_f2_post_fail(false) else #boom -> 0;
  local d3 = for_f1_post_fail(true) else #boom -> 23;
  local d4 = for_f1_post_fail(false) else #boom -> 0;
  local d5 = for_wild_discard_fail(true) else #boom -> 29;
  local d6 = for_wild_discard_fail(false) else #boom -> 0;
  local d7 = for_tuple_wild_fail(true) else #boom -> 31;
  local d8 = for_tuple_wild_fail(false) else #boom -> 0;
  local d9 = for_stmt_expr_fail(true) else #boom -> 37;
  local d10 = for_stmt_expr_fail(false) else #boom -> 0;
  local d11 = for_multi_gen_discard_fail(true) else #boom -> 41;
  local d12 = for_multi_gen_discard_fail(false) else #boom -> 0;
  c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9
    + d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8 + d9 + d10 + d11 + d12
}
";
    // c: 9+2+11+42+13+42+17+42+12 = 190
    // d: 19+2+23+2+29+2+31+2+37+2+41+4 = 194
    // total = 384
    assert_eq!(
        verify_uniform_three_way("kfor_decl_and_fallible_discards", src)?,
        "int:384"
    );
    Ok(())
}

#[test]
fn annotated_decls_indirect_calls_and_multi_guards_parity() -> TestRes {
    let src = r#"
emit_log(v: int | Utf8String) { log <- v; }
err_int(fail: bool) -> int | #boom = if fail { #boom } else { 1 };
form0_fail(fail: bool) {
  log <- 0;
  if fail {
    log <- 1;
    _ = err_int(true);
  };
}
indirect_and_lambda_calls(cb: (int) -> int) -> int {
  local a = {
    cb(4);
    log <- "after_cb";
  };
  local b = {
    ((v: int) -> v + 2)(5);
    log <- "after_lam";
  };
  a + b
}
post_annot_decl_fail(fail: bool) -> int | #boom {
  20;
  type LocalAlias = int;
  @doc("eff") emit_log(1);
  @doc("bind") local _ = err_int(fail);
}
post_annot_expr_fail(fail: bool) -> int | #boom {
  30;
  @doc("eff_fail") form0_fail(fail);
}
multi_while_until_for() -> int {
  local ws = for x in 0..<10 {
    while x < 8;
    while x < 5;
    x
  };
  local us = for x in 0..<10 {
    x;
    until x == 3;
    until x == 7;
  };
  ws.len() * 10 + us.len()
}
for_annotated_decls(fail_bind: bool, fail_expr: bool) -> int | #boom {
  local xs = for x in [1, 2] {
    type StepI = int;
    @doc("bind") local y = x + 1;
    @doc("tbind") local p, _ = (y, err_int(fail_bind && x == 2));
    @doc("eff") emit_log(p);
    @doc("eff_fail") form0_fail(fail_expr && x == 2);
    p
  };
  xs.len()
}
main() -> int {
  local c1 = indirect_and_lambda_calls((v: int) -> v * 3);
  local c2 = post_annot_decl_fail(true) else #boom -> 5;
  local c3 = post_annot_decl_fail(false) else #boom -> 0;
  local c4 = post_annot_expr_fail(true) else #boom -> 7;
  local c5 = post_annot_expr_fail(false) else #boom -> 0;
  local c6 = multi_while_until_for();
  local c7 = for_annotated_decls(true, false) else #boom -> 11;
  local c8 = for_annotated_decls(false, true) else #boom -> 13;
  local c9 = for_annotated_decls(false, false) else #boom -> 0;
  c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9
}
"#;
    // c1=(12+7)=19, c2=5, c3=20, c4=7, c5=30, c6=(5*10+4)=54, c7=11, c8=13, c9=2 -> 161
    assert_eq!(
        verify_uniform_three_way("annot_decls_indirect_multi_guards", src)?,
        "int:161"
    );
    Ok(())
}

#[test]
fn guard_if_prefix_kblock_and_post_seq_guard_if_parity() -> TestRes {
    // Strict zero-diag `CheckConfig::UNIFORM_BLOCKS` regression for prefix
    // `GuardIf` fallback in `plan_kblock_with_norm` and guard-clause diverging
    // `if` in `post_stmts` / unsemicoloned `post_tail` across ZIR and `zed-kernel`.
    let src = r#"
err_int(fail: bool) -> int | #boom = if fail { #boom } else { 1 };
emit_log(v: int | Utf8String) { log <- v; }
form0_fail(fail: bool) { log <- 0; if fail { log <- 1; _ = err_int(true); }; }
f1a(early: bool, fail: bool) -> int | #boom {
  @log if early { return 99; } else { 0; };
  42;
  _ = err_int(fail);
}
f1a_c2(early: bool, c: bool, fail: bool) -> { a: int } | #boom {
  @log if early { return { a = 9; }; } else { a = 0; };
  if c { a = 1; } else { a = 2; };
  _ = err_int(fail);
}
g1b(early: bool, fail: bool) -> int | #boom {
  @log if early { return 99; } else { 0; };
  42;
  form0_fail(fail)
}
h1c(early: bool) -> { a: int } {
  @log if early { return { a = 99; }; } else { a = 0; };
  a = 42;
  emit_log(a)
}
p4_f1_stmt(c: bool) -> int { 42; @log if c { return 99; } else { 0; }; }
p4_f1_else_ret(c: bool) -> int { 42; @log if c { 0; } else { return 77; }; }
p4_f1_both_ret(c: bool) -> int { 42; @log if c { return 11; } else { return 13; }; }
p4_f1_ret_blk() -> int { 42; @log { return 19; }; }
p4_f1_mix(c: bool, fail: bool) -> int | #boom {
  local k = 2; 40 + k; local x = 10;
  @log if c { return x + k; } else { 0; };
  _ = err_int(fail);
  emit_log("tail")
}
p4_f2_stmt(c: bool) -> { a: int } { a = 42; @log if c { return { a = 99; }; } else { a = 0; }; }
p4_f1_tail(x: int) -> int { if x == 1 { 42; if x == 2 { return 99; } } else { 10 } }
p4_f1_else_tail(x: int) -> int { if x == 1 { 42; if x == 1 { emit_log("ok") } else { return 77; } } else { 10 } }
p4_f2_tail(x: int) -> { a: int } { if x == 1 { a = 42; if x == 2 { return { a = 99; }; } } else { a = 10; } }
p4_f2_else_tail(x: int, fail: bool) -> { a: int } | #boom {
  if x == 1 { a = 42; if x == 1 { form0_fail(fail); } else { return { a = 99; }; } } else { a = 10; }
}
p4_dead_after_both_ret(c: bool) -> int { if c { return 31; } else { return 37; }; log <- "dead"; }
main() -> int {
  local r1 = f1a(false, true) else #boom -> 5;
  local r2 = f1a(true, true) else #boom -> 0;
  local r3 = f1a(false, false) else #boom -> 0;
  local r4 = (f1a_c2(false, true, true) else #boom -> { a = 7; }).a;
  local r5 = (f1a_c2(true, true, true) else #boom -> { a = 0; }).a;
  local r6 = (f1a_c2(false, false, false) else #boom -> { a = 0; }).a;
  local r7 = g1b(true, true) else #boom -> 0;
  local r8 = g1b(false, true) else #boom -> 11;
  local r9 = g1b(false, false) else #boom -> 0;
  local r10 = h1c(true).a + h1c(false).a;
  local p1 = p4_f1_stmt(true) + p4_f1_stmt(false);
  local p2 = p4_f1_else_ret(true) + p4_f1_else_ret(false);
  local p3 = p4_f1_both_ret(true) + p4_f1_both_ret(false);
  local p4 = p4_f1_ret_blk();
  local p5 = (p4_f1_mix(true, true) else #boom -> 0)
    + (p4_f1_mix(false, true) else #boom -> 17)
    + (p4_f1_mix(false, false) else #boom -> 0);
  local p6 = p4_f2_stmt(true).a + p4_f2_stmt(false).a;
  local p7 = p4_f1_tail(1) + p4_f1_tail(0) + p4_f1_else_tail(1) + p4_f1_else_tail(0);
  local p8 = p4_f2_tail(1).a + p4_f2_tail(0).a;
  local p9 = (p4_f2_else_tail(1, true) else #boom -> { a = 23; }).a
    + (p4_f2_else_tail(1, false) else #boom -> { a = 0; }).a
    + (p4_f2_else_tail(0, false) else #boom -> { a = 0; }).a;
  local p10 = p4_dead_after_both_ret(true) + p4_dead_after_both_ret(false);
  r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9 + r10
    + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10
}
"#;
    // r: 5+99+42+7+9+2+99+11+42+(99+42) = 457
    // p: (99+42)+(42+77)+(11+13)+19+(12+17+42)+(99+42)+(42+10+42+10)+(42+10)+(23+42+10)+(31+37) = 814
    // total = 1271
    assert_eq!(
        verify_uniform_three_way("guard_if_prefix_and_post_seq", src)?,
        "int:1271"
    );
    Ok(())
}

#[test]
fn kfor_indexed_def_and_loop_tail_annotated_effects_parity() -> TestRes {
    // Regression for `KForItem::DefLet` / `wrap_kdef_let` on local
    // `Decl::IndexedDef` inside `for`, unsemicoloned `loop` tail effects,
    // annotated `Decl::Expr`/`Decl::Push`, and `@doc(...) local h' = ...;`.
    let src = r#"
emit_log(v: int | Utf8String) { log <- v; }
touch(v: int) -> int = v + 1;
loop_form0_tail() {
  loop i {
    while i < 3;
    @doc("p") log <- touch(i);
    emit_log(touch(i))
  }
}
for_indexed_def() -> int {
  local xs = for k in [1, 2, 3] {
    local tbl[i in 0..<3] = i * 10 + k;
    tbl[2]
  };
  local x0 = xs[0] else #outOfBounds -> 0;
  local x1 = xs[1] else #outOfBounds -> 0;
  local x2 = xs[2] else #outOfBounds -> 0;
  x0 + x1 + x2
}
loop_form2_tail_and_annot() -> int {
  local r = loop t {
    while t < 3;
    initial h = 1;
    initial s = 0;
    @doc("u") local h' = h + 1;
    s' = s + h;
    local msg = s + t;
    @doc("e") emit_log(touch(t));
    emit_log(touch(msg))
  };
  r.s
}
main() -> int {
  loop_form0_tail();
  for_indexed_def() + loop_form2_tail_and_annot()
}
"#;
    // for_indexed_def: 21+22+23 = 66; loop_form2_tail_and_annot: 1+2+3 = 6 -> 72
    assert_eq!(
        verify_uniform_three_way("kfor_indexed_def_and_loop_tail", src)?,
        "int:72"
    );

    // Non-vacuous AST -> ZIR & `zed-kernel` structural check: verify `touch`
    // calls inside unsemicoloned `loop` tails and `@doc` `Decl::Expr`/`Decl::Push`
    // are actually lowered (not dropped).
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(parsed.errors.is_empty(), "parse errs: {:?}", parsed.errors);
    assert!(!typed.has_errors(), "type errs: {:?}", typed.diags);
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let touch_fid = elab
        .module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (interner.resolve(f.name) == Some("touch")).then_some(fid))
        .ok_or("missing touch func in ZIR")?;
    let touch_calls = elab
        .module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| {
            matches!(
                n.kind,
                zed_zir::NodeKind::Apply {
                    target: zed_zir::ApplyTarget::Direct(fid),
                } if fid == touch_fid
            )
        })
        .count();
    assert!(
        touch_calls >= 4,
        "expected >= 4 lowered ZIR calls to touch() across loop tail/Decl::Expr/Decl::Push, got {touch_calls}"
    );
    Ok(())
}

#[test]
fn diverging_match_and_nested_if_break_chains_check_cleanly() -> TestRes {
    // Regression for O(1) bottom-up `BlockTable::diverging_exprs`: diverging `match` arm,
    // diverging `Stmt::Bind` (`local _v = if ... { return } else { return }`), and nested
    // diverging `match` with `break;` inside a Form 2 `loop` all check with zero diagnostics.
    let src = r#"
match_div_vs_form2(c: bool, x: int) -> { a: int } = {
  local r = if c { match x { 0 -> { return { a: 10 }; }, _ -> { return { a: 20 }; } } } else { a = 1; };
  r
};
bind_div_vs_form2(c: bool, d: bool) -> { a: int } = {
  local r = if c { local _v = if d { return { a: 30 }; } else { return { a: 40 }; }; _v } else { a = 2; };
  r
};
nested_match_break_in_loop(x: int) -> int = {
  local sim = loop t {
    while t < 5;
    initial acc = 0;
    if t == 2 { match x { 0 -> { break; }, _ -> { break; } }; };
    acc' = acc + t;
  };
  sim.acc
};
main() -> int = match_div_vs_form2(false, 1).a + bind_div_vs_form2(false, true).a + nested_match_break_in_loop(1);
"#;
    let mut interner = Interner::new();
    let (parsed, mut resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    zed_check::elab::prune_uniform_excused_resolve_errors(
        &parsed.arena,
        &typed,
        &interner,
        &mut resolved,
    );
    assert!(parsed.errors.is_empty() && resolved.errors.is_empty());
    assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());

    let loop_only = r#"
nested_match_break_in_loop(x: int) -> int = {
  local sim = loop t {
    while t < 5;
    initial acc = 0;
    if t == 2 { match x { 0 -> { break; }, _ -> { break; } }; };
    acc' = acc + t;
  };
  sim.acc
};
main() -> int = nested_match_break_in_loop(1);
"#;
    assert_eq!(
        verify_uniform_three_way("div_match_break_loop", loop_only)?,
        "int:1"
    );
    Ok(())
}
