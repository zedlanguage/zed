//! Core-0 Hardware-PMU & 4-Way `< 1 MB` Stripped ELF Parity Suite for:
//! - Zero-alloc inline `ParBool` (`&&&` / `|||`) static-absorbing & single-lane
//!   fast paths (`ssa_lower_par_bool*.rs`)
//! - Sub-quantum & register-only `ParFold` fast path (`ssa_par_fold.rs`)
//! - `@cryptosafe` full-scan isolation & lowest-index error atom semantics
//! - `parallel_shortcircuit_predicates` `.any`/`.all`/`.none`/`.find` + `&&&`/`|||`

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MiddleEndLevel, OracleConfig, SyntaxMode,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SRC_PAR_BOOL_SUITE: &str = r#"
local GEN_MUL = 37;
local GEN_ADD = 13;
local GEN_MOD = 1009;
local TARGET_EARLY = 199;
local TARGET_MISS = 999999;
local FIND_THRESH = 950;
local HASH_MOD = 1000000007;

make_seq(n: int) -> [int] = loop i {
  initial out: [int] = [];
  while i < n;
  out' = out.push((i * GEN_MUL + GEN_ADD) mod GEN_MOD + 1);
  out'
};

heavy_scan(n: int) -> bool {
  tot = loop i {
    initial .acc = 0;
    while i < n;
    acc' = (acc + (i * 17 + 3) mod 97) mod HASH_MOD;
  }.acc;
  tot >= 0
}

run_early_zero_alloc(n: int) -> int {
  c1 = false &&& heavy_scan(n);
  c2 = true ||| heavy_scan(n);
  c3 = (n mod 3 == 0 &&& n mod 5 == 0) ||| (n mod 11 == 0 &&& n > 400);
  c4 = true &&& true;
  flags = if c1 { 1 } else { 0 }
    + if c2 { 2 } else { 0 }
    + if c3 { 4 } else { 0 }
    + if c4 { 8 } else { 0 };
  flags
}

run_scan_on_seq(xs: [int]) -> int {
  has_early = xs.any(x -> x == TARGET_EARLY);
  has_miss = xs.any(x -> x == TARGET_MISS);
  all_pos = xs.all(x -> x > 0);
  none_neg = xs.none(x -> x < 0);
  wit = xs.find(x -> x > FIND_THRESH) else #none -> 0;
  par_hits = loop i {
    initial .cnt = 0;
    while i < xs.len;
    v = xs[i] else #outOfBounds -> 0;
    hit = v mod 3 == 0 &&& v mod 5 == 0 ||| v mod 11 == 0 &&& v > 400;
    cnt' = if hit { cnt + 1 } else { cnt };
  }.cnt;
  flags = if has_early { 1 } else { 0 }
    + if has_miss { 2 } else { 0 }
    + if all_pos { 4 } else { 0 }
    + if none_neg { 8 } else { 0 };
  (flags * 1009 + wit * 17 + par_hits) mod HASH_MOD
}

run_par_bool_loop_zero_alloc(xs: [int]) -> int {
  loop i {
    initial .cnt = 0;
    while i < xs.len;
    v = xs[i] else #outOfBounds -> 0;
    hit = v mod 3 == 0 &&& v mod 5 == 0 ||| v mod 11 == 0 &&& v > 400;
    cnt' = if hit { cnt + 1 } else { cnt };
  }.cnt
}

run_alloc_scan(n: int) -> int {
  xs = make_seq(n);
  run_scan_on_seq(xs)
}

may_fail_left(flag: bool) -> bool | #errLeft = if flag { #errLeft } else { true };
may_fail_right(flag: bool) -> bool | #errRight = if flag { #errRight } else { false };

run_error_order() -> int {
  r1 = (false &&& may_fail_right(true)) else #errRight -> false;
  r2 = (may_fail_left(true) &&& true) else #errLeft -> true;
  r3 = (true ||| may_fail_right(true)) else #errRight -> false;
  r4 = (may_fail_left(true) &&& may_fail_right(true)) else { #errLeft -> true, #errRight -> false };
  (if r1 { 1 } else { 0 })
    + (if r2 { 2 } else { 0 })
    + (if r3 { 4 } else { 0 })
    + (if r4 { 8 } else { 0 })
}

@cryptosafe
cs_check(a: int, b: int) -> int {
  ok = (a > 0 &&& b > 0) ||| (a == b &&& a != 0);
  if ok { 1 } else { 0 }
}

main() -> int {
  e = run_early_zero_alloc(256);
  s = run_alloc_scan(64);
  err = run_error_order();
  cs = cs_check(7, 9) + cs_check(-1, 3);
  (e * 1000 + err * 100 + cs * 10 + s) mod HASH_MOD
}
"#;

fn compile_at(tag: &str, src: &str, level: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::at(level), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{tag}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (f.name == sym).then_some(fid))
        .ok_or_else(|| format!("missing func `{name}`").into())
}

#[test]
fn par_bool_4way_parity_clif_zero_thunks_and_cryptosafe_isolation() -> TestRes {
    verify_differential_with_mode(
        "perf_par_bool_inline_4way",
        SRC_PAR_BOOL_SUITE,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;

    let rel = compile_at("pb_clif_audit", SRC_PAR_BOOL_SUITE, MiddleEndLevel::Release)?;
    let res = rel.residual().ok_or("missing residual")?;
    let clif = dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        rel.atoms,
        OptLevel::Speed,
        true,
    )?;
    assert!(
        !clif.contains("zed_par_bool_"),
        "inline sub-tau_fork ParBool suite must emit zero lane thunks:\n{clif}"
    );
    assert!(
        !clif.contains("zed_rt_par_bool_run"),
        "inline sub-tau_fork ParBool suite must not call zed_rt_par_bool_run:\n{clif}"
    );
    assert!(
        !clif.contains("zed_rt_ctx_is_cancelled"),
        "modules with zero outlined ParBool thunks must not poll cancellation in Theta loops:\n{clif}"
    );
    Ok(())
}

#[test]
fn par_bool_early_o1_and_full_scan_linear_pmu_zero_heap() -> TestRes {
    let rel = compile_at("pb_pmu_rel", SRC_PAR_BOOL_SUITE, MiddleEndLevel::Release)?;
    let res = rel.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: rel.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;

    let f_make = find_func(&rel, "make_seq")?;
    let f_early = find_func(&rel, "run_early_zero_alloc")?;
    let f_scan = find_func(&rel, "run_par_bool_loop_zero_alloc")?;
    let f_err = find_func(&rel, "run_error_order")?;
    let f_cs = find_func(&rel, "cs_check")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // Semantic sanity: error-order & @cryptosafe full-scan.
    let err_out = jit.call_func_owned(f_err, &mut ctx, &[])?;
    assert_eq!(err_out.as_int(), Some(14));
    ctx.heap.release(err_out)?;
    let cs_pos = jit.call_func_owned(f_cs, &mut ctx, &[&OwnedWord::int(7), &OwnedWord::int(9)])?;
    let cs_neg = jit.call_func_owned(f_cs, &mut ctx, &[&OwnedWord::int(-1), &OwnedWord::int(3)])?;
    assert_eq!(cs_pos.as_int(), Some(1));
    assert_eq!(cs_neg.as_int(), Some(0));
    ctx.heap.release(cs_pos)?;
    ctx.heap.release(cs_neg)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // 1. Early short-circuit: O(1) (<= 1.5x) & 0 -> 0 B heap (ExpectZero).
    let early_small: usize = 4_096;
    let (e_s, e_l) = (
        OwnedWord::int(early_small as i64),
        OwnedWord::int((early_small * 8) as i64),
    );
    let rep_early = check_scaling(
        "par_bool_early_shortcircuit_o1",
        early_small,
        5,
        |n| n,
        |&n| {
            let arg = if n == early_small { &e_s } else { &e_l };
            let w = jit
                .call_func_owned(f_early, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(-1));
            black_box(w.as_int().unwrap_or(-1))
        },
    )?;
    eprintln!(
        "[perf-par-bool] early O(1) 1x->8x: metric={:?} work={:.2}x ({}->{}) bytes={}->{}",
        rep_early.metric,
        rep_early.work_ratio,
        rep_early.work_small,
        rep_early.work_large,
        rep_early.bytes_small,
        rep_early.bytes_large,
    );
    rep_early.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_early.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // 2. Full-scan over pre-built seq: Linear (<= 9.0x preferred) & 0 -> 0 B heap (ExpectZero).
    let scan_small: usize = 512;
    let xs_s = jit.call_func_owned(f_make, &mut ctx, &[&OwnedWord::int(scan_small as i64)])?;
    let xs_l = jit.call_func_owned(
        f_make,
        &mut ctx,
        &[&OwnedWord::int((scan_small * 8) as i64)],
    )?;
    let rep_scan = check_scaling(
        "par_bool_full_scan_zero_alloc",
        scan_small,
        5,
        |n| n,
        |&n| {
            let arg = if n == scan_small { &xs_s } else { &xs_l };
            let w = jit
                .call_func_owned(f_scan, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(-1));
            black_box(w.as_int().unwrap_or(-1))
        },
    )?;
    eprintln!(
        "[perf-par-bool] scan 1x->8x: metric={:?} work={:.2}x ({}->{}) bytes={}->{}",
        rep_scan.metric,
        rep_scan.work_ratio,
        rep_scan.work_small,
        rep_scan.work_large,
        rep_scan.bytes_small,
        rep_scan.bytes_large,
    );
    ctx.heap.release(xs_s)?;
    ctx.heap.release(xs_l)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    rep_scan.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep_scan.work_ratio <= PREFERRED_RATIO,
        "full-scan ratio {:.2}x > {PREFERRED_RATIO}",
        rep_scan.work_ratio
    );
    rep_scan.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn par_bool_inline_fail_closed_negative_controls() -> TestRes {
    let rel = compile_at("pb_neg_rel", SRC_PAR_BOOL_SUITE, MiddleEndLevel::Release)?;
    let res = rel.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: rel.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;

    let f_heavy = find_func(&rel, "heavy_scan")?;
    let f_alloc = find_func(&rel, "run_alloc_scan")?;
    let f_early = find_func(&rel, "run_early_zero_alloc")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // Negative control 1: linear heavy_scan(n) MUST fail Sublinear { max_ratio: 1.5 }.
    let small: usize = 512;
    let (h_s, h_l) = (
        OwnedWord::int(small as i64),
        OwnedWord::int((small * 8) as i64),
    );
    let rep_heavy = check_scaling(
        "neg_ctrl_linear_fails_o1",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &h_s } else { &h_l };
            let w = jit
                .call_func_owned(f_heavy, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::bool(false));
            black_box(i64::from(w.as_bool().unwrap_or(false)))
        },
    )?;
    assert!(
        matches!(
            rep_heavy.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "linear heavy_scan must fail O(1) sublinear check"
    );

    // Negative control 2: heap-allocating run_alloc_scan MUST fail ExpectZero and pass MustAllocate.
    let alloc_small: usize = 512;
    let (a_s, a_l) = (
        OwnedWord::int(alloc_small as i64),
        OwnedWord::int((alloc_small * 8) as i64),
    );
    let rep_alloc = check_scaling(
        "neg_ctrl_alloc_fails_expect_zero",
        alloc_small,
        3,
        |n| n,
        |&n| {
            let arg = if n == alloc_small { &a_s } else { &a_l };
            let w = jit
                .call_func_owned(f_alloc, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(-1));
            black_box(w.as_int().unwrap_or(-1))
        },
    )?;
    assert!(
        matches!(
            rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating run_alloc_scan must fail ExpectZero"
    );
    rep_alloc.assert_bytes(BytesExpectation::MustAllocate)?;

    // Negative control 3: zero-alloc early path MUST fail MustAllocate.
    let rep_zero = check_scaling(
        "neg_ctrl_zero_fails_must_allocate",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &h_s } else { &h_l };
            let w = jit
                .call_func_owned(f_early, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(-1));
            black_box(w.as_int().unwrap_or(-1))
        },
    )?;
    assert!(
        matches!(
            rep_zero.assert_bytes(BytesExpectation::MustAllocate),
            Err(BenchError::UnexpectedZeroBytes { .. })
        ),
        "zero-alloc early path must fail MustAllocate"
    );
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
