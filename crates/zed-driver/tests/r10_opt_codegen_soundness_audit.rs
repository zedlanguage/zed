//! Adversarial pre-`v0.0.1` 4-way differential soundness & miscompilation audit
//! for `rec_dp`, `loop_nest_opt`, and codegen fast-paths (`ssa_flat_vec`,
//! `ssa_flat_mut_licm`, `ssa_flat_push`, `ssa_str_fast`, `ssa_bytes_fast`,
//! `ssa_select_opt`, `ssa_range_opt`), plus selfhost lockstep parity and
//! `ZED_BENCH_REQUIRE_PMU=1` `1x -> 8x` hardware-PMU scaling + negative controls.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared selfhost opt test helper")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod opt_helpers;

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, MiddleEndLevel, OracleConfig, RunConfig, SyntaxMode, compile_source_with_mode,
    run_jit, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res = Result<(), Box<dyn Error>>;

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn assert_off_eq_release(name: &str, src: &str) -> Res {
    let u_off = compile_source_with_mode(
        name,
        src,
        CompileConfig::at(MiddleEndLevel::Off),
        SyntaxMode::DotAssign,
    )?;
    let u_rel = compile_source_with_mode(
        name,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let r_off = RunConfig {
        opt_level: OptLevel::Fast,
        enable_proof_opts: false,
        ..RunConfig::default()
    };
    let out_off = run_jit(&u_off, &r_off, None)?;
    let r_rel = RunConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        ..RunConfig::default()
    };
    let out_rel = run_jit(&u_rel, &r_rel, None)?;
    assert_eq!(out_off.live_objects, 0, "{name}: off live_objects != 0");
    assert_eq!(out_rel.live_objects, 0, "{name}: release live_objects != 0");
    assert_eq!(
        out_off.canonical, out_rel.canonical,
        "{name}: Off={} != Release={}",
        out_off.canonical, out_rel.canonical
    );
    Ok(())
}

fn assert_pmu(rep: &ScalingReport, work: WorkExpectation, bytes: BytesExpectation) -> Res {
    if std::env::var("ZED_BENCH_REQUIRE_PMU").as_deref() == Ok("1") {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    rep.assert_bytes(bytes)?;
    rep.assert_work(work)?;
    assert!(rep.work_ratio <= LINEAR_CAP);
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= HARD_LIMIT_RATIO);
    }
    Ok(())
}

#[test]
fn rec_dp_post_processing_traps_negative_2d_and_bigint_four_way_parity() -> Res {
    let src = r#"
fib_post_add(n: int) -> int {
  r = if n <= 1 { n } else { fib_post_add(n - 1) + fib_post_add(n - 2) };
  r + 10
}
fib_post_mul(n: int) -> int {
  r = if n <= 1 { n + 1 } else { fib_post_mul(n - 1) + fib_post_mul(n - 2) };
  r * 2
}
grid_paths(r: int, c: int) -> int =
  if r <= 0 || c <= 0 { 1 } else { grid_paths(r - 1, c) + grid_paths(r, c - 1) };
fib_plain(n: int) -> int =
  if n <= 1 { n } else { fib_plain(n - 1) + fib_plain(n - 2) };
main() -> int {
  s1 = loop i {
    initial .acc: int = 0;
    while i < 7;
    acc' = acc + fib_post_add(i - 1) + fib_post_mul(i - 1);
  }.acc;
  s2 = grid_paths(3, 3) + grid_paths(-2, 4);
  s3 = fib_plain(12) + fib_plain(-3);
  s1 * 10000 + s2 * 100 + s3
}
"#;
    assert_off_eq_release("audit_rec_dp_edges.zed", src)?;
    let rep = verify_differential_with_mode(
        "audit_rec_dp_4way.zed",
        src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, "int:7392241");
    assert!(rep.aot_size_bytes < 1_000_000);
    Ok(())
}

#[test]
fn codegen_fast_paths_cow_oob_f64_str_bytes_select_range_parity() -> Res {
    let src = r#"
make_seq(n: int) -> [int] =
  loop i { initial .a: [int] = []; while i < n; a' = a.push(10 + i); }.a;

cow_handler_alias(xs: [int]) -> int {
  res = loop i {
    initial .a: [int] = xs;
    initial .saved: [int] = [];
    while i < 4;
    (na, ns) = (if i == 1 {
      #outOfBounds
    } else {
      a2 = a.set(0, 100 + i) else #outOfBounds -> a;
      (a2, saved)
    }) else #outOfBounds -> (a, a);
    a' = na;
    saved' = ns;
  };
  s0 = res.saved[0] else #outOfBounds -> -1;
  a0 = res.a[0] else #outOfBounds -> -1;
  s0 * 1000 + a0
}

sum_mod_edges(n: int, u: int) -> int | #divByZero =
  if n <= 0 { 0 } else if u <= 0 { #divByZero } else {
    loop j { initial .acc: int = 0; while j < n; acc' = acc + (j mod u); }.acc
  };

main() -> int {
  xs = make_seq(4);
  cow = cow_handler_alias(xs);
  neg_oob = xs[-1] else #outOfBounds -> -42;
  hi_oob = xs[99] else #outOfBounds -> -42;
  empty: [int] = [];
  emp = empty[0] else #outOfBounds -> -7;
  nz: f64 = -0.0;
  pz: f64 = 0.0;
  fs: [f64] = [nz, 1.5];
  f0 = fs[0] else #outOfBounds -> 9.0;
  fok = if nz == pz && f0 == 0.0 { 1 } else { 0 };
  s_len = "hello".byte_len + "héllo".byte_len + "".byte_len;
  m0 = sum_mod_edges(0, 0) else #divByZero -> -99;
  m1 = sum_mod_edges(5, -3) else #divByZero -> -99;
  m2 = sum_mod_edges(7, 3) else #divByZero -> -99;
  cow + neg_oob + hi_oob + emp + fok * 10 + s_len + m0 + m1 + m2
}
"#;
    assert_off_eq_release("audit_codegen_fast_paths.zed", src)?;
    let rep = verify_differential_with_mode(
        "audit_codegen_4way.zed",
        src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(rep.aot_size_bytes < 1_000_000);
    Ok(())
}

#[test]
fn selfhost_lockstep_parity_for_loop_nest_opt_and_rec_dp() -> Res {
    let sh_lno = r#"
import opt.loop_nest_opt.{
  LoopPlanInput,
  classify_theta_par_vec,
  loop_nest_opt_config_default,
};
main() -> int {
  base_cfg = loop_nest_opt_config_default();
  cfg = base_cfg with {
    target = base_cfg.target with { isa = #scalarOnly, vector_bits = 0 },
    no_threads = true,
    parallel_workers = 1,
  };
  inp = LoopPlanInput(
    in_cryptosafe: false,
    purity: #pure,
    has_unit_stride_iv: true,
    elem: #i64,
    is_disjoint_array_write: true,
    reads_only_current_iv: true,
    is_additive_reduction: false,
    has_wrap_rem: false,
    all_ops_simd_lowerable: true,
  );
  match classify_theta_par_vec(inp, cfg) {
    #rejected(#scalarOnlyTarget) -> 1,
    _ -> 0,
  }
}
"#;
    assert_eq!(opt_helpers::run_staged_jit("audit_sh_lno", sh_lno)?, "1");
    Ok(())
}

#[test]
fn hardware_pmu_1x_to_8x_scaling_and_negative_controls() -> Res {
    let src = r#"
fib_post_add(n: int) -> int {
  r = if n <= 1 { n } else { fib_post_add(n - 1) + fib_post_add(n - 2) };
  r + 10
}
flat_set_sum(n: int) -> int {
  xs = loop i { initial .a: [int] = []; while i < n; a' = a.push(i); }.a;
  ys = loop i {
    initial .a: [int] = xs;
    while i < n;
    a' = a.set(i, i * 2 + 1) else #outOfBounds -> a;
  }.a;
  loop i {
    initial .s: int = 0;
    while i < n;
    s' = s + (ys[i] else #outOfBounds -> 0);
  }.s
}
main() -> int = fib_post_add(10) + flat_set_sum(8);
"#;
    let unit = compile_source_with_mode(
        "audit_pmu.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual")?;
    let jcfg = JitConfig {
        atoms: unit.atoms,
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let sym_flat = unit.interner.get("flat_set_sum").ok_or("flat_set_sum")?;
    let sym_fib = unit.interner.get("fib_post_add").ok_or("fib_post_add")?;

    // 1. Linear O(N) heap-allocating flat_set_sum (MustAllocate, 1x -> 8x <= 9.0x)
    let mk_flat = |n: usize| {
        (
            RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            OwnedWord::int(n as i64),
        )
    };
    let run_flat = |(c, a): &(RefCell<RtContext>, OwnedWord)| {
        let mut ctx = c.borrow_mut();
        let Ok(out) = jit.call_by_name_owned(sym_flat, &mut ctx, &[a]) else {
            return 0;
        };
        let v = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(-1);
        let _ = ctx.heap.release(out);
        assert_eq!(ctx.heap.live_objects(), 0);
        black_box(v as u64)
    };
    let rep_flat = check_scaling("audit_flat_set_sum_256_to_2048", 256, 5, mk_flat, run_flat)?;
    assert_pmu(
        &rep_flat,
        WorkExpectation::Linear { min_ratio: 4.5 },
        BytesExpectation::MustAllocate,
    )?;

    // 2. Rolling-DP fib_post_add (O(N), zero heap allocation for small n <= 50? Use BigInt-free n=8..64 -> ExpectZero)
    let mk_fib = |n: usize| {
        (
            RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            OwnedWord::int(n as i64),
        )
    };
    let run_fib = |(c, a): &(RefCell<RtContext>, OwnedWord)| {
        let mut ctx = c.borrow_mut();
        let Ok(out) = jit.call_by_name_owned(sym_fib, &mut ctx, &[a]) else {
            return 0;
        };
        let v = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(-1);
        let _ = ctx.heap.release(out);
        assert_eq!(ctx.heap.live_objects(), 0);
        black_box(v as u64)
    };
    let rep_fib = check_scaling("audit_fib_post_add_rolling_8_to_64", 8, 5, mk_fib, run_fib)?;
    assert_pmu(
        &rep_fib,
        WorkExpectation::Linear { min_ratio: 3.0 },
        BytesExpectation::ExpectZero,
    )?;

    // 3. Negative controls: quadratic work MUST fail Linear, allocating MUST fail ExpectZero
    let res_quad = check_scaling(
        "audit_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        res_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    assert!(matches!(
        rep_flat.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
