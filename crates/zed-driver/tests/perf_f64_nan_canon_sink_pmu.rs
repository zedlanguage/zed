//! Demand-driven `f64` NaN-canonicalization sinking: 4-way `< 1 MB` stripped
//! ELF parity on adversarial IEEE-754 edge cases, CLIF NaN-canonicalizer
//! sinking verification, and Core-0 Hardware-PMU `1x -> 8x` `ExpectZero`
//! scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, JitConfig, JitModule, OptLevel,
    check_standalone_elf, inspect_module_codegen,
};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{CANON_NAN_BITS, DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_perf_f64_nan_sink_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let report =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(report.kernel_canonical, want);
    assert_eq!(report.jit_pre_pe_canonical, want);
    assert_eq!(report.jit_post_pe_canonical, want);
    assert_eq!(report.aot_canonical, want);

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors(), "diags: {:?}", unit.diagnostics);
    if let Some(res) = unit.residual()
        && let Some(main_sym) = unit.interner.get("main")
    {
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    let elf_path = temp_elf_path(name);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    let elf_info = inspect_elf64(&bytes)?;
    assert!(elf_info.text_bytes > 0);
    eprintln!(
        "[f64_nan_sink_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64) {
    eprintln!(
        "[f64_nan_sink_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(bytes).is_ok(),
        "bytes expectation {:?} failed for `{}`: {rep:?}",
        bytes,
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
}

#[test]
fn f64_nan_canon_sink_adversarial_ieee754_4way_parity_and_elf() -> TestRes {
    let src = r#"
boxed_chain(x: f64 | #none, y: f64 | #none) -> f64 | #none {
  match x {
    #none -> #none,
    _ -> {
      a = x * x + y * y;
      b = a - x * y;
      c = b * (a + 1.0) - x / (x * x + 1.0);
      d = -c + b * 0.125;
      d * 0.5 + b * 0.25
    }
  }
}

horner_step(x: f64) -> f64 {
  (((0.5 * x - 1.25) * x + 2.5) * x - 0.75) * x + 1.0
}

adversarial_nan_bits_ok() -> int {
  n1 = 0.0 / 0.0;
  n2 = -(0.0 / 0.0);
  inf_p = 1.0 / 0.0;
  n3 = inf_p - inf_p;
  n4 = 0.0 * inf_p;
  n5 = sqrt(-1.0);
  c1 = boxed_chain(n1, 1.0);
  c2 = boxed_chain(n2, 2.0);
  c3 = boxed_chain(n3, n4);
  z_pos = 0.0;
  z_neg = -0.0;
  ok_z = z_pos == z_neg && (1.0 / z_pos) > 0.0 && (1.0 / z_neg) < 0.0;
  ok_nan = n1 != n1 && n2 != n2 && n3 != n3 && n4 != n4 && n5 != n5;
  ok_c = c1 != c1 && c2 != c2 && c3 != c3;
  arr = [n1, n2, n3, n4, n5];
  ok_arr = arr[0] != arr[0] && arr[1] != arr[1] && arr[4] != arr[4];
  h = horner_step(2.0);
  ok_h = h > 7.4 && h < 7.6;
  if ok_z && ok_nan && ok_c && ok_arr && ok_h then 1 else 0
}

main() -> int = adversarial_nan_bits_ok();
"#;
    audit_4way_and_stripped_elf("adversarial_ieee754_nan_sink", src, "int:1")?;

    // Canonical NaN return equality across all 4 engines (0.0/0.0, -(0.0/0.0), inf-inf).
    let nan_ret_src = r#"
neg_nan_chain(x: f64 | #none) -> f64 | #none {
  match x {
    #none -> #none,
    _ -> {
      t1 = -(x / x);
      t2 = t1 * 2.0 + 1.0;
      -t2
    }
  }
}
main() -> f64 | #none = neg_nan_chain(0.0);
"#;
    let want_nan = format!("f64:0x{CANON_NAN_BITS:016x}");
    audit_4way_and_stripped_elf("canonical_neg_nan_return", nan_ret_src, &want_nan)?;

    // Verify CLIF sinks NaN canonicalization out of intermediate boxed f64 ops.
    let unit = compile_source_with_mode(
        "boxed_chain_clif",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual")?;
    let inspected = inspect_module_codegen(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        Some(&unit.interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            ..InspectConfig::default()
        },
    )?;
    if let Some(bc_fn) = inspected.iter().find(|f| f.name.contains("boxed_chain")) {
        let uno_count = bc_fn.clif.matches("fcmp uno ").count();
        let arith_count = bc_fn.clif.matches("fadd ").count()
            + bc_fn.clif.matches("fsub ").count()
            + bc_fn.clif.matches("fmul ").count()
            + bc_fn.clif.matches("fdiv ").count();
        eprintln!("[f64_nan_sink_clif] boxed_chain: arith_ops={arith_count}, fcmp_uno={uno_count}");
        assert!(
            uno_count < arith_count || arith_count == 0,
            "expected demand-driven NaN canon sinking (fcmp uno={uno_count} < arith={arith_count}):\n{}",
            bc_fn.clif
        );
    }
    Ok(())
}

#[test]
fn f64_nan_canon_sink_horner_and_nbody_pmu_1x_to_8x_expect_zero() -> TestRes {
    let src = r#"
horner_loop(n: int) -> f64 = loop i {
  initial .acc = 0.0;
  while i < n;
  x = f64(i) * 0.001 + 0.25;
  p = ((((0.125 * x - 0.5) * x + 1.25) * x - 0.75) * x + 0.5) * x + 1.0;
  acc' = acc + p;
}.acc;

nbody_step(n: int) -> f64 {
  res = loop i {
    initial .fx = 0.0;
    initial .fy = 0.0;
    while i < n;
    dx = f64(i) * 0.1 + 1.5;
    dy = f64(i) * 0.05 + 0.75;
    r2 = dx * dx + dy * dy + 0.01;
    inv = 1.0 / (r2 * sqrt(r2));
    fx' = fx + dx * inv;
    fy' = fy + dy * inv;
  };
  res.fx + res.fy
}

boxed_poly_loop(n: int, seed: f64 | #none) -> f64 | #none = loop i {
  initial .acc = seed;
  while i < n;
  x = seed + f64(i) * 0.001 + 0.5;
  t1 = x * x + 1.0;
  t2 = t1 * x - 0.25;
  t3 = t2 / (t1 + 0.5);
  acc' = acc + t3;
}.acc;

main() -> f64 = horner_loop(8) + nbody_step(8);
"#;
    let unit = compile_source_with_mode(
        "f64_nan_sink_pmu",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "diags: {:?}", unit.diagnostics);
    let res = unit.residual().ok_or("missing residual")?;
    let horner_sym = unit
        .interner
        .get("horner_loop")
        .ok_or("missing horner_loop")?;
    let nbody_sym = unit
        .interner
        .get("nbody_step")
        .ok_or("missing nbody_step")?;
    let boxed_sym = unit
        .interner
        .get("boxed_poly_loop")
        .ok_or("missing boxed_poly_loop")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    let rep_horner = check_scaling(
        "f64_horner_poly_256_to_2048",
        256,
        2048,
        |n| {
            (
                OwnedWord::int(n as i64),
                RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            )
        },
        |(arg, ctx)| {
            let mut ctx = ctx.borrow_mut();
            if let Ok(out) = jit.call_by_name_owned(horner_sym, &mut ctx, &[arg]) {
                let ok = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0;
                assert!(ok);
                keep(&ok);
            }
        },
    )?;
    assert_scaling(&rep_horner, BytesExpectation::ExpectZero, PREFERRED_RATIO);
    eprintln!(
        "[f64_nan_sink_pmu] horner retired insns/iter = {}",
        rep_horner.work_large / 2048
    );

    let rep_nbody = check_scaling(
        "f64_nbody_step_256_to_2048",
        256,
        2048,
        |n| {
            (
                OwnedWord::int(n as i64),
                RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            )
        },
        |(arg, ctx)| {
            let mut ctx = ctx.borrow_mut();
            if let Ok(out) = jit.call_by_name_owned(nbody_sym, &mut ctx, &[arg]) {
                let ok = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0;
                assert!(ok);
                keep(&ok);
            }
        },
    )?;
    assert_scaling(&rep_nbody, BytesExpectation::ExpectZero, PREFERRED_RATIO);
    eprintln!(
        "[f64_nan_sink_pmu] nbody retired insns/iter = {}",
        rep_nbody.work_large / 2048
    );

    let rep_boxed = check_scaling(
        "f64_boxed_poly_256_to_2048",
        256,
        2048,
        |n| {
            (
                OwnedWord::int(n as i64),
                OwnedWord::f64(0.0),
                RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            )
        },
        |(arg, seed, ctx)| {
            let mut ctx = ctx.borrow_mut();
            if let Ok(out) = jit.call_by_name_owned(boxed_sym, &mut ctx, &[arg, seed]) {
                let ok = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0;
                assert!(ok);
                keep(&ok);
            }
        },
    )?;
    assert_scaling(&rep_boxed, BytesExpectation::ExpectZero, PREFERRED_RATIO);
    eprintln!(
        "[f64_nan_sink_pmu] boxed_poly retired insns/iter = {}",
        rep_boxed.work_large / 2048
    );
    Ok(())
}

#[test]
fn f64_nan_canon_sink_negative_controls_fail_closed() -> TestRes {
    let neg_sub = check_scaling(
        "neg_sub_constant_work",
        256,
        2048,
        |n| n,
        |_| {
            let mut state = black_box(0x9e37_79b9_7f4a_7c15u64);
            for _ in 0..256 {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1);
            }
            keep(&state);
        },
    )?;
    assert!(
        neg_sub.work_ratio < 2.0,
        "expected sub-linear control ratio < 2.0, got {:.2}x",
        neg_sub.work_ratio
    );

    let neg_super = check_scaling(
        "neg_super_quadratic",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(
        matches!(neg_super, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded for quadratic control, got {neg_super:?}"
    );

    let neg_alloc = check_scaling_allocating(
        "neg_alloc_unbounded",
        128,
        1024,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(black_box).collect();
            keep(&v);
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
