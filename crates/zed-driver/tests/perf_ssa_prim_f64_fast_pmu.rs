//! Strict-IEEE unboxed `f64` arithmetic, branchless `min`/`max`, and fast
//! `int <-> f64` conversions: CLIF quality, 4-way bit-exact IEEE-754 `< 1 MB`
//! stripped ELF parity under `ZED_RT_ASSERT_UNIQUE=1`, and Core-0 Hardware-PMU
//! `1x -> 8x` `ExpectZero` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed
//! negative controls.

#![forbid(unsafe_code)]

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
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_perf_f64_fast_{tag}_{}_{}.elf",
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
        "[perf_f64_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64) {
    eprintln!(
        "[perf_f64_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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

const FP64_HOT_KERNELS_SRC: &str = r#"
fmin_lt(a: f64, b: f64) -> f64 = if a < b then a else b;
fmax_gt(a: f64, b: f64) -> f64 = if a > b then a else b;
fmin_gt(a: f64, b: f64) -> f64 = if b > a then a else b;
fmax_lt(a: f64, b: f64) -> f64 = if b < a then a else b;
fclamp_unit(x: f64) -> f64 {
  a = if x < 0.0 then 0.0 else x;
  if a > 1.0 then 1.0 else a
}

nbody_step_loop(n: int) -> f64 {
  st = loop i {
    initial .x = 1.25;
    initial .y = -0.75;
    initial .vx = 0.05;
    initial .vy = 0.02;
    while i < n;
    d2 = x * x + y * y + 0.01;
    inv = 1.0 / (d2 * sqrt(d2));
    vx' = vx - x * inv * 0.001;
    vy' = vy - y * inv * 0.001;
    x' = x + vx' * 0.001;
    y' = y + vy' * 0.001;
  };
  st.x + st.y
}

spectral_eval_loop(n: int) -> f64 = loop i {
  initial .acc = 0.0;
  while i < n;
  fi = f64(i);
  den = (fi + 1.0) * (fi + 2.0) * 0.5 + fi + 1.0;
  acc' = acc + 1.0 / den;
}.acc;

mandel_iter_loop(n: int) -> int = loop i {
  initial .zr = 0.0;
  initial .zi = 0.0;
  initial .esc = 0;
  while i < n;
  cr = f64(i) * 0.0005 - 0.5;
  ci = f64(i) * 0.00025;
  zr2 = zr * zr;
  zi2 = zi * zi;
  nzr = fclamp_unit(zr2 - zi2 + cr);
  nzi = fclamp_unit(2.0 * zr * zi + ci);
  zr' = nzr;
  zi' = nzi;
  esc' = esc + (int(nzr * 4.0) else #notFinite -> 0) + (int(nzi * 4.0) else #notFinite -> 0);
}.esc;

@cryptosafe
crypto_f64_clamp(x: f64, lo: f64, hi: f64) -> f64 {
  a = if x < lo then lo else x;
  if a > hi then hi else a
}

ieee_edge_ok() -> int {
  pz = 0.0;
  nz = -0.0;
  nan_v = 0.0 / 0.0;
  pinf = 1.0 / 0.0;
  ninf = -1.0 / 0.0;
  sub = 5.0e-324;

  // Signed-zero bit-exact semantics for strict `<` / `>` and `<=`.
  m_nz_pz = fmin_lt(nz, pz);
  m_pz_nz = fmin_lt(pz, nz);
  x_nz_pz = fmax_gt(nz, pz);
  x_pz_nz = fmax_gt(pz, nz);
  le_nz_pz = if nz <= pz then nz else pz;
  c_nz = fclamp_unit(nz);
  ok_z = (1.0 / m_nz_pz) > 0.0
    && (1.0 / m_pz_nz) < 0.0
    && (1.0 / x_nz_pz) > 0.0
    && (1.0 / x_pz_nz) < 0.0
    && (1.0 / le_nz_pz) < 0.0
    && (1.0 / c_nz) < 0.0;

  // NaN, Inf, subnormal, and swapped-operand min/max parity.
  mn1 = fmin_lt(nan_v, 2.5);
  mn2 = fmin_lt(2.5, nan_v);
  mx1 = fmax_gt(nan_v, 2.5);
  mx2 = fmax_gt(2.5, nan_v);
  ok_nan = mn1 == 2.5 && mn2 != mn2 && mx1 == 2.5 && mx2 != mx2
    && fmin_gt(3.0, 1.5) == 1.5 && fmax_lt(3.0, 1.5) == 3.0;
  ok_inf_sub = fmin_lt(pinf, ninf) == ninf
    && fmax_gt(pinf, ninf) == pinf
    && fmin_lt(sub, 0.0) == 0.0
    && fmax_gt(sub, 0.0) == sub;

  // int <-> f64 conversions, trunc fusion, and @cryptosafe clamp.
  ok_conv = int(3.9) == 3 && int(-3.9) == -3 && int(f64(42)) == 42
    && int(trunc(7.75)) == 7 && int(trunc(-7.75)) == -7
    && crypto_f64_clamp(-2.0, -1.0, 1.0) == -1.0
    && crypto_f64_clamp(0.5, -1.0, 1.0) == 0.5;

  if ok_z && ok_nan && ok_inf_sub && ok_conv then 1 else 0
}

main() -> int {
  nb = nbody_step_loop(16);
  sp = spectral_eval_loop(16);
  md = mandel_iter_loop(16);
  ed = ieee_edge_ok();
  if ed == 1 && nb > 0.0 && sp > 1.0 && md >= 0 then 1 else 0
}
"#;

#[test]
fn ssa_prim_f64_fast_4way_ieee_parity_clif_and_stripped_elf() -> TestRes {
    audit_4way_and_stripped_elf("ssa_prim_f64_fast_ieee", FP64_HOT_KERNELS_SRC, "int:1")?;

    let unit = compile_source_with_mode(
        "ssa_prim_f64_fast_clif",
        FP64_HOT_KERNELS_SRC,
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

    let find_clif = |needle: &str| -> Result<&str, Box<dyn Error>> {
        inspected
            .iter()
            .find(|f| f.name.contains(needle))
            .map(|f| f.clif.as_str())
            .ok_or_else(|| format!("missing `{needle}` in CLIF inspection").into())
    };

    // 1. Branchless strict-IEEE min/max canonicalize to `fcmp lt` + `select` (hardware minsd/maxsd).
    for fname in ["fmin_lt", "fmax_gt", "fmin_gt", "fmax_lt", "fclamp_unit"] {
        let clif = find_clif(fname)?;
        assert!(
            clif.contains("fcmp lt") && clif.contains("select "),
            "expected canonical `fcmp lt` + `select` in `{fname}` CLIF:\n{clif}"
        );
        assert!(
            !clif.contains("brif") && !clif.contains("fma"),
            "unexpected branch or FMA in `{fname}` CLIF:\n{clif}"
        );
    }

    // 2. `@cryptosafe` clamp stays strictly branchless IEEE-754 with zero FMA.
    let crypto_clif = find_clif("crypto_f64_clamp")?;
    assert!(
        crypto_clif.contains("fcmp lt")
            && crypto_clif.contains("select ")
            && !crypto_clif.contains("brif")
            && !crypto_clif.contains("fma"),
        "expected branchless strict-IEEE @cryptosafe clamp CLIF:\n{crypto_clif}"
    );

    // 3. Hot FP64 loops emit unboxed hardware FP64 ops with zero boxed prim calls and zero FMA.
    for fname in ["nbody_step_loop", "spectral_eval_loop", "mandel_iter_loop"] {
        let clif = find_clif(fname)?;
        assert!(
            !clif.contains("zed_jit_prim_binary")
                && !clif.contains("zed_jit_cast_to_f64")
                && !clif.contains("fma"),
            "unexpected boxed call or FMA in `{fname}` CLIF:\n{clif}"
        );
    }
    let spec_clif = find_clif("spectral_eval_loop")?;
    assert!(
        spec_clif.contains("fcvt_from_sint.f64") && spec_clif.contains("fdiv"),
        "expected hardware int->f64 and fdiv in spectral_eval_loop CLIF:\n{spec_clif}"
    );
    let mandel_clif = find_clif("mandel_iter_loop")?;
    assert!(
        mandel_clif.contains("fcvt_to_sint_sat.i64") && mandel_clif.contains("cold"),
        "expected hardware fcvt_to_sint_sat and cold slow block in mandel_iter_loop CLIF:\n{mandel_clif}"
    );
    Ok(())
}

#[test]
fn ssa_prim_f64_fast_pmu_1x_to_8x_expect_zero_and_neg_controls() -> TestRes {
    let unit = compile_source_with_mode(
        "ssa_prim_f64_fast_pmu",
        FP64_HOT_KERNELS_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "diags: {:?}", unit.diagnostics);
    let res = unit.residual().ok_or("missing residual")?;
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
    for (fname, label) in [
        ("nbody_step_loop", "f64_fast_nbody_1024_to_8192"),
        ("spectral_eval_loop", "f64_fast_spectral_1024_to_8192"),
        ("mandel_iter_loop", "f64_fast_mandel_conv_1024_to_8192"),
    ] {
        let sym = unit
            .interner
            .get(fname)
            .ok_or_else(|| format!("missing `{fname}`"))?;
        let rep = check_scaling(
            label,
            1024,
            64,
            |n| OwnedWord::int(n as i64),
            |arg| {
                if let Ok(out) = jit.call_by_name_owned(sym, &mut ctx, &[arg]) {
                    let ok = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0;
                    assert!(ok);
                    keep(&ok);
                }
            },
        )?;
        assert_scaling(&rep, BytesExpectation::ExpectZero, PREFERRED_RATIO);
    }

    // Negative control 1: O(n^2) work must fail closed with WorkLimitExceeded.
    let quad = check_scaling(
        "f64_fast_neg_quadratic",
        32,
        16,
        |n| n,
        |&n| {
            let mut acc = 0.0f64;
            for i in 0..n {
                for j in 0..n {
                    acc += black_box(((i ^ j) as f64) * 0.25);
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    // Negative control 2: unexpected heap allocation must fail BytesExpectation::ExpectZero.
    let alloc_rep = check_scaling_allocating(
        "f64_fast_neg_unexpected_alloc",
        64,
        16,
        |n| n,
        |&n| {
            let v: Vec<f64> = (0..n).map(|i| i as f64).collect();
            keep(&v.len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // Negative control 3: zero-alloc loop must fail BytesExpectation::MustAllocate.
    let zero_rep = check_scaling(
        "f64_fast_neg_must_allocate",
        64,
        16,
        |n| n,
        |&n| {
            let mut acc = 0.0f64;
            for i in 0..n {
                acc += black_box(i as f64);
            }
            keep(&acc);
        },
    )?;
    assert!(matches!(
        zero_rep.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
