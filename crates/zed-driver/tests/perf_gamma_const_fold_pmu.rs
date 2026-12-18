//! Residual ZIR `Gamma` elimination, `@cryptosafe` preservation, 4-way
//! differential parity (`< 1 MB` stripped AOT ELF, `0` compiler dynamic
//! symbols, `debug_bytes == 0`, `live_objects() == 0` under
//! `ZED_RT_ASSERT_UNIQUE=1`), and Core-0 Hardware-PMU `1x -> 8x` scaling +
//! unoptimized-vs-optimized speedup (`ZED_BENCH_REQUIRE_PMU=1`) + all 3
//! fail-closed negative controls for `gamma_const_fold`.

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
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, SyntaxMode,
    build_aot, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::NodeKind;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_gamma_cf_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn count_gammas(m: &zed_zir::ZirModule) -> usize {
    m.nodes
        .values()
        .filter(|n| matches!(n.kind, NodeKind::Gamma { .. }))
        .count()
}

fn compile_with_level(
    name: &str,
    src: &str,
    level: MiddleEndLevel,
) -> Result<zed_driver::CompiledUnit, Box<dyn Error>> {
    let cfg = CompileConfig {
        middle_end: level,
        ..CompileConfig::default()
    };
    let unit = compile_source_with_mode(name, src, cfg, SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors(), "compile errors in `{name}`");
    Ok(unit)
}

fn compile_jit(
    name: &str,
    src: &str,
    entry: &str,
    level: MiddleEndLevel,
) -> Result<(JitModule, zed_intern::SymId), Box<dyn Error>> {
    let unit = compile_with_level(name, src, level)?;
    let res = unit.residual().ok_or("missing residual")?;
    let fn_sym = unit.interner.get(entry).ok_or("missing entry symbol")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, fn_sym))
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let report =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(report.kernel_canonical, want);
    assert_eq!(report.jit_pre_pe_canonical, want);
    assert_eq!(report.jit_post_pe_canonical, want);
    assert_eq!(report.aot_canonical, want);

    let unit = compile_with_level(name, src, MiddleEndLevel::Release)?;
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
        "[gamma_cf_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[gamma_cf_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x for `{}`",
            br,
            rep.name
        );
    }
}

/// Nested redundant predicates & constant-tag checks inside a hot loop.
const PATH_FOLD_LOOP_SRC: &str = r#"
bench_path_fold(n: int) -> int {
  mode = 2;
  loop i {
    initial .acc = 0;
    while i < n;
    k = i mod 4;
    step = if mode == 2 {
      if k == 0 {
        if k == 0 {
          if mode == 2 { 7 } else { 999 }
        } else {
          888
        }
      } else {
        if k == 0 { 777 } else { 3 }
      }
    } else {
      555
    };
    acc' = acc + step;
  }.acc
}
main() -> int = bench_path_fold(16);
"#;

/// Allocating companion benchmark proving MustAllocate linear scaling.
const ALLOC_COMPANION_SRC: &str = r#"
bench_alloc(n: int) -> int {
  flag = true;
  xs = loop i {
    initial .a: [int] = [];
    while i < n;
    v = if flag { i * 2 + 1 } else { 0 };
    a' = a.push(v);
  }.a;
  xs.len
}
main() -> int = bench_alloc(12);
"#;

/// `@cryptosafe` function must preserve constant-time branches untouched.
const CRYPTOSAFE_SRC: &str = r#"
@cryptosafe
ct_select(x: int) -> int {
  if x > 0 {
    if x > 0 { x + 1 } else { x + 2 }
  } else {
    x
  }
}
main() -> int = ct_select(41);
"#;

#[test]
fn gamma_const_fold_eliminates_residual_gammas_and_4way_parity() -> TestRes {
    let unopt = compile_with_level("gcf_off", PATH_FOLD_LOOP_SRC, MiddleEndLevel::Off)?;
    let mut folded_zir = unopt
        .residual()
        .ok_or("off residual")?
        .residual_module
        .clone();
    let g_off = count_gammas(&folded_zir);
    let fold_rep = zed_opt::fold_gamma_constants_validated(&mut folded_zir);
    let g_after = count_gammas(&folded_zir);
    eprintln!(
        "[gamma_cf_zir] Gamma count: Off={g_off} -> AfterGammaConstFold={g_after} (folded={})",
        fold_rep.gammas_folded
    );
    assert!(
        g_after < g_off && fold_rep.gammas_folded >= 4,
        "expected Gamma count drop: {g_off} -> {g_after} (folded={})",
        fold_rep.gammas_folded
    );

    let ct_off = compile_with_level("gcf_ct_off", CRYPTOSAFE_SRC, MiddleEndLevel::Off)?;
    let mut ct_zir = ct_off
        .residual()
        .ok_or("ct off residual")?
        .residual_module
        .clone();
    let g_ct_before = count_gammas(&ct_zir);
    let ct_rep = zed_opt::fold_gamma_constants_validated(&mut ct_zir);
    let g_ct_after = count_gammas(&ct_zir);
    assert!(
        g_ct_before >= 1 && g_ct_after == g_ct_before && ct_rep.cryptosafe_skipped >= 1,
        "@cryptosafe Gamma must not be folded: {g_ct_before} -> {g_ct_after} (skipped={})",
        ct_rep.cryptosafe_skipped
    );

    audit_4way_and_stripped_elf("gcf_path_fold", PATH_FOLD_LOOP_SRC, "int:64")?;
    audit_4way_and_stripped_elf("gcf_alloc", ALLOC_COMPANION_SRC, "int:12")?;
    audit_4way_and_stripped_elf("gcf_cryptosafe", CRYPTOSAFE_SRC, "int:42")?;
    Ok(())
}

#[test]
fn gamma_const_fold_core0_pmu_speedup_and_negative_controls() -> TestRes {
    // 1. Core-0 PMU 1x -> 8x ExpectZero scaling (Release) + speedup vs Off.
    let (jit_off, sym_off) = compile_jit(
        "pmu_gcf_off",
        PATH_FOLD_LOOP_SRC,
        "bench_path_fold",
        MiddleEndLevel::Off,
    )?;
    let (jit_rel, sym_rel) = compile_jit(
        "pmu_gcf_rel",
        PATH_FOLD_LOOP_SRC,
        "bench_path_fold",
        MiddleEndLevel::Release,
    )?;

    let rep_off = check_scaling(
        "gamma_cf_unopt_off_1024_to_8192",
        1024,
        5,
        |n| {
            (
                RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
                OwnedWord::int(n as i64),
            )
        },
        |(ctx_cell, arg)| {
            let mut ctx = ctx_cell.borrow_mut();
            if let Ok(out) = jit_off.call_by_name_owned(sym_off, &mut ctx, &[arg]) {
                let ok = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0;
                assert!(ok);
                keep(&ok);
            }
        },
    )?;
    let rep_rel = check_scaling(
        "gamma_cf_opt_release_1024_to_8192",
        1024,
        5,
        |n| {
            (
                RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
                OwnedWord::int(n as i64),
            )
        },
        |(ctx_cell, arg)| {
            let mut ctx = ctx_cell.borrow_mut();
            if let Ok(out) = jit_rel.call_by_name_owned(sym_rel, &mut ctx, &[arg]) {
                let ok = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0;
                assert!(ok);
                keep(&ok);
            }
        },
    )?;
    assert_scaling(&rep_rel, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0);
    assert!(
        rep_rel.work_large < rep_off.work_large,
        "expected Release ({}) < Off ({}) retired instructions",
        rep_rel.work_large,
        rep_off.work_large
    );

    // 2. MustAllocate linear scaling on allocating companion.
    let (jit_a, sym_a) = compile_jit(
        "pmu_gcf_alloc",
        ALLOC_COMPANION_SRC,
        "bench_alloc",
        MiddleEndLevel::Release,
    )?;
    let rep_alloc = check_scaling_allocating(
        "gamma_cf_alloc_1024_to_8192",
        1024,
        5,
        |n| {
            (
                RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
                OwnedWord::int(n as i64),
            )
        },
        |(ctx_cell, arg)| {
            let mut ctx = ctx_cell.borrow_mut();
            if let Ok(out) = jit_a.call_by_name_owned(sym_a, &mut ctx, &[arg]) {
                let ok = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0;
                assert!(ok);
                keep(&ok);
            }
        },
    )?;
    assert_scaling(
        &rep_alloc,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        10.5,
    );

    // 3. All 3 fail-closed negative controls (neg_super, neg_alloc, neg_sub with LCG).
    let neg_super = check_scaling(
        "gamma_cf_neg_super_quadratic",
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
            keep(&acc);
        },
    );
    assert!(matches!(
        neg_super,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling_allocating(
        "gamma_cf_neg_alloc_trap",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            keep(&v.len());
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_sub = check_scaling(
        "gamma_cf_neg_sub_lcg",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = (n as u64) | 1;
            for i in 0..256u64 {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(i | 1);
            }
            keep(&black_box(s));
        },
    )?;
    assert!(
        neg_sub
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
    Ok(())
}
