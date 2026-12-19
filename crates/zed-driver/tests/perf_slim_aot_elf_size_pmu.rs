//! Standalone AOT stripped ELF size reduction & Tier-0 static-syscall slim
//! emission (§6.1):
//! - Tier-0 static-syscall Linux ELF64 (`< 4 KB`, zero `PT_INTERP`, zero
//!   `PT_DYNAMIC`, `debug_bytes == 0`, `0` RPATHs, `0` compiler symbols, `0`
//!   symbols) for pure arithmetic/exit and constant-folded CLI programs.
//! - Non-Tier-0 stripped AOT ELF (`< 1 MB`, `0` debug bytes, `0` RPATHs, `0`
//!   compiler symbols) exercising pruned `libzed_aot_rt.a` and post-leaf-inline
//!   IR tree-shaking with 4-way differential parity (`zed-kernel == Pre-PE JIT
//!   == Post-PE JIT == stripped AOT ELF`) and `live_objects() == 0`.
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`ExpectZero` + `MustAllocate`)
//!   and all 3 fail-closed negative controls (`neg_super`, `neg_sub` with LCG,
//!   and `neg_bytes`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    AotOutputMode, BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES,
    MiddleEndLevel, OracleConfig, PortCaps, build_aot, compile_source_with_mode,
    verify_cli_differential_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const TIER0_MAX_BYTES: usize = 4096;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TmpDir(PathBuf);

impl TmpDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-slim-aot-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct RtFixture {
    n: i64,
    ctx: RefCell<RtContext>,
}

impl RtFixture {
    fn new(n: usize) -> Self {
        Self {
            n: i64::try_from(n).unwrap_or(i64::MAX),
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
        }
    }
}

const SRC_TIER0_PURE_EXIT: &str = "main(m: MainArgs) -> int { 6 * 7 }\n";

const SRC_TIER0_FOLDED_IO: &str = r#"
main(m: MainArgs) -> int {
  x = 6 * 7;
  m.stdout <- "ans=${x}\n";
  m.stderr <- "ok\n";
  7
}
"#;

const SRC_PURE_ARITH: &str = "main() -> int = 6 * 7;\n";

const SRC_LEAF_INLINE_SHAKE: &str = r#"
step_a(x: int) -> int = x + 3;
step_b(x: int) -> int = step_a(x) * 2;
step_c(x: int) -> int = step_b(x) - 1;
unused_heavy(x: int) -> int = (x * 17 + 31) + (x * 7);
bench_leaf_chain(n: int) -> int {
  loop i { initial acc: int = 0; while i < n; acc' = acc + step_c(i mod 16); acc' }
}
main() -> int = bench_leaf_chain(64);
"#;

const SRC_DYNAMIC_CLI_ARGS: &str = r#"
main(m: MainArgs) -> int {
  n = m.args.len;
  m.stdout <- "argc=${n}\n";
  n
}
"#;

const SRC_ALLOC_WORKLOAD: &str = r#"
bench_alloc_loop(n: int) -> int {
  xs = loop i {
    initial arr: [int] = [];
    while i < n;
    arr' = arr.push(i * 3 + 1);
    arr'
  };
  xs.len
}
main() -> int = bench_alloc_loop(32);
"#;

fn elf_has_phdr_type(bytes: &[u8], target_type: u32) -> bool {
    let (Some(phoff_b), Some(phent_b), Some(phnum_b)) = (
        bytes.get(32..40).and_then(|s| <[u8; 8]>::try_from(s).ok()),
        bytes.get(54..56).and_then(|s| <[u8; 2]>::try_from(s).ok()),
        bytes.get(56..58).and_then(|s| <[u8; 2]>::try_from(s).ok()),
    ) else {
        return false;
    };
    if bytes.get(0..4) != Some(b"\x7fELF".as_slice()) {
        return false;
    }
    let phoff = u64::from_le_bytes(phoff_b) as usize;
    let phentsize = u16::from_le_bytes(phent_b) as usize;
    let phnum = u16::from_le_bytes(phnum_b) as usize;
    for i in 0..phnum {
        let off = phoff + i * phentsize;
        if let Some(pt_b) = bytes
            .get(off..off + 4)
            .and_then(|s| <[u8; 4]>::try_from(s).ok())
            && u32::from_le_bytes(pt_b) == target_type
        {
            return true;
        }
    }
    false
}

fn build_cli_exe(src: &str, exe: &Path) -> Result<Vec<u8>, Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "slim_aot_case.zed",
        src,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "compile diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let mut bcfg = BuildConfig::new(exe.to_path_buf());
    bcfg.strip = true;
    bcfg.emit_dwarf = false;
    bcfg.output_mode = AotOutputMode::PrintResult;
    bcfg.port_caps = PortCaps {
        stdout: true,
        stderr: true,
        ..PortCaps::default()
    };
    let _built = build_aot(&unit, &bcfg)?;
    Ok(fs::read(exe)?)
}

fn assert_tier0_static_elf(tag: &str, bytes: &[u8]) -> TestRes {
    assert!(
        bytes.len() < TIER0_MAX_BYTES,
        "[{tag}] Tier-0 static ELF {} B >= {TIER0_MAX_BYTES} B",
        bytes.len()
    );
    assert!(
        !elf_has_phdr_type(bytes, 3),
        "[{tag}] Tier-0 static ELF must not have PT_INTERP"
    );
    assert!(
        !elf_has_phdr_type(bytes, 2),
        "[{tag}] Tier-0 static ELF must not have PT_DYNAMIC"
    );
    let summary = check_standalone_elf(
        bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(TIER0_MAX_BYTES as u64),
    )?;
    assert_eq!(summary.debug_bytes, 0, "[{tag}] expected 0 debug bytes");
    assert_eq!(summary.symbol_count, 0, "[{tag}] expected 0 symbols");
    eprintln!(
        "[slim_aot_elf_pmu] Tier-0 {tag}: {} B (< 4 KB, 0 PT_INTERP, 0 PT_DYNAMIC, 0 debug, 0 syms)",
        bytes.len()
    );
    Ok(())
}

fn compile_jit(
    tag: &str,
    src: &str,
    level: MiddleEndLevel,
) -> Result<(zed_driver::CompiledUnit, JitModule), Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::at(level), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    Ok((unit, jit))
}

fn assert_4way_oracle(tag: &str, src: &str, expected: i64) -> TestRes {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"), "[{tag}]");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    eprintln!(
        "[slim_aot_elf_pmu] 4-way {tag}: {} ({} B stripped AOT ELF)",
        rep.aot_canonical, rep.aot_size_bytes
    );
    let (unit, jit) = compile_jit(tag, src, MiddleEndLevel::Release)?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    let val = out.as_ref(&ctx.heap)?.as_word().as_int();
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] RC leak in JIT");
    assert_eq!(val, Some(expected), "[{tag}] JIT value mismatch");
    Ok(())
}

fn assert_pmu_report(r: &ScalingReport, bytes: BytesExpectation, work_cap: f64) -> TestRes {
    eprintln!(
        "[slim_aot_elf_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        r.name,
        r.metric,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(r.metric, WorkMetric::RetiredInstructions);
    }
    assert!(
        r.work_ratio <= work_cap,
        "{} work_ratio {:.2}x > {:.2}x",
        r.name,
        r.work_ratio,
        work_cap
    );
    r.assert_bytes(bytes)?;
    Ok(())
}

fn run_jit_pmu_scaling(
    tag: &str,
    src: &str,
    fn_name: &str,
    small_n: usize,
) -> Result<ScalingReport, Box<dyn Error>> {
    let (unit, jit) = compile_jit(tag, src, MiddleEndLevel::Release)?;
    let sym = unit.interner.get(fn_name).ok_or("missing target symbol")?;
    Ok(check_scaling(tag, small_n, 5, RtFixture::new, |fx| {
        let mut ctx = fx.ctx.borrow_mut();
        let arg = OwnedWord::int(fx.n);
        let Ok(out) = jit.call_by_name_owned(sym, &mut ctx, &[&arg]) else {
            assert_eq!(0usize, 1usize, "{tag}: JIT call failed");
            return 0;
        };
        let v = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(-1);
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0, "{tag}: RC leak");
        black_box(v.cast_unsigned())
    })?)
}

#[test]
fn tier0_static_syscall_elf_under_4kb_and_4way_parity() -> TestRes {
    let tmp = TmpDir::new("tier0")?;

    let exit_exe = tmp.0.join("pure_exit");
    let exit_bytes = build_cli_exe(SRC_TIER0_PURE_EXIT, &exit_exe)?;
    assert_tier0_static_elf("pure_arith_exit", &exit_bytes)?;
    let exit_out = Command::new(&exit_exe).output()?;
    assert_eq!(exit_out.status.code(), Some(42));
    assert!(exit_out.stdout.is_empty());
    assert!(exit_out.stderr.is_empty());
    let exit_rep = verify_cli_differential_with_mode(
        "tier0_pure_exit",
        SRC_TIER0_PURE_EXIT,
        &["./pure_exit"],
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(exit_rep.exit_code, 42);

    let io_exe = tmp.0.join("folded_io");
    let io_bytes = build_cli_exe(SRC_TIER0_FOLDED_IO, &io_exe)?;
    assert_tier0_static_elf("folded_io_exit", &io_bytes)?;
    let io_out = Command::new(&io_exe).output()?;
    assert_eq!(io_out.status.code(), Some(7));
    assert_eq!(io_out.stdout, b"ans=42\n");
    assert_eq!(io_out.stderr, b"ok\n");
    let io_rep = verify_cli_differential_with_mode(
        "tier0_folded_io",
        SRC_TIER0_FOLDED_IO,
        &["./folded_io"],
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(io_rep.exit_code, 7);
    assert_eq!(io_rep.aot_stdout, b"ans=42\n");
    assert_eq!(io_rep.aot_stderr, b"ok\n");
    Ok(())
}

#[test]
fn dynamic_stripped_aot_elf_size_hygiene_and_4way_parity() -> TestRes {
    assert_4way_oracle("pure_arith", SRC_PURE_ARITH, 42)?;
    assert_4way_oracle("leaf_inline_shake", SRC_LEAF_INLINE_SHAKE, 1280)?;
    assert_4way_oracle("alloc_workload", SRC_ALLOC_WORKLOAD, 32)?;

    let tmp = TmpDir::new("dyn_cli")?;
    let dyn_exe = tmp.0.join("dyn_cli");
    let dyn_bytes = build_cli_exe(SRC_DYNAMIC_CLI_ARGS, &dyn_exe)?;
    let summary = check_standalone_elf(
        &dyn_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(summary.debug_bytes, 0, "dynamic AOT ELF has debug bytes");
    eprintln!(
        "[slim_aot_elf_pmu] dynamic_cli_args: {} B (< 1 MB, 0 debug, 0 RPATH, 0 compiler syms)",
        dyn_bytes.len()
    );
    let dyn_out = Command::new(&dyn_exe).args(["alpha", "beta"]).output()?;
    assert_eq!(dyn_out.status.code(), Some(3));
    assert_eq!(dyn_out.stdout, b"argc=3\n");
    let dyn_rep = verify_cli_differential_with_mode(
        "dyn_cli_args",
        SRC_DYNAMIC_CLI_ARGS,
        &["./dyn_cli", "alpha", "beta"],
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(dyn_rep.exit_code, 3);
    assert_eq!(dyn_rep.aot_stdout, b"argc=3\n");
    Ok(())
}

#[test]
fn pmu_slim_aot_workloads_1x_to_8x_scaling() -> TestRes {
    let zero_rep = run_jit_pmu_scaling(
        "leaf_inline_shake_0B_1k_to_8k",
        SRC_LEAF_INLINE_SHAKE,
        "bench_leaf_chain",
        1_000,
    )?;
    zero_rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_pmu_report(&zero_rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;

    let alloc_rep = run_jit_pmu_scaling(
        "alloc_workload_256_to_2048",
        SRC_ALLOC_WORKLOAD,
        "bench_alloc_loop",
        256,
    )?;
    alloc_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.5 })?;
    assert_pmu_report(&alloc_rep, BytesExpectation::MustAllocate, LINEAR_WORK_CAP)?;
    Ok(())
}

#[test]
fn pmu_slim_aot_fail_closed_negative_controls() -> TestRes {
    // 1. neg_super: O(n^2) must be rejected by WorkLimitExceeded.
    let neg_super = check_scaling(
        "neg_super_quadratic_256_to_2048",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            acc
        },
    );
    match neg_super {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[slim_aot_elf_pmu] neg_super: rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    // 2. neg_sub: constant-iteration LCG (non-foldable by LLVM) must fail Linear.
    let neg_sub_rep = check_scaling(
        "neg_sub_lcg_const_1k_to_8k",
        1_000,
        3,
        |n| n,
        |&_n| {
            let mut s = black_box(0x9e37_79b9_7f4a_7c15u64);
            for i in 0..1_000usize {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s)
        },
    )?;
    match neg_sub_rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }) {
        Err(BenchError::WorkBelowMinimum { work_ratio, .. }) => {
            eprintln!("[slim_aot_elf_pmu] neg_sub: rejected at {work_ratio:.2}x");
            assert!(work_ratio < 2.0);
        }
        other => return Err(format!("expected WorkBelowMinimum, got {other:?}").into()),
    }

    // 3. neg_bytes: unexpected allocation under ExpectZero must fail.
    let neg_bytes_rep = check_scaling(
        "neg_bytes_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    match neg_bytes_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {
            eprintln!("[slim_aot_elf_pmu] neg_bytes: rejected unexpected allocation");
        }
        other => return Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
    Ok(())
}
