//! §9.5 Tiny-Binary Sprint Phase 2 — Standalone AOT ELF section/symbol footprint
//! analyzer & linker GC hardening (`tiny_elf_gc`):
//! - Linker GC flag hardening (`-Wl,--gc-sections`, `--as-needed`, `--strip-all`,
//!   `--icf=safe`, `--no-eh-frame-hdr`, zero `-rpath`/`-rdynamic`).
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped
//!   AOT ELF < 1 MB`, `ZED_RT_ASSERT_UNIQUE=1`, `live_objects() == 0`) with strict
//!   per-tier `TinyElfBudget` verification across Tier-0 scalar hello-world,
//!   arithmetic loop, dynamic CLI, and collection programs.
//! - Core-0 Hardware-PMU `1x -> 8x` scaling for `audit_tiny_elf_with_expected`
//!   plus runtime execution (`ExpectZero` + `MustAllocate`), and all 3 fail-closed
//!   negative controls (`neg_super`, `neg_sub` with LCG, `neg_alloc`).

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
use zed_codegen::tiny_elf_gc::{
    BinaryTier, LinkerGcProfile, TinyElfBudget, audit_linker_flags, audit_tiny_elf,
    audit_tiny_elf_with_expected, optimize_linker_flags, verify_tiny_elf_budget,
};
use zed_codegen::{JitConfig, JitModule, LinkerKind, OptLevel};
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
        let dir = std::env::temp_dir().join(format!(
            "zed-tiny-elf-gc-{tag}-{}-{seq}",
            std::process::id()
        ));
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

const SRC_SCALAR_HELLO: &str = "main(m: MainArgs) {\n  m.stdout <- \"Hello, Zed!\\n\";\n}\n";

const SRC_ARITH_LOOP: &str = r#"
bench_arith_loop(n: int) -> int {
  loop i { initial acc: int = 0; while i < n; acc' = acc + (i * 3 + 1); acc' }
}
main() -> int = bench_arith_loop(100);
"#;

const SRC_COLL_PROG: &str = r#"
bench_coll_loop(n: int) -> int {
  xs = loop i { initial arr: [int] = []; while i < n; arr' = arr.push(i * 2 + 1); arr' };
  xs.len
}
main() -> int = bench_coll_loop(32);
"#;

const SRC_DYN_CLI: &str = r#"
main(m: MainArgs) -> int {
  n = m.args.len;
  m.stdout <- "n=${n}\n";
  n
}
"#;

fn build_stripped_exe(src: &str, exe: &Path) -> Result<Vec<u8>, Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "tiny_elf_gc_case.zed",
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

fn compile_jit(
    tag: &str,
    src: &str,
) -> Result<(zed_driver::CompiledUnit, JitModule), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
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

fn assert_4way_and_budget(
    tag: &str,
    src: &str,
    expected: i64,
    tier: BinaryTier,
    tmp: &TmpDir,
) -> TestRes {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"), "[{tag}]");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let exe = tmp.0.join(tag);
    let bytes = build_stripped_exe(src, &exe)?;
    let budget = TinyElfBudget::for_tier(tier);
    let audit = verify_tiny_elf_budget(&bytes, budget, None)?;
    assert!(
        audit.is_clean_standalone(),
        "[{tag}] unclean ELF: {audit:?}"
    );
    eprintln!(
        "[tiny_elf_gc_pmu] {tag}: total={} B (.text={} B .rodata={} B .data={} B .eh_frame={} B .strtab={} B)",
        audit.total_bytes,
        audit.sections.text_bytes,
        audit.sections.rodata_bytes,
        audit.sections.data_bytes,
        audit.sections.eh_frame_bytes,
        audit.sections.strtab_bytes,
    );

    let (unit, jit) = compile_jit(tag, src)?;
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
        "[tiny_elf_gc_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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

fn run_jit_pmu(
    tag: &str,
    src: &str,
    fn_name: &str,
    small_n: usize,
) -> Result<ScalingReport, Box<dyn Error>> {
    let (unit, jit) = compile_jit(tag, src)?;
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
fn linker_gc_flags_hardening_and_tier_budgets() -> TestRes {
    for kind in [LinkerKind::Lld, LinkerKind::SystemDriver] {
        let prof = LinkerGcProfile::hardened(kind);
        let flags = optimize_linker_flags(&prof);
        let refs: Vec<&str> = flags.iter().map(String::as_str).collect();
        let audit = audit_linker_flags(&refs, kind, true);
        assert!(
            audit.is_hardened(),
            "linker {kind:?} audit failed: {audit:?}"
        );
    }
    let bad = audit_linker_flags(&["-Wl,-rpath,/tmp", "-rdynamic"], LinkerKind::Lld, true);
    assert!(!bad.is_hardened());
    assert_eq!(bad.forbidden_found.len(), 2);

    let tmp = TmpDir::new("tiers")?;
    let hello_exe = tmp.0.join("scalar_hello");
    let hello_bytes = build_stripped_exe(SRC_SCALAR_HELLO, &hello_exe)?;
    let hello_rep = verify_tiny_elf_budget(
        &hello_bytes,
        TinyElfBudget::for_tier(BinaryTier::Tier0StaticSyscall),
        Some(&[]),
    )?;
    assert!(!hello_rep.has_pt_interp && !hello_rep.has_pt_dynamic);
    let hello_out = Command::new(&hello_exe).output()?;
    assert_eq!(hello_out.status.code(), Some(0));
    assert_eq!(hello_out.stdout, b"Hello, Zed!\n");
    let cli_rep = verify_cli_differential_with_mode(
        "scalar_hello_cli",
        SRC_SCALAR_HELLO,
        &["./scalar_hello"],
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(cli_rep.aot_stdout, b"Hello, Zed!\n");

    assert_4way_and_budget(
        "arith_loop",
        SRC_ARITH_LOOP,
        14_950,
        BinaryTier::ArithmeticLoop,
        &tmp,
    )?;
    assert_4way_and_budget(
        "coll_prog",
        SRC_COLL_PROG,
        32,
        BinaryTier::CollectionProgram,
        &tmp,
    )?;

    let dyn_exe = tmp.0.join("dyn_cli");
    let dyn_bytes = build_stripped_exe(SRC_DYN_CLI, &dyn_exe)?;
    let dyn_rep = verify_tiny_elf_budget(
        &dyn_bytes,
        TinyElfBudget::for_tier(BinaryTier::ScalarHelloWorld),
        None,
    )?;
    assert!(dyn_rep.is_clean_standalone());
    let dyn_cli_rep = verify_cli_differential_with_mode(
        "dyn_cli_4way",
        SRC_DYN_CLI,
        &["./dyn_cli", "a", "b"],
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(dyn_cli_rep.exit_code, 3);
    assert_eq!(dyn_cli_rep.aot_stdout, b"n=3\n");
    Ok(())
}

#[test]
fn pmu_tiny_elf_audit_and_runtime_1x_to_8x_scaling() -> TestRes {
    // 1. ELF64 footprint auditor scaling over 1x -> 8x repeated audits of a real stripped ELF.
    let tmp = TmpDir::new("pmu_elf")?;
    let exe = tmp.0.join("arith_pmu");
    let elf_bytes = build_stripped_exe(SRC_ARITH_LOOP, &exe)?;
    let audit_rep = check_scaling(
        "tiny_elf_audit_16_to_128",
        16,
        5,
        |n| (n, elf_bytes.clone()),
        |(n, bytes)| {
            let mut total = 0u64;
            for _ in 0..*n {
                if let Ok(r) = audit_tiny_elf(bytes) {
                    total = total.wrapping_add(r.total_bytes ^ r.sections.text_bytes);
                }
            }
            black_box(total)
        },
    )?;
    audit_rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_pmu_report(&audit_rep, BytesExpectation::MustAllocate, LINEAR_WORK_CAP)?;

    // 2. Pure arithmetic loop JIT execution (0 -> 0 B heap).
    let arith_rep = run_jit_pmu(
        "arith_loop_0B_1k_to_8k",
        SRC_ARITH_LOOP,
        "bench_arith_loop",
        1_000,
    )?;
    arith_rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_pmu_report(&arith_rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;

    // 3. Collection push loop JIT execution (MustAllocate).
    let coll_rep = run_jit_pmu(
        "coll_loop_alloc_256_to_2048",
        SRC_COLL_PROG,
        "bench_coll_loop",
        256,
    )?;
    coll_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.5 })?;
    assert_pmu_report(&coll_rep, BytesExpectation::MustAllocate, LINEAR_WORK_CAP)?;
    let _ = audit_tiny_elf_with_expected(&elf_bytes, Some(&[]));
    Ok(())
}

#[test]
fn pmu_tiny_elf_gc_fail_closed_negative_controls() -> TestRes {
    // 1. neg_super: O(n^2) rejected by WorkLimitExceeded.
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
            eprintln!("[tiny_elf_gc_pmu] neg_super rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    // 2. neg_sub: non-foldable constant-iteration LCG rejected by WorkBelowMinimum.
    let neg_sub = check_scaling(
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
    match neg_sub.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }) {
        Err(BenchError::WorkBelowMinimum { work_ratio, .. }) => {
            eprintln!("[tiny_elf_gc_pmu] neg_sub rejected at {work_ratio:.2}x");
            assert!(work_ratio < 2.0);
        }
        other => return Err(format!("expected WorkBelowMinimum, got {other:?}").into()),
    }

    // 3. neg_alloc: unexpected allocation under ExpectZero rejected by UnexpectedAllocation.
    let neg_alloc = check_scaling(
        "neg_alloc_unexpected_vec",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    match neg_alloc.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {
            eprintln!("[tiny_elf_gc_pmu] neg_alloc rejected");
        }
        other => return Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
    Ok(())
}
