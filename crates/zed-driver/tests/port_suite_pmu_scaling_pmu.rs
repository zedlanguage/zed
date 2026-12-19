//! Hardware-PMU `1x -> 8x` scaling, fail-closed negative controls, and 4-way `< 1 MB` ELF parity
//! verification harness for the pure-Zed `port(Pmu)` suite (`zed/tests/port_rust_suites/pmu_scaling/`).
//!
//! Verifies:
//! 1. Hygiene, `<= 500` LOC, `<= 110` cols, zero `.filter(`, `CanonFmt(DotAssign)` 0-drift, and
//!    manifest capability isolation (`port(Pmu)` granted only to the live harnesses).
//! 2. 4-way differential parity (`zed-kernel` == Pre-PE JIT == Post-PE JIT == stripped `< 1 MB`
//!    AOT ELF, `0` compiler symbols, `0` RPATHs, `live_objects() == 0`, `unique_poison_trips() == 0`)
//!    on the pure modules (`verdict_engine.zed` and `workloads.zed`).
//! 3. Live hardware-PMU execution of `live_scaling_harness.zed` (`int:9`) and
//!    `live_negative_controls.zed` (`int:6`) across Pre-PE JIT, Post-PE JIT, and stripped `< 1 MB`
//!    AOT ELF with `0` leaked RC objects, `0` unique poison trips, `0` leaked PMU handles, `0` FD
//!    leaks, plus fail-closed `PortCaps::deny_all()` denial (`int:-1`).
//! 4. Direct `zed-benchkit` `1x -> 8x` hardware-PMU scaling (`O(1)`, `O(log n)`, `O(n)` zero-alloc,
//!    `O(n)` `MustAllocate`, `O(n log n)`) and fail-closed `BenchError` negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, black_box,
    check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, compile_source_with_mode, compile_workspace_file,
    derive_workspace_runtime_policy, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{OwnedWord, PortCaps, RtContext, StdPortHost};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_port_pmu_scaling_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[cfg(target_os = "linux")]
fn open_fd_count() -> Result<usize, Box<dyn Error>> {
    Ok(fs::read_dir("/proc/self/fd")?.count())
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn suite_root() -> PathBuf {
    repo_root().join("zed/tests/port_rust_suites/pmu_scaling")
}

fn check_elf_hygiene(elf_bytes: &[u8], size_bytes: u64, label: &str) -> BenchRes {
    assert!(
        size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{label}] stripped AOT ELF {size_bytes} B >= 1 MB"
    );
    let info = inspect_elf64(elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !low.contains(bad),
                "[{label}] compiler symbol `{sym}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(
        extract_elf_rpaths(elf_bytes)?.is_empty(),
        "[{label}] unexpected RPATH in stripped AOT ELF"
    );
    Ok(())
}

struct JitWorkload {
    jit: JitModule,
    fid: zed_zir::FuncId,
}

impl JitWorkload {
    fn compile(file: &Path, fn_name: &str) -> Result<Self, Box<dyn Error>> {
        let src = fs::read_to_string(file)?;
        let unit = compile_source_with_mode(
            &file.display().to_string(),
            &src,
            CompileConfig {
                middle_end: MiddleEndLevel::Release,
                ..CompileConfig::default()
            },
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !unit.has_errors(),
            "{}: compile errors:\n{}",
            file.display(),
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
            },
        )?;
        let sym = unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing `{fn_name}` in {}", file.display()))?;
        let fid = jit
            .func_by_name(sym)
            .ok_or_else(|| format!("compiled module missing `{fn_name}`"))?;
        Ok(Self { jit, fid })
    }

    fn run_once(&self, mut rt: RtContext, n: i64) -> (RtContext, i64) {
        let arg = OwnedWord::int(black_box(n));
        let Ok(out) = self.jit.call_func_owned(self.fid, &mut rt, &[&arg]) else {
            return (rt, -1);
        };
        let val = out.as_int().unwrap_or(-1);
        let _ = rt.heap.release(out);
        assert_eq!(rt.heap.live_objects(), 0, "JIT call leaked RC objects");
        assert_eq!(
            rt.heap.unique_poison_trips(),
            0,
            "JIT call tripped unique-ownership poison"
        );
        (rt, black_box(val))
    }
}

#[test]
fn port_pmu_scaling_static_hygiene_and_manifest_isolation() -> BenchRes {
    let files = [
        "verdict_engine.zed",
        "workloads.zed",
        "live_scaling_harness.zed",
        "live_negative_controls.zed",
    ];
    for name in files {
        let path = suite_root().join(name);
        let src = fs::read_to_string(&path)?;
        let lines = src.lines().count();
        assert!(lines <= 500, "{name}: {lines} LOC > 500");
        assert!(!src.contains(".filter("), "{name}: forbidden `.filter(`");
        for (idx, line) in src.lines().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "{name}:{}: line length {} > 110",
                idx + 1,
                line.chars().count()
            );
        }
    }
    for (file, expect_pmu) in [
        ("verdict_engine.zed", false),
        ("workloads.zed", false),
        ("live_scaling_harness.zed", true),
        ("live_negative_controls.zed", true),
    ] {
        let cw = compile_workspace_file(
            &suite_root().join(file),
            PackageConfig {
                syntax_mode: SyntaxMode::DotAssign,
                middle_end: MiddleEndLevel::Release,
                ..PackageConfig::default()
            },
        )?;
        assert!(
            !cw.has_errors(),
            "{file}:\n{}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
        let policy = derive_workspace_runtime_policy(&cw);
        assert!(policy.from_manifest, "{file}: expected zed.manifest");
        assert_eq!(
            policy.port_caps.pmu, expect_pmu,
            "{file}: unexpected port(Pmu) grant"
        );
    }
    Ok(())
}

#[test]
fn port_pmu_scaling_pure_modules_4way_differential_parity() -> BenchRes {
    let oracle_cfg = OracleConfig {
        middle_end: MiddleEndLevel::Release,
        opt_level: OptLevel::Speed,
        ..OracleConfig::default()
    };
    for (file, expected) in [("verdict_engine.zed", "int:3"), ("workloads.zed", "int:1")] {
        let src = fs::read_to_string(suite_root().join(file))?;
        let rep = verify_differential_with_mode(file, &src, &oracle_cfg, SyntaxMode::DotAssign)?;
        assert_eq!(rep.kernel_canonical, expected, "{file}: kernel mismatch");
        assert_eq!(rep.jit_pre_pe_canonical, rep.kernel_canonical);
        assert_eq!(rep.jit_post_pe_canonical, rep.kernel_canonical);
        assert_eq!(rep.aot_canonical, rep.kernel_canonical);
        assert!(
            rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
            "{file}: AOT {} B >= 1 MB",
            rep.aot_size_bytes
        );
    }
    Ok(())
}

#[cfg(target_os = "linux")]
fn verify_live_port_pmu_file(file: &str, expected_int: i64) -> BenchRes {
    let entry = suite_root().join(file);
    let cw = compile_workspace_file(
        &entry,
        PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            middle_end: MiddleEndLevel::Release,
            ..PackageConfig::default()
        },
    )?;
    assert!(
        !cw.has_errors(),
        "{file}:\n{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    let unit = cw.require_compiled()?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
    let res = unit.residual().ok_or("missing residual ZIR")?;

    let fds_before = open_fd_count()?;
    for (stage, zir_mod, rc_plan) in [
        ("pre_pe", &elab.module, &elab.rc_plan),
        ("post_pe", &res.residual_module, &res.residual_rc_plan),
    ] {
        let jit = JitModule::compile(
            zir_mod,
            rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
            },
        )?;
        // Fail-closed capability denial check under PortCaps::deny_all().
        let mut denied_rt =
            RtContext::default().with_ports(Box::new(StdPortHost::new(PortCaps::deny_all())));
        let denied_out = jit.call_by_name_owned(main_sym, &mut denied_rt, &[])?;
        assert_eq!(
            denied_out.as_int(),
            Some(-1),
            "[{file}/{stage}] deny_all must fail closed with -1"
        );
        let _ = denied_rt.heap.release(denied_out);
        assert_eq!(denied_rt.heap.live_objects(), 0);
        assert_eq!(denied_rt.heap.unique_poison_trips(), 0);
        assert_eq!(denied_rt.pmu.open_count(), 0);

        // Live hardware PMU run with port(Pmu) granted.
        let caps = PortCaps::deny_all().with_pmu(true);
        let mut rt = RtContext::default().with_ports(Box::new(StdPortHost::new(caps)));
        let out = jit.call_by_name_owned(main_sym, &mut rt, &[])?;
        assert_eq!(
            out.as_int(),
            Some(expected_int),
            "[{file}/{stage}] expected int:{expected_int}, got {out:?}"
        );
        let _ = rt.heap.release(out);
        assert_eq!(rt.heap.live_objects(), 0, "[{file}/{stage}] RC leak");
        assert_eq!(
            rt.heap.unique_poison_trips(),
            0,
            "[{file}/{stage}] unique poison trip"
        );
        assert_eq!(rt.pmu.open_count(), 0, "[{file}/{stage}] PMU handle leak");
    }
    assert_eq!(fds_before, open_fd_count()?, "[{file}] FD leak after JIT");

    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            port_caps: PortCaps::deny_all().with_pmu(true),
            ..AotConfig::default()
        },
    )?;
    let tmp = TempDirGuard::new("aot_pmu")?;
    let exe_path = tmp.0.join(file.trim_end_matches(".zed"));
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    let elf_bytes = fs::read(&linked.path)?;
    check_elf_hygiene(&elf_bytes, linked.size_bytes, file)?;

    let run_out = Command::new(&linked.path).output()?;
    assert!(
        run_out.status.success(),
        "[{file}] AOT exit {:?}, stderr: {}",
        run_out.status,
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(
        String::from_utf8(run_out.stdout)?.trim(),
        format!("int:{expected_int}"),
        "[{file}] AOT output mismatch"
    );
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
fn port_pmu_scaling_live_harnesses_jit_and_stripped_aot_elf() -> BenchRes {
    verify_live_port_pmu_file("live_scaling_harness.zed", 9)?;
    verify_live_port_pmu_file("live_negative_controls.zed", 6)?;
    Ok(())
}

#[test]
fn zed_benchkit_1x_to_8x_positive_and_negative_controls() -> BenchRes {
    let wf = suite_root().join("workloads.zed");

    let o1 = JitWorkload::compile(&wf, "work_o1_const_hash")?;
    let rep_o1 = check_scaling_fresh(
        "port_pmu_o1_hash",
        64,
        5,
        |n| (RtContext::default(), n as i64),
        |(rt, n)| o1.run_once(rt, n),
    )?;
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    let ologn = JitWorkload::compile(&wf, "work_ologn_pow_mod")?;
    let rep_ologn = check_scaling_fresh(
        "port_pmu_ologn_pow",
        1024,
        5,
        |n| (RtContext::default(), n as i64),
        |(rt, n)| ologn.run_once(rt, n),
    )?;
    rep_ologn.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    rep_ologn.assert_bytes(BytesExpectation::ExpectZero)?;

    let lin_zero = JitWorkload::compile(&wf, "work_linear_zero_lcg")?;
    let rep_lz = check_scaling_fresh(
        "port_pmu_linear_zero",
        64,
        5,
        |n| (RtContext::default(), n as i64),
        |(rt, n)| lin_zero.run_once(rt, n),
    )?;
    rep_lz.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep_lz.work_ratio <= 9.0,
        "linear zero {:.2}x > 9.0x",
        rep_lz.work_ratio
    );
    rep_lz.assert_bytes(BytesExpectation::ExpectZero)?;

    let lin_alloc = JitWorkload::compile(&wf, "work_linear_alloc_push")?;
    let rep_la = check_scaling_fresh(
        "port_pmu_linear_alloc",
        512,
        5,
        |n| (RtContext::default(), n as i64),
        |(rt, n)| lin_alloc.run_once(rt, n),
    )?;
    rep_la.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep_la.work_ratio <= 9.0,
        "linear alloc {:.2}x > 9.0x",
        rep_la.work_ratio
    );
    rep_la.assert_bytes(BytesExpectation::MustAllocate)?;

    let nlogn = JitWorkload::compile(&wf, "work_nlogn_zero_bit_scan")?;
    let rep_nl = check_scaling_fresh(
        "port_pmu_nlogn_zero",
        1024,
        5,
        |n| (RtContext::default(), n as i64),
        |(rt, n)| nlogn.run_once(rt, n),
    )?;
    rep_nl.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep_nl.work_ratio < 10.5,
        "nlogn zero {:.2}x >= 10.5x",
        rep_nl.work_ratio
    );
    rep_nl.assert_bytes(BytesExpectation::ExpectZero)?;

    // Fail-closed negative controls proving every check can fail.
    let quad = JitWorkload::compile(&wf, "neg_quadratic_zero")?;
    let quad_res = check_scaling_fresh(
        "port_pmu_neg_quadratic",
        32,
        3,
        |n| (RtContext::default(), n as i64),
        |(rt, n)| quad.run_once(rt, n),
    );
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    assert!(matches!(
        rep_lz.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    assert!(matches!(
        rep_lz.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    assert!(matches!(
        rep_la.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        rep_lz.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));

    let quad_alloc = JitWorkload::compile(&wf, "neg_quadratic_alloc")?;
    let quad_alloc_res = check_scaling_fresh(
        "port_pmu_neg_quadratic_alloc",
        16,
        3,
        |n| (RtContext::default(), n as i64),
        |(rt, n)| quad_alloc.run_once(rt, n),
    );
    assert!(matches!(
        quad_alloc_res,
        Err(BenchError::BytesLimitExceeded { .. } | BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}
