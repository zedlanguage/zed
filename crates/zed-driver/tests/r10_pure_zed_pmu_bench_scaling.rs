//! Hardware-PMU `1x -> 8x` scaling verification harness for `zed/tests/bench_pmu/`:
//!
//! 1. Executes every positive benchmark suite (`scaling_core.zed`,
//!    `scaling_collections.zed`, `scaling_subsystems.zed`) through `zedc bench
//!    --require-pmu --json`, asserting `RetiredInstructions` (`pmu_instructions`),
//!    `0` failures, `<= 9.0x` preferred / `< 10.5x` hard cap / `<= 1.5x` `O(1)` /
//!    `<= 2.0x` `O(log n)`, and `live_objects() == 0`.
//! 2. Parses every `expect-bench-fail:` negative control from
//!    `zed/tests/bench_pmu/negative_controls.zed` and verifies each fails closed
//!    with its exact expected failure reason (`WorkLimitExceeded`,
//!    `SublinearLimitExceeded`, `UnexpectedAllocation`, `UnexpectedZeroBytes`,
//!    `BytesLimitExceeded`) under real hardware PMU (`--require-pmu`).
//! 3. Compiles and executes the manifest-granted `port(Pmu)` harness
//!    (`zed/tests/bench_pmu/port_harness/pmu_scaling.zed`) across Pre-PE JIT,
//!    Post-PE JIT, and stripped `< 1 MB` AOT ELF (`0` compiler symbols, `0` RPATHs,
//!    `live_objects() == 0`, `0` leaked PMU handles or FDs).
//! 4. Directly runs `zed-benchkit` `1x -> 8x` scaling checks with `black_box`,
//!    `BytesExpectation::{ExpectZero, MustAllocate}`, and explicit `BenchError`
//!    negative controls (`WorkLimitExceeded` and `UnexpectedAllocation`).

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
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, PackageConfig, SyntaxMode,
    compile_source_with_mode, compile_workspace_file, derive_workspace_runtime_policy,
    inspect_elf64,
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
            "zed_r10_pmu_bench_{tag}_{}_{}",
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

fn bench_pmu_root() -> PathBuf {
    repo_root().join("zed/tests/bench_pmu")
}

fn locate_or_build_zedc() -> Result<PathBuf, Box<dyn Error>> {
    if let Ok(p) = std::env::var("CARGO_BIN_EXE_zedc") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Ok(pb);
        }
    }
    let exe = std::env::current_exe()?;
    for anc in exe.ancestors().skip(1) {
        let cand = anc.join("zedc");
        if cand.is_file() {
            return Ok(cand);
        }
    }
    let mut profile_dir = None;
    let mut profile_name = "debug";
    for anc in exe.ancestors().skip(1) {
        if let Some(name) = anc.file_name().and_then(|n| n.to_str())
            && matches!(name, "debug" | "release" | "bench-test")
        {
            profile_dir = Some(anc.to_path_buf());
            profile_name = name;
            break;
        }
    }
    let root = repo_root();
    let profile_dir = profile_dir.unwrap_or_else(|| root.join("build/cargo/debug"));
    let mut cmd = Command::new("cargo");
    cmd.current_dir(&root)
        .args(["build", "--offline", "-p", "zedc", "--bin", "zedc"]);
    if profile_name == "release" {
        cmd.arg("--release");
    } else if profile_name != "debug" {
        cmd.args(["--profile", profile_name]);
    }
    let out = cmd.output()?;
    assert!(
        out.status.success(),
        "cargo build zedc failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let cand = profile_dir.join("zedc");
    assert!(cand.is_file(), "built zedc missing at {}", cand.display());
    Ok(cand)
}

fn parse_expect_bench_fails(src: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for line in src.lines() {
        if let Some(rest) = line.split("expect-bench-fail:").nth(1) {
            let mut parts = rest.split_whitespace();
            if let (Some(name), Some(reason)) = (parts.next(), parts.next()) {
                out.push((name.to_owned(), reason.to_owned()));
            }
        }
    }
    out
}

fn extract_json_case_verdict<'a>(json: &'a str, fn_name: &str) -> Option<&'a str> {
    let marker = format!("\"name\":\"{fn_name}\"");
    let start = json.find(&marker)?;
    let slice = &json[start..];
    let v_key = "\"verdict\":\"";
    let v_start = slice.find(v_key)? + v_key.len();
    let tail = &slice[v_start..];
    let v_end = tail.find('"')?;
    Some(&tail[..v_end])
}

fn expected_verdict_fragment(reason: &str) -> &'static str {
    match reason {
        "WorkLimitExceeded" => "exceeded limit 10.5x",
        "SublinearLimitExceeded" => "exceeded limit",
        "UnexpectedAllocation" => "unexpected allocation under ExpectZero",
        "UnexpectedZeroBytes" => "zero allocation under MustAllocate",
        "BytesLimitExceeded" => "bytes ratio",
        _ => "UNKNOWN_REASON",
    }
}

struct JitBenchHarness {
    jit: JitModule,
    fid: zed_zir::FuncId,
}

impl JitBenchHarness {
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
        assert_eq!(rt.heap.live_objects(), 0, "JIT bench call leaked RC heap");
        (rt, black_box(val))
    }
}

#[test]
fn pure_zed_pmu_positive_suites_pass_hardware_pmu_1x_to_8x_scaling() -> BenchRes {
    let zedc = locate_or_build_zedc()?;
    let suites = [
        ("scaling_core.zed", 8usize),
        ("scaling_collections.zed", 7usize),
        ("scaling_subsystems.zed", 5usize),
    ];
    let mut total_passed = 0usize;
    for (file_name, expected_cases) in suites {
        let path = bench_pmu_root().join(file_name);
        let out = Command::new(&zedc)
            .env("ZED_BENCH_REQUIRE_PMU", "1")
            .args(["bench", "--require-pmu", "--json"])
            .arg(&path)
            .output()?;
        let stdout = String::from_utf8(out.stdout)?;
        let stderr = String::from_utf8(out.stderr)?;
        assert!(
            out.status.success(),
            "zedc bench --require-pmu failed on {file_name}:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        assert!(
            stdout.contains("\"schema\":\"zedc.bench.v1\""),
            "{file_name}: missing schema in {stdout}"
        );
        assert!(
            stdout.contains(&format!("\"passed\":{expected_cases},\"failed\":0")),
            "{file_name}: expected {expected_cases} passed, 0 failed:\n{stdout}"
        );
        assert!(
            stdout.contains("\"metric\":\"pmu_instructions\""),
            "{file_name}: expected hardware PMU instructions metric:\n{stdout}"
        );
        assert!(
            !stdout.contains("\"metric\":\"wall_ns\""),
            "{file_name}: unexpected wall_ns fallback:\n{stdout}"
        );
        total_passed += expected_cases;
    }
    assert_eq!(total_passed, 20);
    Ok(())
}

#[test]
fn pure_zed_pmu_negative_controls_fail_closed_with_expected_reasons() -> BenchRes {
    let zedc = locate_or_build_zedc()?;
    let neg_path = bench_pmu_root().join("negative_controls.zed");
    let src = fs::read_to_string(&neg_path)?;
    let expected = parse_expect_bench_fails(&src);
    assert_eq!(
        expected.len(),
        6,
        "expected 6 expect-bench-fail controls in negative_controls.zed"
    );

    let out = Command::new(&zedc)
        .env("ZED_BENCH_REQUIRE_PMU", "1")
        .args([
            "bench",
            "--require-pmu",
            "--size",
            "16",
            "--runs",
            "2",
            "--json",
        ])
        .arg(&neg_path)
        .output()?;
    let stdout = String::from_utf8(out.stdout)?;
    let stderr = String::from_utf8(out.stderr)?;
    assert!(
        !out.status.success(),
        "negative_controls.zed MUST fail closed, but exited 0:\n{stdout}"
    );
    let combined = format!("{stdout}\n{stderr}");
    assert!(
        combined.contains("\"passed\":0,\"failed\":6"),
        "expected 0 passed, 6 failed on negative_controls.zed:\n{combined}"
    );
    assert!(
        combined.contains("pmu_instructions"),
        "expected hardware PMU instructions metric on negative_controls.zed:\n{combined}"
    );

    // JSON payload may be wrapped in error output (`\"` escaped inside JSON error envelope)
    // so unescape `\"` before extracting per-case verdicts.
    let unescaped = combined.replace("\\\"", "\"");
    for (fn_name, reason) in &expected {
        let verdict = extract_json_case_verdict(&unescaped, fn_name)
            .ok_or_else(|| format!("missing verdict for `{fn_name}` in:\n{unescaped}"))?;
        let needle = expected_verdict_fragment(reason);
        assert!(
            verdict.contains(needle),
            "negative control `{fn_name}` expected `{reason}` (`{needle}`), got `{verdict}`"
        );
    }
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
fn pure_zed_port_pmu_harness_executes_live_pmu_in_jit_and_stripped_aot_elf() -> BenchRes {
    let entry = bench_pmu_root().join("port_harness/pmu_scaling.zed");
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
        "{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    let policy = derive_workspace_runtime_policy(&cw);
    assert!(
        policy.from_manifest,
        "expected zed.manifest in port_harness"
    );
    assert!(policy.port_caps.pmu, "expected port(Pmu) grant");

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
        let caps = PortCaps::deny_all().with_pmu(true);
        let mut rt = RtContext::default().with_ports(Box::new(StdPortHost::new(caps)));
        let out = jit.call_by_name_owned(main_sym, &mut rt, &[])?;
        assert_eq!(
            out.as_int(),
            Some(3),
            "[pmu_scaling/{stage}] expected live PMU verdict int:3, got {out:?}"
        );
        let _ = rt.heap.release(out);
        assert_eq!(rt.heap.live_objects(), 0, "[pmu_scaling/{stage}] RC leak");
        assert_eq!(
            rt.pmu.open_count(),
            0,
            "[pmu_scaling/{stage}] PMU handle leak"
        );
    }
    assert_eq!(
        fds_before,
        open_fd_count()?,
        "FD leak after JIT port(Pmu) runs"
    );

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
    let tmp = TempDirGuard::new("port_pmu_aot")?;
    let exe_path = tmp.0.join("pmu_scaling_aot");
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(
        linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} B >= 1 MB",
        linked.size_bytes
    );
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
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
                "compiler symbol `{sym}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());

    let run_out = Command::new(&linked.path).output()?;
    assert!(
        run_out.status.success(),
        "AOT exit {:?}, stderr: {}",
        run_out.status,
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(String::from_utf8(run_out.stdout)?.trim(), "int:3");
    Ok(())
}

#[test]
fn zed_benchkit_pure_zed_jit_linear_o1_and_negative_controls() -> BenchRes {
    let core_file = bench_pmu_root().join("scaling_core.zed");
    let coll_file = bench_pmu_root().join("scaling_collections.zed");
    let neg_file = bench_pmu_root().join("negative_controls.zed");

    // 1. O(n) zero-allocation compiled Zed workload (`<= 9.0x`, `ExpectZero`).
    let lin_zero = JitBenchHarness::compile(&core_file, "bench_zero_affine_series")?;
    let rep_zero = check_scaling_fresh(
        "r10_pure_zed_linear_zero",
        64,
        5,
        |n| (RtContext::default(), n as i64),
        |(rt, n)| lin_zero.run_once(rt, n),
    )?;
    rep_zero.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep_zero.work_ratio <= 9.0,
        "linear zero-alloc work ratio {:.2}x exceeded preferred 9.0x",
        rep_zero.work_ratio
    );
    rep_zero.assert_bytes(BytesExpectation::ExpectZero)?;

    // 2. O(n) allocating compiled Zed workload (`<= 9.0x`, `MustAllocate`).
    let lin_alloc = JitBenchHarness::compile(&coll_file, "bench_alloc_push_sum")?;
    let rep_alloc = check_scaling_fresh(
        "r10_pure_zed_linear_alloc",
        64,
        5,
        |n| (RtContext::default(), n as i64),
        |(rt, n)| lin_alloc.run_once(rt, n),
    )?;
    rep_alloc.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep_alloc.work_ratio <= 9.0,
        "linear alloc work ratio {:.2}x exceeded preferred 9.0x",
        rep_alloc.work_ratio
    );
    rep_alloc.assert_bytes(BytesExpectation::MustAllocate)?;

    // 3. O(1) compiled Zed workload (`<= 1.5x`, `ExpectZero`).
    let o1_hash = JitBenchHarness::compile(&core_file, "bench_o1_affine_hash")?;
    let rep_o1 = check_scaling_fresh(
        "r10_pure_zed_o1_hash",
        64,
        5,
        |n| (RtContext::default(), n as i64),
        |(rt, n)| o1_hash.run_once(rt, n),
    )?;
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    // 4. Negative controls proving `zed-benchkit` catches quadratic work and unexpected allocations.
    let quad = JitBenchHarness::compile(&neg_file, "bench_zero_quadratic_pairs")?;
    let quad_res = check_scaling_fresh(
        "r10_neg_quadratic_pairs",
        16,
        3,
        |n| (RtContext::default(), n as i64),
        |(rt, n)| quad.run_once(rt, n),
    );
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on quadratic pairs, got {quad_res:?}"
    );

    let hidden_alloc = JitBenchHarness::compile(&neg_file, "bench_zero_hidden_alloc")?;
    let rep_ha = check_scaling_fresh(
        "r10_neg_hidden_alloc",
        32,
        3,
        |n| (RtContext::default(), n as i64),
        |(rt, n)| hidden_alloc.run_once(rt, n),
    )?;
    assert!(
        matches!(
            rep_ha.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation on hidden alloc, got {} -> {} B",
        rep_ha.bytes_small,
        rep_ha.bytes_large
    );
    Ok(())
}
