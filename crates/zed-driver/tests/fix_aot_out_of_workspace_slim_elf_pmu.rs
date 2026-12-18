//! Regression, 4-Way Parity, Slim-ELF Audit, and Core-0 Hardware-PMU Scaling Suite
//! for outside-workspace `zedc build` (`os error 17` fix) and stripped AOT ELF slimming.
//!
//! Run with:
//! `taskset -c 0 env ZED_RT_ASSERT_UNIQUE=1 ZED_BENCH_REQUIRE_PMU=1 \
//!  cargo test --profile bench-test -p zed-driver \
//!  --test fix_aot_out_of_workspace_slim_elf_pmu -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, RuntimeArchiveConfig,
    check_standalone_elf, find_disallowed_symbols, inspect_elf_summary,
};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MiddleEndLevel, OracleConfig, build_aot,
    compile_source, verify_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SRC_DYNAMIC_WORKLOAD: &str = r#"
mix_step(acc: int, i: int) -> int = (acc * 31 + i * 17 + 7) mod 1000003;

accum_linear(n: int) -> int = loop i {
  initial acc: int = 1;
  while i < n;
  acc' = mix_step(acc, i);
  acc'
};

accum_weighted(n: int) -> int = loop i {
  initial acc: int = 3;
  while i < n;
  acc' = mix_step(acc, i + 1) + (i mod 5);
  acc'
};

bench_linear(n: int) -> int = accum_linear(n) + accum_weighted(n);

main(m: MainArgs) -> int {
  n = 32 + m.args.len;
  v = bench_linear(n);
  v mod 127
}
"#;

const SRC_PURE_SCALAR_PARITY: &str = r#"
mix_step(acc: int, i: int) -> int = (acc * 31 + i * 17 + 7) mod 1000003;

accum_linear(n: int) -> int = loop i {
  initial acc: int = 1;
  while i < n;
  acc' = mix_step(acc, i);
  acc'
};

main() -> int = accum_linear(64);
"#;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(prefix: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!("{prefix}_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn compile_ok(tag: &str, src: &str, level: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source(tag, src, CompileConfig::at(level))?;
    if unit.has_errors() {
        return Err(format!("{tag}: {}", unit.render_diagnostics(DiagFormat::Plain)).into());
    }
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

fn readelf_section_names(path: &Path) -> Result<Vec<String>, Box<dyn Error>> {
    let out = Command::new("readelf").args(["-SW"]).arg(path).output()?;
    if !out.status.success() {
        return Err(format!("readelf failed: {}", out.status).into());
    }
    let text = String::from_utf8_lossy(&out.stdout);
    let mut names = Vec::new();
    for line in text.lines() {
        if let Some(after) = line.split(']').nth(1)
            && let Some(sec) = after.split_whitespace().next()
            && sec.starts_with('.')
        {
            names.push(sec.to_owned());
        }
    }
    Ok(names)
}

#[test]
fn outside_workspace_dangling_symlink_and_parallel_aot_builds() -> TestRes {
    let ext = TempDirGuard::new("zed_ext_aot_fix")?;
    let fake_ws = ext.0.join("fake_ws");
    fs::create_dir_all(fake_ws.join("build"))?;
    let real_ws = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .ok_or("cannot locate workspace root")?;
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(real_ws.join("crates"), fake_ws.join("crates"))?;
        std::os::unix::fs::symlink(real_ws.join("Cargo.lock"), fake_ws.join("Cargo.lock"))?;
        std::os::unix::fs::symlink(real_ws.join("Cargo.toml"), fake_ws.join("Cargo.toml"))?;
        let rt_tc = real_ws.join("rust-toolchain.toml");
        if rt_tc.is_file() {
            std::os::unix::fs::symlink(rt_tc, fake_ws.join("rust-toolchain.toml"))?;
        }
        // Exact os error 17 trigger: dangling build/cargo symlink inside workspace.
        std::os::unix::fs::symlink(ext.0.join("deleted_target"), fake_ws.join("build/cargo"))?;
    }

    let unit = compile_ok("ext_dyn", SRC_DYNAMIC_WORKLOAD, MiddleEndLevel::Release)?;
    let fallback_out = ext.0.join("out_dangling_ws");
    let mut bcfg = BuildConfig::new(&fallback_out);
    bcfg.archive = RuntimeArchiveConfig {
        cache_dir: None,
        workspace_root: Some(fake_ws),
    };
    let built = build_aot(&unit, &bcfg)?;
    let run = Command::new(&built.binary.path).output()?;
    let expected_code = run.status.code().ok_or("missing exit code")?;
    assert!(expected_code >= 0);

    // Parallel & back-to-back builds in external temp dir: zero os error 17, zero temp leaks.
    let par_dir = ext.0.join("parallel_out");
    fs::create_dir_all(&par_dir)?;
    std::thread::scope(|s| -> TestRes {
        let mut handles = Vec::new();
        for idx in 0..4 {
            let out_p = par_dir.join(format!("bin_{idx}"));
            let unit_ref = &unit;
            handles.push(s.spawn(move || -> Result<i32, String> {
                let mut cfg = BuildConfig::new(&out_p);
                cfg.strip = true;
                let res = build_aot(unit_ref, &cfg).map_err(|e| e.to_string())?;
                let st = Command::new(&res.binary.path)
                    .status()
                    .map_err(|e| e.to_string())?;
                st.code().ok_or_else(|| "no exit code".to_owned())
            }));
        }
        for h in handles {
            let code = h.join().map_err(|_| "worker thread panicked")??;
            assert_eq!(code, expected_code);
        }
        Ok(())
    })?;

    let leftover: Vec<_> = fs::read_dir(&par_dir)?
        .filter_map(Result::ok)
        .filter(|e| e.file_name().to_string_lossy().contains("zed_link_tmp"))
        .collect();
    assert!(leftover.is_empty(), "leftover temp objs: {leftover:?}");
    Ok(())
}

#[test]
fn slim_stripped_elf_audit_and_four_way_parity() -> TestRes {
    let report = verify_differential(
        "slim_elf_4way",
        SRC_PURE_SCALAR_PARITY,
        &OracleConfig::default(),
    )?;
    eprintln!(
        "FOUR_WAY_PARITY: value={} aot_bytes={}",
        report.aot_canonical, report.aot_size_bytes
    );

    let ext = TempDirGuard::new("zed_slim_elf_audit")?;
    let unit = compile_ok("slim_dyn", SRC_DYNAMIC_WORKLOAD, MiddleEndLevel::Release)?;

    let unstripped_p = ext.0.join("dyn_unstripped");
    let mut unstripped_cfg = BuildConfig::new(&unstripped_p);
    unstripped_cfg.strip = false;
    unstripped_cfg.emit_dwarf = true;
    let before = build_aot(&unit, &unstripped_cfg)?;

    let stripped_p = ext.0.join("dyn_stripped");
    let mut stripped_cfg = BuildConfig::new(&stripped_p);
    stripped_cfg.strip = true;
    stripped_cfg.emit_dwarf = true;
    let after = build_aot(&unit, &stripped_cfg)?;

    let stripped_bytes = fs::read(&after.binary.path)?;
    let summary = check_standalone_elf(&stripped_bytes, COMPILER_SYMBOL_DENYLIST, Some(1_048_576))?;
    assert_eq!(summary.debug_bytes, 0);
    assert!(find_disallowed_symbols(&stripped_bytes, COMPILER_SYMBOL_DENYLIST)?.is_empty());
    assert!(
        after.binary.size_bytes < before.binary.size_bytes,
        "stripped ({}) must be smaller than unstripped ({})",
        after.binary.size_bytes,
        before.binary.size_bytes
    );

    let secs = readelf_section_names(&after.binary.path)?;
    for forbidden in [
        ".eh_frame",
        ".eh_frame_hdr",
        ".comment",
        ".note.gnu.property",
    ] {
        assert!(
            !secs.iter().any(|s| s == forbidden),
            "stripped ELF must not retain dead section `{forbidden}`: {secs:?}"
        );
    }

    let r_before = Command::new(&before.binary.path).status()?;
    let r_after = Command::new(&after.binary.path).status()?;
    assert_eq!(r_before.code(), r_after.code());

    let ins = inspect_elf_summary(&stripped_bytes)?;
    eprintln!(
        concat!(
            "SLIM_ELF_AUDIT: before_unstripped={} B  after_stripped={} B  ",
            "saved={} B  text={} B  rodata={} B  debug={} B"
        ),
        before.binary.size_bytes,
        after.binary.size_bytes,
        before
            .binary
            .size_bytes
            .saturating_sub(after.binary.size_bytes),
        ins.text_bytes,
        ins.rodata_bytes,
        ins.debug_bytes
    );
    Ok(())
}

#[test]
fn core0_pmu_scaling_and_negative_controls() -> TestRes {
    let unit = compile_ok("pmu_dyn", SRC_DYNAMIC_WORKLOAD, MiddleEndLevel::Release)?;
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    let f_lin = find_func(&unit, "bench_linear")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let small: usize = 512;
    let n_s = OwnedWord::int(small as i64);
    let n_l = OwnedWord::int((small * 8) as i64);

    let warm = jit.call_func_owned(f_lin, &mut ctx, &[&n_s])?;
    ctx.heap.release(warm)?;

    let lin_rep = check_scaling(
        "fix_aot_slim_elf_linear_1x_8x",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit
                .call_func_owned(f_lin, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    eprintln!(
        "PMU_LINEAR: metric={:?} work_s={} work_l={} ratio={:.2}x (limit {:.1}x) bytes={}->{}",
        lin_rep.metric,
        lin_rep.work_small,
        lin_rep.work_large,
        lin_rep.work_ratio,
        PREFERRED_RATIO,
        lin_rep.bytes_small,
        lin_rep.bytes_large
    );
    lin_rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(lin_rep.work_ratio <= PREFERRED_RATIO, "{lin_rep:?}");
    lin_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // Fail-closed negative control 1: O(n^2) workload MUST trip WorkLimitExceeded.
    let neg_quad = check_scaling(
        "neg_control_quadratic",
        128,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..(n as u64) {
                for j in 0..(n as u64) {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail closed: {neg_quad:?}"
    );

    // Fail-closed negative control 2: unexpected heap allocation under ExpectZero MUST fail closed.
    let neg_alloc = check_scaling(
        "neg_control_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..(n as u64)).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        neg_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "allocation negative control must fail closed"
    );
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
