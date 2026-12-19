//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler symbols,
//! `live_objects() == 0`, `unique_poison_trips() == 0`), bit-for-bit Rust `zed-rt`
//! oracle lockstep parity, pure-Zed unit test execution, and Core-0 Hardware-PMU
//! `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative controls
//! for `zed/selfhost/rt/ffi_isolate_handle/**`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    build_aot, compile_source_with_mode, inspect_elf64, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_differential_with_mode,
};
#[path = "audit_selfhost_rt_ffi_isolate_handle_pmu/oracle.rs"]
mod oracle;

use oracle::{auto_spec, rust_oracle_ffi_handle_checksum, rust_oracle_ffi_isolate_checksum};
use zed_rt::ffi_handle::{FfiHandleRegistry, HandleId, HandleKind};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const TEMP_MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n\
                             cprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n";

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_path(tag: &str, ext: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_selfhost_ffi_iso_{tag}_{}_{}.{ext}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn copy_dir_all(src: &Path, dst: &Path) -> Result<(), Box<dyn Error>> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let to = dst.join(entry.file_name());
        if entry.file_type()?.is_dir() {
            copy_dir_all(&entry.path(), &to)?;
        } else {
            fs::copy(entry.path(), to)?;
        }
    }
    Ok(())
}

fn link_selfhost_entry(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let dir = temp_path(tag, "ws");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    fs::write(dir.join("zed.manifest"), TEMP_MANIFEST)?;
    let selfhost = repo_root().join("zed/selfhost");
    for lib in ["hash", "num", "span", "ds", "intern", "rt"] {
        copy_dir_all(&selfhost.join(lib), &dir.join(lib))?;
    }
    let entry = dir.join("entry.zed");
    fs::write(&entry, entry_src)?;
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    let diags = render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain);
    let _ = fs::remove_dir_all(&dir);
    if ws.has_errors() {
        return Err(diags.into());
    }
    Ok(link_workspace_to_source(&ws))
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let r = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(
        (&r.kernel_canonical, &r.jit_pre_pe_canonical),
        (&want.to_owned(), &want.to_owned())
    );
    assert_eq!(
        (&r.jit_post_pe_canonical, &r.aot_canonical),
        (&want.to_owned(), &want.to_owned())
    );
    let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    if let (Some(res), Some(main_sym)) = (unit.residual(), unit.interner.get("main")) {
        let cfg = JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(
            (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
            (0, 0)
        );
    }
    let elf_path = temp_path(name, "elf");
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
    assert_eq!(
        (audit.debug_bytes, extract_elf_rpaths(&bytes)),
        (0, Ok(Vec::new()))
    );
    assert!(inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[ffi_iso_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[ffi_iso_pmu] {} ({:?}): work={:.2}x, bytes={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    assert!(
        rep.assert_bytes(bytes).is_ok(),
        "bytes {bytes:?} failed: {rep:?}"
    );
    assert!(
        rep.work_ratio <= max_work,
        "work {:.2}x > {max_work:.2}x",
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_bytes, "bytes {br:.2}x > {max_bytes:.2}x");
    }
}

#[test]
fn selfhost_rt_ffi_handle_4way_oracle_and_stripped_elf() -> TestRes {
    let want = rust_oracle_ffi_handle_checksum()?;
    let entry = "import rt.ffi_isolate_handle.tests_parity_drivers.{driver_ffi_handle_oracle_checksum};\n\
                 main() -> int = driver_ffi_handle_oracle_checksum();\n";
    let linked = link_selfhost_entry("ffi_handle_4way", entry)?;
    audit_4way_and_stripped_elf("selfhost_rt_ffi_handle", &linked, &format!("int:{want}"))
}

fn assert_jit_int(name: &str, src: &str, want: i64, both_tiers: bool) -> TestRes {
    let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let (elab, res) = (
        unit.elaborated().ok_or("elab")?,
        unit.residual().ok_or("res")?,
    );
    let tiers: &[(&zed_zir::ZirModule, &zed_zir::ModuleRcPlan)] = if both_tiers {
        &[
            (&elab.module, &elab.rc_plan),
            (&res.residual_module, &res.residual_rc_plan),
        ]
    } else {
        &[(&res.residual_module, &res.residual_rc_plan)]
    };
    for &(m, rc) in tiers {
        let cfg = JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(m, rc, cfg)?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert_eq!(out.as_ref(&ctx.heap)?.as_int(), Some(want));
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(
            (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
            (0, 0)
        );
    }
    Ok(())
}

#[test]
fn selfhost_rt_ffi_isolate_4way_oracle_and_stripped_elf() -> TestRes {
    let want = rust_oracle_ffi_isolate_checksum()?;
    let entry_full = "import rt.ffi_isolate_handle.tests_parity_drivers.{driver_ffi_isolate_oracle_checksum};\n\
                      main() -> int = driver_ffi_isolate_oracle_checksum();\n";
    assert_jit_int(
        "ffi_isolate_3way",
        &link_selfhost_entry("ffi_isolate_3way", entry_full)?,
        want,
        true,
    )?;
    let entry_ipc = "import rt.ffi_isolate_handle.tests_parity_drivers.{driver_bench_ipc_roundtrip};\n\
                     main() -> int = driver_bench_ipc_roundtrip(16);\n";
    let linked_ipc = link_selfhost_entry("ffi_isolate_ipc_4way", entry_ipc)?;
    let rep = verify_differential_with_mode(
        "selfhost_rt_ffi_isolate_ipc",
        &linked_ipc,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn selfhost_rt_ffi_isolate_handle_pure_zed_unit_tests_jit() -> TestRes {
    let entry = "import rt.ffi_isolate_handle.tests_parity_drivers.{driver_run_all_unit_tests};\n\
                 main() -> int = driver_run_all_unit_tests();\n";
    assert_jit_int(
        "ffi_iso_unit_tests",
        &link_selfhost_entry("ffi_iso_unit_tests", entry)?,
        9,
        false,
    )
}

fn run_negative_controls() -> TestRes {
    let quad = check_scaling(
        "ffi_iso_neg_quadratic_trap",
        32,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 10.5));
    let alloc_v = check_scaling_allocating(
        "ffi_iso_neg_expect_zero_trap",
        16,
        3,
        |n| n,
        |&n| {
            keep(&vec![1u64; n].len());
        },
    )?;
    assert!(matches!(
        alloc_v.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let neg_sub = check_scaling(
        "ffi_iso_neg_sublinear_lcg_trap",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn pmu_selfhost_rt_ffi_isolate_handle_1x_to_8x_and_negative_controls() -> TestRes {
    let entry = "import rt.ffi_isolate_handle.tests_parity_drivers.{\n\
                   driver_bench_ipc_roundtrip, driver_bench_reg_and_loss,\n\
                 };\n\
                 bench_reg_and_loss(n: int) -> int = driver_bench_reg_and_loss(n);\n\
                 bench_ipc_roundtrip(n: int) -> int = driver_bench_ipc_roundtrip(n);\n\
                 main() -> int = bench_reg_and_loss(16) + bench_ipc_roundtrip(32);\n";
    let linked = link_selfhost_entry("ffi_iso_pmu", entry)?;
    let unit =
        compile_source_with_mode("ffi_iso_pmu", &linked, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let fn_loss = unit.interner.get("bench_reg_and_loss").ok_or("missing")?;
    let fn_ipc = unit.interner.get("bench_ipc_roundtrip").ok_or("missing")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    for (name, sym, base) in [
        ("selfhost_ffi_handle_reg_loss_128_to_1024", fn_loss, 128),
        (
            "selfhost_ffi_isolate_ipc_roundtrip_256_to_2048",
            fn_ipc,
            256,
        ),
    ] {
        let rep = check_scaling_fresh(
            name,
            base,
            5,
            |n| {
                (
                    RtContext::new(DEFAULT_STACK_LIMIT),
                    OwnedWord::int(n as i64),
                )
            },
            |(mut ctx, arg)| {
                if let Ok(out) = jit.call_by_name_owned(sym, &mut ctx, &[&arg]) {
                    assert!(ctx.heap.release(out).is_ok());
                    assert_eq!(
                        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                        (0, 0)
                    );
                    keep(&ctx.heap.live_objects());
                }
            },
        )?;
        assert_scaling(&rep, BytesExpectation::MustAllocate, 10.5, 10.5);
    }
    let rep_o1 = check_scaling(
        "ffi_handle_registry_is_live_o1_expect_zero",
        64,
        5,
        |n| {
            let (mut reg, mut last) = (FfiHandleRegistry::with_capacity(n), HandleId::new(0, 1));
            for i in 0..n {
                let k = HandleKind::IntegerFd {
                    raw_fd: i as i64,
                    min_valid: 0,
                };
                if let Ok(id) = reg.register(auto_spec(k, "fd_close", Vec::new(), false)) {
                    last = id;
                }
            }
            (reg, last)
        },
        |(reg, id)| {
            let acc: usize = (0..256).filter(|_| reg.is_live(*id)).count();
            keep(&acc);
        },
    )?;
    assert_scaling(&rep_o1, BytesExpectation::ExpectZero, 1.5, 1.5);
    run_negative_controls()
}
