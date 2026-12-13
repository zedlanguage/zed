//! End-to-end verification, hygiene audit, 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`), zero-leak (`live_objects() == 0`) audit, and PE
//! runtime-pruning negative controls for `zed/lib/arch/` (Step 10D).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_syntax::ast::Decl;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_r10_arch_{tag}_{}_{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn lib_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/lib")
}

fn arch_dir() -> PathBuf {
    lib_dir().join("arch")
}

fn sorted_zed_files(dir: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut out = Vec::new();
    for entry in fs::read_dir(dir)? {
        let p = entry?.path();
        if p.extension().is_some_and(|e| e == "zed") {
            out.push(p);
        }
    }
    out.sort();
    Ok(out)
}

fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    }
}

fn stage_arch_driver(
    tag: &str,
    driver_src: &str,
) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    fs::copy(
        lib_dir().join("zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    let arch_dst = tmp.path().join("arch");
    fs::create_dir_all(&arch_dst)?;
    for path in sorted_zed_files(&arch_dir())? {
        let fname = path.file_name().ok_or("missing file name")?;
        fs::copy(&path, arch_dst.join(fname))?;
    }
    let entry = tmp.path().join("_arch_driver.zed");
    fs::write(&entry, driver_src)?;
    Ok((tmp, entry))
}

fn link_and_compile(tag: &str, entry: &Path) -> Result<(String, CompiledUnit), Box<dyn Error>> {
    let ws = load_workspace_from_file(entry, &dot_pkg_config())?;
    assert!(
        !ws.has_errors(),
        "[{tag}] workspace errors:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let linked = link_workspace_to_source(&ws);
    let unit = compile_source_with_mode(tag, &linked, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] compile diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok((linked, unit))
}

fn verify_four_way_sub1mb_and_zero_leaks(tag: &str, drv: &str, expected: &str) -> TestRes {
    let (_stage, entry) = stage_arch_driver(tag, drv)?;
    let (linked, unit) = link_and_compile(tag, &entry)?;
    let rep = verify_differential_with_mode(
        tag,
        &linked,
        &OracleConfig {
            strip_aot: false,
            ..OracleConfig::default()
        },
        DotAssign,
    )?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, expected, "[{tag}] kernel mismatch");
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);

    // Stripped standalone AOT ELF audit: < 1 MB, 0 compiler symbols, 0 debug bytes, empty RPATH.
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.path().join(tag)))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] expected 0 debug bytes");
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let run = Command::new(&built.binary.path).output()?;
    assert!(
        run.status.success(),
        "[{tag}] AOT execution failed: {run:?}"
    );
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected);

    // JIT execution zero-leak (`live_objects() == 0`) check.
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
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] Perceus heap leak");

    eprintln!(
        "[r10_arch_platform_intrinsics] 4-way parity + zero-leak OK ({tag}): {} ({} B stripped ELF < 1 MB)",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

#[test]
fn arch_modules_pass_canon_fmt_loc_col_fn_size_and_check_hygiene() -> TestRes {
    let files = sorted_zed_files(&arch_dir())?;
    assert_eq!(
        files.len(),
        7,
        "expected 7 pure-Zed modules in zed/lib/arch/"
    );
    for (idx, path) in files.iter().enumerate() {
        let src = fs::read_to_string(path)?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{} has {loc} LOC (> 500)", path.display());
        for (lno, line) in src.lines().enumerate() {
            let cols = line.chars().count();
            assert!(
                cols <= 110,
                "{}:{} has {cols} cols (> 110)",
                path.display(),
                lno + 1
            );
        }
        let fid = FileId(u32::try_from(idx)?);
        let fmt1 = format_source_canonical_with_mode(fid, &src, DotAssign)?;
        assert_eq!(fmt1.formatted, src, "{} has CanonFmt drift", path.display());

        let mut int = zed_intern::Interner::new();
        let parsed = parse_module_with_mode(fid, &src, &mut int, DotAssign);
        assert!(
            parsed.errors.is_empty(),
            "{}: {:?}",
            path.display(),
            parsed.errors
        );
        for decl_id in &parsed.top_decls {
            if let Some(Decl::Function { name, .. }) = parsed.arena.decl(*decl_id) {
                let sp = parsed.arena.decl_span(*decl_id).ok_or("missing span")?;
                let fn_loc = src[sp.start.as_usize()..sp.end.as_usize()].lines().count();
                assert!(
                    fn_loc <= 80,
                    "{} fn `{}` has {fn_loc} LOC (> 80)",
                    path.display(),
                    int.resolve(*name).unwrap_or("?")
                );
            }
        }
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("m.zed");
        let (_linked, _unit) = link_and_compile(name, path)?;
    }
    Ok(())
}

#[test]
fn arch_four_way_differential_parity_sub1mb_elf_and_zero_leaks() -> TestRes {
    let drv = r#"
import arch.arch_test.{arch_self_check};
main() -> int = arch_self_check();
"#;
    verify_four_way_sub1mb_and_zero_leaks("arch_self_check", drv, "int:707")
}

#[test]
fn arch_pe_specialization_prunes_runtime_subsystems_and_negative_controls() -> TestRes {
    let drv = r#"
import arch.ffi_bridge.{pe_specialize_runtime, utf16le_to_utf8_checked, utf8_to_utf16le_checked};
import arch.linux.{linux_check_path_confined, linux_pmu_query};
import arch.target.{arch_default_profile, arch_kernel_profile, arch_single_core_profile};
import arch.wasi.{wasi_pmu_query, wasi_require_op};

main() -> int {
  caps = ["fs", "clock", "random"];
  mt = pe_specialize_runtime(#linuxX86_64, arch_default_profile(#linuxX86_64), caps);
  sc = pe_specialize_runtime(#linuxX86_64, arch_single_core_profile(), caps);
  kn = pe_specialize_runtime(#linuxAarch64, arch_kernel_profile(), caps);
  ws = pe_specialize_runtime(#wasm32Wasip1, arch_default_profile(#wasm32Wasip1), caps);
  pruned_ok = mt.thread_symbol_count > 0
    && mt.scheduler_symbol_count == 1
    && sc.thread_symbol_count == 0
    && sc.scheduler_symbol_count == 0
    && kn.thread_symbol_count == 0
    && kn.scheduler_symbol_count == 0
    && !kn.mask.include_os_fs
    && ws.thread_symbol_count == 0
    && ws.scheduler_symbol_count == 0
    && ws.jit_symbol_count == 0;
  neg_ok = linux_check_path_confined([97, 47, 98], true) == #symlinkEscape
    && match utf8_to_utf16le_checked([65, 0, 66]) { #embeddedNul -> true, _ -> false }
    && match utf16le_to_utf8_checked([55357, 65]) { #invalidUtf16 -> true, _ -> false }
    && match linux_pmu_query(#x86_64, arch_default_profile(#linuxX86_64), 3) {
      #pmuUnavailable -> true,
      _ -> false,
    }
    && match wasi_pmu_query(arch_default_profile(#wasm32Wasip1)) {
      #pmuUnavailable -> true,
      _ -> false,
    }
    && wasi_require_op("jit_wx") == #unsupportedOnTarget;
  if pruned_ok && neg_ok then 909 else -1
}
"#;
    verify_four_way_sub1mb_and_zero_leaks("arch_pe_pruning_neg", drv, "int:909")
}
