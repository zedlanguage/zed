//! Wave O29 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//! < 1 MB`, `0` compiler symbols, `live_objects() == 0`) for:
//! - Pure-Zed register allocator optimizations (`zed/backend/abi/regalloc_opt.zed`,
//!   `regalloc_split.zed`, `regalloc_coalesce.zed`)
//! - x86-64 short-branch relaxation & zero-storage NOP spans (`zed/backend/x64_full/branch_relax.zed`)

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

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_r10_o29_{tag}_{}_{seq}", std::process::id()));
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

fn backend_pkg_dir(sub: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/backend")
        .join(sub)
}

fn stage_pkg_with_driver(
    pkg_sub: &str,
    tag: &str,
    driver_src: &str,
) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let src_dir = backend_pkg_dir(pkg_sub);
    let tmp = TempDirGuard::new(tag)?;
    fs::copy(
        src_dir.join("zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    for entry in fs::read_dir(&src_dir)? {
        let p = entry?.path();
        if p.extension().is_some_and(|e| e == "zed") {
            let fname = p.file_name().ok_or("missing file name")?;
            fs::copy(&p, tmp.path().join(fname))?;
        }
    }
    let entry = tmp.path().join("_driver_entry.zed");
    fs::write(&entry, driver_src)?;
    Ok((tmp, entry))
}

fn link_and_compile(tag: &str, entry: &Path) -> Result<(String, CompiledUnit), Box<dyn Error>> {
    let pkg_cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(entry, &pkg_cfg)?;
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

fn verify_four_way_sub1mb(pkg_sub: &str, tag: &str, drv: &str, expected: &str) -> TestRes {
    let (_stage, entry) = stage_pkg_with_driver(pkg_sub, tag, drv)?;
    let (linked, unit) = link_and_compile(tag, &entry)?;

    let rep = verify_differential_with_mode(tag, &linked, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, expected);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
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
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let main_sym = unit.interner.get("main").ok_or("missing `main`")?;
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    ctx.heap.release(out)?;
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "[{tag}] RtHeap leak: live_objects() != 0"
    );

    let tmp = TempDirGuard::new(&format!("{tag}_elf"))?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.path().join(tag)))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(
        audit.debug_bytes, 0,
        "[{tag}] stripped AOT ELF must have 0 debug bytes"
    );
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let run = Command::new(&built.binary.path).output()?;
    assert!(
        run.status.success(),
        "[{tag}] AOT execution failed: {run:?}"
    );
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected);
    eprintln!(
        "[r10_abi_regalloc_opt_parity] 4-way parity OK ({tag}): {} ({} B stripped ELF < 1 MB, live_objects=0)",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

const REGALLOC_OPT_DRIVER: &str = r#"
import regalloc_coalesce_test.{
  test_regalloc_call_boundary_splitting,
  test_regalloc_coalescing_negative_controls,
  test_regalloc_loop_depth_spill_weighting,
  test_regalloc_move_coalescing_reduces_moves,
  test_regalloc_phi_backedge_coalescing,
  test_regalloc_remat_zero_spill_slots,
};
main() -> int {
  ok = test_regalloc_move_coalescing_reduces_moves()
    && test_regalloc_phi_backedge_coalescing()
    && test_regalloc_loop_depth_spill_weighting()
    && test_regalloc_remat_zero_spill_slots()
    && test_regalloc_call_boundary_splitting()
    && test_regalloc_coalescing_negative_controls();
  if ok then 505 else -6
}
"#;

const X64_BRANCH_RELAX_DRIVER: &str = r#"
import branch_relax.{
  test_x64_branch_relax_cascading_chain,
  test_x64_branch_relax_exact_boundaries,
  test_x64_branch_relax_hot_loop_savings,
  x64_bbuf_jmp,
  x64_bbuf_label,
  x64_bbuf_new,
  x64_relax_and_emit,
};
main() -> int {
  dup_ok = match x64_relax_and_emit(x64_bbuf_label(x64_bbuf_label(x64_bbuf_new(2), 0), 0)) {
    #invalidBranch -> true,
    _ -> false,
  };
  undef_ok = match x64_relax_and_emit(x64_bbuf_jmp(x64_bbuf_new(2), 1)) {
    #invalidBranch -> true,
    _ -> false,
  };
  ok = test_x64_branch_relax_exact_boundaries()
    && test_x64_branch_relax_cascading_chain()
    && test_x64_branch_relax_hot_loop_savings()
    && dup_ok
    && undef_ok;
  if ok then 606 else -7
}
"#;

#[test]
fn wave_o29_regalloc_opt_and_x64_branch_relax_four_way_parity() -> TestRes {
    verify_four_way_sub1mb(
        "abi",
        "abi_regalloc_opt_o29",
        REGALLOC_OPT_DRIVER,
        "int:505",
    )?;
    verify_four_way_sub1mb(
        "x64_full",
        "x64_branch_relax_o29",
        X64_BRANCH_RELAX_DRIVER,
        "int:606",
    )?;
    Ok(())
}
