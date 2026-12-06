//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE
//! Residual JIT == stripped standalone AOT ELF < 1 MB`, `0` compiler symbols,
//! `0` host rpaths, `live_objects() == 0`) on FFI-checked Zed compilation units
//! (`R7-03a/ffi-audit`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::ffi::{FfiTargetAbi, check_unit_ffi};
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, RunConfig, format_word_canonical, inspect_elf64, kernel_to_word,
    run_zir_jit,
};
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, EvalConfig, MemoryPorts, eval_with_ports_and_interner};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_stage::{
    MixConfig, MixResidualCache, StageLimits, compile_unit_interleaved, mix_staged_unit,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r7_ffi_parity_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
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

fn verify_four_way_parity(tag: &str, src: &str, expected: &str) -> TestRes {
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    assert!(staged.parsed.errors.is_empty(), "[{tag}] parse errors");
    assert!(staged.resolved.errors.is_empty(), "[{tag}] resolve errors");
    assert!(!staged.typed.has_errors(), "[{tag}] type errors");

    let ffi_rep = check_unit_ffi(
        &staged.parsed.arena,
        &staged.parsed.top_decls,
        &interner,
        FfiTargetAbi::SysVAmd64,
    );
    assert!(
        ffi_rep.is_ok(),
        "[{tag}] FFI violations: {:?}",
        ffi_rep.violations
    );

    let elab = staged.elaborated.as_ref().ok_or("missing elaborated")?;
    let mut cache = MixResidualCache::default();
    let mixed = mix_staged_unit(&staged, &mut interner, MixConfig::default(), &mut cache)?
        .ok_or("missing mix residual")?;

    // Tier 1: zed-kernel reference evaluator (`live_objects() == 0`).
    let entry_term = elab.kernel.entry.ok_or("missing kernel entry")?;
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::default();
    let k_atoms = BuiltinAtoms::from_interner(&mut interner);
    let k_val = eval_with_ports_and_interner(
        &elab.kernel.arena,
        entry_term,
        &mut env,
        &mut ports,
        k_atoms,
        EvalConfig::default(),
        &interner,
    )?;
    let mut k_rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let k_word = kernel_to_word(&mut k_rt, &k_val)?;
    let kernel_canon = format_word_canonical(&k_rt, k_word.as_ref(&k_rt.heap)?);
    k_rt.heap.release(k_word)?;
    assert_eq!(k_rt.heap.live_objects(), 0, "[{tag}] kernel heap leak");
    assert_eq!(kernel_canon, expected, "[{tag}] Tier 1 zed-kernel mismatch");

    // Tier 2 & Tier 3: Pre-PE JIT & Post-PE Residual JIT.
    let atoms = AtomTable::from_interner(&mut interner);
    let pre_cfg = RunConfig {
        opt_level: OptLevel::Speed,
        use_residual: false,
        ..RunConfig::default()
    };
    let post_cfg = RunConfig {
        use_residual: true,
        ..pre_cfg.clone()
    };
    let pre_out = run_zir_jit(
        &elab.module,
        &elab.rc_plan,
        atoms,
        &interner,
        &pre_cfg,
        None,
    )?;
    let post_out = run_zir_jit(
        &mixed.residual.residual_module,
        &mixed.residual.residual_rc_plan,
        atoms,
        &interner,
        &post_cfg,
        None,
    )?;
    assert_eq!(
        pre_out.canonical, expected,
        "[{tag}] Tier 2 Pre-PE JIT mismatch"
    );
    assert_eq!(
        post_out.canonical, expected,
        "[{tag}] Tier 3 Post-PE JIT mismatch"
    );

    // Tier 4: Stripped standalone AOT ELF (< 1 MB, 0 compiler symbols, 0 host rpaths).
    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path().join(tag);
    let obj = emit_module_object(
        &mixed.residual.residual_module,
        &mixed.residual.residual_rc_plan,
        None,
        Some(&interner),
        &AotConfig {
            atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym in &info.defined {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.name.to_ascii_lowercase().contains(bad),
                "[{tag}] compiler symbol `{}` leaked into stripped AOT ELF",
                sym.name
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let run = Command::new(&linked.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT ELF failed: {:?}", run);
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected);
    Ok(())
}

#[test]
fn four_way_differential_parity_ffi_checked_units() -> TestRes {
    let src_export_unit = "combine(a: int, b: int) -> int = (a * 3 + b) * 2;\n\
                           main() -> int = combine(5, 6);\n";
    verify_four_way_parity("ffi_export_unit", src_export_unit, "int:42")?;

    let src_crypto_unit = "@cryptosafe\n\
                           seal_pick(flag: bool, x: int) -> int = if flag { x + 12 } else { x + 1 };\n\
                           main() -> int = seal_pick(true, 30);\n";
    verify_four_way_parity("ffi_crypto_unit", src_crypto_unit, "int:42")?;
    Ok(())
}
