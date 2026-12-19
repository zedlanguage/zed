//! 4-way differential parity harness (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` debug bytes, `0` RPATHs,
//! `live_objects() == 0`) with `ZED_RT_ASSERT_UNIQUE` poison-heap verification.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    SyntaxMode, build_aot, compile_source_with_mode, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

use super::prng::FuzzProgram;

pub type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Summary metrics for one 4-way verified program.
#[derive(Clone, Debug)]
pub struct ProgramOutcome {
    pub aot_size_bytes: u64,
    pub deep_elf_audited: bool,
}

/// RAII temporary directory guard for stripped AOT ELF inspection.
struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_wave11_fuzz_{tag}_{}_{seq}",
            std::process::id()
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

/// Runs the full 4-way differential oracle, poisoned-heap `live_objects() == 0` check,
/// and (when `prog.audit_elf_deep`) explicit stripped AOT ELF symbol/debug/RPATH audit.
pub fn verify_program_4way(prog: &FuzzProgram) -> Result<ProgramOutcome, Box<dyn Error>> {
    let mut unit = compile_source_with_mode(
        &format!("{}.zed", prog.tag),
        &prog.source,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err(format!(
            "[{}:{}] compile errors:\n{}\n--- source ---\n{}",
            prog.category,
            prog.tag,
            unit.render_diagnostics(DiagFormat::Plain),
            prog.source
        )
        .into());
    }

    let oracle_cfg = OracleConfig {
        middle_end: MiddleEndLevel::Release,
        strip_aot: true,
        ..OracleConfig::default()
    };
    let rep = verify_unit_differential(&prog.tag, &mut unit, &oracle_cfg).map_err(|e| {
        format!(
            "[{}] 4-way parity error: {e}\n--- source ---\n{}",
            prog.tag, prog.source
        )
    })?;

    if rep.max_check_executions > 1 {
        return Err(format!(
            "[{}] duplicate check executions: {}",
            prog.tag, rep.max_check_executions
        )
        .into());
    }
    if rep.kernel_canonical != rep.jit_pre_pe_canonical
        || rep.kernel_canonical != rep.jit_post_pe_canonical
        || rep.kernel_canonical != rep.aot_canonical
    {
        return Err(format!(
            "[{}] 4-way mismatch: kernel={} pre={} post={} aot={}\n--- source ---\n{}",
            prog.tag,
            rep.kernel_canonical,
            rep.jit_pre_pe_canonical,
            rep.jit_post_pe_canonical,
            rep.aot_canonical,
            prog.source
        )
        .into());
    }
    if rep.aot_size_bytes >= MAX_STANDALONE_AOT_BYTES {
        return Err(format!(
            "[{}] stripped AOT ELF {} B >= {MAX_STANDALONE_AOT_BYTES}",
            prog.tag, rep.aot_size_bytes
        )
        .into());
    }

    if prog.source.contains("@fuel(") {
        let out = zed_driver::run_jit(&unit, &zed_driver::RunConfig::default(), None)?;
        if out.canonical != rep.aot_canonical {
            return Err(format!(
                "[{}] fueled JIT canonical mismatch: got {}, want {}",
                prog.tag, out.canonical, rep.aot_canonical
            )
            .into());
        }
        if out.live_objects != 0 {
            return Err(format!(
                "[{}] fueled JIT leaked {} objects",
                prog.tag, out.live_objects
            )
            .into());
        }
    } else {
        verify_poisoned_heap_zero_leaks(&prog.tag, &unit, &rep.aot_canonical)?;
    }

    if prog.audit_elf_deep {
        audit_stripped_elf_deep(&prog.tag, &unit)?;
    }

    Ok(ProgramOutcome {
        aot_size_bytes: rep.aot_size_bytes,
        deep_elf_audited: prog.audit_elf_deep,
    })
}

fn verify_poisoned_heap_zero_leaks(
    tag: &str,
    unit: &zed_driver::CompiledUnit,
    expected_canonical: &str,
) -> TestRes {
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
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let out = jit.call_entry_owned(&mut rt)?;
    let canonical = {
        let wref = out.as_ref(&rt.heap)?;
        format_word_canonical(&rt, wref)
    };
    rt.heap.release(out)?;
    if canonical != expected_canonical {
        return Err(format!(
            "[{tag}] poisoned-heap JIT canonical mismatch: got {canonical}, want {expected_canonical}"
        )
        .into());
    }
    if rt.heap.unique_poison_trips() != 0 {
        return Err(format!(
            "[{tag}] ZED_RT_ASSERT_UNIQUE poison tripped {} times",
            rt.heap.unique_poison_trips()
        )
        .into());
    }
    if rt.heap.live_objects() != 0 {
        return Err(format!(
            "[{tag}] heap leak: live_objects() == {}",
            rt.heap.live_objects()
        )
        .into());
    }
    Ok(())
}

fn audit_stripped_elf_deep(tag: &str, unit: &zed_driver::CompiledUnit) -> TestRes {
    let guard = TempDirGuard::new(tag)?;
    let elf_path = guard.0.join(tag);
    let mut build_cfg = BuildConfig::new(elf_path.clone());
    build_cfg.strip = true;
    build_cfg.opt_level = OptLevel::Speed;
    build_cfg.enable_proof_opts = true;
    let _ = build_aot(unit, &build_cfg)?;
    let elf_bytes = fs::read(&elf_path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    if audit.total_bytes >= MAX_STANDALONE_AOT_BYTES {
        return Err(format!("[{tag}] ELF {} B >= 1 MB", audit.total_bytes).into());
    }
    if audit.debug_bytes != 0 {
        return Err(format!("[{tag}] ELF debug_bytes == {} != 0", audit.debug_bytes).into());
    }
    if !extract_elf_rpaths(&elf_bytes)?.is_empty() {
        return Err(format!("[{tag}] stripped ELF retained RPATH").into());
    }
    Ok(())
}

/// Runs a batch of programs and returns all outcomes or fails with exact tag + diagnostics.
pub fn verify_batch(
    batch_name: &str,
    programs: &[FuzzProgram],
) -> Result<Vec<ProgramOutcome>, Box<dyn Error>> {
    let mut outcomes = Vec::with_capacity(programs.len());
    let mut max_elf = 0u64;
    let mut deep_count = 0usize;
    for prog in programs {
        let out = verify_program_4way(prog)?;
        if out.aot_size_bytes > max_elf {
            max_elf = out.aot_size_bytes;
        }
        if out.deep_elf_audited {
            deep_count += 1;
        }
        outcomes.push(out);
    }
    eprintln!(
        "[wave11-4way] {batch_name}: {}/{} PASS | max_elf={} B (< 1 MB) | deep_elf_audits={} | live=0",
        outcomes.len(),
        programs.len(),
        max_elf,
        deep_count
    );
    Ok(outcomes)
}
