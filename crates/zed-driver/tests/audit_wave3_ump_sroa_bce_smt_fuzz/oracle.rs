//! 4-way differential parity oracle (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` debug bytes, `0` RPATHs,
//! `live_objects() == 0`, poisoned-heap uniqueness audit under `ZED_RT_ASSERT_UNIQUE=1`)
//! and reusable fail-closed invariant checkers.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    build_aot, compile_source_with_mode, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

use super::FuzzCase;

pub type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Summary returned for each verified fuzz case.
#[derive(Clone, Debug)]
pub struct FuzzOutcome {
    pub canonical: String,
    pub aot_bytes: u64,
    pub poison_trips: u64,
}

struct TempElfGuard(PathBuf);

impl TempElfGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_w3fuzz_{tag}_{}_{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempElfGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Fail-closed check asserting 4-way canonical bit-exact equality.
pub fn check_four_way_canonical(
    tag: &str,
    kernel: &str,
    pre_pe: &str,
    post_pe: &str,
    aot: &str,
) -> Result<(), String> {
    if kernel != pre_pe {
        return Err(format!(
            "[{tag}] kernel != pre-PE JIT: kernel={kernel} pre_pe={pre_pe}"
        ));
    }
    if pre_pe != post_pe {
        return Err(format!(
            "[{tag}] pre-PE JIT != post-PE JIT: pre_pe={pre_pe} post_pe={post_pe}"
        ));
    }
    if post_pe != aot {
        return Err(format!(
            "[{tag}] post-PE JIT != AOT ELF: post_pe={post_pe} aot={aot}"
        ));
    }
    Ok(())
}

/// Fail-closed check asserting stripped ELF size `< 1 MB`, `0` debug bytes, and `0` RPATHs.
pub fn check_elf_hygiene_invariants(
    tag: &str,
    total_bytes: u64,
    debug_bytes: u64,
    rpath_count: usize,
) -> Result<(), String> {
    if total_bytes >= MAX_STANDALONE_AOT_BYTES {
        return Err(format!(
            "[{tag}] stripped AOT ELF {total_bytes} B >= {MAX_STANDALONE_AOT_BYTES} B"
        ));
    }
    if debug_bytes != 0 {
        return Err(format!(
            "[{tag}] stripped AOT ELF has {debug_bytes} debug bytes"
        ));
    }
    if rpath_count != 0 {
        return Err(format!(
            "[{tag}] stripped AOT ELF retains {rpath_count} RPATHs"
        ));
    }
    Ok(())
}

/// Fail-closed check asserting zero live heap objects and zero uniqueness poison trips.
pub fn check_heap_invariants(
    tag: &str,
    live_objects: u64,
    poison_trips: u64,
) -> Result<(), String> {
    if live_objects != 0 {
        return Err(format!("[{tag}] live_objects() == {live_objects} != 0"));
    }
    if poison_trips != 0 {
        return Err(format!(
            "[{tag}] assert_unique_poison tripped {poison_trips} times"
        ));
    }
    Ok(())
}

/// Verifies a single fuzz case through the full 4-way differential oracle,
/// poisoned-heap Post-PE JIT audit, and optional explicit RPATH/ELF audit.
pub fn verify_fuzz_case_4way(
    case: &FuzzCase,
    explicit_elf_rpath_audit: bool,
) -> Result<FuzzOutcome, Box<dyn Error>> {
    let tag = &case.name;
    let mut unit = compile_source_with_mode(
        &format!("{tag}.zed"),
        &case.source,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if unit.has_errors() || unit.diagnostics.warning_count() > 0 {
        return Err(format!(
            "[{tag}] seed={} compile diagnostics:\n{}\n--- SOURCE ---\n{}",
            case.seed,
            unit.render_diagnostics(DiagFormat::Plain),
            case.source
        )
        .into());
    }

    let rep = verify_unit_differential(tag, &mut unit, &OracleConfig::default()).map_err(|e| {
        format!(
            "[{tag}] seed={} family={} 4-way oracle failed: {e}\n--- SOURCE ---\n{}",
            case.seed, case.family, case.source
        )
    })?;
    if rep.max_check_executions > 1 {
        return Err(format!(
            "[{tag}] max_check_executions={} > 1",
            rep.max_check_executions
        )
        .into());
    }
    check_four_way_canonical(
        tag,
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    )
    .map_err(|e| format!("{e}\n--- SOURCE ---\n{}", case.source))?;
    if rep.aot_size_bytes >= MAX_STANDALONE_AOT_BYTES {
        return Err(format!(
            "[{tag}] AOT ELF {} B >= {MAX_STANDALONE_AOT_BYTES} B",
            rep.aot_size_bytes
        )
        .into());
    }

    // Explicit poisoned-heap Post-PE JIT audit under unique-mutation assertion.
    let res = unit.residual().ok_or("missing residual unit")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let out = jit.call_entry_owned(&mut rt)?;
    let poison_canon = {
        let wref = out.as_ref(&rt.heap)?;
        format_word_canonical(&rt, wref)
    };
    rt.heap.release(out)?;
    if poison_canon != rep.kernel_canonical {
        return Err(format!(
            "[{tag}] poisoned-heap JIT mismatch: got={poison_canon} want={}",
            rep.kernel_canonical
        )
        .into());
    }
    let trips = rt.heap.unique_poison_trips();
    check_heap_invariants(tag, rt.heap.live_objects(), trips)?;

    if explicit_elf_rpath_audit {
        let guard = TempElfGuard::new(tag)?;
        let elf_path = guard.0.join(tag);
        let mut build_cfg = BuildConfig::new(elf_path.clone());
        build_cfg.strip = true;
        let _ = build_aot(&unit, &build_cfg)?;
        let elf_bytes = fs::read(&elf_path)?;
        let audit = check_standalone_elf(
            &elf_bytes,
            COMPILER_SYMBOL_DENYLIST,
            Some(MAX_STANDALONE_AOT_BYTES),
        )?;
        let rpaths = extract_elf_rpaths(&elf_bytes)?;
        check_elf_hygiene_invariants(tag, audit.total_bytes, audit.debug_bytes, rpaths.len())?;
    }

    Ok(FuzzOutcome {
        canonical: rep.aot_canonical,
        aot_bytes: rep.aot_size_bytes,
        poison_trips: trips,
    })
}
