//! Deterministic seeded PRNG, 4-way differential + bit-exact `f64` oracle,
//! stripped standalone AOT ELF audit (`< 1 MB`, `0` compiler symbols,
//! `ZED_RT_ASSERT_UNIQUE=1`, `live_objects() == 0`), and fail-closed divergence
//! negative-control helpers for the Wave 13 adversarial fuzzer.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    OracleReport, RunConfig, build_aot, compile_source_with_mode, run_jit,
    verify_differential_with_mode,
};

pub type TestRes = Result<(), Box<dyn Error>>;

/// Deterministic xorshift64* PRNG with zero external dependencies or flakiness.
#[derive(Clone, Debug)]
pub struct SeededRng {
    state: u64,
}

impl SeededRng {
    pub const fn new(seed: u64) -> Self {
        let s = if seed == 0 {
            0x9E37_79B9_7F4A_7C15
        } else {
            seed
        };
        Self { state: s }
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.state = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    pub fn gen_range(&mut self, upper: usize) -> usize {
        if upper <= 1 {
            return 0;
        }
        (self.next_u64() as usize) % upper
    }

    pub fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        let idx = self.gen_range(items.len());
        &items[idx]
    }
}

/// Summary statistics recorded across a family of 4-way differential fuzz cases.
#[derive(Clone, Debug, Default)]
pub struct FamilySummary {
    pub passed: usize,
    pub min_elf_bytes: u64,
    pub max_elf_bytes: u64,
}

impl FamilySummary {
    pub fn record(&mut self, elf_bytes: u64) {
        if self.passed == 0 {
            self.min_elf_bytes = elf_bytes;
            self.max_elf_bytes = elf_bytes;
        } else {
            self.min_elf_bytes = self.min_elf_bytes.min(elf_bytes);
            self.max_elf_bytes = self.max_elf_bytes.max(elf_bytes);
        }
        self.passed += 1;
    }
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_wave13_fuzz_{label}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Checks 4-way canonical equality across all four execution tiers.
pub fn check_four_way_equality(
    tag: &str,
    kernel: &str,
    pre_pe: &str,
    post_pe: &str,
    aot: &str,
) -> TestRes {
    if kernel != pre_pe {
        return Err(format!("{tag}: kernel `{kernel}` != pre-PE JIT `{pre_pe}`").into());
    }
    if kernel != post_pe {
        return Err(format!("{tag}: kernel `{kernel}` != post-PE JIT `{post_pe}`").into());
    }
    if kernel != aot {
        return Err(format!("{tag}: kernel `{kernel}` != AOT ELF `{aot}`").into());
    }
    Ok(())
}

/// Verifies 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
/// stripped AOT ELF < 1 MB`).
pub fn assert_4way_program(tag: &str, src: &str) -> Result<OracleReport, Box<dyn Error>> {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)
        .map_err(|e| format!("{tag}: 4-way oracle failed: {e}\n--- SOURCE ---\n{src}"))?;
    check_four_way_equality(
        tag,
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    )?;
    if rep.aot_size_bytes >= MAX_STANDALONE_AOT_BYTES {
        return Err(format!(
            "{tag}: stripped AOT ELF {} B >= {} B",
            rep.aot_size_bytes, MAX_STANDALONE_AOT_BYTES
        )
        .into());
    }
    Ok(rep)
}

/// Verifies 4-way parity AND checks raw bit-exact `Off` vs `Release` JIT output
/// (catching `-0.0` vs `+0.0`, subnormal, or `NaN` canonicalization drift).
pub fn assert_4way_f64_bit_exact(tag: &str, src: &str) -> Result<OracleReport, Box<dyn Error>> {
    let rep = assert_4way_program(tag, src)?;
    let off_unit =
        compile_source_with_mode(tag, src, CompileConfig::at(MiddleEndLevel::Off), DotAssign)?;
    let rel_unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let off_out = run_jit(&off_unit, &RunConfig::default(), None)?;
    let rel_out = run_jit(&rel_unit, &RunConfig::default(), None)?;
    if off_out.live_objects != 0 || rel_out.live_objects != 0 {
        return Err(format!(
            "{tag}: leaked objects (off={}, rel={})",
            off_out.live_objects, rel_out.live_objects
        )
        .into());
    }
    if off_out.canonical != rel_out.canonical || off_out.surface != rel_out.surface {
        return Err(format!(
            "{tag}: Off vs Release drift (`{}`/`{}` vs `{}`/`{}`)",
            off_out.canonical, off_out.surface, rel_out.canonical, rel_out.surface
        )
        .into());
    }
    Ok(rep)
}

/// Deeply audits a stripped standalone AOT ELF binary: `< 1 MB`, `0` debug bytes,
/// `0` compiler symbols from `COMPILER_SYMBOL_DENYLIST`, `0` RPATHs, executes
/// under `ZED_RT_ASSERT_UNIQUE=1`, and confirms `live_objects() == 0` in JIT.
pub fn assert_elf_unique_and_zero_leaks(tag: &str, src: &str) -> Result<u64, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    let guard = TempDirGuard::new(tag)?;
    let elf_path = guard.0.join(tag);
    let mut bcfg = BuildConfig::new(elf_path.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&elf_path)?;
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    if audit.total_bytes >= MAX_STANDALONE_AOT_BYTES {
        return Err(format!("{tag}: ELF {} B >= limit", audit.total_bytes).into());
    }
    if audit.debug_bytes != 0 {
        return Err(format!("{tag}: non-zero debug bytes {}", audit.debug_bytes).into());
    }
    if !extract_elf_rpaths(&bytes)?.is_empty() {
        return Err(format!("{tag}: RPATH/RUNPATH leaked into stripped ELF").into());
    }
    let out = Command::new(&elf_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(format!("{tag}: AOT failed under ZED_RT_ASSERT_UNIQUE=1: {stderr}").into());
    }
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    if jit_out.live_objects != 0 {
        return Err(format!("{tag}: JIT leaked {} objects", jit_out.live_objects).into());
    }
    Ok(audit.total_bytes)
}

/// Fail-closed negative control proving a planted 4-way divergence is rejected.
pub fn assert_planted_divergence_fails() -> TestRes {
    let res = check_four_way_equality("neg_ctrl_planted_div", "42", "42", "42", "43");
    if res.is_ok() {
        return Err("planted 4-way divergence unexpectedly passed".into());
    }
    let res_jit = check_four_way_equality("neg_ctrl_planted_jit", "42", "42", "41", "42");
    if res_jit.is_ok() {
        return Err("planted post-PE JIT divergence unexpectedly passed".into());
    }
    Ok(())
}
