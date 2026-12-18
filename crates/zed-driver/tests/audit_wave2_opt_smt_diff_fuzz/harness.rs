//! Deterministic seeded PRNG, 4-way differential + bit-exact `f64` oracle, and
//! stripped standalone AOT ELF audit helpers for the Wave 2 adversarial fuzzer.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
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
            "zed_wave2_fuzz_{label}_{}_{id}",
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

/// Verifies 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
/// stripped AOT ELF < 1 MB`, `live_objects() == 0`).
pub fn assert_4way_program(tag: &str, src: &str) -> Result<OracleReport, Box<dyn Error>> {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)
        .map_err(|e| format!("{tag}: 4-way oracle failed: {e}\n--- SOURCE ---\n{src}"))?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag}: kernel vs pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.kernel_canonical, rep.jit_post_pe_canonical,
        "{tag}: kernel vs post-PE JIT mismatch"
    );
    assert_eq!(
        rep.kernel_canonical, rep.aot_canonical,
        "{tag}: kernel vs stripped AOT ELF mismatch"
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {} B >= {} B",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    Ok(rep)
}

/// Verifies 4-way parity AND checks raw bit-exact `Off` vs `Release` JIT output
/// (catching any `-0.0` vs `+0.0`, subnormal, or `NaN` reassociation drift).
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
    assert_eq!(off_out.live_objects, 0, "{tag}: Off JIT leaked objects");
    assert_eq!(rel_out.live_objects, 0, "{tag}: Release JIT leaked objects");
    assert_eq!(
        off_out.canonical, rel_out.canonical,
        "{tag}: Off vs Release JIT canonical mismatch"
    );
    assert_eq!(
        off_out.surface, rel_out.surface,
        "{tag}: Off vs Release JIT surface mismatch"
    );
    Ok(rep)
}

/// Deeply audits a stripped standalone AOT ELF binary: `< 1 MB`, `0` debug bytes,
/// `0` compiler symbols from `COMPILER_SYMBOL_DENYLIST`, `0` RPATHs, and `live_objects() == 0`.
pub fn assert_elf_and_zero_leaks(tag: &str, src: &str) -> Result<u64, Box<dyn Error>> {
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
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(
        audit.debug_bytes, 0,
        "{tag}: non-zero debug bytes in stripped ELF"
    );
    assert!(
        extract_elf_rpaths(&bytes)?.is_empty(),
        "{tag}: RPATH/RUNPATH leaked into stripped ELF"
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "{tag}: JIT leaked heap objects");
    Ok(audit.total_bytes)
}
