//! Deterministic seeded PRNG, 4-way differential oracle wrapper, stripped AOT
//! ELF + zero-leak verifier, and static rejection helper for Wave 5 fuzzing.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, OracleReport, RunConfig,
    build_aot, compile_source_with_mode, run_jit, verify_differential_with_mode,
};

pub type TestRes = Result<(), Box<dyn Error>>;

/// Deterministic xorshift64* PRNG with zero external dependencies.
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

    pub fn gen_i64_range(&mut self, lo: i64, hi_incl: i64) -> i64 {
        let span = (hi_incl - lo + 1) as usize;
        lo + (self.gen_range(span) as i64)
    }

    pub fn gen_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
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
            "zed_wave5_fuzz_{label}_{}_{id}",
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
/// stripped AOT ELF < 1 MB`).
pub fn assert_4way_program(tag: &str, src: &str) -> Result<OracleReport, Box<dyn Error>> {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)
        .map_err(|e| format!("{tag}: 4-way oracle failed: {e}\n--- SOURCE ---\n{src}"))?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag}: kernel vs pre-PE JIT mismatch\n--- SOURCE ---\n{src}"
    );
    assert_eq!(
        rep.kernel_canonical, rep.jit_post_pe_canonical,
        "{tag}: kernel vs post-PE JIT mismatch\n--- SOURCE ---\n{src}"
    );
    assert_eq!(
        rep.kernel_canonical, rep.aot_canonical,
        "{tag}: kernel vs stripped AOT ELF mismatch\n--- SOURCE ---\n{src}"
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {} B >= {} B",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    Ok(rep)
}

/// Audits the stripped standalone AOT ELF (`0` compiler symbols, `0` debug bytes,
/// `0` RPATHs, `< 1 MB`) and verifies `live_objects() == 0` under JIT execution.
pub fn assert_elf_and_zero_leaks(tag: &str, src: &str) -> TestRes {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)
        .map_err(|e| format!("{tag}: compile failed: {e}\n--- SOURCE ---\n{src}"))?;
    let jit_out = run_jit(&unit, &RunConfig::default(), None)
        .map_err(|e| format!("{tag}: JIT run failed: {e}\n--- SOURCE ---\n{src}"))?;
    assert_eq!(
        jit_out.live_objects, 0,
        "{tag}: live_objects={} != 0",
        jit_out.live_objects
    );

    let tmp = TempDirGuard::new(tag)?;
    let bin = tmp.0.join(format!("{tag}.elf"));
    let mut bcfg = BuildConfig::new(&bin);
    bcfg.strip = true;
    let built = build_aot(&unit, &bcfg)
        .map_err(|e| format!("{tag}: build_aot failed: {e}\n--- SOURCE ---\n{src}"))?;
    let bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )
    .map_err(|e| format!("{tag}: ELF audit failed: {e}"))?;
    assert_eq!(
        audit.debug_bytes, 0,
        "{tag}: non-zero debug_bytes={}",
        audit.debug_bytes
    );
    let rpaths = extract_elf_rpaths(&bytes)?;
    assert!(rpaths.is_empty(), "{tag}: unexpected RPATHs: {rpaths:?}");
    Ok(())
}

/// Verifies that invalid or removed surface syntax is statically rejected
/// (optionally checking for an expected diagnostic code).
pub fn assert_compile_rejected(tag: &str, src: &str, want_code: Option<&str>) -> TestRes {
    match compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign) {
        Ok(unit) => {
            let diags = unit.diagnostics.as_slice();
            assert!(
                !diags.is_empty() && unit.residual().is_none(),
                "{tag}: expected compile rejection, but succeeded cleanly\n{src}"
            );
            if let Some(code) = want_code {
                assert!(
                    diags.iter().any(|d| d.code == code),
                    "{tag}: expected diagnostic code `{code}`, got: {diags:?}"
                );
            }
            Ok(())
        }
        Err(err) => {
            if let Some(code) = want_code {
                let msg = format!("{err}");
                assert!(
                    msg.contains(code),
                    "{tag}: expected diagnostic code `{code}`, got:\n{msg}"
                );
            }
            Ok(())
        }
    }
}
