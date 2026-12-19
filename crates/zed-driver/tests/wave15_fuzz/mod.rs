//! Shared harness for Wave 15 adversarial 4-way differential SMT fuzzer
//! (`#158`-`#166` compiler & codegen passes) and Core-0 hardware-PMU scaling.

pub mod gen_a;
pub mod gen_b;

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, ScalingReport, WorkExpectation, WorkMetric, black_box,
    check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig,
    build_aot, compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_zir::FuncId;

pub type TestRes = Result<(), Box<dyn Error>>;
pub const CASES_PER_FAMILY: usize = 20;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Debug)]
pub struct Rng(u64);

impl Rng {
    pub const fn new(seed: u64) -> Self {
        Self(seed | 1)
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    pub fn range(&mut self, n: usize) -> usize {
        (self.next_u64() as usize) % n
    }
}

pub struct TempDirGuard(pub PathBuf);

impl TempDirGuard {
    pub fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_w15_fuzz_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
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

/// Runs 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
/// stripped AOT ELF < 1 MB`), and on `deep_elf` cases also audits `debug_bytes == 0`,
/// `0` RPATHs, `0` compiler symbols, and `live_objects() == 0`.
pub fn assert_4way_and_elf(tag: &str, src: &str, deep_elf: bool) -> Result<u64, Box<dyn Error>> {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)
        .map_err(|e| format!("{tag}: 4-way oracle failed: {e}\n--- SRC ---\n{src}"))?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag}: pre-PE"
    );
    assert_eq!(
        rep.kernel_canonical, rep.jit_post_pe_canonical,
        "{tag}: post-PE"
    );
    assert_eq!(rep.kernel_canonical, rep.aot_canonical, "{tag}: AOT");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: ELF >= 1 MB"
    );
    if !deep_elf {
        return Ok(rep.aot_size_bytes);
    }
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    let tmp = TempDirGuard::new(tag)?;
    let exe = tmp.0.join(tag);
    let mut bcfg = BuildConfig::new(exe.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
    let elf = fs::read(&exe)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "{tag}: stripped ELF kept debug bytes");
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "{tag}: RPATH leaked");
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "{tag}: JIT leaked heap objects");
    Ok(audit.total_bytes)
}

pub fn run_family_cases(prefix: &str, seed: u64, gen_fn: fn(usize, &mut Rng) -> String) -> TestRes {
    let mut rng = Rng::new(seed);
    let mut max_elf = 0u64;
    for idx in 0..CASES_PER_FAMILY {
        let src = gen_fn(idx, &mut rng);
        let tag = format!("{prefix}_{idx:02}");
        let sz = assert_4way_and_elf(&tag, &src, idx % 4 == 0)?;
        max_elf = max_elf.max(sz);
    }
    eprintln!(
        "[W15-FUZZ] {prefix}: {CASES_PER_FAMILY}/{CASES_PER_FAMILY} 4-way PASS (max_elf={max_elf} B)"
    );
    Ok(())
}

pub fn compile_jit_fn(
    tag: &str,
    src: &str,
    level: MiddleEndLevel,
    fn_name: &str,
) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::at(level), DotAssign)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: !matches!(level, MiddleEndLevel::Off),
            atoms: unit.atoms,
        },
    )?;
    let sym = unit.interner.get(fn_name).ok_or("missing entry symbol")?;
    let fid = jit.func_by_name(sym).ok_or("missing compiled function")?;
    Ok((jit, fid))
}

pub fn assert_pmu_linear(
    rep: &ScalingReport,
    bytes: BytesExpectation,
    max_w: f64,
    max_b: f64,
) -> TestRes {
    eprintln!(
        "[W15-PMU] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= max_w,
        "{}: work {:.2}x > {max_w:.2}x",
        rep.name,
        rep.work_ratio
    );
    rep.assert_bytes(bytes)?;
    if let BytesExpectation::MustAllocate = bytes {
        let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
        assert!(br <= max_b, "{}: bytes {:.2}x > {max_b:.2}x", rep.name, br);
    }
    Ok(())
}

pub fn assert_pmu_o1(rep: &ScalingReport, max_w: f64) -> TestRes {
    eprintln!(
        "[W15-PMU-O1] {} ({:?}): work={:.2}x ({} -> {}), bytes=({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_small,
        rep.bytes_large
    );
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    assert!(
        rep.work_ratio <= max_w,
        "{}: O(1) work {:.2}x > {max_w:.2}x",
        rep.name,
        rep.work_ratio
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

/// Verifies all 3 fail-closed negative controls: `neg_super` (quadratic),
/// `neg_sub` (LCG constant work), and `neg_alloc` (allocation polarity inversions).
pub fn assert_negative_controls(r_fused: &ScalingReport, r_alloc: &ScalingReport) -> TestRes {
    let neg_super = check_scaling(
        "w15_neg_super",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            let _ = black_box(acc);
        },
    );
    assert!(matches!(
        neg_super,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_sub = check_scaling(
        "w15_neg_sub_lcg",
        256,
        3,
        |n| n as u64,
        |&n| {
            let mut st = n ^ 0x9E37_79B9_7F4A_7C15;
            for _ in 0..64 {
                st = st
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
            }
            let _ = black_box(st);
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }),
        Err(BenchError::WorkBelowMinimum { .. })
    ));

    assert!(matches!(
        r_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        r_fused.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
