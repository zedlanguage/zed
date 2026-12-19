//! DOCS/TODO §6.1 x86-64 Lemire microarchitecture follow-ups audit:
//! 1. Decoupled 128/256-bit `AVX512VL` EVEX predication vs 512-bit ZMM (`v4+` only).
//! 2. `SimdSwizzleU8x16` (`pshufb`) strict `SSSE3` gating (no `SSE41` proxy).
//! 3. Pure-Zed `x64_full` encoding round-trips (`decode(encode(i)) == i`), 4-way `< 1 MB`
//!    stripped AOT ELF parity, and Core-0 hardware-PMU `1x -> 8x` scaling + negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling_fresh,
};
use zed_codegen::intrinsics::{TargetIntrinsicLowering, isa_for_tiers, target_intrinsic_lowering};
use zed_codegen::quant_simd::{LutQuantFormat, QuantKernelOp};
use zed_codegen::ssa_vec_backends::{
    X86IsaTier, active_x86_isa_tier, evex_vl_predication_supported, quant_isa_gate_ok,
    validate_evex_lane_gate, validate_quant_isa_gate, zmm512_supported,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    compile_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::intrinsics::{IntrinsicId, cpu_feat};
use zed_zir::intrinsics_tiers::{CpuTierSpec, TargetArch, required_feature_mask};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Bare Skylake-X host mask (`v3+` + `AVX512{F,BW,CD,DQ,VL}`, no `VBMI`/`VNNI`/`GFNI`).
const SKX_MASK: u64 = cpu_feat::X86_V3_PLUS
    | cpu_feat::AVX512F
    | cpu_feat::AVX512BW
    | cpu_feat::AVX512CD
    | cpu_feat::AVX512DQ
    | cpu_feat::AVX512VL;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_lemire_evex_ssse3_{tag}_{}_{}",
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

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn stage_x64_full(tag: &str, driver_src: &str) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let src_dir = repo_root().join("zed/backend/x64_full");
    let tmp = TempDirGuard::new(tag)?;
    fs::copy(
        src_dir.join("zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    let mut entries = Vec::new();
    for entry in fs::read_dir(&src_dir)? {
        let path = entry?.path();
        if path.extension().is_some_and(|e| e == "zed") {
            entries.push(path);
        }
    }
    entries.sort();
    for path in entries {
        let fname = path.file_name().ok_or("missing file name")?;
        fs::copy(&path, tmp.path().join(fname))?;
    }
    let entry = tmp.path().join("_lemire_audit_driver.zed");
    fs::write(&entry, driver_src)?;
    Ok((tmp, entry))
}

fn link_and_compile(tag: &str, entry: &Path) -> Result<(String, CompiledUnit), Box<dyn Error>> {
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(entry, &cfg)?;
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

fn compile_jit(unit: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?)
}

#[cfg(target_arch = "x86_64")]
fn has_isa_flag(tier: &CpuTierSpec, name: &str) -> Result<bool, Box<dyn Error>> {
    let isa = isa_for_tiers(OptLevel::Speed, false, std::slice::from_ref(tier), false)?;
    Ok(isa
        .isa_flags()
        .iter()
        .any(|v| v.name == name && v.as_bool() == Some(true)))
}

#[test]
fn lemire_evex_vl_and_ssse3_tier_dispatch_matrix() -> TestRes {
    // 1. Tier dispatch across v2+, v3, v3+, bare Skylake-X v4, and v4+.
    assert_eq!(
        active_x86_isa_tier(cpu_feat::SSE2),
        X86IsaTier::BaselineSse2
    );
    assert_eq!(
        active_x86_isa_tier(cpu_feat::X86_V2_PLUS),
        X86IsaTier::V2Plus
    );
    assert_eq!(active_x86_isa_tier(cpu_feat::X86_V3), X86IsaTier::V3Avx2);
    assert_eq!(
        active_x86_isa_tier(cpu_feat::X86_V3_PLUS),
        X86IsaTier::V3Plus
    );
    assert_eq!(active_x86_isa_tier(SKX_MASK), X86IsaTier::V3Plus);
    assert_eq!(
        active_x86_isa_tier(cpu_feat::X86_V4_PLUS),
        X86IsaTier::V4Plus
    );

    // 2. Decoupled 128/256-bit EVEX (`AVX512VL`) vs 512-bit ZMM (`v4+` only).
    assert!(!evex_vl_predication_supported(cpu_feat::X86_V3_PLUS));
    assert!(!zmm512_supported(cpu_feat::X86_V3_PLUS));
    assert!(evex_vl_predication_supported(SKX_MASK));
    assert!(!zmm512_supported(SKX_MASK));
    assert!(evex_vl_predication_supported(cpu_feat::X86_V4_PLUS));
    assert!(zmm512_supported(cpu_feat::X86_V4_PLUS));

    assert!(validate_evex_lane_gate(128, SKX_MASK).is_ok());
    assert!(validate_evex_lane_gate(256, SKX_MASK).is_ok());
    assert!(validate_evex_lane_gate(512, SKX_MASK).is_err());
    assert!(validate_evex_lane_gate(512, cpu_feat::X86_V4_PLUS).is_ok());
    assert!(validate_evex_lane_gate(128, cpu_feat::X86_V3_PLUS).is_err());
    assert!(validate_evex_lane_gate(256, cpu_feat::X86_V2_PLUS).is_err());

    // 3. `SimdSwizzleU8x16` (`pshufb`) strictly SSSE3-gated (no SSE4.1 proxy).
    let swizzle = IntrinsicId::SimdSwizzleU8x16;
    assert_eq!(
        required_feature_mask(TargetArch::X86_64, swizzle),
        cpu_feat::SSSE3
    );
    let ssse3_only = cpu_feat::SSE2 | cpu_feat::SSSE3;
    let sse41_only = cpu_feat::SSE2 | cpu_feat::SSE41 | cpu_feat::SSE42;
    assert!(matches!(
        target_intrinsic_lowering(TargetArch::X86_64, ssse3_only, swizzle),
        TargetIntrinsicLowering::NativeInst {
            clif_mnemonic: "pshufb",
            ..
        }
    ));
    assert_eq!(
        target_intrinsic_lowering(TargetArch::X86_64, sse41_only, swizzle),
        TargetIntrinsicLowering::FallbackToZedBody
    );
    let lut = QuantKernelOp::QuantLutDot {
        format: LutQuantFormat::I4,
    };
    assert!(quant_isa_gate_ok(lut, ssse3_only));
    assert!(validate_quant_isa_gate(lut, ssse3_only).is_ok());
    assert!(!quant_isa_gate_ok(lut, sse41_only));
    assert!(validate_quant_isa_gate(lut, sse41_only).is_err());

    for slug in ["v2+", "v3", "v3+", "v4", "v4+"] {
        let tier = CpuTierSpec::from_name(slug, TargetArch::X86_64)?;
        assert!(
            tier.supports_intrinsic(swizzle),
            "tier `{slug}` must support pshufb"
        );
    }

    #[cfg(target_arch = "x86_64")]
    {
        let skx_tier = CpuTierSpec::from_host_mask(TargetArch::X86_64, SKX_MASK);
        let ssse3_tier = CpuTierSpec::from_host_mask(TargetArch::X86_64, ssse3_only);
        let sse41_tier = CpuTierSpec::from_host_mask(TargetArch::X86_64, sse41_only);
        assert_eq!(skx_tier.vector_width_bits, 256);
        assert!(has_isa_flag(&skx_tier, "has_avx512vl")?);
        assert!(has_isa_flag(&ssse3_tier, "has_ssse3")?);
        assert!(!has_isa_flag(&sse41_tier, "has_ssse3")?);
    }
    Ok(())
}

#[test]
fn lemire_x64_full_roundtrip_4way_parity_and_stripped_aot_elf() -> TestRes {
    let drv = r#"
import samples.{evex_noncanonical_rejections, verify_evex_pred_roundtrip};
import tests_lemire_tiers.{
  x64_full_evex_invalid_ll_and_non_evex_rejected,
  x64_full_evex_vl_decoupled_from_zmm512,
  x64_full_evex_vl_encode_decode_roundtrip,
  x64_full_pshufb_ssse3_gating,
};

main() -> int {
  ok_tier = x64_full_pshufb_ssse3_gating()
    && x64_full_evex_vl_decoupled_from_zmm512()
    && x64_full_evex_vl_encode_decode_roundtrip()
    && x64_full_evex_invalid_ll_and_non_evex_rejected();
  rt = verify_evex_pred_roundtrip();
  rej = evex_noncanonical_rejections();
  if ok_tier && rt == 9 && rej == 8 then 0 else 1
}
"#;
    let (_tmp, entry) = stage_x64_full("4way", drv)?;
    let (linked, unit) = link_and_compile("x64_lemire_4way", &entry)?;
    let rep = verify_differential_with_mode(
        "x64_lemire_4way",
        &linked,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, "int:0");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} B >= {MAX_STANDALONE_AOT_BYTES} B",
        rep.aot_size_bytes
    );

    // Direct JIT check asserting zero Perceus RC leaks (`live_objects() == 0`).
    let jit = compile_jit(&unit)?;
    let sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(sym, &mut ctx, &[])?;
    let val = out
        .as_ref(&ctx.heap)?
        .as_word()
        .as_int()
        .ok_or("expected int")?;
    ctx.heap.release(out)?;
    assert_eq!(val, 0);
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak in 4way driver");
    Ok(())
}

fn log_scaling(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

#[test]
fn pmu_lemire_evex_vl_and_ssse3_scaling_1x_to_8x() -> TestRes {
    let drv = r#"
import tests_lemire_tiers_pmu.{
  bench_alloc_evex_vl_roundtrip_linear,
  bench_o1_evex_vl_and_ssse3_gate,
};

pmu_const(n: int) -> int = bench_o1_evex_vl_and_ssse3_gate(n);

pmu_linear(n: int) -> int = bench_alloc_evex_vl_roundtrip_linear(n);
"#;
    let (_tmp, entry) = stage_x64_full("pmu", drv)?;
    let (_linked, unit) = link_and_compile("x64_lemire_pmu", &entry)?;
    let jit = compile_jit(&unit)?;
    let sym_const = unit.interner.get("pmu_const").ok_or("missing pmu_const")?;
    let sym_lin = unit
        .interner
        .get("pmu_linear")
        .ok_or("missing pmu_linear")?;

    let rep_const = check_scaling_fresh(
        "x64_lemire_const_evex_vl_ssse3_probe_64_to_512",
        64,
        3,
        |n| (n, RtContext::new(DEFAULT_STACK_LIMIT)),
        |(n, mut ctx)| {
            let arg = OwnedWord::int(n as i64);
            let out = jit
                .call_by_name_owned(sym_const, &mut ctx, &[&arg])
                .expect("jit const");
            let v = out
                .as_ref(&ctx.heap)
                .expect("ref")
                .as_word()
                .as_int()
                .expect("int");
            ctx.heap.release(out).expect("release");
            assert_eq!(ctx.heap.live_objects(), 0, "RC leak in pmu_const");
            black_box(v);
        },
    )?;
    log_scaling(&rep_const);
    assert!(
        rep_const
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_ok()
    );
    assert!(rep_const.assert_bytes(BytesExpectation::ExpectZero).is_ok());

    let rep_lin = check_scaling_fresh(
        "x64_lemire_linear_evex_pshufb_roundtrip_64_to_512",
        64,
        3,
        |n| (n, RtContext::new(DEFAULT_STACK_LIMIT)),
        |(n, mut ctx)| {
            let arg = OwnedWord::int(n as i64);
            let out = jit
                .call_by_name_owned(sym_lin, &mut ctx, &[&arg])
                .expect("jit linear");
            let v = out
                .as_ref(&ctx.heap)
                .expect("ref")
                .as_word()
                .as_int()
                .expect("int");
            ctx.heap.release(out).expect("release");
            assert_eq!(ctx.heap.live_objects(), 0, "RC leak in pmu_linear");
            black_box(v);
        },
    )?;
    log_scaling(&rep_lin);
    assert!(
        rep_lin
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok()
    );
    assert!(rep_lin.assert_bytes(BytesExpectation::MustAllocate).is_ok());
    assert!(rep_lin.work_ratio <= PREFERRED_RATIO);
    if let Some(br) = rep_lin.bytes_ratio {
        assert!(br <= PREFERRED_RATIO);
    }
    Ok(())
}

#[test]
fn pmu_lemire_all_three_negative_controls_fail_closed() {
    // Negative control 1: quadratic O(n^2) work must fail closed (`WorkLimitExceeded`).
    let quad = check_scaling_fresh(
        "x64_lemire_neg_quadratic",
        64,
        3,
        |n| n,
        |n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    // Negative control 2: unexpected heap allocation on `ExpectZero` must fail closed.
    let alloc = check_scaling_fresh(
        "x64_lemire_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v.len());
        },
    )
    .expect("linear alloc succeeds");
    assert!(
        matches!(
            alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation"
    );

    // Negative control 3: zero allocation on `MustAllocate` must fail closed.
    let zero = check_scaling_fresh(
        "x64_lemire_neg_unexpected_zero_bytes",
        64,
        3,
        |n| n,
        |n| {
            let mut acc = 0usize;
            for i in 0..n {
                acc = acc.wrapping_add(i.wrapping_mul(31));
            }
            black_box(acc);
        },
    )
    .expect("linear zero-alloc succeeds");
    assert!(
        matches!(
            zero.assert_bytes(BytesExpectation::MustAllocate),
            Err(BenchError::UnexpectedZeroBytes { .. })
        ),
        "expected UnexpectedZeroBytes"
    );
}
