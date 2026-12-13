//! Integration & negative-control tests for Lemire x86-64 microarchitecture ISA flags:
//! 1. `SimdSwizzleU8x16` (`pshufb`) is strictly gated on `SSSE3` (`1 << 25`) — accepted on
//!    SSSE3-only CPUs (without SSE4.1) and rejected on SSE4.1-only / baseline CPUs (no `SSE41` proxy).
//! 2. `has_avx512vl` (128/256-bit EVEX predication) is decoupled from 512-bit auto-vectorization
//!    width (`v4+` is the sole 512-bit tier; bare Skylake-X `v4` stays 256-bit).

#![forbid(unsafe_code)]

use zed_codegen::OptLevel;
use zed_codegen::intrinsics::{TargetIntrinsicLowering, isa_for_tiers, target_intrinsic_lowering};
use zed_zir::intrinsics::{IntrinsicId, cpu_feat};
use zed_zir::intrinsics_tiers::{CpuTierSpec, TargetArch};

type TestRes = Result<(), Box<dyn std::error::Error>>;

#[cfg(target_arch = "x86_64")]
fn isa_flag(tier: &CpuTierSpec, name: &str) -> Result<bool, Box<dyn std::error::Error>> {
    let isa = isa_for_tiers(OptLevel::Speed, false, std::slice::from_ref(tier), false)?;
    Ok(isa
        .isa_flags()
        .iter()
        .any(|v| v.name == name && v.as_bool() == Some(true)))
}

#[test]
fn ssse3_only_accepts_swizzle_while_sse41_only_and_baseline_reject_without_proxy() -> TestRes {
    let ssse3_only =
        CpuTierSpec::from_host_mask(TargetArch::X86_64, cpu_feat::SSE2 | cpu_feat::SSSE3);
    let sse41_only =
        CpuTierSpec::from_host_mask(TargetArch::X86_64, cpu_feat::SSE2 | cpu_feat::SSE41);
    let baseline = CpuTierSpec::baseline(TargetArch::X86_64);

    assert!(matches!(
        target_intrinsic_lowering(
            TargetArch::X86_64,
            ssse3_only.req_mask,
            IntrinsicId::SimdSwizzleU8x16,
        ),
        TargetIntrinsicLowering::NativeInst {
            clif_mnemonic: "pshufb",
            ..
        }
    ));
    assert_eq!(
        target_intrinsic_lowering(
            TargetArch::X86_64,
            sse41_only.req_mask,
            IntrinsicId::SimdSwizzleU8x16,
        ),
        TargetIntrinsicLowering::FallbackToZedBody
    );
    assert_eq!(
        target_intrinsic_lowering(
            TargetArch::X86_64,
            baseline.req_mask,
            IntrinsicId::SimdSwizzleU8x16,
        ),
        TargetIntrinsicLowering::FallbackToZedBody
    );

    #[cfg(target_arch = "x86_64")]
    {
        assert!(isa_flag(&ssse3_only, "has_ssse3")?);
        assert!(!isa_flag(&ssse3_only, "has_sse41")?);
        // Negative control: SSE4.1 without SSSE3 must NOT set has_ssse3.
        assert!(!isa_flag(&sse41_only, "has_ssse3")?);
        assert!(!isa_flag(&baseline, "has_ssse3")?);
    }
    Ok(())
}

#[test]
fn multi_tier_and_avx512vl_decoupled_from_512_bit_auto_vec() -> TestRes {
    let multi = CpuTierSpec::parse_tier_list("multi", TargetArch::X86_64)?;
    let names: Vec<&str> = multi.iter().map(|t| t.name.as_str()).collect();
    let widths: Vec<u16> = multi.iter().map(|t| t.vector_width_bits).collect();
    assert_eq!(names, ["baseline", "v3+", "v4+"]);
    assert_eq!(widths, [128, 256, 512]);

    let skx = CpuTierSpec::from_host_mask(
        TargetArch::X86_64,
        cpu_feat::X86_V4
            | cpu_feat::AVX512BW
            | cpu_feat::AVX512CD
            | cpu_feat::AVX512DQ
            | cpu_feat::AVX512VL,
    );
    assert_eq!(skx.vector_width_bits, 256);

    #[cfg(target_arch = "x86_64")]
    {
        // Skylake-X keeps AVX512VL (128/256-bit EVEX predication) while staying 256-bit wide.
        assert!(isa_flag(&skx, "has_avx512vl")?);
        assert!(isa_flag(&skx, "has_ssse3")?);
        assert!(isa_flag(&multi[1], "has_ssse3")?);
        assert!(!isa_flag(&multi[1], "has_avx512f")?);
        assert!(isa_flag(&multi[2], "has_avx512f")?);
        assert!(isa_flag(&multi[2], "has_avx512vl")?);
        assert!(isa_flag(&multi[2], "has_avx512vbmi")?);
        assert!(isa_flag(&multi[2], "has_avx512vnni")?);
    }
    Ok(())
}
