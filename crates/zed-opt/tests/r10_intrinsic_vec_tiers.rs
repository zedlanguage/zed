//! Integration tests for [`zed_opt::simd_target_for_tier`]: `v4+` is the sole x86-64
//! 512-bit EVL auto-vectorization target (bare Skylake-X `v4` stays 256-bit).

#![forbid(unsafe_code)]

use zed_opt::{SimdTargetSpec, simd_target_for_tier, tier_wrapper_tile_and_unroll};
use zed_zir::intrinsics::cpu_feat;
use zed_zir::intrinsics_tiers::{CpuTierSpec, TargetArch};

type TestRes = Result<(), Box<dyn std::error::Error>>;

#[test]
fn only_full_v4_plus_selects_512_bit_evl() -> TestRes {
    let v4p = CpuTierSpec::from_name("v4+", TargetArch::X86_64)?;
    let v4 = CpuTierSpec::from_name("v4", TargetArch::X86_64)?;
    let v3p = CpuTierSpec::from_name("v3+", TargetArch::X86_64)?;
    let base = CpuTierSpec::baseline(TargetArch::X86_64);
    assert_eq!(simd_target_for_tier(&v4p), SimdTargetSpec::avx512_evl());
    // Negative control: bare `AVX512F` (`v4`) previously selected 512-bit EVL.
    assert_eq!(simd_target_for_tier(&v4), SimdTargetSpec::avx2());
    assert_eq!(simd_target_for_tier(&v3p), SimdTargetSpec::avx2());
    assert_eq!(simd_target_for_tier(&base).vector_bits, 128);
    assert_eq!(tier_wrapper_tile_and_unroll(&v4p).0, 64);
    assert_eq!(tier_wrapper_tile_and_unroll(&v4).0, 32);
    let skx_host = CpuTierSpec::from_host_mask(
        TargetArch::X86_64,
        cpu_feat::X86_V4 | cpu_feat::AVX512BW | cpu_feat::AVX512VL,
    );
    assert_eq!(simd_target_for_tier(&skx_host), SimdTargetSpec::avx2());
    Ok(())
}
