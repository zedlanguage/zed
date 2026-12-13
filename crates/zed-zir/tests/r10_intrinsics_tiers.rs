//! Integration tests for [`zed_zir::intrinsics_tiers`] Lemire x86-64 tier expansion
//! (`multi` = `baseline,v3+,v4+`), `v4+`-only 512-bit vector width, host-mask width
//! selection, and `SSSE3`-gated `simd.swizzle_u8x16` (`pshufb`).

#![forbid(unsafe_code)]

use zed_zir::intrinsics::{IntrinsicId, cpu_feat};
use zed_zir::intrinsics_tiers::{CpuTierSpec, TargetArch, required_feature_mask};

type TestRes = Result<(), Box<dyn std::error::Error>>;

#[test]
fn multi_expands_to_baseline_v3_plus_v4_plus_with_128_256_512_widths() -> TestRes {
    let tiers = CpuTierSpec::parse_tier_list("multi", TargetArch::X86_64)?;
    let names: Vec<&str> = tiers.iter().map(|t| t.name.as_str()).collect();
    let widths: Vec<u16> = tiers.iter().map(|t| t.vector_width_bits).collect();
    assert_eq!(names, ["baseline", "v3+", "v4+"]);
    assert_eq!(widths, [128, 256, 512]);
    assert_eq!(tiers[1].req_mask, cpu_feat::X86_V3_PLUS);
    assert_eq!(tiers[2].req_mask, cpu_feat::X86_V4_PLUS);
    // Negative control: the legacy `baseline,v3,v4` expansion is gone.
    assert!(!names.contains(&"v3") && !names.contains(&"v4"));
    // Other architectures keep their `multi` expansions.
    let a64 = CpuTierSpec::parse_tier_list(" multi ", TargetArch::Aarch64)?;
    assert_eq!(a64.len(), 2);
    assert_eq!(a64[1].name, "crypto");
    Ok(())
}

#[test]
fn v4_plus_is_the_sole_512_bit_named_tier() -> TestRes {
    let v4 = CpuTierSpec::from_name("v4", TargetArch::X86_64)?;
    let v4p = CpuTierSpec::from_name("v4+", TargetArch::X86_64)?;
    assert_eq!(v4.vector_width_bits, 256);
    assert_eq!(v4.req_mask, cpu_feat::X86_V4);
    assert_eq!(v4p.vector_width_bits, 512);
    for slug in ["baseline", "v2+", "v3", "v3+", "crypto", "v4"] {
        let t = CpuTierSpec::from_name(slug, TargetArch::X86_64)?;
        assert!(
            t.vector_width_bits < 512,
            "`{slug}` must not auto-vectorize at 512 bits"
        );
    }
    assert!(CpuTierSpec::from_name("v5", TargetArch::X86_64).is_err());
    Ok(())
}

#[test]
fn from_host_mask_promotes_512_only_on_full_v4_plus() {
    let skx = cpu_feat::X86_V4 | cpu_feat::AVX512BW | cpu_feat::AVX512DQ | cpu_feat::AVX512VL;
    let w = |m| CpuTierSpec::from_host_mask(TargetArch::X86_64, m).vector_width_bits;
    assert_eq!(w(skx), 256);
    assert_eq!(w(cpu_feat::AVX512F), 128);
    assert_eq!(w(cpu_feat::X86_V4_PLUS), 512);
    assert_eq!(w(cpu_feat::X86_V4_PLUS & !cpu_feat::AVX512VBMI), 256);
    assert_eq!(w(cpu_feat::X86_V3), 256);
    assert_eq!(w(cpu_feat::SSE2), 128);
}

#[test]
fn swizzle_requires_ssse3_and_every_composite_tier_carries_it() -> TestRes {
    let req = required_feature_mask(TargetArch::X86_64, IntrinsicId::SimdSwizzleU8x16);
    assert_eq!(req, cpu_feat::SSSE3);
    for mask in [
        cpu_feat::X86_V2_PLUS,
        cpu_feat::X86_V3,
        cpu_feat::X86_V3_PLUS,
        cpu_feat::X86_V4,
        cpu_feat::X86_V4_PLUS,
        cpu_feat::X86_CRYPTO,
    ] {
        assert_eq!(
            mask & cpu_feat::SSSE3,
            cpu_feat::SSSE3,
            "mask {mask:#x} lacks SSSE3"
        );
    }
    for slug in ["v2+", "v3", "v3+", "crypto", "v4", "v4+"] {
        let t = CpuTierSpec::from_name(slug, TargetArch::X86_64)?;
        assert!(
            t.supports_intrinsic(IntrinsicId::SimdSwizzleU8x16),
            "`{slug}`"
        );
    }
    // Negative controls: SSE4.1 alone no longer satisfies `pshufb`; baseline SSE2 never did.
    let sse41_only = CpuTierSpec::from_host_mask(TargetArch::X86_64, cpu_feat::SSE41);
    assert!(!sse41_only.supports_intrinsic(IntrinsicId::SimdSwizzleU8x16));
    assert!(sse41_only.supports_intrinsic(IntrinsicId::MathFloor));
    let base = CpuTierSpec::baseline(TargetArch::X86_64);
    assert!(!base.supports_intrinsic(IntrinsicId::SimdSwizzleU8x16));
    Ok(())
}
