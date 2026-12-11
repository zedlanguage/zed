//! Multi-target `--cpu-tiers` specifications, per-architecture feature masks,
//! and ZIR intrinsic side-table validation, hashing, and tree-shake remapping
//! (`R9-04b/target-intrinsics-rust`, `design/05-04 §5b.2–§5b.5`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{Digest, Domain, Hasher};

use crate::error::ZirError;
use crate::intrinsics::{IntrinsicId, cpu_feat};
use crate::ir::{FuncId, ZirModule};

/// Target ISA family for exhaustive intrinsic lowering and `--cpu-tiers` dispatch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TargetArch {
    /// 64-bit x86 (`x86-64` Intel & AMD).
    X86_64,
    /// 64-bit Arm (`AArch64`).
    Aarch64,
    /// 32-bit Arm without hardware FPU (`arm_softfp`, integer/CORDIC fallback).
    ArmSoftfp,
    /// 32-bit WebAssembly (`wasm32`).
    Wasm32,
    /// 64-bit RISC-V (`riscv64`).
    Riscv64,
}

impl TargetArch {
    /// Returns the compile-host [`TargetArch`].
    #[must_use]
    pub const fn host() -> Self {
        #[cfg(target_arch = "aarch64")]
        {
            Self::Aarch64
        }
        #[cfg(target_arch = "wasm32")]
        {
            Self::Wasm32
        }
        #[cfg(target_arch = "riscv64")]
        {
            Self::Riscv64
        }
        #[cfg(not(any(
            target_arch = "aarch64",
            target_arch = "wasm32",
            target_arch = "riscv64"
        )))]
        {
            Self::X86_64
        }
    }
}

/// One compiled CPU microarchitecture tier inside a single- or multi-target build.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CpuTierSpec {
    /// Canonical tier name (`"baseline"`, `"v3"`, `"v4"`, `"crypto"`, ...).
    pub name: String,
    /// Target architecture family.
    pub arch: TargetArch,
    /// Required ISA feature capability bits (`(host_mask & req_mask) == req_mask`).
    pub req_mask: u64,
    /// Active SIMD vector register width in bits (`64` scalar, `128`, `256`, `512`).
    pub vector_width_bits: u16,
    /// `true` when hardware data-independent timing (DOIT/DIT/`Zkt`) is active on this tier.
    pub ct_dit_active: bool,
}

impl CpuTierSpec {
    fn new_tier(
        name: &str,
        arch: TargetArch,
        req_mask: u64,
        vector_width_bits: u16,
        ct_dit_active: bool,
    ) -> Self {
        Self {
            name: name.to_owned(),
            arch,
            req_mask,
            vector_width_bits,
            ct_dit_active,
        }
    }

    /// Universal lowest-common-denominator baseline tier for `arch`.
    #[must_use]
    pub fn baseline(arch: TargetArch) -> Self {
        match arch {
            TargetArch::X86_64 => Self::new_tier("baseline", arch, cpu_feat::SSE2, 128, true),
            TargetArch::Aarch64 => Self::new_tier("baseline", arch, cpu_feat::NEON, 128, true),
            TargetArch::ArmSoftfp => Self::new_tier("softfp", arch, 0, 64, true),
            TargetArch::Wasm32 => Self::new_tier("baseline", arch, 0, 64, true),
            TargetArch::Riscv64 => Self::new_tier("rv64imac", arch, 0, 64, true),
        }
    }

    /// Resolves one named tier slug for `arch`.
    pub fn from_name(name: &str, arch: TargetArch) -> Result<Self, String> {
        let t = name.trim();
        let mk = |mask, width| Ok(Self::new_tier(t, arch, mask, width, true));
        match (arch, t) {
            (_, "baseline") => Ok(Self::baseline(arch)),
            (TargetArch::X86_64, "v2+") => mk(cpu_feat::X86_V2_PLUS, 128),
            (TargetArch::X86_64, "v3") => mk(cpu_feat::X86_V3, 256),
            (TargetArch::X86_64, "v3+") => mk(cpu_feat::X86_V3_PLUS, 256),
            (TargetArch::X86_64, "crypto") => mk(cpu_feat::X86_CRYPTO, 256),
            (TargetArch::X86_64, "v4") => mk(cpu_feat::X86_V4, 512),
            (TargetArch::X86_64, "v4+") => mk(cpu_feat::X86_V4_PLUS, 512),
            (TargetArch::Aarch64, "crypto") => mk(cpu_feat::AARCH64_CRYPTO, 128),
            (TargetArch::Aarch64, "sve2") => mk(cpu_feat::AARCH64_SVE2, 256),
            (TargetArch::ArmSoftfp, "softfp") => Ok(Self::baseline(arch)),
            (TargetArch::ArmSoftfp, "vfpv4-neon") => mk(cpu_feat::ARM_VFPV4_NEON, 128),
            (TargetArch::Wasm32, "simd128") => mk(cpu_feat::WASM_SIMD128, 128),
            (TargetArch::Riscv64, "rv64imac") => Ok(Self::baseline(arch)),
            (TargetArch::Riscv64, "rv64gc_zbb_zkt") => mk(cpu_feat::RV64GC_ZBB_ZKT, 64),
            _ => Err(format!("unknown CPU tier `{t}` for {arch:?}")),
        }
    }

    /// Parses a comma-separated `--cpu-tiers` specification (or `"multi"`),
    /// ensuring the universal baseline tier is always present at index `0`.
    pub fn parse_tier_list(spec: &str, arch: TargetArch) -> Result<Vec<Self>, String> {
        let raw = spec.trim();
        let expanded = if raw == "multi" {
            match arch {
                TargetArch::X86_64 => "baseline,v3,v4",
                TargetArch::Aarch64 => "baseline,crypto",
                TargetArch::ArmSoftfp => "softfp,vfpv4-neon",
                TargetArch::Wasm32 => "baseline,simd128",
                TargetArch::Riscv64 => "rv64imac,rv64gc_zbb_zkt",
            }
        } else {
            raw
        };
        let mut out = vec![Self::baseline(arch)];
        for part in expanded.split(',').filter(|s| !s.trim().is_empty()) {
            let tier = Self::from_name(part, arch)?;
            if !out.iter().any(|existing| existing.name == tier.name) {
                out.push(tier);
            }
        }
        Ok(out)
    }

    /// Builds a [`CpuTierSpec`] directly from a probed host capability bitmask.
    #[must_use]
    pub fn from_host_mask(arch: TargetArch, mask: u64) -> Self {
        let width = match arch {
            TargetArch::X86_64 => {
                if (mask & cpu_feat::AVX512F) != 0 {
                    512
                } else if (mask & cpu_feat::AVX2) != 0 {
                    256
                } else {
                    128
                }
            }
            TargetArch::Aarch64 => {
                if (mask & cpu_feat::ARM_SVE2) != 0 {
                    256
                } else {
                    128
                }
            }
            TargetArch::Wasm32 => 128,
            TargetArch::ArmSoftfp => {
                if (mask & cpu_feat::ARM_VFPV4_NEON) != 0 {
                    128
                } else {
                    64
                }
            }
            TargetArch::Riscv64 => 64,
        };
        let req_mask = mask | Self::baseline(arch).req_mask;
        let ct_dit = (mask & cpu_feat::DIT_DOIT) != 0;
        Self::new_tier("host", arch, req_mask, width, ct_dit)
    }

    /// Returns `true` when this tier's ISA + feature mask natively supports `id`.
    #[must_use]
    pub const fn supports_intrinsic(&self, id: IntrinsicId) -> bool {
        let req = required_feature_mask(self.arch, id);
        req != u64::MAX && (self.req_mask & req) == req
    }
}

/// Exhaustive wildcard-free required feature bitmask per `(TargetArch, IntrinsicId)`.
///
/// Returns `u64::MAX` when the architecture has no native instruction lowering
/// and must fall back to the pure-Zed implementation body.
#[must_use]
pub const fn required_feature_mask(arch: TargetArch, id: IntrinsicId) -> u64 {
    match arch {
        TargetArch::X86_64 => required_x86_64_mask(id),
        TargetArch::Aarch64 => required_aarch64_mask(id),
        TargetArch::ArmSoftfp => required_arm_softfp_mask(id),
        TargetArch::Wasm32 => required_wasm32_mask(id),
        TargetArch::Riscv64 => required_riscv64_mask(id),
    }
}

const fn required_x86_64_mask(id: IntrinsicId) -> u64 {
    use IntrinsicId as I;
    match id {
        I::BitPopcount => cpu_feat::POPCNT,
        I::BitClz => cpu_feat::LZCNT,
        I::BitCtz => cpu_feat::BMI1,
        I::BitRotl | I::BitRotr | I::BitBswap | I::BitBitreverse => 0,
        I::MathSqrt | I::MathAbs | I::MathCopysign | I::MathMinIeee | I::MathMaxIeee => {
            cpu_feat::SSE2
        }
        I::MathFma => cpu_feat::FMA,
        I::MathFloor | I::MathCeil | I::MathTrunc | I::MathRoundEven | I::SimdSwizzleU8x16 => {
            cpu_feat::SSE41
        }
        I::CryptoCrc32cStep => cpu_feat::SSE42,
        I::CryptoAesEncRound | I::CryptoAesDecRound => cpu_feat::AES,
        I::CryptoSha256Compress => cpu_feat::SHA,
        I::CryptoClmul => cpu_feat::PCLMULQDQ,
        I::BytesMemchr | I::BytesUtf8Validate | I::SimdDotI8 => cpu_feat::AVX2,
    }
}

const fn required_aarch64_mask(id: IntrinsicId) -> u64 {
    use IntrinsicId as I;
    match id {
        I::BitPopcount
        | I::BitClz
        | I::BitCtz
        | I::BitRotl
        | I::BitRotr
        | I::BitBswap
        | I::BitBitreverse
        | I::MathSqrt
        | I::MathFma
        | I::MathAbs
        | I::MathFloor
        | I::MathCeil
        | I::MathTrunc
        | I::MathRoundEven
        | I::MathCopysign
        | I::MathMinIeee
        | I::MathMaxIeee
        | I::BytesMemchr
        | I::BytesUtf8Validate
        | I::SimdSwizzleU8x16 => cpu_feat::NEON,
        I::CryptoCrc32cStep => cpu_feat::ARM_CRC32,
        I::CryptoAesEncRound | I::CryptoAesDecRound => cpu_feat::ARM_AES,
        I::CryptoSha256Compress => cpu_feat::ARM_SHA2,
        I::CryptoClmul => cpu_feat::ARM_PMULL,
        I::SimdDotI8 => cpu_feat::ARM_DOTPROD,
    }
}

const fn required_arm_softfp_mask(id: IntrinsicId) -> u64 {
    use IntrinsicId as I;
    match id {
        I::BitClz | I::BitCtz | I::BitRotl | I::BitRotr | I::BitBswap | I::BitBitreverse => 0,
        I::BitPopcount
        | I::MathSqrt
        | I::MathFma
        | I::MathAbs
        | I::MathFloor
        | I::MathCeil
        | I::MathTrunc
        | I::MathRoundEven
        | I::MathCopysign
        | I::MathMinIeee
        | I::MathMaxIeee
        | I::BytesMemchr
        | I::BytesUtf8Validate
        | I::SimdSwizzleU8x16
        | I::SimdDotI8 => cpu_feat::ARM_VFPV4_NEON,
        I::CryptoCrc32cStep
        | I::CryptoAesEncRound
        | I::CryptoAesDecRound
        | I::CryptoSha256Compress
        | I::CryptoClmul => u64::MAX,
    }
}

const fn required_wasm32_mask(id: IntrinsicId) -> u64 {
    use IntrinsicId as I;
    match id {
        I::BitPopcount
        | I::BitClz
        | I::BitCtz
        | I::BitRotl
        | I::BitRotr
        | I::MathSqrt
        | I::MathAbs
        | I::MathFloor
        | I::MathCeil
        | I::MathTrunc
        | I::MathRoundEven
        | I::MathCopysign
        | I::MathMinIeee
        | I::MathMaxIeee => 0,
        I::SimdSwizzleU8x16 | I::BytesMemchr | I::BytesUtf8Validate | I::SimdDotI8 => {
            cpu_feat::WASM_SIMD128
        }
        I::BitBswap
        | I::BitBitreverse
        | I::MathFma
        | I::CryptoCrc32cStep
        | I::CryptoAesEncRound
        | I::CryptoAesDecRound
        | I::CryptoSha256Compress
        | I::CryptoClmul => u64::MAX,
    }
}

const fn required_riscv64_mask(id: IntrinsicId) -> u64 {
    use IntrinsicId as I;
    match id {
        I::BitPopcount
        | I::BitClz
        | I::BitCtz
        | I::BitRotl
        | I::BitRotr
        | I::BitBswap
        | I::BitBitreverse => cpu_feat::RV_ZBB,
        I::MathSqrt
        | I::MathFma
        | I::MathAbs
        | I::MathCopysign
        | I::MathMinIeee
        | I::MathMaxIeee => cpu_feat::RV_FPU,
        I::MathFloor
        | I::MathCeil
        | I::MathTrunc
        | I::MathRoundEven
        | I::CryptoCrc32cStep
        | I::CryptoAesEncRound
        | I::CryptoAesDecRound
        | I::CryptoSha256Compress
        | I::CryptoClmul
        | I::BytesMemchr
        | I::BytesUtf8Validate
        | I::SimdSwizzleU8x16
        | I::SimdDotI8 => u64::MAX,
    }
}

/// Tag associating a top-level ZIR function with its canonical `@intrinsic("<id>")`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct IntrinsicTag {
    /// Function holding the pure-Zed fallback body.
    pub func: FuncId,
    /// Canonical intrinsic identity.
    pub id: IntrinsicId,
}

/// Multi-target dispatch entry binding `(base_func, tier_idx)` to its specialized
/// per-tier function variant (`fn__tierK`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TierVariantEntry {
    /// Original unspecialized base function ID.
    pub base_func: FuncId,
    /// Index into [`ZirModule::cpu_tiers`].
    pub tier_idx: u16,
    /// Specialized function ID compiled for `cpu_tiers[tier_idx]`.
    pub variant_func: FuncId,
}

/// Validates intrinsic tags, `@cryptosafe` tags, and multi-tier dispatch entries.
pub(crate) fn validate_intrinsics_metadata(module: &ZirModule) -> Result<(), ZirError> {
    let fcount = module.funcs.len();
    let check_fid = |func: FuncId| -> Result<(), ZirError> {
        if func.index() >= fcount {
            return Err(ZirError::FuncOutOfBounds {
                func,
                count: fcount,
            });
        }
        Ok(())
    };
    for tag in &module.intrinsics {
        check_fid(tag.func)?;
    }
    for &fid in module.cryptosafe_funcs.iter().chain(&module.memoized_funcs) {
        check_fid(fid)?;
    }
    for tv in &module.tier_variants {
        check_fid(tv.base_func)?;
        check_fid(tv.variant_func)?;
    }
    Ok(())
}

/// Mixes intrinsic, `@cryptosafe`, `@memoized`, and multi-tier side-tables into the module digest
/// (returns `base` unchanged when all five tables are empty).
#[must_use]
pub(crate) fn mix_intrinsics_digest(mut base: Digest, module: &ZirModule) -> Digest {
    if !(module.intrinsics.is_empty()
        && module.cryptosafe_funcs.is_empty()
        && module.cpu_tiers.is_empty()
        && module.tier_variants.is_empty())
    {
        let mut h = Hasher::new(Domain::Zir);
        h.write_tag(0xA7);
        h.write_digest(base);
        h.write_u64(module.intrinsics.len() as u64);
        for tag in &module.intrinsics {
            h.write_u32(tag.func.0);
            h.write_u32(u32::from(tag.id.to_u16()));
        }
        h.write_u64(module.cryptosafe_funcs.len() as u64);
        for &fid in &module.cryptosafe_funcs {
            h.write_u32(fid.0);
        }
        h.write_u64(module.cpu_tiers.len() as u64);
        for tier in &module.cpu_tiers {
            h.write_str(&tier.name);
            h.write_u64(tier.req_mask);
            h.write_u32(u32::from(tier.vector_width_bits));
            h.write_bool(tier.ct_dit_active);
        }
        h.write_u64(module.tier_variants.len() as u64);
        for tv in &module.tier_variants {
            h.write_u32(tv.base_func.0);
            h.write_u32(u32::from(tv.tier_idx));
            h.write_u32(tv.variant_func.0);
        }
        base = h.finish();
    }
    crate::ir::mix_memoized_digest(base, &module.memoized_funcs)
}

/// Compacts and remaps intrinsic, `@cryptosafe`, and multi-tier dispatch side-tables
/// across [`crate::tree_shake_module`].
pub(crate) fn remap_intrinsics_metadata(
    module: &ZirModule,
    func_remap: &[Option<FuncId>],
    shaken: &mut ZirModule,
) {
    for tag in &module.intrinsics {
        if let Some(func) = func_remap.get(tag.func.index()).copied().flatten() {
            shaken.intrinsics.push(IntrinsicTag { func, id: tag.id });
        }
    }
    crate::ir::remap_func_id_list(
        &module.cryptosafe_funcs,
        func_remap,
        &mut shaken.cryptosafe_funcs,
    );
    crate::ir::remap_func_id_list(
        &module.memoized_funcs,
        func_remap,
        &mut shaken.memoized_funcs,
    );
    shaken.cpu_tiers = module.cpu_tiers.clone();
    for tv in &module.tier_variants {
        if let (Some(base_func), Some(variant_func)) = (
            func_remap.get(tv.base_func.index()).copied().flatten(),
            func_remap.get(tv.variant_func.index()).copied().flatten(),
        ) {
            shaken.tier_variants.push(TierVariantEntry {
                base_func,
                tier_idx: tv.tier_idx,
                variant_func,
            });
        }
    }
}
