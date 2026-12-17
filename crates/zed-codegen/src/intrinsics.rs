//! Exhaustive target-architecture intrinsic lowering manifest, `@cryptosafe`
//! DOIT/DIT/`Zkt` gating, and per-tier Cranelift ISA construction
//! (`R9-04b/target-intrinsics-rust`, `design/05-04 §5b.2–§5b.4`).

#![forbid(unsafe_code)]

use cranelift_codegen::isa::{self, OwnedTargetIsa};
use cranelift_codegen::settings::{self, Configurable};
use zed_zir::{
    CpuTierSpec, FuncId, IntrinsicId, TargetArch, ZirModule, cpu_feat, required_feature_mask,
};

use crate::{CodegenError, OptLevel, target_err};

/// Lowering disposition for a single `(TargetArch, CpuTierSpec, IntrinsicId)` call site.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TargetIntrinsicLowering {
    /// Lower directly into a native hardware instruction sequence.
    NativeInst {
        /// Canonical Cranelift / target instruction mnemonic for inspection and verification.
        clif_mnemonic: &'static str,
        /// Required target capability bitmask (`zed_zir::cpu_feat`).
        req_mask: u64,
        /// `true` iff the hardware instruction executes in data-independent time.
        const_time_safe: bool,
        /// `true` iff `@cryptosafe` / `#secret` requires active hardware DIT/DOIT/`Zkt`.
        dit_required: bool,
    },
    /// Fall back to the verified pure-Zed implementation body.
    FallbackToZedBody,
}

impl TargetIntrinsicLowering {
    /// Returns `true` when this lowering emits a native hardware instruction.
    #[inline]
    #[must_use]
    pub const fn is_native(self) -> bool {
        matches!(self, Self::NativeInst { .. })
    }
}

const fn make_lowering(
    tier_mask: u64,
    req_mask: u64,
    clif_mnemonic: &'static str,
    const_time_safe: bool,
    dit_required: bool,
) -> TargetIntrinsicLowering {
    if req_mask != u64::MAX && (tier_mask & req_mask) == req_mask {
        TargetIntrinsicLowering::NativeInst {
            clif_mnemonic,
            req_mask,
            const_time_safe,
            dit_required,
        }
    } else {
        TargetIntrinsicLowering::FallbackToZedBody
    }
}

/// Exhaustive, wildcard-free lowering decision for `(arch, tier_mask, id)`
/// across all 5 [`TargetArch`] families and all 26 [`IntrinsicId`] variants.
#[must_use]
pub const fn target_intrinsic_lowering(
    arch: TargetArch,
    tier_mask: u64,
    id: IntrinsicId,
) -> TargetIntrinsicLowering {
    match arch {
        TargetArch::X86_64 => lowering_x86_64(tier_mask, id),
        TargetArch::Aarch64 => lowering_aarch64(tier_mask, id),
        TargetArch::ArmSoftfp => lowering_arm_softfp(tier_mask, id),
        TargetArch::Wasm32 => lowering_wasm32(tier_mask, id),
        TargetArch::Riscv64 => lowering_riscv64(tier_mask, id),
    }
}

const fn lowering_x86_64(mask: u64, id: IntrinsicId) -> TargetIntrinsicLowering {
    use IntrinsicId as I;
    let req = required_feature_mask(TargetArch::X86_64, id);
    let ct = id.signature().const_time_safe;
    match id {
        I::BitPopcount => make_lowering(mask, req, "popcnt", ct, true),
        I::BitClz => make_lowering(mask, req, "clz", ct, true),
        I::BitCtz => make_lowering(mask, req, "ctz", ct, true),
        I::BitRotl => make_lowering(mask, req, "rotl", ct, true),
        I::BitRotr => make_lowering(mask, req, "rotr", ct, true),
        I::BitBswap => make_lowering(mask, req, "bswap", ct, true),
        I::BitBitreverse => make_lowering(mask, req, "bitrev", ct, true),
        I::MathSqrt => make_lowering(mask, req, "sqrt", false, true),
        I::MathFma => make_lowering(mask, req, "fma", ct, true),
        I::MathAbs => make_lowering(mask, req, "fabs", ct, true),
        I::MathFloor => make_lowering(mask, req, "floor", ct, true),
        I::MathCeil => make_lowering(mask, req, "ceil", ct, true),
        I::MathTrunc => make_lowering(mask, req, "trunc", ct, true),
        I::MathRoundEven => make_lowering(mask, req, "nearest", ct, true),
        I::MathCopysign => make_lowering(mask, req, "fcopysign", ct, true),
        I::MathMinIeee => make_lowering(mask, req, "fmin", ct, true),
        I::MathMaxIeee => make_lowering(mask, req, "fmax", ct, true),
        I::CryptoCrc32cStep => make_lowering(mask, req, "crc32", ct, true),
        I::CryptoAesEncRound => make_lowering(mask, req, "aesenc", ct, true),
        I::CryptoAesDecRound => make_lowering(mask, req, "aesdec", ct, true),
        I::CryptoSha256Compress => make_lowering(mask, req, "sha256rnds2", ct, true),
        I::CryptoClmul => make_lowering(mask, req, "pclmulqdq", ct, true),
        I::BytesMemchr => make_lowering(mask, req, "vpcmpeqb", ct, false),
        I::BytesUtf8Validate => make_lowering(mask, req, "vpshufb", ct, false),
        I::SimdSwizzleU8x16 => make_lowering(mask, req, "pshufb", ct, true),
        I::SimdDotI8 => make_lowering(mask, req, "vpmaddubsw", ct, true),
    }
}

const fn lowering_aarch64(mask: u64, id: IntrinsicId) -> TargetIntrinsicLowering {
    use IntrinsicId as I;
    let req = required_feature_mask(TargetArch::Aarch64, id);
    let ct = id.signature().const_time_safe;
    match id {
        I::BitPopcount => make_lowering(mask, req, "cnt", ct, true),
        I::BitClz => make_lowering(mask, req, "clz", ct, true),
        I::BitCtz => make_lowering(mask, req, "rbit+clz", ct, true),
        I::BitRotl => make_lowering(mask, req, "ror", ct, true),
        I::BitRotr => make_lowering(mask, req, "ror", ct, true),
        I::BitBswap => make_lowering(mask, req, "rev", ct, true),
        I::BitBitreverse => make_lowering(mask, req, "rbit", ct, true),
        I::MathSqrt => make_lowering(mask, req, "fsqrt", false, true),
        I::MathFma => make_lowering(mask, req, "fmadd", ct, true),
        I::MathAbs => make_lowering(mask, req, "fabs", ct, true),
        I::MathFloor => make_lowering(mask, req, "frintm", ct, true),
        I::MathCeil => make_lowering(mask, req, "frintp", ct, true),
        I::MathTrunc => make_lowering(mask, req, "frintz", ct, true),
        I::MathRoundEven => make_lowering(mask, req, "frintn", ct, true),
        I::MathCopysign => make_lowering(mask, req, "fcopysign", ct, true),
        I::MathMinIeee => make_lowering(mask, req, "fmin", ct, true),
        I::MathMaxIeee => make_lowering(mask, req, "fmax", ct, true),
        I::CryptoCrc32cStep => make_lowering(mask, req, "crc32c", ct, true),
        I::CryptoAesEncRound => make_lowering(mask, req, "aese+aesmc", ct, true),
        I::CryptoAesDecRound => make_lowering(mask, req, "aesd+aesimc", ct, true),
        I::CryptoSha256Compress => make_lowering(mask, req, "sha256h", ct, true),
        I::CryptoClmul => make_lowering(mask, req, "pmull", ct, true),
        I::BytesMemchr => make_lowering(mask, req, "cmeq", ct, false),
        I::BytesUtf8Validate => make_lowering(mask, req, "tbl", ct, false),
        I::SimdSwizzleU8x16 => make_lowering(mask, req, "tbl", ct, true),
        I::SimdDotI8 => make_lowering(mask, req, "sdot", ct, true),
    }
}

const fn lowering_arm_softfp(mask: u64, id: IntrinsicId) -> TargetIntrinsicLowering {
    use IntrinsicId as I;
    let req = required_feature_mask(TargetArch::ArmSoftfp, id);
    let ct = id.signature().const_time_safe;
    match id {
        I::BitPopcount => make_lowering(mask, req, "vcnt", ct, true),
        I::BitClz => make_lowering(mask, req, "clz", ct, true),
        I::BitCtz => make_lowering(mask, req, "rbit+clz", ct, true),
        I::BitRotl => make_lowering(mask, req, "ror", ct, true),
        I::BitRotr => make_lowering(mask, req, "ror", ct, true),
        I::BitBswap => make_lowering(mask, req, "rev", ct, true),
        I::BitBitreverse => make_lowering(mask, req, "rbit", ct, true),
        I::MathSqrt => make_lowering(mask, req, "vsqrt.f64", false, true),
        I::MathFma => make_lowering(mask, req, "vfma.f64", ct, true),
        I::MathAbs => make_lowering(mask, req, "vabs.f64", ct, true),
        I::MathFloor => make_lowering(mask, req, "vrintm.f64", ct, true),
        I::MathCeil => make_lowering(mask, req, "vrintp.f64", ct, true),
        I::MathTrunc => make_lowering(mask, req, "vrintz.f64", ct, true),
        I::MathRoundEven => make_lowering(mask, req, "vrintn.f64", ct, true),
        I::MathCopysign => make_lowering(mask, req, "vbsl", ct, true),
        I::MathMinIeee => make_lowering(mask, req, "vminnm.f64", ct, true),
        I::MathMaxIeee => make_lowering(mask, req, "vmaxnm.f64", ct, true),
        I::CryptoCrc32cStep
        | I::CryptoAesEncRound
        | I::CryptoAesDecRound
        | I::CryptoSha256Compress
        | I::CryptoClmul => TargetIntrinsicLowering::FallbackToZedBody,
        I::BytesMemchr => make_lowering(mask, req, "vceq.i8", ct, false),
        I::BytesUtf8Validate => make_lowering(mask, req, "vtbl.8", ct, false),
        I::SimdSwizzleU8x16 => make_lowering(mask, req, "vtbl.8", ct, true),
        I::SimdDotI8 => make_lowering(mask, req, "vmlal.s8", ct, true),
    }
}

const fn lowering_wasm32(mask: u64, id: IntrinsicId) -> TargetIntrinsicLowering {
    use IntrinsicId as I;
    let req = required_feature_mask(TargetArch::Wasm32, id);
    let ct = id.signature().const_time_safe;
    match id {
        I::BitPopcount => make_lowering(mask, req, "i64.popcnt", ct, true),
        I::BitClz => make_lowering(mask, req, "i64.clz", ct, true),
        I::BitCtz => make_lowering(mask, req, "i64.ctz", ct, true),
        I::BitRotl => make_lowering(mask, req, "i64.rotl", ct, true),
        I::BitRotr => make_lowering(mask, req, "i64.rotr", ct, true),
        I::MathSqrt => make_lowering(mask, req, "f64.sqrt", false, true),
        I::MathAbs => make_lowering(mask, req, "f64.abs", ct, true),
        I::MathFloor => make_lowering(mask, req, "f64.floor", ct, true),
        I::MathCeil => make_lowering(mask, req, "f64.ceil", ct, true),
        I::MathTrunc => make_lowering(mask, req, "f64.trunc", ct, true),
        I::MathRoundEven => make_lowering(mask, req, "f64.nearest", ct, true),
        I::MathCopysign => make_lowering(mask, req, "f64.copysign", ct, true),
        I::MathMinIeee => make_lowering(mask, req, "f64.min", ct, true),
        I::MathMaxIeee => make_lowering(mask, req, "f64.max", ct, true),
        I::BytesMemchr => make_lowering(mask, req, "i8x16.eq", ct, false),
        I::BytesUtf8Validate => make_lowering(mask, req, "i8x16.swizzle", ct, false),
        I::SimdSwizzleU8x16 => make_lowering(mask, req, "i8x16.swizzle", ct, true),
        I::SimdDotI8 => make_lowering(mask, req, "i32x4.dot_i16x8_s", ct, true),
        I::BitBswap
        | I::BitBitreverse
        | I::MathFma
        | I::CryptoCrc32cStep
        | I::CryptoAesEncRound
        | I::CryptoAesDecRound
        | I::CryptoSha256Compress
        | I::CryptoClmul => TargetIntrinsicLowering::FallbackToZedBody,
    }
}

const fn lowering_riscv64(mask: u64, id: IntrinsicId) -> TargetIntrinsicLowering {
    use IntrinsicId as I;
    let req = required_feature_mask(TargetArch::Riscv64, id);
    let ct = id.signature().const_time_safe;
    match id {
        I::BitPopcount => make_lowering(mask, req, "cpop", ct, true),
        I::BitClz => make_lowering(mask, req, "clz", ct, true),
        I::BitCtz => make_lowering(mask, req, "ctz", ct, true),
        I::BitRotl => make_lowering(mask, req, "rol", ct, true),
        I::BitRotr => make_lowering(mask, req, "ror", ct, true),
        I::BitBswap => make_lowering(mask, req, "rev8", ct, true),
        I::BitBitreverse => make_lowering(mask, req, "brev8+rev8", ct, true),
        I::MathSqrt => make_lowering(mask, req, "fsqrt.d", false, true),
        I::MathFma => make_lowering(mask, req, "fmadd.d", ct, true),
        I::MathAbs => make_lowering(mask, req, "fabs.d", ct, true),
        I::MathCopysign => make_lowering(mask, req, "fsgnj.d", ct, true),
        I::MathMinIeee => make_lowering(mask, req, "fmin.d", ct, true),
        I::MathMaxIeee => make_lowering(mask, req, "fmax.d", ct, true),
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
        | I::SimdDotI8 => TargetIntrinsicLowering::FallbackToZedBody,
    }
}

/// Computes the effective lowering for `(arch, tier, id)` enforcing `@cryptosafe`
/// and `#secret` DOIT/DIT/`Zkt` constant-time discipline (`design/05-04 §5b.2`).
#[must_use]
pub const fn effective_intrinsic_lowering(
    arch: TargetArch,
    tier: &CpuTierSpec,
    id: IntrinsicId,
    in_cryptosafe_or_secret: bool,
) -> TargetIntrinsicLowering {
    match target_intrinsic_lowering(arch, tier.req_mask, id) {
        TargetIntrinsicLowering::NativeInst {
            clif_mnemonic,
            req_mask,
            const_time_safe,
            dit_required,
        } => {
            if in_cryptosafe_or_secret
                && (!const_time_safe || (dit_required && !tier.ct_dit_active))
            {
                TargetIntrinsicLowering::FallbackToZedBody
            } else {
                TargetIntrinsicLowering::NativeInst {
                    clif_mnemonic,
                    req_mask,
                    const_time_safe,
                    dit_required,
                }
            }
        }
        TargetIntrinsicLowering::FallbackToZedBody => TargetIntrinsicLowering::FallbackToZedBody,
    }
}

/// Returns a [`CpuTierSpec`] reflecting the current host CPU's probed ISA features.
#[must_use]
pub fn host_active_tier() -> CpuTierSpec {
    CpuTierSpec::from_host_mask(TargetArch::host(), zed_rt::host_cpu_feature_mask())
}

/// Resolves the active [`CpuTierSpec`] governing function `fid` inside `zir`.
///
/// Tier-variant functions use their assigned `cpu_tiers[tier_idx]`; single-tier
/// modules use `cpu_tiers[0]`; tier-invariant functions in multi-tier modules
/// strictly use baseline `cpu_tiers[0]` so non-baseline instructions never leak
/// into shared code; modules with empty `cpu_tiers` use [`host_active_tier`].
#[must_use]
pub fn active_tier_for_func(zir: &ZirModule, fid: FuncId) -> CpuTierSpec {
    if let Some(tv) = zir.tier_variants.iter().find(|tv| tv.variant_func == fid)
        && let Some(tier) = zir.cpu_tiers.get(usize::from(tv.tier_idx))
    {
        return tier.clone();
    }
    if let Some(base_tier) = zir.cpu_tiers.first() {
        return base_tier.clone();
    }
    host_active_tier()
}

/// Builds the module's baseline Cranelift [`OwnedTargetIsa`] from `tiers[0]`
/// (never unioning higher-tier flags into baseline/dispatcher/tier-invariant code;
/// `design/05-04 §5b.4(1)-(2)`).
///
/// Higher-tier variants (`fn__tierK`, `tier_idx > 0`) are compiled individually
/// against their own per-tier ISA via `tier_isa_override`. When `cap_to_host`
/// is `true` (JIT or runnable host AOT), `tiers[0]` is masked with
/// `zed_rt::host_cpu_feature_mask()` so single-tier builds targeting features
/// absent on the host fall back safely instead of emitting illegal instructions.
pub fn isa_for_tiers(
    opt: OptLevel,
    is_pic: bool,
    tiers: &[CpuTierSpec],
    cap_to_host: bool,
) -> Result<OwnedTargetIsa, CodegenError> {
    let Some(base_tier) = tiers.first() else {
        return if is_pic {
            crate::host_isa_pic(opt)
        } else {
            crate::host_isa(opt)
        };
    };
    let mut base_mask = base_tier.req_mask;
    if cap_to_host {
        base_mask &= zed_rt::host_cpu_feature_mask();
    }
    build_host_isa_for_mask(opt, is_pic, base_mask)
}

pub(crate) fn isa_for_module(
    opt: OptLevel,
    is_pic: bool,
    zir: &ZirModule,
    cap_to_host: bool,
) -> Result<OwnedTargetIsa, CodegenError> {
    isa_for_tiers(opt, is_pic, &zir.cpu_tiers, cap_to_host)
}

/// Builds a per-tier [`OwnedTargetIsa`] for explicit `tier_idx > 0`.
pub(crate) fn tier_isa_override_for_idx(
    base_isa: &dyn isa::TargetIsa,
    zir: &ZirModule,
    tier_idx: usize,
) -> Result<Option<OwnedTargetIsa>, CodegenError> {
    if tier_idx == 0 {
        return Ok(None);
    }
    let Some(tier) = zir.cpu_tiers.get(tier_idx) else {
        return Ok(None);
    };
    let opt = match base_isa.flags().opt_level() {
        settings::OptLevel::None => OptLevel::Fast,
        _ => OptLevel::Speed,
    };
    build_host_isa_for_mask(opt, base_isa.flags().is_pic(), tier.req_mask).map(Some)
}

pub(crate) fn build_native_host_isa(
    opt: OptLevel,
    is_pic: bool,
) -> Result<OwnedTargetIsa, CodegenError> {
    let fb = build_isa_flags(opt, is_pic)?;
    let isa_b = cranelift_native::builder().map_err(target_err)?;
    isa_b.finish(fb).map_err(target_err)
}

fn build_isa_flags(opt: OptLevel, is_pic: bool) -> Result<settings::Flags, CodegenError> {
    let mut flag_builder = settings::builder();
    let level = match opt {
        OptLevel::Fast => "none",
        OptLevel::Speed => "speed",
    };
    flag_builder.set("opt_level", level).map_err(target_err)?;
    flag_builder
        .set("preserve_frame_pointers", "true")
        .map_err(target_err)?;
    if is_pic {
        flag_builder.set("is_pic", "true").map_err(target_err)?;
    }
    Ok(settings::Flags::new(flag_builder))
}

fn build_host_isa_for_mask(
    opt: OptLevel,
    is_pic: bool,
    mask: u64,
) -> Result<OwnedTargetIsa, CodegenError> {
    let flags = build_isa_flags(opt, is_pic)?;
    #[cfg(target_arch = "x86_64")]
    {
        let mut isa_b = isa::lookup_by_name("x86_64").map_err(target_err)?;
        apply_x86_64_mask_flags(&mut isa_b, mask)?;
        isa_b.finish(flags).map_err(target_err)
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        let _ = mask;
        let isa_b = cranelift_native::builder().map_err(target_err)?;
        isa_b.finish(flags).map_err(target_err)
    }
}

/// Applies Cranelift's x86-64 feature implication chain (`ssse3 -> sse41 -> sse42 -> avx -> avx2 -> avx512f`).
pub(crate) const fn effective_x86_64_tier_mask(mask: u64) -> u64 {
    const fn sel(ok: bool, bits: u64) -> u64 {
        if ok { bits } else { 0 }
    }
    let ssse3 = (mask & cpu_feat::SSSE3) == cpu_feat::SSSE3;
    let sse41 = ssse3 && (mask & cpu_feat::SSE41) == cpu_feat::SSE41;
    let sse42 = sse41 && (mask & cpu_feat::SSE42) == cpu_feat::SSE42;
    let avx = sse42 && (mask & cpu_feat::AVX) == cpu_feat::AVX;
    let avx2 = avx && (mask & cpu_feat::AVX2) == cpu_feat::AVX2;
    let avx512f = avx2 && (mask & cpu_feat::AVX512F) == cpu_feat::AVX512F;
    let avx512_sub = cpu_feat::AVX512DQ
        | cpu_feat::AVX512VL
        | cpu_feat::AVX512VBMI
        | cpu_feat::AVX512BITALG
        | cpu_feat::AVX512VNNI;
    (mask & (cpu_feat::POPCNT | cpu_feat::LZCNT | cpu_feat::BMI1 | cpu_feat::BMI2))
        | sel(ssse3, cpu_feat::SSSE3)
        | sel(sse41, cpu_feat::SSE41)
        | sel(sse42, cpu_feat::SSE42)
        | sel(avx, cpu_feat::AVX | (mask & cpu_feat::FMA))
        | sel(avx2, cpu_feat::AVX2)
        | sel(avx512f, cpu_feat::AVX512F | (mask & avx512_sub))
}

#[cfg(target_arch = "x86_64")]
fn apply_x86_64_mask_flags(
    isa_b: &mut cranelift_codegen::isa::Builder,
    mask: u64,
) -> Result<(), CodegenError> {
    let eff = effective_x86_64_tier_mask(mask);
    let has = |bit: u64| (eff & bit) == bit;
    let flags: [(&str, bool); 17] = [
        ("has_sse3", has(cpu_feat::SSSE3)),
        ("has_ssse3", has(cpu_feat::SSSE3)),
        ("has_sse41", has(cpu_feat::SSE41)),
        ("has_sse42", has(cpu_feat::SSE42)),
        ("has_popcnt", has(cpu_feat::POPCNT)),
        ("has_lzcnt", has(cpu_feat::LZCNT)),
        ("has_bmi1", has(cpu_feat::BMI1)),
        ("has_bmi2", has(cpu_feat::BMI2)),
        ("has_avx", has(cpu_feat::AVX)),
        ("has_avx2", has(cpu_feat::AVX2)),
        ("has_fma", has(cpu_feat::FMA)),
        ("has_avx512f", has(cpu_feat::AVX512F)),
        ("has_avx512dq", has(cpu_feat::AVX512DQ)),
        ("has_avx512vl", has(cpu_feat::AVX512VL)),
        ("has_avx512vbmi", has(cpu_feat::AVX512VBMI)),
        ("has_avx512bitalg", has(cpu_feat::AVX512BITALG)),
        ("has_avx512vnni", has(cpu_feat::AVX512VNNI)),
    ];
    for (name, enabled) in flags {
        isa_b
            .set(name, if enabled { "true" } else { "false" })
            .map_err(target_err)?;
    }
    Ok(())
}

/// Compiles and defines `clif_id` inside `clif` using an optional pre-built
/// per-tier ISA override (`O(1)` when cached in `TierVariantIndex`).
pub(crate) fn define_func_with_tier_isa<M: cranelift_module::Module>(
    clif: &mut M,
    clif_id: cranelift_module::FuncId,
    tier_isa: Option<&dyn isa::TargetIsa>,
    ctx: &mut cranelift_codegen::Context,
) -> Result<(), CodegenError> {
    if let Some(isa) = tier_isa {
        let mut ctrl = cranelift_codegen::control::ControlPlane::default();
        let alignment = match ctx.compile(isa, &mut ctrl) {
            Ok(res) => u64::from(res.buffer.min_alignment),
            Err(e) => return Err(cranelift_module::ModuleError::Compilation(e.inner).into()),
        };
        let compiled = crate::need(ctx.compiled_code(), "missing compiled tier code")?;
        let relocs: Vec<cranelift_module::ModuleReloc> = compiled
            .buffer
            .relocs()
            .iter()
            .map(|r| cranelift_module::ModuleReloc::from_mach_reloc(r, &ctx.func, clif_id))
            .collect();
        let bytes = compiled.buffer.data().to_vec();
        clif.define_function_bytes(clif_id, alignment, &bytes, &relocs)?;
    } else {
        clif.define_function(clif_id, ctx)?;
    }
    Ok(())
}
