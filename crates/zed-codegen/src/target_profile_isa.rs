//! §10.0 Target Specialization Phase 2: Cranelift ISA feature profiles and
//! deterministic host/portable target selection.
//!
//! Maps portable baseline (`x86_64` / `aarch64`), `AVX2+FMA+BMI2`, native host,
//! and tiny-size profiles onto Cranelift `settings::Flags` and `isa::Builder`
//! with fail-closed validation and domain-separated BLAKE3 profile digesting.

#![forbid(unsafe_code)]

use cranelift_codegen::isa::{self, OwnedTargetIsa};
use cranelift_codegen::settings::{self, Configurable};
use thiserror::Error;
use zed_hash::{Digest, Hasher};

mod probe;
pub use probe::{compile_bitmanip_kernel_bytes, compile_fma_dot_kernel_bytes};

const PROFILE_HASH_DOMAIN: &str = "zed.codegen.target_profile_isa.v1";

macro_rules! pub_bits {
    ($(($name:ident, $val:expr, $doc:expr)),+ $(,)?) => {
        $(#[doc = $doc] pub const $name: u32 = $val;)+
    };
}

pub_bits! {
    (FEAT_PORTABLE_NONE, 0, "Zero optional ISA extensions (portable baseline)."),
    (FEAT_SSE3, 1 << 0, "x86-64 SSE3."), (FEAT_SSSE3, 1 << 1, "x86-64 SSSE3 (requires SSE3)."),
    (FEAT_SSE41, 1 << 2, "x86-64 SSE4.1."), (FEAT_SSE42, 1 << 3, "x86-64 SSE4.2."),
    (FEAT_AVX, 1 << 4, "x86-64 AVX."), (FEAT_AVX2, 1 << 5, "x86-64 AVX2 (requires AVX)."),
    (FEAT_FMA, 1 << 6, "x86-64 FMA (requires AVX)."), (FEAT_BMI1, 1 << 7, "x86-64 BMI1."),
    (FEAT_BMI2, 1 << 8, "x86-64 BMI2."), (FEAT_POPCNT, 1 << 9, "x86-64 POPCNT."),
    (FEAT_LZCNT, 1 << 10, "x86-64 LZCNT."), (FEAT_ALL_X86_64, 0x7FF, "All x86-64 ISA bits."),
    (FEAT_AVX2_FMA_BMI2_FULL, 0x7FF, "Full AVX2 + FMA + BMI1/2 + POPCNT + LZCNT chain."),
}

/// Target ISA architecture supported by [`IsaFeatureProfile`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum IsaTargetArch {
    /// 64-bit x86-64 ISA.
    X86_64 = 0,
    /// 64-bit ARM64 (`aarch64`) ISA.
    Aarch64 = 1,
}

impl IsaTargetArch {
    /// Returns the Cranelift architecture lookup name.
    #[must_use]
    pub const fn triple_name(self) -> &'static str {
        match self {
            Self::X86_64 => "x86_64",
            Self::Aarch64 => "aarch64",
        }
    }
}

/// Cranelift optimization level mode for a target profile.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum IsaOptMode {
    /// No optimization (`opt_level = "none"`).
    None = 0,
    /// Speed optimization (`opt_level = "speed"`).
    Speed = 1,
    /// Speed-and-size optimization (`opt_level = "speed_and_size"`).
    SpeedAndSize = 2,
}

impl IsaOptMode {
    /// Returns the Cranelift `opt_level` setting string.
    #[must_use]
    pub const fn as_clif_str(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::Speed => "speed",
            Self::SpeedAndSize => "speed_and_size",
        }
    }
}

/// Canonical profile kind selected for code generation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum IsaProfileKind {
    /// Portable x86-64 baseline (all optional extensions disabled).
    PortableX86_64 = 0,
    /// Portable ARM64 baseline.
    PortableAarch64 = 1,
    /// High-throughput x86-64 `AVX2 + FMA + BMI1/2 + POPCNT + LZCNT`.
    X86_64Avx2FmaBmi2 = 2,
    /// Native host CPU detected via `cranelift_native`.
    NativeHost = 3,
    /// Compact size-optimized x86-64 profile (`speed_and_size`).
    TinySizeX86_64 = 4,
    /// Compact size-optimized ARM64 profile (`speed_and_size`).
    TinySizeAarch64 = 5,
    /// Explicit custom feature configuration.
    Custom = 6,
}

/// Fail-closed validation or Cranelift builder error for [`IsaFeatureProfile`].
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum IsaProfileError {
    /// Unknown bits set outside [`FEAT_ALL_X86_64`].
    #[error("unknown ISA feature bits: 0x{0:x}")]
    UnknownFeatureBits(u32),
    /// Non-zero x86-64 feature flags requested on a non-x86-64 target architecture.
    #[error("unsupported feature bits 0x{features:x} for target arch {arch:?}")]
    UnsupportedArchFeature {
        /// Target architecture.
        arch: IsaTargetArch,
        /// Invalid feature bitmask.
        features: u32,
    },
    /// Required Cranelift x86-64 implication prerequisite is missing.
    #[error("missing required ISA prerequisite feature `{missing}`")]
    MissingPrerequisite {
        /// Missing prerequisite feature name.
        missing: &'static str,
    },
    /// `NativeHost` profile architecture does not match the current build host.
    #[error("native host profile arch does not match current host")]
    NativeHostMismatch,
    /// Cranelift settings flag configuration rejected a parameter.
    #[error("cranelift settings flag error: {0}")]
    CraneliftFlag(String),
    /// Cranelift ISA lookup or feature configuration failed.
    #[error("cranelift ISA builder error: {0}")]
    CraneliftIsa(String),
}

/// Deterministic ISA feature profile mapping onto Cranelift `settings::Flags`
/// and `isa::Builder`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct IsaFeatureProfile {
    /// Profile preset or custom kind.
    pub kind: IsaProfileKind,
    /// Target architecture.
    pub arch: IsaTargetArch,
    /// Cranelift optimization level.
    pub opt_mode: IsaOptMode,
    /// Bitmask of `FEAT_*` flags.
    pub features: u32,
    /// Emit position-independent code (`is_pic`).
    pub is_pic: bool,
    /// Preserve frame pointers (`preserve_frame_pointers`).
    pub preserve_frame_pointers: bool,
}

/// Returns the current host architecture supported by this module.
#[must_use]
pub const fn host_target_arch() -> IsaTargetArch {
    #[cfg(target_arch = "aarch64")]
    {
        IsaTargetArch::Aarch64
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        IsaTargetArch::X86_64
    }
}

impl IsaFeatureProfile {
    const fn preset(
        kind: IsaProfileKind,
        arch: IsaTargetArch,
        opt_mode: IsaOptMode,
        features: u32,
        preserve_frame_pointers: bool,
    ) -> Self {
        Self {
            kind,
            arch,
            opt_mode,
            features,
            is_pic: true,
            preserve_frame_pointers,
        }
    }

    /// Portable x86-64 baseline profile (no AVX2/FMA/BMI/POPCNT/LZCNT).
    #[must_use]
    pub const fn portable_x86_64() -> Self {
        use {IsaOptMode::Speed, IsaProfileKind::PortableX86_64, IsaTargetArch::X86_64};
        Self::preset(PortableX86_64, X86_64, Speed, FEAT_PORTABLE_NONE, true)
    }

    /// Portable ARM64 (`aarch64`) baseline profile.
    #[must_use]
    pub const fn portable_aarch64() -> Self {
        use {IsaOptMode::Speed, IsaProfileKind::PortableAarch64, IsaTargetArch::Aarch64};
        Self::preset(PortableAarch64, Aarch64, Speed, FEAT_PORTABLE_NONE, true)
    }

    /// x86-64 `AVX2 + FMA + BMI1 + BMI2 + POPCNT + LZCNT` profile.
    #[must_use]
    pub const fn avx2_fma_bmi2_x86_64() -> Self {
        use {IsaOptMode::Speed, IsaProfileKind::X86_64Avx2FmaBmi2, IsaTargetArch::X86_64};
        Self::preset(
            X86_64Avx2FmaBmi2,
            X86_64,
            Speed,
            FEAT_AVX2_FMA_BMI2_FULL,
            true,
        )
    }

    /// Native host profile (delegates CPU feature detection to `cranelift_native`).
    #[must_use]
    pub const fn native_host() -> Self {
        use {IsaOptMode::Speed, IsaProfileKind::NativeHost};
        Self::preset(
            NativeHost,
            host_target_arch(),
            Speed,
            FEAT_PORTABLE_NONE,
            true,
        )
    }

    /// Tiny-size x86-64 profile (`opt_level = "speed_and_size"`, no frame pointers).
    #[must_use]
    pub const fn tiny_size_x86_64() -> Self {
        use {IsaOptMode::SpeedAndSize, IsaProfileKind::TinySizeX86_64, IsaTargetArch::X86_64};
        Self::preset(
            TinySizeX86_64,
            X86_64,
            SpeedAndSize,
            FEAT_PORTABLE_NONE,
            false,
        )
    }

    /// Tiny-size ARM64 profile (`opt_level = "speed_and_size"`, no frame pointers).
    #[must_use]
    pub const fn tiny_size_aarch64() -> Self {
        use {IsaOptMode::SpeedAndSize, IsaProfileKind::TinySizeAarch64, IsaTargetArch::Aarch64};
        Self::preset(
            TinySizeAarch64,
            Aarch64,
            SpeedAndSize,
            FEAT_PORTABLE_NONE,
            false,
        )
    }

    /// Constructs a custom profile for explicit feature testing or cross-compilation.
    #[must_use]
    pub const fn custom(
        arch: IsaTargetArch,
        opt_mode: IsaOptMode,
        features: u32,
        is_pic: bool,
        preserve_frame_pointers: bool,
    ) -> Self {
        Self {
            kind: IsaProfileKind::Custom,
            arch,
            opt_mode,
            features,
            is_pic,
            preserve_frame_pointers,
        }
    }

    /// Fail-closed validation of feature bits, arch compatibility, and Cranelift
    /// x86-64 implication chains (`O(1)`, `0 B` heap).
    pub const fn validate(&self) -> Result<(), IsaProfileError> {
        let unknown = self.features & !FEAT_ALL_X86_64;
        if unknown != 0 {
            return Err(IsaProfileError::UnknownFeatureBits(unknown));
        }
        if matches!(self.kind, IsaProfileKind::NativeHost)
            && (self.arch as u8) != (host_target_arch() as u8)
        {
            return Err(IsaProfileError::NativeHostMismatch);
        }
        if matches!(self.arch, IsaTargetArch::Aarch64) {
            if self.features != 0 {
                return Err(IsaProfileError::UnsupportedArchFeature {
                    arch: self.arch,
                    features: self.features,
                });
            }
            return Ok(());
        }
        validate_x86_64_chain(self.features)
    }

    /// Computes a deterministic domain-separated BLAKE3 digest of this profile
    /// (`O(1)`, `0 B` heap).
    #[must_use]
    pub fn profile_digest(&self) -> Digest {
        let mut h = Hasher::with_domain(PROFILE_HASH_DOMAIN);
        h.write_u8(self.kind as u8);
        h.write_u8(self.arch as u8);
        h.write_u8(self.opt_mode as u8);
        h.write_u32(self.features);
        h.write_bool(self.is_pic);
        h.write_bool(self.preserve_frame_pointers);
        h.finish()
    }

    /// Builds validated Cranelift `settings::Flags` for this profile.
    pub fn build_settings_flags(&self) -> Result<settings::Flags, IsaProfileError> {
        self.validate()?;
        let mut fb = settings::builder();
        fb.set("opt_level", self.opt_mode.as_clif_str())
            .map_err(flag_err)?;
        fb.set(
            "preserve_frame_pointers",
            bool_str(self.preserve_frame_pointers),
        )
        .map_err(flag_err)?;
        fb.set("is_pic", bool_str(self.is_pic)).map_err(flag_err)?;
        Ok(settings::Flags::new(fb))
    }

    /// Builds a validated Cranelift `isa::Builder` with all feature flags applied.
    pub fn build_isa_builder(&self) -> Result<isa::Builder, IsaProfileError> {
        self.validate()?;
        if matches!(self.kind, IsaProfileKind::NativeHost) {
            return cranelift_native::builder().map_err(isa_err);
        }
        let mut isa_b = isa::lookup_by_name(self.arch.triple_name()).map_err(isa_err)?;
        if matches!(self.arch, IsaTargetArch::X86_64) {
            apply_x86_64_features(&mut isa_b, self.features)?;
        }
        Ok(isa_b)
    }

    /// Builds a finalized `OwnedTargetIsa` ready for JIT or AOT compilation.
    pub fn build_target_isa(&self) -> Result<OwnedTargetIsa, IsaProfileError> {
        let flags = self.build_settings_flags()?;
        let isa_b = self.build_isa_builder()?;
        isa_b.finish(flags).map_err(isa_err)
    }
}

fn flag_err(e: impl core::fmt::Display) -> IsaProfileError {
    IsaProfileError::CraneliftFlag(e.to_string())
}

pub(crate) fn isa_err(e: impl core::fmt::Display) -> IsaProfileError {
    IsaProfileError::CraneliftIsa(e.to_string())
}

const fn bool_str(v: bool) -> &'static str {
    if v { "true" } else { "false" }
}

const fn has_bit(mask: u32, bit: u32) -> bool {
    (mask & bit) == bit
}

const fn validate_x86_64_chain(f: u32) -> Result<(), IsaProfileError> {
    if has_bit(f, FEAT_AVX2) && !has_bit(f, FEAT_AVX) {
        return Err(IsaProfileError::MissingPrerequisite { missing: "has_avx" });
    }
    if has_bit(f, FEAT_FMA) && !has_bit(f, FEAT_AVX) {
        return Err(IsaProfileError::MissingPrerequisite { missing: "has_avx" });
    }
    if has_bit(f, FEAT_AVX) && !has_bit(f, FEAT_SSE42) {
        return Err(IsaProfileError::MissingPrerequisite {
            missing: "has_sse42",
        });
    }
    if has_bit(f, FEAT_SSE42) && !has_bit(f, FEAT_SSE41) {
        return Err(IsaProfileError::MissingPrerequisite {
            missing: "has_sse41",
        });
    }
    if has_bit(f, FEAT_SSE41) && !has_bit(f, FEAT_SSSE3) {
        return Err(IsaProfileError::MissingPrerequisite {
            missing: "has_ssse3",
        });
    }
    if has_bit(f, FEAT_SSSE3) && !has_bit(f, FEAT_SSE3) {
        return Err(IsaProfileError::MissingPrerequisite {
            missing: "has_sse3",
        });
    }
    Ok(())
}

fn apply_x86_64_features(isa_b: &mut isa::Builder, features: u32) -> Result<(), IsaProfileError> {
    let entries: [(&str, u32); 11] = [
        ("has_sse3", FEAT_SSE3),
        ("has_ssse3", FEAT_SSSE3),
        ("has_sse41", FEAT_SSE41),
        ("has_sse42", FEAT_SSE42),
        ("has_avx", FEAT_AVX),
        ("has_avx2", FEAT_AVX2),
        ("has_fma", FEAT_FMA),
        ("has_bmi1", FEAT_BMI1),
        ("has_bmi2", FEAT_BMI2),
        ("has_popcnt", FEAT_POPCNT),
        ("has_lzcnt", FEAT_LZCNT),
    ];
    for (name, bit) in entries {
        isa_b
            .set(name, bool_str(has_bit(features, bit)))
            .map_err(isa_err)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn presets_build_valid_cranelift_isas_and_distinct_digests() -> Result<(), IsaProfileError> {
        let presets = [
            IsaFeatureProfile::portable_x86_64(),
            IsaFeatureProfile::portable_aarch64(),
            IsaFeatureProfile::avx2_fma_bmi2_x86_64(),
            IsaFeatureProfile::native_host(),
            IsaFeatureProfile::tiny_size_x86_64(),
            IsaFeatureProfile::tiny_size_aarch64(),
            IsaFeatureProfile::custom(
                IsaTargetArch::X86_64,
                IsaOptMode::None,
                FEAT_POPCNT | FEAT_LZCNT | FEAT_BMI1 | FEAT_BMI2,
                false,
                false,
            ),
        ];
        let mut digests = Vec::with_capacity(presets.len());
        for p in presets {
            p.validate()?;
            let _flags = p.build_settings_flags()?;
            match p.build_target_isa() {
                Ok(isa) => assert_eq!(isa.triple().architecture.to_string(), p.arch.triple_name()),
                Err(IsaProfileError::CraneliftIsa(_)) if p.arch != host_target_arch() => {}
                Err(e) => return Err(e),
            }
            let d = p.profile_digest();
            assert_eq!(d, p.profile_digest());
            assert!(!digests.contains(&d));
            digests.push(d);
        }
        let p_bit = compile_bitmanip_kernel_bytes(IsaFeatureProfile::portable_x86_64())?;
        let a_bit = compile_bitmanip_kernel_bytes(IsaFeatureProfile::avx2_fma_bmi2_x86_64())?;
        let p_dot = compile_fma_dot_kernel_bytes(IsaFeatureProfile::portable_x86_64())?;
        let a_dot = compile_fma_dot_kernel_bytes(IsaFeatureProfile::avx2_fma_bmi2_x86_64())?;
        assert!(p_bit > 0 && a_bit > 0 && a_bit <= p_bit && p_dot > 0 && a_dot > 0);
        Ok(())
    }

    #[test]
    fn fail_closed_validation_rejects_invalid_profiles() {
        let mut bad_bits = IsaFeatureProfile::portable_x86_64();
        bad_bits.features = 1 << 20;
        assert_eq!(
            bad_bits.validate(),
            Err(IsaProfileError::UnknownFeatureBits(1 << 20))
        );
        use {IsaOptMode::Speed as S, IsaProfileError as E, IsaTargetArch as A};
        let bad_arm = IsaFeatureProfile::custom(A::Aarch64, S, FEAT_POPCNT, true, true);
        assert_eq!(
            bad_arm.validate(),
            Err(E::UnsupportedArchFeature {
                arch: A::Aarch64,
                features: FEAT_POPCNT
            })
        );
        let mut bad_native = IsaFeatureProfile::native_host();
        bad_native.arch = if matches!(host_target_arch(), A::X86_64) {
            A::Aarch64
        } else {
            A::X86_64
        };
        assert_eq!(bad_native.validate(), Err(E::NativeHostMismatch));
        for (bits, missing) in [
            (FEAT_AVX2, "has_avx"),
            (FEAT_FMA, "has_avx"),
            (FEAT_AVX, "has_sse42"),
            (FEAT_SSE42, "has_sse41"),
            (FEAT_SSE41, "has_ssse3"),
            (FEAT_SSSE3, "has_sse3"),
        ] {
            let p = IsaFeatureProfile::custom(A::X86_64, S, bits, true, true);
            assert_eq!(p.validate(), Err(E::MissingPrerequisite { missing }));
            assert!(p.build_target_isa().is_err());
        }
        assert_eq!(flag_err("bad"), E::CraneliftFlag("bad".into()));
        assert_eq!(isa_err("bad"), E::CraneliftIsa("bad".into()));
    }
}
