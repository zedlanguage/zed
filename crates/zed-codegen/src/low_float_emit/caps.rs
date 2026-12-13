//! Per-GPU generation capability bitmask ([`GpuCapMask`]) and architecture
//! profile catalog ([`GpuArchProfile`]) covering NVIDIA CUDA (`sm_70`..`sm_100`),
//! AMD ROCm CDNA (`gfx90a`..`gfx950`), Vulkan / SPIR-V extension tiers, and
//! Apple Metal (`Apple7/8`, `Apple9+` Ozaki II `f64`).

#![forbid(unsafe_code)]

use std::ops::{BitAnd, BitOr};

use zed_num::{FloatFormat, IntWidth};

use crate::strategy::TargetKind;

use super::decoders::{ptx_float_descriptor, spirv_float_descriptor};
use super::{FloatLoweringMode, IntLoweringMode};

const VALID_CAP_BITS: u32 = 0x0fff;

/// Deterministic 12-bit hardware capability mask gating native GPU float and
/// quantized integer Tensor-Core / Matrix-Core / SPIR-V instructions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct GpuCapMask(u32);

impl GpuCapMask {
    /// Empty capability set (baseline `f32` and scalar `i32` only).
    pub const EMPTY: Self = Self(0);
    /// Native IEEE 754 binary64 (`f64`).
    pub const FP64: Self = Self(1 << 0);
    /// Native IEEE 754 binary16 (`f16` / `SPV_KHR_16bit_storage`).
    pub const FP16: Self = Self(1 << 1);
    /// Native bfloat16 (`bf16` / `SPV_KHR_bfloat16`).
    pub const BF16: Self = Self(1 << 2);
    /// Native TensorFloat-32 (`tf32`, Ampere+).
    pub const TF32: Self = Self(1 << 3);
    /// Native OCP MX / IEEE FP8 (`f8e4m3fn`, `f8e5m2` / `SPV_EXT_float8`).
    pub const FP8_OCP: Self = Self(1 << 4);
    /// Native AMD CDNA3 FNUZ FP8 (`f8e4m3fnuz`, `f8e5m2fnuz`).
    pub const FP8_FNUZ: Self = Self(1 << 5);
    /// Native OCP MX FP6 (`f6e2m3`, `f6e3m2`, Blackwell / CDNA4).
    pub const FP6_MX: Self = Self(1 << 6);
    /// Native OCP MX / NVFP4 FP4 (`f4e2m1`, Blackwell / CDNA4).
    pub const FP4_MX: Self = Self(1 << 7);
    /// Native OCP MX shared block scale (`e8m0`, Blackwell / CDNA4).
    pub const E8M0: Self = Self(1 << 8);
    /// Native 8-bit integer dot-product (`dp4a` / `v_dot4` / `SPV_KHR_integer_dot_product`).
    pub const INT8_DP4A: Self = Self(1 << 9);
    /// Native 4-bit integer matrix multiply-accumulate (`mma.sync.s4`, Turing+).
    pub const INT4_MMA: Self = Self(1 << 10);
    /// Native 1-bit binary XNOR-popcount MMA (`bmma.sync.b1`, Turing+).
    pub const INT1_BMMA: Self = Self(1 << 11);
    /// All 12 defined GPU capability bits set.
    pub const ALL: Self = Self(VALID_CAP_BITS);

    /// Constructs a capability mask from raw bits, masking unknown high bits.
    #[inline]
    #[must_use]
    pub const fn from_bits(bits: u32) -> Self {
        Self(bits & VALID_CAP_BITS)
    }

    /// Returns the raw deterministic capability bitmask (`0..=0x0fff`).
    #[inline]
    #[must_use]
    pub const fn bits(self) -> u32 {
        self.0
    }

    /// Bitwise union `self | other`.
    #[inline]
    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Returns `true` iff every bit in `other` is present in `self`.
    #[inline]
    #[must_use]
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }

    /// Returns `true` iff `self` and `other` share at least one capability bit.
    #[inline]
    #[must_use]
    pub const fn intersects(self, other: Self) -> bool {
        (self.0 & other.0) != 0
    }

    /// Bitwise difference `self & !other`.
    #[inline]
    #[must_use]
    pub const fn without(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }
}

impl BitOr for GpuCapMask {
    type Output = Self;

    #[inline]
    fn bitor(self, rhs: Self) -> Self {
        self.union(rhs)
    }
}

impl BitAnd for GpuCapMask {
    type Output = Self;

    #[inline]
    fn bitand(self, rhs: Self) -> Self {
        Self(self.0 & rhs.0)
    }
}

/// GPU backend family paired with a [`GpuArchProfile`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GpuBackendKind {
    /// NVIDIA CUDA / PTX.
    Cuda,
    /// AMD ROCm / AMDGPU CDNA.
    Rocm,
    /// Khronos Vulkan / SPIR-V compute shaders.
    Vulkan,
    /// Apple Metal Shading Language (MSL).
    Metal,
}

/// Named or capability-driven GPU architecture profile driving per-format
/// native-vs-emulation lowering decisions in Universal PE.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct GpuArchProfile {
    /// Canonical architecture / tier identifier (`"sm_80"`, `"gfx942"`, `"vulkan_fp8_ext"`, ...).
    pub name: &'static str,
    /// Target GPU backend family.
    pub backend: GpuBackendKind,
    /// Native silicon / SPIR-V extension capability bitmask.
    pub caps: GpuCapMask,
    /// Uses Ozaki II CRT matrix decomposition for software `f64` (Apple9+ Metal).
    pub ozaki2_f64: bool,
}

const C_FP64: u32 = GpuCapMask::FP64.bits();
const C_FP16: u32 = GpuCapMask::FP16.bits();
const C_BF16: u32 = GpuCapMask::BF16.bits();
const C_TF32: u32 = GpuCapMask::TF32.bits();
const C_FP8_OCP: u32 = GpuCapMask::FP8_OCP.bits();
const C_FP8_FNUZ: u32 = GpuCapMask::FP8_FNUZ.bits();
const C_FP6_MX: u32 = GpuCapMask::FP6_MX.bits();
const C_FP4_MX: u32 = GpuCapMask::FP4_MX.bits();
const C_E8M0: u32 = GpuCapMask::E8M0.bits();
const C_INT8: u32 = GpuCapMask::INT8_DP4A.bits();
const C_INT4: u32 = GpuCapMask::INT4_MMA.bits();
const C_INT1: u32 = GpuCapMask::INT1_BMMA.bits();

impl GpuArchProfile {
    /// NVIDIA Volta (`sm_70`): `FP64 | FP16 | INT8_DP4A`.
    pub const SM_70: Self =
        Self::with_caps("sm_70", GpuBackendKind::Cuda, C_FP64 | C_FP16 | C_INT8);
    /// NVIDIA Turing (`sm_75`): `sm_70 + INT4_MMA | INT1_BMMA`.
    pub const SM_75: Self = Self::with_caps(
        "sm_75",
        GpuBackendKind::Cuda,
        Self::SM_70.caps.bits() | C_INT4 | C_INT1,
    );
    /// NVIDIA Ampere (`sm_80`): `sm_75 + BF16 | TF32`.
    pub const SM_80: Self = Self::with_caps(
        "sm_80",
        GpuBackendKind::Cuda,
        Self::SM_75.caps.bits() | C_BF16 | C_TF32,
    );
    /// NVIDIA Ada Lovelace (`sm_89`): `sm_80 + FP8_OCP`.
    pub const SM_89: Self = Self::with_caps(
        "sm_89",
        GpuBackendKind::Cuda,
        Self::SM_80.caps.bits() | C_FP8_OCP,
    );
    /// NVIDIA Hopper (`sm_90`): `sm_80 + FP8_OCP`.
    pub const SM_90: Self = Self::with_caps(
        "sm_90",
        GpuBackendKind::Cuda,
        Self::SM_80.caps.bits() | C_FP8_OCP,
    );
    /// NVIDIA Blackwell (`sm_100`): `sm_90 + FP6_MX | FP4_MX | E8M0`.
    pub const SM_100: Self = Self::with_caps(
        "sm_100",
        GpuBackendKind::Cuda,
        Self::SM_90.caps.bits() | C_FP6_MX | C_FP4_MX | C_E8M0,
    );
    /// AMD CDNA2 (`gfx90a`): `FP64 | FP16 | BF16 | INT8_DP4A`.
    pub const GFX90A: Self = Self::with_caps(
        "gfx90a",
        GpuBackendKind::Rocm,
        C_FP64 | C_FP16 | C_BF16 | C_INT8,
    );
    /// AMD CDNA3 (`gfx942`): `gfx90a + FP8_FNUZ`.
    pub const GFX942: Self = Self::with_caps(
        "gfx942",
        GpuBackendKind::Rocm,
        Self::GFX90A.caps.bits() | C_FP8_FNUZ,
    );
    /// AMD CDNA4 (`gfx950`): `gfx942 + FP8_OCP | FP6_MX | FP4_MX | E8M0`.
    pub const GFX950: Self = Self::with_caps(
        "gfx950",
        GpuBackendKind::Rocm,
        Self::GFX942.caps.bits() | C_FP8_OCP | C_FP6_MX | C_FP4_MX | C_E8M0,
    );
    /// Vulkan baseline (GLSL 450, no optional FP16/BF16/FP8/FP64/dot extensions).
    pub const VULKAN_BASE: Self = Self::with_caps("vulkan_base", GpuBackendKind::Vulkan, 0);
    /// Vulkan + `SPV_KHR_16bit_storage` (`FP16`).
    pub const VULKAN_FP16: Self = Self::with_caps("vulkan_fp16", GpuBackendKind::Vulkan, C_FP16);
    /// Vulkan + `SPV_KHR_16bit_storage` + `SPV_KHR_bfloat16` (`FP16 | BF16`).
    pub const VULKAN_BF16: Self =
        Self::with_caps("vulkan_bf16", GpuBackendKind::Vulkan, C_FP16 | C_BF16);
    /// Vulkan + `SPV_EXT_float8` + `SPV_KHR_integer_dot_product`.
    pub const VULKAN_FP8_EXT: Self = Self::with_caps(
        "vulkan_fp8_ext",
        GpuBackendKind::Vulkan,
        C_FP16 | C_BF16 | C_FP8_OCP | C_INT8,
    );
    /// Vulkan full extension tier (`FP64 | FP16 | BF16 | FP8_OCP | INT8_DP4A`).
    pub const VULKAN_FULL: Self = Self::with_caps(
        "vulkan_full",
        GpuBackendKind::Vulkan,
        C_FP64 | C_FP16 | C_BF16 | C_FP8_OCP | C_INT8,
    );
    /// Apple Metal `Apple7`/`Apple8` (`FP16 | BF16`, no native `FP64`).
    pub const METAL_APPLE7: Self =
        Self::with_caps("apple7_8", GpuBackendKind::Metal, C_FP16 | C_BF16);
    /// Apple Metal `Apple9+` (`FP16 | BF16` + Ozaki II `FP64` CRT emulation).
    pub const METAL_APPLE9: Self = Self::new(
        "apple9_plus",
        GpuBackendKind::Metal,
        GpuCapMask::from_bits(C_FP16 | C_BF16),
        true,
    );

    /// Complete ordered catalog of all 16 named GPU architecture profiles.
    pub const ALL: [Self; 16] = [
        Self::SM_70,
        Self::SM_75,
        Self::SM_80,
        Self::SM_89,
        Self::SM_90,
        Self::SM_100,
        Self::GFX90A,
        Self::GFX942,
        Self::GFX950,
        Self::VULKAN_BASE,
        Self::VULKAN_FP16,
        Self::VULKAN_BF16,
        Self::VULKAN_FP8_EXT,
        Self::VULKAN_FULL,
        Self::METAL_APPLE7,
        Self::METAL_APPLE9,
    ];

    /// Constructs a custom GPU architecture profile from explicit capability bits.
    #[inline]
    #[must_use]
    pub const fn new(
        name: &'static str,
        backend: GpuBackendKind,
        caps: GpuCapMask,
        ozaki2_f64: bool,
    ) -> Self {
        Self {
            name,
            backend,
            caps,
            ozaki2_f64,
        }
    }

    /// Constructs a non-Ozaki GPU profile from raw capability bits.
    #[inline]
    #[must_use]
    pub const fn with_caps(name: &'static str, backend: GpuBackendKind, bits: u32) -> Self {
        Self::new(name, backend, GpuCapMask::from_bits(bits), false)
    }

    /// Returns the default flagship [`GpuArchProfile`] for a GPU [`TargetKind`],
    /// or `None` for non-GPU targets.
    #[inline]
    #[must_use]
    pub const fn default_for_target(target: TargetKind) -> Option<Self> {
        match target {
            TargetKind::GpuCuda => Some(Self::SM_100),
            TargetKind::GpuRocm => Some(Self::GFX950),
            TargetKind::GpuMetal => Some(Self::METAL_APPLE9),
            _ => None,
        }
    }

    /// Resolves a canonical architecture profile name (e.g. `"sm_80"`, `"gfx942"`,
    /// `"vulkan_fp8_ext"`, `"apple7_8"`, `"apple9+"`).
    #[must_use]
    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "sm_70" => Some(Self::SM_70),
            "sm_75" => Some(Self::SM_75),
            "sm_80" => Some(Self::SM_80),
            "sm_89" => Some(Self::SM_89),
            "sm_90" => Some(Self::SM_90),
            "sm_100" => Some(Self::SM_100),
            "gfx90a" => Some(Self::GFX90A),
            "gfx942" => Some(Self::GFX942),
            "gfx950" => Some(Self::GFX950),
            "vulkan_base" | "VulkanBase" => Some(Self::VULKAN_BASE),
            "vulkan_fp16" | "VulkanFp16" => Some(Self::VULKAN_FP16),
            "vulkan_bf16" | "VulkanBf16" => Some(Self::VULKAN_BF16),
            "vulkan_fp8_ext" | "VulkanFp8Ext" => Some(Self::VULKAN_FP8_EXT),
            "vulkan_full" | "VulkanFull" => Some(Self::VULKAN_FULL),
            "apple7" | "apple8" | "apple7_8" => Some(Self::METAL_APPLE7),
            "apple9" | "apple9+" | "apple9_plus" => Some(Self::METAL_APPLE9),
            _ => None,
        }
    }

    /// Returns the SPIR-V extension names gated by `self.caps` (`O(1)`, zero allocation).
    #[must_use]
    pub const fn required_spirv_extensions(self) -> [Option<&'static str>; 4] {
        [
            pick_ext(self.caps, GpuCapMask::FP16, "SPV_KHR_16bit_storage"),
            pick_ext(self.caps, GpuCapMask::BF16, "SPV_KHR_bfloat16"),
            pick_ext(self.caps, GpuCapMask::FP8_OCP, "SPV_EXT_float8"),
            pick_ext(
                self.caps,
                GpuCapMask::INT8_DP4A,
                "SPV_KHR_integer_dot_product",
            ),
        ]
    }

    /// Returns `true` iff `self.caps` provides native silicon/extension support for `format`.
    #[inline]
    #[must_use]
    pub const fn supports_float_native(self, format: FloatFormat) -> bool {
        match format {
            FloatFormat::F32 => true,
            FloatFormat::F128 | FloatFormat::F8E4M3 => false,
            FloatFormat::F64 => self.caps.contains(GpuCapMask::FP64),
            FloatFormat::F16 => self.caps.contains(GpuCapMask::FP16),
            FloatFormat::Bf16 => self.caps.contains(GpuCapMask::BF16),
            FloatFormat::Tf32 => self.caps.contains(GpuCapMask::TF32),
            FloatFormat::F8E4M3Fn | FloatFormat::F8E5M2 => self.caps.contains(GpuCapMask::FP8_OCP),
            FloatFormat::F8E4M3Fnuz | FloatFormat::F8E5M2Fnuz => {
                self.caps.contains(GpuCapMask::FP8_FNUZ)
            }
            FloatFormat::F6E2M3 | FloatFormat::F6E3M2 => self.caps.contains(GpuCapMask::FP6_MX),
            FloatFormat::F4E2M1 => self.caps.contains(GpuCapMask::FP4_MX),
            FloatFormat::E8M0 => self.caps.contains(GpuCapMask::E8M0),
        }
    }
}

const fn pick_ext(caps: GpuCapMask, bit: GpuCapMask, ext: &'static str) -> Option<&'static str> {
    if caps.contains(bit) { Some(ext) } else { None }
}

const fn native_gpu_float_isa(backend: GpuBackendKind, format: FloatFormat) -> &'static str {
    match backend {
        GpuBackendKind::Cuda => ptx_float_descriptor(format),
        GpuBackendKind::Rocm => "amdgpu_cdna_mfma_fp",
        GpuBackendKind::Vulkan => spirv_float_descriptor(format),
        GpuBackendKind::Metal => "msl_simdgroup_fp",
    }
}

/// Returns the bit-exact GPU shader software codec symbol for an emulated format.
#[must_use]
pub const fn gpu_sw_float_helper(format: FloatFormat) -> &'static str {
    match format {
        FloatFormat::F128 => "zed_num::CanonF128",
        FloatFormat::F64 => "zed_sw_f64_emulation",
        FloatFormat::F32 => "f32_native",
        FloatFormat::Tf32 => "zed_encode_tf32",
        FloatFormat::F16 => "zed_encode_f16",
        FloatFormat::Bf16 => "zed_encode_bf16",
        FloatFormat::F8E4M3 => "zed_encode_f8e4m3",
        FloatFormat::F8E4M3Fn => "zed_encode_f8e4m3fn",
        FloatFormat::F8E4M3Fnuz => "zed_encode_f8e4m3fnuz",
        FloatFormat::F8E5M2 => "zed_encode_f8e5m2",
        FloatFormat::F8E5M2Fnuz => "zed_encode_f8e5m2fnuz",
        FloatFormat::F6E2M3 => "zed_encode_f6e2m3",
        FloatFormat::F6E3M2 => "zed_encode_f6e3m2",
        FloatFormat::F4E2M1 => "zed_encode_f4e2m1",
        FloatFormat::E8M0 => "zed_encode_e8m0",
    }
}

/// Capability-gated GPU float lowering selector (`O(1)`, zero allocation).
pub(super) const fn select_gpu_float_mode(
    profile: GpuArchProfile,
    format: FloatFormat,
) -> FloatLoweringMode {
    if matches!(format, FloatFormat::F128) {
        return FloatLoweringMode::SoftwareExactEmulation {
            helper: "zed_num::CanonF128",
        };
    }
    if profile.supports_float_native(format) {
        return FloatLoweringMode::NativeHardware {
            isa_op: native_gpu_float_isa(profile.backend, format),
        };
    }
    if matches!(format, FloatFormat::F64) {
        return FloatLoweringMode::SoftwareExactEmulation {
            helper: if profile.ozaki2_f64 {
                "zed_ozaki2_crt_f64"
            } else {
                "zed_sw_f64_emulation"
            },
        };
    }
    FloatLoweringMode::NarrowestHardwareWithRound {
        carrier: FloatFormat::F32,
        helper: gpu_sw_float_helper(format),
    }
}

const fn native_gpu_int8_isa(backend: GpuBackendKind) -> &'static str {
    match backend {
        GpuBackendKind::Cuda => "dp4a.s32 / mma.sync.s8",
        GpuBackendKind::Rocm => "amdgpu_v_dot4_i32_i8",
        GpuBackendKind::Vulkan => "OpSDotKHR (SPV_KHR_integer_dot_product)",
        GpuBackendKind::Metal => "msl_int8_dot",
    }
}

/// Capability-gated GPU integer lowering selector (`O(1)`, zero allocation).
pub(super) const fn select_gpu_int_mode(
    profile: GpuArchProfile,
    width: IntWidth,
) -> IntLoweringMode {
    let layout = width.layout();
    if layout.bit_width > 64 {
        return IntLoweringMode::SoftwareBitPacked { register_bits: 128 };
    }
    if !layout.is_sub_byte {
        if layout.bit_width == 8 && profile.caps.contains(GpuCapMask::INT8_DP4A) {
            return IntLoweringMode::NativeHardware {
                isa_op: native_gpu_int8_isa(profile.backend),
            };
        }
        return IntLoweringMode::NativeHardware {
            isa_op: "gpu_int_native",
        };
    }
    match width {
        IntWidth::Signed(1) | IntWidth::Unsigned(1)
            if profile.caps.contains(GpuCapMask::INT1_BMMA) =>
        {
            IntLoweringMode::NativeHardware {
                isa_op: "bmma.sync.b1.xor.popc",
            }
        }
        IntWidth::Signed(4) | IntWidth::Unsigned(4)
            if profile.caps.contains(GpuCapMask::INT4_MMA) =>
        {
            IntLoweringMode::NativeHardware {
                isa_op: "mma.sync.s4",
            }
        }
        _ => IntLoweringMode::SoftwareBitPacked {
            register_bits: layout.register_bits,
        },
    }
}
