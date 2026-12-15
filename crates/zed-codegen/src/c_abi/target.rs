//! Target psABI metric profiles, C11 vs C++11 empty-struct rules, runtime
//! alignment verification, and overflow-checked rounding helpers (`design/05-06 §2`).

#![forbid(unsafe_code)]

use super::types::CPrim;

/// Supported native and embedded C ABI targets.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CAbiTarget {
    /// x86-64 System V ABI (Linux / BSD / macOS LP64).
    SysVAmd64,
    /// ARM64 AAPCS64 (Linux / BSD LP64; 16-byte IEEE quad `long double`).
    ///
    /// ```
    /// use zed_codegen::c_abi::{CAbiTarget, CPrim, target_abi_spec};
    /// let spec = target_abi_spec(CAbiTarget::Aarch64Aapcs64);
    /// assert_eq!(spec.prim_layout(CPrim::LongDouble), Some((16, 16)));
    /// ```
    Aarch64Aapcs64,
    /// Windows x64 ABI (LLP64, 32-byte home shadow space).
    Win64,
    /// WebAssembly 32-bit linear-memory C ABI (ILP32).
    Wasm32,
    /// RISC-V RV32IM soft-float embedded ABI (ILP32, XLEN = 4).
    Rv32Im,
    /// ARM Cortex-M AAPCS32 soft-float embedded ABI (ILP32).
    CortexM,
    /// Apple ARM64 ABI (macOS / iOS LP64; 8-byte `long double` and natural stack packing).
    Aarch64Apple,
    /// Windows ARM64 ABI (MSVC LLP64; 4-byte `long`, 8-byte `long double`, no `__int128`).
    Aarch64Windows,
}

/// Complete ordered list of all eight supported [`CAbiTarget`] variants.
pub const ALL_C_ABI_TARGETS: [CAbiTarget; 8] = [
    CAbiTarget::SysVAmd64,
    CAbiTarget::Aarch64Aapcs64,
    CAbiTarget::Win64,
    CAbiTarget::Wasm32,
    CAbiTarget::Rv32Im,
    CAbiTarget::CortexM,
    CAbiTarget::Aarch64Apple,
    CAbiTarget::Aarch64Windows,
];

impl CAbiTarget {
    /// Stable integer discriminant for canonical BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::SysVAmd64 => 1,
            Self::Aarch64Aapcs64 => 2,
            Self::Win64 => 3,
            Self::Wasm32 => 4,
            Self::Rv32Im => 5,
            Self::CortexM => 6,
            Self::Aarch64Apple => 7,
            Self::Aarch64Windows => 8,
        }
    }

    /// Canonical stable target identifier string.
    #[inline]
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::SysVAmd64 => "sysv-amd64",
            Self::Aarch64Aapcs64 => "aarch64-aapcs64",
            Self::Win64 => "win64",
            Self::Wasm32 => "wasm32",
            Self::Rv32Im => "rv32im",
            Self::CortexM => "cortex-m",
            Self::Aarch64Apple => "aarch64-apple",
            Self::Aarch64Windows => "aarch64-windows",
        }
    }
}

/// C vs C++ ABI standard governing empty-struct sizing and assertion syntax.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AbiStandard {
    /// ISO C11 (`_Static_assert`, `_Alignof`; GNU/Clang empty struct has size `0`).
    C11,
    /// ISO C++11 (`static_assert`, `alignof`; empty struct has size `>= 1`).
    Cpp11,
}

impl AbiStandard {
    /// Stable discriminant tag for BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::C11 => 1,
            Self::Cpp11 => 2,
        }
    }

    /// Canonical display identifier.
    #[inline]
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::C11 => "c11",
            Self::Cpp11 => "c++11",
        }
    }
}

/// Target hardware byte order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Endianness {
    /// Least-significant byte first.
    Little,
    /// Most-significant byte first.
    Big,
}

impl Endianness {
    /// Stable discriminant tag for BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Little => 1,
            Self::Big => 2,
        }
    }
}

/// Explicit per-field byte-order annotation (`with endian(#big|#little)`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FieldEndian {
    /// Target native byte order (no swap required).
    #[default]
    Native,
    /// Explicit little-endian wire/MMIO representation.
    Little,
    /// Explicit big-endian network/MMIO representation.
    Big,
}

impl FieldEndian {
    /// Returns `true` iff reading/writing this field on `host` requires byte swapping.
    #[inline]
    #[must_use]
    pub const fn needs_byte_swap(self, host: Endianness) -> bool {
        match (self, host) {
            (Self::Native, _)
            | (Self::Little, Endianness::Little)
            | (Self::Big, Endianness::Big) => false,
            (Self::Little, Endianness::Big) | (Self::Big, Endianness::Little) => true,
        }
    }

    /// Stable discriminant tag for BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Native => 0,
            Self::Little => 1,
            Self::Big => 2,
        }
    }
}

/// Complete target psABI metric table for a [`CAbiTarget`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TargetAbiSpec {
    /// Target identifier.
    pub target: CAbiTarget,
    /// Pointer width in bytes (`4` or `8`).
    pub pointer_size: u64,
    /// Natural pointer alignment in bytes (`4` or `8`).
    pub pointer_align: u64,
    /// `sizeof(long)` in bytes (`4` on Win64/ILP32, `8` on LP64).
    pub c_long_size: u64,
    /// `alignof(long)` in bytes.
    pub c_long_align: u64,
    /// `sizeof(long double)` in bytes (`8` or `16`).
    pub long_double_size: u64,
    /// `alignof(long double)` in bytes (`8` or `16`).
    pub long_double_align: u64,
    /// Whether `__int128` / `unsigned __int128` is natively supported in this ABI.
    pub supports_int128: bool,
    /// Maximum fundamental scalar alignment (`alignof(max_align_t)`).
    pub max_align: u64,
    /// Required call-boundary stack pointer alignment in bytes.
    pub stack_align: u64,
    /// Target hardware endianness.
    pub endianness: Endianness,
    /// Number of integer argument registers (`0` for Wasm32 value-based calling).
    pub int_arg_regs: u8,
    /// Number of floating-point/SIMD argument registers (`0` for soft-float).
    pub fp_arg_regs: u8,
    /// Caller-allocated register home shadow space in bytes (`32` on Win64, else `0`).
    pub shadow_space_bytes: u64,
    /// Whether bit-fields follow MSVC/Win64 storage-unit rules (no cross-type-size packing).
    pub msvc_bitfield_rules: bool,
}

const SYSV_AMD64_SPEC: TargetAbiSpec = TargetAbiSpec {
    target: CAbiTarget::SysVAmd64,
    pointer_size: 8,
    pointer_align: 8,
    c_long_size: 8,
    c_long_align: 8,
    long_double_size: 16,
    long_double_align: 16,
    supports_int128: true,
    max_align: 16,
    stack_align: 16,
    endianness: Endianness::Little,
    int_arg_regs: 6,
    fp_arg_regs: 8,
    shadow_space_bytes: 0,
    msvc_bitfield_rules: false,
};

const AARCH64_AAPCS64_SPEC: TargetAbiSpec = TargetAbiSpec {
    target: CAbiTarget::Aarch64Aapcs64,
    pointer_size: 8,
    pointer_align: 8,
    c_long_size: 8,
    c_long_align: 8,
    long_double_size: 16,
    long_double_align: 16,
    supports_int128: true,
    max_align: 16,
    stack_align: 16,
    endianness: Endianness::Little,
    int_arg_regs: 8,
    fp_arg_regs: 8,
    shadow_space_bytes: 0,
    msvc_bitfield_rules: false,
};

const WIN64_SPEC: TargetAbiSpec = TargetAbiSpec {
    target: CAbiTarget::Win64,
    pointer_size: 8,
    pointer_align: 8,
    c_long_size: 4,
    c_long_align: 4,
    long_double_size: 8,
    long_double_align: 8,
    supports_int128: false,
    max_align: 16,
    stack_align: 16,
    endianness: Endianness::Little,
    int_arg_regs: 4,
    fp_arg_regs: 4,
    shadow_space_bytes: 32,
    msvc_bitfield_rules: true,
};

const WASM32_SPEC: TargetAbiSpec = TargetAbiSpec {
    target: CAbiTarget::Wasm32,
    pointer_size: 4,
    pointer_align: 4,
    c_long_size: 4,
    c_long_align: 4,
    long_double_size: 16,
    long_double_align: 16,
    supports_int128: false,
    max_align: 16,
    stack_align: 16,
    endianness: Endianness::Little,
    int_arg_regs: 0,
    fp_arg_regs: 0,
    shadow_space_bytes: 0,
    msvc_bitfield_rules: false,
};

const RV32IM_SPEC: TargetAbiSpec = TargetAbiSpec {
    target: CAbiTarget::Rv32Im,
    pointer_size: 4,
    pointer_align: 4,
    c_long_size: 4,
    c_long_align: 4,
    long_double_size: 16,
    long_double_align: 16,
    supports_int128: false,
    max_align: 16,
    stack_align: 16,
    endianness: Endianness::Little,
    int_arg_regs: 8,
    fp_arg_regs: 0,
    shadow_space_bytes: 0,
    msvc_bitfield_rules: false,
};

const CORTEX_M_SPEC: TargetAbiSpec = TargetAbiSpec {
    target: CAbiTarget::CortexM,
    pointer_size: 4,
    pointer_align: 4,
    c_long_size: 4,
    c_long_align: 4,
    long_double_size: 8,
    long_double_align: 8,
    supports_int128: false,
    max_align: 8,
    stack_align: 8,
    endianness: Endianness::Little,
    int_arg_regs: 4,
    fp_arg_regs: 0,
    shadow_space_bytes: 0,
    msvc_bitfield_rules: false,
};

const AARCH64_APPLE_SPEC: TargetAbiSpec = TargetAbiSpec {
    target: CAbiTarget::Aarch64Apple,
    pointer_size: 8,
    pointer_align: 8,
    c_long_size: 8,
    c_long_align: 8,
    long_double_size: 8,
    long_double_align: 8,
    supports_int128: true,
    max_align: 16,
    stack_align: 16,
    endianness: Endianness::Little,
    int_arg_regs: 8,
    fp_arg_regs: 8,
    shadow_space_bytes: 0,
    msvc_bitfield_rules: false,
};

const AARCH64_WINDOWS_SPEC: TargetAbiSpec = TargetAbiSpec {
    target: CAbiTarget::Aarch64Windows,
    pointer_size: 8,
    pointer_align: 8,
    c_long_size: 4,
    c_long_align: 4,
    long_double_size: 8,
    long_double_align: 8,
    supports_int128: false,
    max_align: 16,
    stack_align: 16,
    endianness: Endianness::Little,
    int_arg_regs: 8,
    fp_arg_regs: 8,
    shadow_space_bytes: 0,
    msvc_bitfield_rules: true,
};

/// Returns the constant [`TargetAbiSpec`] for `target` in `O(1)` with zero allocation.
#[inline]
#[must_use]
pub const fn target_abi_spec(target: CAbiTarget) -> TargetAbiSpec {
    match target {
        CAbiTarget::SysVAmd64 => SYSV_AMD64_SPEC,
        CAbiTarget::Aarch64Aapcs64 => AARCH64_AAPCS64_SPEC,
        CAbiTarget::Win64 => WIN64_SPEC,
        CAbiTarget::Wasm32 => WASM32_SPEC,
        CAbiTarget::Rv32Im => RV32IM_SPEC,
        CAbiTarget::CortexM => CORTEX_M_SPEC,
        CAbiTarget::Aarch64Apple => AARCH64_APPLE_SPEC,
        CAbiTarget::Aarch64Windows => AARCH64_WINDOWS_SPEC,
    }
}

impl TargetAbiSpec {
    /// Returns `(size, align)` in bytes for `prim` on this target, or `None` if
    /// `prim` is `Void` or unsupported on this target (e.g. `__int128` on Win64/ILP32).
    #[inline]
    #[must_use]
    pub const fn prim_layout(self, prim: CPrim) -> Option<(u64, u64)> {
        match prim {
            CPrim::Void => None,
            CPrim::Bool | CPrim::I8 | CPrim::U8 => Some((1, 1)),
            CPrim::I16 | CPrim::U16 => Some((2, 2)),
            CPrim::I32 | CPrim::U32 | CPrim::F32 => Some((4, 4)),
            CPrim::I64 | CPrim::U64 | CPrim::F64 => Some((8, 8)),
            CPrim::I128 | CPrim::U128 => {
                if self.supports_int128 {
                    Some((16, 16))
                } else {
                    None
                }
            }
            CPrim::CLong | CPrim::CULong => Some((self.c_long_size, self.c_long_align)),
            CPrim::SizeT | CPrim::SSizeT | CPrim::PtrDiffT => {
                Some((self.pointer_size, self.pointer_align))
            }
            CPrim::LongDouble => Some((self.long_double_size, self.long_double_align)),
        }
    }

    /// Returns the value bit width of an integer primitive on this target, or
    /// `None` if `prim` is not a supported integer primitive (`CPrim::Bool` is `1`).
    #[inline]
    #[must_use]
    pub const fn int_prim_bits(self, prim: CPrim) -> Option<u32> {
        if matches!(prim, CPrim::Bool) {
            return Some(1);
        }
        if !prim.is_integer() {
            return None;
        }
        match self.prim_layout(prim) {
            Some((bytes, _)) => Some((bytes as u32) * 8),
            None => None,
        }
    }
}

/// Returns `true` iff `align` is a non-zero power of two (`1, 2, 4, 8, ...`).
#[inline]
#[must_use]
pub const fn is_valid_alignment(align: u32) -> bool {
    align > 0 && align.is_power_of_two()
}

/// Runtime pointer alignment predicate (`design/05-06 §2.2(2)`): returns `true`
/// iff `align` is a non-zero power of two and `addr % align == 0`.
#[inline]
#[must_use]
pub const fn check_pointer_alignment(addr: u64, align: u64) -> bool {
    align > 0 && align.is_power_of_two() && (addr & (align - 1)) == 0
}

/// Rounds `offset` up to the next multiple of `align` with checked arithmetic.
///
/// Returns `None` if `align == 0`, `!align.is_power_of_two()`, or rounding
/// overflows `u64::MAX`.
#[inline]
#[must_use]
pub const fn align_up_checked(offset: u64, align: u64) -> Option<u64> {
    if align == 0 || !align.is_power_of_two() {
        return None;
    }
    let mask = align - 1;
    match offset.checked_add(mask) {
        Some(sum) => Some(sum & !mask),
        None => None,
    }
}
