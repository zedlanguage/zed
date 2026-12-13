//! Canonical `@intrinsic` registry and CPU ISA feature bitmasks
//! (`R9-04b/target-intrinsics-rust`, `design/05-04 §5b.1–§5b.5`).

#![forbid(unsafe_code)]

/// Target-independent ISA feature capability bits (strictly ISA capability bits,
/// never CPU vendor strings; mirrored verbatim in `zed-rt::cpu_features`).
pub mod cpu_feat {
    /// x86-64 baseline SSE2.
    pub const SSE2: u64 = 1 << 0;
    /// x86-64 SSE4.1 (`roundsd`, `pshufb`).
    pub const SSE41: u64 = 1 << 1;
    /// x86-64 SSE4.2 (`crc32`).
    pub const SSE42: u64 = 1 << 2;
    /// x86-64 hardware `popcnt`.
    pub const POPCNT: u64 = 1 << 3;
    /// x86-64 hardware `lzcnt` (ABM).
    pub const LZCNT: u64 = 1 << 4;
    /// x86-64 BMI1 (`tzcnt`).
    pub const BMI1: u64 = 1 << 5;
    /// x86-64 BMI2 (`rorx`).
    pub const BMI2: u64 = 1 << 6;
    /// x86-64 AVX.
    pub const AVX: u64 = 1 << 7;
    /// x86-64 AVX2 (256-bit integer SIMD).
    pub const AVX2: u64 = 1 << 8;
    /// x86-64 FMA3 (`vfmadd*`).
    pub const FMA: u64 = 1 << 9;
    /// x86-64 AVX-512 Foundation (512-bit SIMD).
    pub const AVX512F: u64 = 1 << 10;
    /// x86-64 AES-NI (`aesenc`/`aesdec`).
    pub const AES: u64 = 1 << 11;
    /// x86-64 SHA extensions (`sha256rnds2`).
    pub const SHA: u64 = 1 << 12;
    /// x86-64 carry-less multiply (`pclmulqdq`).
    pub const PCLMULQDQ: u64 = 1 << 13;
    /// ARM / AArch64 NEON / ASIMD (128-bit SIMD).
    pub const NEON: u64 = 1 << 14;
    /// ARMv8 CRC32 extension.
    pub const ARM_CRC32: u64 = 1 << 15;
    /// ARMv8 AES crypto extension.
    pub const ARM_AES: u64 = 1 << 16;
    /// ARMv8 SHA2 crypto extension.
    pub const ARM_SHA2: u64 = 1 << 17;
    /// ARMv8 PMULL polynomial multiply.
    pub const ARM_PMULL: u64 = 1 << 18;
    /// ARMv8.2 DOTPROD (`sdot`/`udot`).
    pub const ARM_DOTPROD: u64 = 1 << 19;
    /// WebAssembly SIMD128 (`i8x16.swizzle`).
    pub const WASM_SIMD128: u64 = 1 << 20;
    /// RISC-V F/D hardware floating-point extension.
    pub const RV_FPU: u64 = 1 << 21;
    /// RISC-V `Zbb` basic bit-manipulation extension.
    pub const RV_ZBB: u64 = 1 << 22;
    /// RISC-V `Zkt` data-independent execution latency extension.
    pub const RV_ZKT: u64 = 1 << 23;
    /// Active hardware Data-Independent Timing contract (Intel DOIT / Arm DIT / RISC-V `Zkt`).
    pub const DIT_DOIT: u64 = 1 << 24;
    /// x86-64 SSSE3 (`pshufb` 16-byte shuffle LUT).
    pub const SSSE3: u64 = 1 << 25;
    /// x86-64 AVX-512 Byte and Word Instructions.
    pub const AVX512BW: u64 = 1 << 26;
    /// x86-64 AVX-512 Conflict Detection.
    pub const AVX512CD: u64 = 1 << 27;
    /// x86-64 AVX-512 Doubleword and Quadword.
    pub const AVX512DQ: u64 = 1 << 28;
    /// x86-64 AVX-512 Vector Length Extensions (128/256-bit EVEX).
    pub const AVX512VL: u64 = 1 << 29;
    /// x86-64 AVX-512 Vector Byte Manipulation (`vpermb` for quantized LUTs).
    pub const AVX512VBMI: u64 = 1 << 30;
    /// x86-64 AVX-512 Vector Byte Manipulation 2 (`vpcompressb`/`vpexpandb`).
    pub const AVX512VBMI2: u64 = 1 << 31;
    /// x86-64 AVX-512 Bit Algorithms.
    pub const AVX512BITALG: u64 = 1 << 32;
    /// x86-64 AVX-512 Vector Popcount (`i1` XNOR-popcnt).
    pub const AVX512VPOPCNTDQ: u64 = 1 << 33;
    /// x86-64 AVX-512 VNNI (`vpdpbusd` int8 dot product).
    pub const AVX512VNNI: u64 = 1 << 34;
    /// x86-64 AVX-512 Integer FMA.
    pub const AVX512IFMA: u64 = 1 << 35;
    /// x86-64 Galois Field New Instructions (`vgf2p8affineqb`).
    pub const GFNI: u64 = 1 << 36;
    /// x86-64 Vector AES.
    pub const VAES: u64 = 1 << 37;
    /// x86-64 Vector Carry-Less Multiply.
    pub const VPCLMULQDQ: u64 = 1 << 38;
    /// ARMv9 Scalable Vector Extension 2 (`SVE2`, 256-bit nominal EVL).
    pub const ARM_SVE2: u64 = 1 << 39;

    /// Composite mask for x86-64-v2+ (Westmere+: SSE2..SSE4.2 + POPCNT + PCLMULQDQ + AES).
    pub const X86_V2_PLUS: u64 = SSE2 | SSSE3 | SSE41 | SSE42 | POPCNT | PCLMULQDQ | AES;
    /// Composite mask for x86-64-v3 (AVX2 + FMA3 + BMI1/BMI2 + POPCNT + LZCNT + SSSE3 + SSE4.1/4.2).
    ///
    /// psABI `x86-64-v3` strictly includes `x86-64-v2`, which mandates `SSSE3`;
    /// carrying the bit here keeps `v3`, `v4`, and `crypto` (all derived from
    /// this mask) eligible for `SSSE3`-gated `pshufb` lowerings such as
    /// `simd.swizzle_u8x16`.
    pub const X86_V3: u64 =
        SSE2 | SSSE3 | SSE41 | SSE42 | POPCNT | LZCNT | BMI1 | BMI2 | AVX | AVX2 | FMA;
    /// Composite mask for x86-64-v3+ (Haswell+/Zen+: v3 + SSSE3 + PCLMULQDQ + AES, without SHA-NI).
    pub const X86_V3_PLUS: u64 = X86_V3 | SSSE3 | PCLMULQDQ | AES;
    /// Composite mask for x86-64-v4 (v3 + AVX-512F + AES-NI + PCLMULQDQ, without SHA-NI).
    pub const X86_V4: u64 = X86_V3 | AVX512F | AES | PCLMULQDQ;
    /// Composite mask for x86-64-v4+ (Ice Lake / Zen 4 / Zen 5: full 512-bit SIMD without Skylake-X downclock).
    pub const X86_V4_PLUS: u64 = X86_V3_PLUS
        | AVX512F
        | AVX512BW
        | AVX512CD
        | AVX512DQ
        | AVX512VL
        | AVX512VBMI
        | AVX512VBMI2
        | AVX512BITALG
        | AVX512VPOPCNTDQ
        | AVX512VNNI
        | AVX512IFMA
        | GFNI
        | VAES
        | VPCLMULQDQ;
    /// Composite mask for x86-64 crypto tier (v3 + AES-NI + SHA + PCLMULQDQ, no AVX-512).
    pub const X86_CRYPTO: u64 = X86_V3 | AES | SHA | PCLMULQDQ;
    /// Composite mask for AArch64 crypto tier (NEON + CRC32 + AES + SHA2 + PMULL + DOTPROD).
    pub const AARCH64_CRYPTO: u64 = NEON | ARM_CRC32 | ARM_AES | ARM_SHA2 | ARM_PMULL | ARM_DOTPROD;
    /// Composite mask for AArch64 SVE2 tier (AArch64 crypto + ARMv9 SVE2).
    pub const AARCH64_SVE2: u64 = AARCH64_CRYPTO | ARM_SVE2;
    /// Composite mask for ARMv7 `vfpv4-neon`.
    pub const ARM_VFPV4_NEON: u64 = NEON | FMA;
    /// Composite mask for RISC-V `rv64gc_zbb_zkt`.
    pub const RV64GC_ZBB_ZKT: u64 = RV_FPU | RV_ZBB | RV_ZKT | DIT_DOIT;
}

/// Normative category of a canonical `@intrinsic("<id>")` (`design/05-04 §5b.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IntrinsicCategory {
    /// Bitwise scalar integer instructions (`bit.*`).
    Bitwise,
    /// Exact IEEE-754 floating-point math instructions (`math.*`).
    ExactFpMath,
    /// Hardware cryptographic & integrity primitives (`crypto.*`).
    CryptoIntegrity,
    /// Byte-scanning and vector primitives (`bytes.*`, `simd.*`).
    BytesSimd,
}

/// Canonical parameter/return value type in [`IntrinsicSig`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IntrinsicTy {
    /// 64-bit integer (`int`).
    Int,
    /// IEEE-754 binary64 float (`f64`).
    F64,
    /// Boolean (`bool`).
    Bool,
    /// Immutable byte buffer (`Bytes`).
    Bytes,
}

/// Canonical signature and security metadata for an [`IntrinsicId`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntrinsicSig {
    /// Required parameter types in positional order.
    pub params: &'static [IntrinsicTy],
    /// Required return type.
    pub ret: IntrinsicTy,
    /// `true` iff the native instruction has data-independent latency under DOIT/DIT/`Zkt`.
    pub const_time_safe: bool,
}

/// Exhaustive canonical registry of target-overridable `@intrinsic("<id>")`
/// identifiers (`design/05-04 §5b.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u16)]
pub enum IntrinsicId {
    /// `bit.popcount`: 64-bit population count.
    BitPopcount = 0,
    /// `bit.clz`: 64-bit count leading zeros.
    BitClz = 1,
    /// `bit.ctz`: 64-bit count trailing zeros.
    BitCtz = 2,
    /// `bit.rotl`: 64-bit rotate left.
    BitRotl = 3,
    /// `bit.rotr`: 64-bit rotate right.
    BitRotr = 4,
    /// `bit.bswap`: 64-bit byte-order swap.
    BitBswap = 5,
    /// `bit.bitreverse`: 64-bit bit-order reversal.
    BitBitreverse = 6,
    /// `math.sqrt`: exact IEEE-754 binary64 square root (variable latency).
    MathSqrt = 7,
    /// `math.fma`: exact IEEE-754 fused multiply-add `(a * b) + c`.
    MathFma = 8,
    /// `math.abs`: exact IEEE-754 binary64 absolute value.
    MathAbs = 9,
    /// `math.floor`: exact IEEE-754 round toward `-inf`.
    MathFloor = 10,
    /// `math.ceil`: exact IEEE-754 round toward `+inf`.
    MathCeil = 11,
    /// `math.trunc`: exact IEEE-754 round toward zero.
    MathTrunc = 12,
    /// `math.round_even`: exact IEEE-754 round-to-nearest-even.
    MathRoundEven = 13,
    /// `math.copysign`: exact IEEE-754 sign transfer.
    MathCopysign = 14,
    /// `math.min_ieee`: exact IEEE-754 binary64 minimum.
    MathMinIeee = 15,
    /// `math.max_ieee`: exact IEEE-754 binary64 maximum.
    MathMaxIeee = 16,
    /// `crypto.crc32c_step`: Castagnoli CRC-32C single-word step.
    CryptoCrc32cStep = 17,
    /// `crypto.aes_enc_round`: single AES encryption round.
    CryptoAesEncRound = 18,
    /// `crypto.aes_dec_round`: single AES decryption round.
    CryptoAesDecRound = 19,
    /// `crypto.sha256_compress`: SHA-256 block compression step.
    CryptoSha256Compress = 20,
    /// `crypto.clmul`: carry-less 64-bit polynomial multiplication.
    CryptoClmul = 21,
    /// `bytes.memchr`: first index of byte needle in `Bytes` (`-1` if absent).
    BytesMemchr = 22,
    /// `bytes.utf8_validate`: strict RFC 3629 UTF-8 validity test on `Bytes`.
    BytesUtf8Validate = 23,
    /// `simd.swizzle_u8x16`: 16-byte lane table lookup (`pshufb`/`tbl`/`i8x16.swizzle`).
    SimdSwizzleU8x16 = 24,
    /// `simd.dot_i8`: signed 8-bit integer dot product accumulation.
    SimdDotI8 = 25,
}

impl IntrinsicId {
    /// Complete ordered list of all 26 canonical intrinsics.
    pub const ALL: &'static [Self] = &[
        Self::BitPopcount,
        Self::BitClz,
        Self::BitCtz,
        Self::BitRotl,
        Self::BitRotr,
        Self::BitBswap,
        Self::BitBitreverse,
        Self::MathSqrt,
        Self::MathFma,
        Self::MathAbs,
        Self::MathFloor,
        Self::MathCeil,
        Self::MathTrunc,
        Self::MathRoundEven,
        Self::MathCopysign,
        Self::MathMinIeee,
        Self::MathMaxIeee,
        Self::CryptoCrc32cStep,
        Self::CryptoAesEncRound,
        Self::CryptoAesDecRound,
        Self::CryptoSha256Compress,
        Self::CryptoClmul,
        Self::BytesMemchr,
        Self::BytesUtf8Validate,
        Self::SimdSwizzleU8x16,
        Self::SimdDotI8,
    ];

    /// Parses a canonical `@intrinsic("<id>")` string identifier.
    #[must_use]
    pub fn from_canonical(id: &str) -> Option<Self> {
        match id {
            "bit.popcount" => Some(Self::BitPopcount),
            "bit.clz" => Some(Self::BitClz),
            "bit.ctz" => Some(Self::BitCtz),
            "bit.rotl" => Some(Self::BitRotl),
            "bit.rotr" => Some(Self::BitRotr),
            "bit.bswap" => Some(Self::BitBswap),
            "bit.bitreverse" => Some(Self::BitBitreverse),
            "math.sqrt" => Some(Self::MathSqrt),
            "math.fma" => Some(Self::MathFma),
            "math.abs" => Some(Self::MathAbs),
            "math.floor" => Some(Self::MathFloor),
            "math.ceil" => Some(Self::MathCeil),
            "math.trunc" => Some(Self::MathTrunc),
            "math.round_even" => Some(Self::MathRoundEven),
            "math.copysign" => Some(Self::MathCopysign),
            "math.min_ieee" => Some(Self::MathMinIeee),
            "math.max_ieee" => Some(Self::MathMaxIeee),
            "crypto.crc32c_step" => Some(Self::CryptoCrc32cStep),
            "crypto.aes_enc_round" => Some(Self::CryptoAesEncRound),
            "crypto.aes_dec_round" => Some(Self::CryptoAesDecRound),
            "crypto.sha256_compress" => Some(Self::CryptoSha256Compress),
            "crypto.clmul" => Some(Self::CryptoClmul),
            "bytes.memchr" => Some(Self::BytesMemchr),
            "bytes.utf8_validate" => Some(Self::BytesUtf8Validate),
            "simd.swizzle_u8x16" => Some(Self::SimdSwizzleU8x16),
            "simd.dot_i8" => Some(Self::SimdDotI8),
            _ => None,
        }
    }

    /// Returns the canonical string identifier (e.g. `"bit.popcount"`).
    #[must_use]
    pub const fn canonical_name(self) -> &'static str {
        match self {
            Self::BitPopcount => "bit.popcount",
            Self::BitClz => "bit.clz",
            Self::BitCtz => "bit.ctz",
            Self::BitRotl => "bit.rotl",
            Self::BitRotr => "bit.rotr",
            Self::BitBswap => "bit.bswap",
            Self::BitBitreverse => "bit.bitreverse",
            Self::MathSqrt => "math.sqrt",
            Self::MathFma => "math.fma",
            Self::MathAbs => "math.abs",
            Self::MathFloor => "math.floor",
            Self::MathCeil => "math.ceil",
            Self::MathTrunc => "math.trunc",
            Self::MathRoundEven => "math.round_even",
            Self::MathCopysign => "math.copysign",
            Self::MathMinIeee => "math.min_ieee",
            Self::MathMaxIeee => "math.max_ieee",
            Self::CryptoCrc32cStep => "crypto.crc32c_step",
            Self::CryptoAesEncRound => "crypto.aes_enc_round",
            Self::CryptoAesDecRound => "crypto.aes_dec_round",
            Self::CryptoSha256Compress => "crypto.sha256_compress",
            Self::CryptoClmul => "crypto.clmul",
            Self::BytesMemchr => "bytes.memchr",
            Self::BytesUtf8Validate => "bytes.utf8_validate",
            Self::SimdSwizzleU8x16 => "simd.swizzle_u8x16",
            Self::SimdDotI8 => "simd.dot_i8",
        }
    }

    /// Encodes this intrinsic ID as its stable `u16` wire discriminant.
    #[must_use]
    pub const fn to_u16(self) -> u16 {
        self as u16
    }

    /// Decodes a `u16` wire discriminant back into an [`IntrinsicId`].
    #[must_use]
    pub const fn from_u16(raw: u16) -> Option<Self> {
        let idx = raw as usize;
        if idx < Self::ALL.len() {
            Some(Self::ALL[idx])
        } else {
            None
        }
    }

    /// Returns the normative [`IntrinsicCategory`] for this intrinsic.
    #[must_use]
    pub const fn category(self) -> IntrinsicCategory {
        match self {
            Self::BitPopcount
            | Self::BitClz
            | Self::BitCtz
            | Self::BitRotl
            | Self::BitRotr
            | Self::BitBswap
            | Self::BitBitreverse => IntrinsicCategory::Bitwise,
            Self::MathSqrt
            | Self::MathFma
            | Self::MathAbs
            | Self::MathFloor
            | Self::MathCeil
            | Self::MathTrunc
            | Self::MathRoundEven
            | Self::MathCopysign
            | Self::MathMinIeee
            | Self::MathMaxIeee => IntrinsicCategory::ExactFpMath,
            Self::CryptoCrc32cStep
            | Self::CryptoAesEncRound
            | Self::CryptoAesDecRound
            | Self::CryptoSha256Compress
            | Self::CryptoClmul => IntrinsicCategory::CryptoIntegrity,
            Self::BytesMemchr
            | Self::BytesUtf8Validate
            | Self::SimdSwizzleU8x16
            | Self::SimdDotI8 => IntrinsicCategory::BytesSimd,
        }
    }

    /// Returns the canonical signature and constant-time safety contract.
    #[must_use]
    pub const fn signature(self) -> IntrinsicSig {
        use IntrinsicTy::{Bool, Bytes, F64, Int};
        match self {
            Self::BitPopcount
            | Self::BitClz
            | Self::BitCtz
            | Self::BitBswap
            | Self::BitBitreverse => IntrinsicSig {
                params: &[Int],
                ret: Int,
                const_time_safe: true,
            },
            Self::BitRotl | Self::BitRotr | Self::CryptoCrc32cStep | Self::CryptoClmul => {
                IntrinsicSig {
                    params: &[Int, Int],
                    ret: Int,
                    const_time_safe: true,
                }
            }
            Self::MathSqrt
            | Self::MathAbs
            | Self::MathFloor
            | Self::MathCeil
            | Self::MathTrunc
            | Self::MathRoundEven => IntrinsicSig {
                params: &[F64],
                ret: F64,
                const_time_safe: false,
            },
            Self::MathCopysign | Self::MathMinIeee | Self::MathMaxIeee => IntrinsicSig {
                params: &[F64, F64],
                ret: F64,
                const_time_safe: false,
            },
            Self::MathFma => IntrinsicSig {
                params: &[F64, F64, F64],
                ret: F64,
                const_time_safe: false,
            },
            Self::CryptoAesEncRound
            | Self::CryptoAesDecRound
            | Self::CryptoSha256Compress
            | Self::SimdSwizzleU8x16 => IntrinsicSig {
                params: &[Bytes, Bytes],
                ret: Bytes,
                const_time_safe: true,
            },
            Self::BytesMemchr => IntrinsicSig {
                params: &[Bytes, Int],
                ret: Int,
                const_time_safe: false,
            },
            Self::BytesUtf8Validate => IntrinsicSig {
                params: &[Bytes],
                ret: Bool,
                const_time_safe: false,
            },
            Self::SimdDotI8 => IntrinsicSig {
                params: &[Bytes, Bytes],
                ret: Int,
                const_time_safe: true,
            },
        }
    }
}
