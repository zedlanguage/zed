//! Compiler-pushdown ML/tensor kernel plan IR (`docs/TODO.md` §6.1, §11.4–§11.6).
//!
//! These plans are the lowering targets of the three general-purpose
//! `zed-opt` pushdown passes, so every Zed program (not only the thin
//! `zed/lib/ml/` libraries) inherits fused block-quantized micro-kernels,
//! multi-pass reduction fusion, and batch-lifting/checkpointing schedules:
//!
//! - [`QuantKernelPlan`]: fused dequantize-in-register blocked GEMV/GEMM
//!   micro-kernel recognized from a `Theta` dot-product accumulator over
//!   block-scaled packed codes (`i2`/`i4`/`i8`/`q4_k`/`q8_0`/`fp8`/MXFP4/NVFP4).
//! - [`ReduceFusionPlan`]: leveled producer-consumer and multi-pass reduction
//!   fusion (online softmax, FlashAttention, matmul epilogues + normalization).
//! - [`BatchLiftPlan`] / [`ScanCheckpointPlan`]: `vmap`-style batch lifting and
//!   Revolve-checkpointed reverse-mode schedules over `scan` loops with
//!   physical-unit ([`PhysDim`]) preservation.
//!
//! Every plan carries a deterministic framed BLAKE3 digest (`Domain::Zir`)
//! independent of allocation order and a total structural validator.

use zed_hash::{Digest, Domain, Hasher};

pub use crate::ml_kernel_fusion::{
    BatchLiftPlan, LiftDecision, PhysDim, ReduceChainKind, ReduceFusionPlan, ReduceSchedule,
    ScanCheckpointPlan,
};
use crate::{NodeId, ZirError};

/// Digest tag for [`QuantKernelPlan`].
pub const QUANT_PLAN_TAG: u8 = 0xA1;
/// Digest tag for [`ReduceFusionPlan`].
pub const REDUCE_PLAN_TAG: u8 = 0xA2;
/// Digest tag for [`BatchLiftPlan`].
pub const BATCH_PLAN_TAG: u8 = 0xA3;
/// Digest tag for [`ScanCheckpointPlan`].
pub const SCAN_PLAN_TAG: u8 = 0xA4;

/// Structural plan validation failures.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum MlKernelError {
    /// The register tile does not evenly divide the scale block.
    #[error("block {block} is not a multiple of the {lanes}-lane register tile")]
    InvalidTile {
        /// Scale block length.
        block: u32,
        /// Register lanes.
        lanes: u32,
    },
    /// The packed-code codec is inconsistent with its format.
    #[error("invalid quantized codec for {format:?}")]
    InvalidCodec {
        /// Offending format.
        format: QuantFormat,
    },
    /// A fusion plan has no consumers or inconsistent pass counts.
    #[error("invalid fusion plan: {reason}")]
    InvalidFusion {
        /// Violated invariant.
        reason: &'static str,
    },
    /// A physical dimension changed across a dimension-preserving transform.
    #[error("unit mismatch: expected {expected:?}, found {found:?}")]
    UnitMismatch {
        /// Required dimension.
        expected: PhysDim,
        /// Observed dimension.
        found: PhysDim,
    },
    /// Structural ZIR error surfaced while planning.
    #[error(transparent)]
    Zir(#[from] ZirError),
}

/// Block-quantized storage format of a packed weight operand.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum QuantFormat {
    /// Signed 2-bit codes (`code - 2`), 4 codes per byte.
    I2,
    /// Signed 4-bit codes (`code - 8`), 2 codes per byte.
    I4,
    /// Signed 8-bit codes with one per-tensor scale.
    I8,
    /// `q4_k`: 4-bit codes with two-level (super-block × sub-block) scales.
    Q4K,
    /// `q8_0`: signed 8-bit codes with one scale per 32-code block.
    Q80,
    /// OCP FP8 `E4M3` codes decoded through a 256-entry table.
    Fp8E4M3,
    /// OCP MXFP4 (`E2M1` codes, 32-code blocks, `e8m0` scales).
    MxFp4,
    /// NVFP4 (`E2M1` codes, 16-code blocks, `fp8` scales).
    NvFp4,
}

impl QuantFormat {
    /// Every supported format in canonical tag order.
    pub const ALL: [Self; 8] = [
        Self::I2,
        Self::I4,
        Self::I8,
        Self::Q4K,
        Self::Q80,
        Self::Fp8E4M3,
        Self::MxFp4,
        Self::NvFp4,
    ];

    /// Stable one-byte digest tag.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::I2 => 1,
            Self::I4 => 2,
            Self::I8 => 3,
            Self::Q4K => 4,
            Self::Q80 => 5,
            Self::Fp8E4M3 => 6,
            Self::MxFp4 => 7,
            Self::NvFp4 => 8,
        }
    }

    /// Code width in bits.
    #[must_use]
    pub const fn code_bits(self) -> u32 {
        match self {
            Self::I2 => 2,
            Self::I4 | Self::Q4K | Self::MxFp4 | Self::NvFp4 => 4,
            Self::I8 | Self::Q80 | Self::Fp8E4M3 => 8,
        }
    }

    /// Canonical scale block length (`0` = one per-tensor scale).
    #[must_use]
    pub const fn canonical_block(self) -> u32 {
        match self {
            Self::I8 => 0,
            Self::NvFp4 => 16,
            Self::I2 | Self::I4 | Self::Q4K | Self::Q80 | Self::Fp8E4M3 | Self::MxFp4 => 32,
        }
    }

    /// `true` when codes decode through a value table instead of integer conversion.
    #[must_use]
    pub const fn lut_decoded(self) -> bool {
        matches!(self, Self::Fp8E4M3 | Self::MxFp4 | Self::NvFp4)
    }

    /// Canonical packed-code codec for this format.
    #[must_use]
    pub const fn canonical_codec(self) -> QuantCodec {
        let bits = self.code_bits();
        let zero_point = match self {
            Self::I2 => 2,
            Self::I4 | Self::Q4K => 8,
            Self::I8 | Self::Q80 | Self::Fp8E4M3 | Self::MxFp4 | Self::NvFp4 => 0,
        };
        let raw = matches!(self, Self::I8 | Self::Q80);
        QuantCodec {
            codes_per_word: if raw { 1 } else { 8 / bits },
            mask: if raw { 0 } else { (1u64 << bits) - 1 },
            zero_point,
            lut: self.lut_decoded(),
        }
    }

    /// Exact decoded value of one raw code (before block scaling).
    #[must_use]
    pub fn decode(self, code: u32) -> f64 {
        match self {
            Self::I2 | Self::I4 | Self::Q4K => {
                let codec = self.canonical_codec();
                let masked = i64::from(code) & codec.mask_i64();
                f64::from(i32::try_from(masked - codec.zero_point).unwrap_or(0))
            }
            Self::I8 | Self::Q80 => f64::from(i32::from((code & 0xFF) as u8 as i8)),
            Self::Fp8E4M3 => decode_e4m3(code),
            Self::MxFp4 | Self::NvFp4 => decode_e2m1(code),
        }
    }

    /// Full decode table (`2^code_bits` entries) used by table-decoded formats.
    #[must_use]
    pub fn decode_table(self) -> Vec<f64> {
        (0..(1u32 << self.code_bits()))
            .map(|c| self.decode(c))
            .collect()
    }
}

/// Exact OCP FP8 `E4M3` decode (bias 7, no infinities, `S.1111.111` is NaN).
fn decode_e4m3(code: u32) -> f64 {
    let c = code & 0xFF;
    let exp = (c >> 3) & 0xF;
    let man = c & 0x7;
    if exp == 0xF && man == 0x7 {
        return f64::NAN;
    }
    let mag = if exp == 0 {
        f64::from(man) * 2f64.powi(-9)
    } else {
        f64::from(8 + man) * 2f64.powi(i32::try_from(exp).unwrap_or(0) - 10)
    };
    if c & 0x80 == 0 { mag } else { -mag }
}

/// Exact OCP `E2M1` (FP4) decode: `{0, 0.5, 1, 1.5, 2, 3, 4, 6}` with sign.
fn decode_e2m1(code: u32) -> f64 {
    let c = code & 0xF;
    let exp = (c >> 1) & 0x3;
    let man = c & 0x1;
    let mag = if exp == 0 {
        f64::from(man) * 0.5
    } else {
        f64::from(2 + man) * 2f64.powi(i32::try_from(exp).unwrap_or(0) - 2)
    };
    if c & 0x8 == 0 { mag } else { -mag }
}

/// Packed-code extraction recognized from the source loop: code `k` of word
/// `w` is `((w >> (k * bits)) & mask) - zero_point` (`mask == 0` reads the raw
/// word), optionally decoded through a value table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct QuantCodec {
    /// Codes packed into one storage word (`1` for raw words).
    pub codes_per_word: u32,
    /// Code mask after shifting (`0` = raw word, no unpacking).
    pub mask: u64,
    /// Integer zero point subtracted after masking.
    pub zero_point: i64,
    /// `true` when the masked code indexes a decode table.
    pub lut: bool,
}

impl QuantCodec {
    /// Bits per packed code (`64` for raw words).
    #[must_use]
    pub const fn code_bits(self) -> u32 {
        if self.mask == 0 {
            64
        } else {
            64 - self.mask.leading_zeros()
        }
    }

    /// Mask as a signed word (`-1` = all bits for raw words).
    #[must_use]
    pub const fn mask_i64(self) -> i64 {
        if self.mask == 0 {
            -1
        } else {
            self.mask.cast_signed()
        }
    }

    /// Extracts code `index` (global element index) from packed `words`.
    #[must_use]
    pub fn extract(self, words: &[i64], index: usize) -> i64 {
        let cpw = self.codes_per_word.max(1) as usize;
        let word = words.get(index / cpw).copied().unwrap_or(0);
        let shift = u32::try_from(index % cpw)
            .unwrap_or(0)
            .saturating_mul(self.code_bits().min(63));
        ((word >> shift.min(63)) & self.mask_i64()).wrapping_sub(self.zero_point)
    }
}

/// Matrix shape class of a recognized quantized contraction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum KernelShape {
    /// Single dot product (no enclosing row loop).
    Dot,
    /// Matrix-vector product (one enclosing row loop).
    Gemv,
    /// Matrix-matrix product (two or more enclosing loops).
    Gemm,
}

/// Deterministic reduction order of the fused micro-kernel.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReductionOrder {
    /// Exact source order (strict IEEE default): bit-identical to the scalar loop.
    SequentialLeftToRight,
    /// Per-block sequential partials combined by a canonical balanced tree
    /// (opt-in `@approx`); independent of core count.
    CanonicalBlockTree,
}

/// Fused dequantize-in-register blocked GEMV/GEMM micro-kernel plan.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct QuantKernelPlan {
    /// Source `Theta` dot-product loop.
    pub theta: NodeId,
    /// Accumulator update `Prim(Add)` inside the loop body.
    pub update: NodeId,
    /// Inferred storage format.
    pub format: QuantFormat,
    /// Recognized packed-code codec.
    pub codec: QuantCodec,
    /// Contraction shape.
    pub shape: KernelShape,
    /// Scale block length (`0` = per-tensor scale).
    pub block: u32,
    /// Outer super-block length for two-level scales (`0` when single-level).
    pub super_block: u32,
    /// Register-tile lanes unpacked per step.
    pub lanes: u32,
    /// Deterministic reduction order.
    pub order: ReductionOrder,
    /// `true` when independent rows may run on separate cores (`1-core == N-core`).
    pub row_parallel: bool,
}

impl QuantKernelPlan {
    /// Validates tile/block/codec consistency.
    ///
    /// # Errors
    /// Returns [`MlKernelError`] when the block is not tile-aligned, the super
    /// block is not a multiple of the block, or the codec contradicts the format.
    pub fn validate(&self) -> Result<(), MlKernelError> {
        if self.lanes == 0 || (self.block != 0 && !self.block.is_multiple_of(self.lanes)) {
            return Err(MlKernelError::InvalidTile {
                block: self.block,
                lanes: self.lanes,
            });
        }
        let packed_bits =
            u64::from(self.codec.codes_per_word).saturating_mul(u64::from(self.format.code_bits()));
        let codec_ok = self.codec.lut == self.format.lut_decoded()
            && self.codec.codes_per_word >= 1
            && packed_bits <= 64
            && (self.codec.mask == 0 || self.codec.code_bits() == self.format.code_bits())
            && (self.super_block == 0
                || (self.block != 0 && self.super_block.is_multiple_of(self.block)));
        if codec_ok {
            Ok(())
        } else {
            Err(MlKernelError::InvalidCodec {
                format: self.format,
            })
        }
    }

    /// Deterministic digest (independent of node numbering).
    #[must_use]
    pub fn digest(&self) -> Digest {
        let mut h = Hasher::new(Domain::Zir);
        h.write_tag(QUANT_PLAN_TAG);
        h.write_u8(self.format.tag());
        h.write_u32(self.codec.codes_per_word);
        h.write_u64(self.codec.mask);
        h.write_i64(self.codec.zero_point);
        h.write_bool(self.codec.lut);
        h.write_u8(shape_tag(self.shape));
        h.write_u32(self.block);
        h.write_u32(self.super_block);
        h.write_u32(self.lanes);
        h.write_bool(self.order == ReductionOrder::CanonicalBlockTree);
        h.write_bool(self.row_parallel);
        h.finish()
    }
}

const fn shape_tag(shape: KernelShape) -> u8 {
    match shape {
        KernelShape::Dot => 1,
        KernelShape::Gemv => 2,
        KernelShape::Gemm => 3,
    }
}

/// Combined digest over an ordered slice of plan digests under `tag`.
#[must_use]
pub fn plans_digest(tag: u8, digests: &[Digest]) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(tag);
    h.write_u64(u64::try_from(digests.len()).unwrap_or(u64::MAX));
    for d in digests {
        h.write_digest(*d);
    }
    h.finish()
}
