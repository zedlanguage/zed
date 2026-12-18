//! Automatic pure-Zed `Theta` reduction, dot-product, affine-map, and AXPY
//! loop recognition producing certified [`DetectedSimdLoop`] plans that lower
//! directly into `zed_codegen::simd::SimdKernelPlan` (`256`-bit dual-`128b`
//! SIMD execution).
//!
//! Operates in a single `O(V + E)` sweep over post-bounds-elimination ZIR
//! (`#159`), strictly rejecting `@cryptosafe` floating-point loops, aliasing
//! writes, non-contiguous indices, non-unit strides, or effectful loop bodies
//! fail-closed.

#![forbid(unsafe_code)]

mod analyze;
#[cfg(test)]
mod tests;

use zed_hash::Hasher;
use zed_zir::{FuncId, NodeId, RegionId, ValueId, ZirModule, validate_module};

use crate::OptError;

/// Canonical BLAKE3 domain tag for [`DetectedSimdLoop::digest`] and
/// [`ThetaVecDetectReport::digest`].
pub const THETA_VEC_DETECT_DOMAIN: &str = "zed.opt.theta_vec_detect.v1";

/// Contiguous scalar element carrier recognized for SIMD lowering.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DetectedSimdElem {
    /// IEEE 754 binary64 (`f64`, 4 lanes per 256-bit dual-128b step).
    F64,
    /// IEEE 754 binary32 (`f32`, 8 lanes per 256-bit dual-128b step).
    F32,
    /// Signed 64-bit integer (`int`/`i64`, 4 lanes per 256-bit dual-128b step).
    I64,
    /// Signed 32-bit integer (`i32`, 8 lanes per 256-bit dual-128b step).
    I32,
}

impl DetectedSimdElem {
    /// Returns `true` for IEEE floating-point carriers (`F64`, `F32`).
    #[inline]
    #[must_use]
    pub const fn is_float(self) -> bool {
        matches!(self, Self::F64 | Self::F32)
    }

    /// Canonical tag byte for BLAKE3 plan digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::F64 => 1,
            Self::F32 => 2,
            Self::I64 => 3,
            Self::I32 => 4,
        }
    }

    /// Number of lanes processed per 256-bit dual-128b SIMD step (`4` or `8`).
    #[inline]
    #[must_use]
    pub const fn lanes_256(self) -> u32 {
        match self {
            Self::F64 | Self::I64 => 4,
            Self::F32 | Self::I32 => 8,
        }
    }
}

/// Canonical vectorizable `Theta` loop pattern matching `SimdKernelOp`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DetectedSimdPattern {
    /// Contiguous dot product `acc' = acc + lhs[i] * rhs[i]`.
    DotProduct {
        /// Scalar element carrier.
        elem: DetectedSimdElem,
        /// Left contiguous input array value.
        lhs: ValueId,
        /// Right contiguous input array value.
        rhs: ValueId,
    },
    /// Contiguous sum reduction `acc' = acc + src[i]`.
    ReduceSumFast {
        /// Scalar element carrier.
        elem: DetectedSimdElem,
        /// Contiguous input array value.
        src: ValueId,
    },
    /// Contiguous integer XOR reduction `acc' = acc ^ src[i]`.
    ReduceXorInt {
        /// `true` for 64-bit `i64` elements, `false` for 32-bit `i32`.
        elem_is_i64: bool,
        /// Contiguous integer input array value.
        src: ValueId,
    },
    /// Contiguous affine map `out[i] = scale * src[i] + bias`.
    MapAffine {
        /// Scalar element carrier.
        elem: DetectedSimdElem,
        /// Contiguous input array value.
        src: ValueId,
        /// Raw bit pattern of constant `scale`.
        scale_bits: u64,
        /// Raw bit pattern of constant `bias`.
        bias_bits: u64,
    },
    /// Contiguous AXPY `out[i] = alpha * x[i] + y[i]`.
    Axpy {
        /// Scalar element carrier.
        elem: DetectedSimdElem,
        /// Loop-invariant scalar multiplier `alpha`.
        alpha: ValueId,
        /// Contiguous `x` input array value.
        x: ValueId,
        /// Contiguous `y` input array value.
        y: ValueId,
    },
}

impl DetectedSimdPattern {
    /// Element carrier of this pattern.
    #[inline]
    #[must_use]
    pub const fn elem(self) -> DetectedSimdElem {
        match self {
            Self::DotProduct { elem, .. }
            | Self::ReduceSumFast { elem, .. }
            | Self::MapAffine { elem, .. }
            | Self::Axpy { elem, .. } => elem,
            Self::ReduceXorInt { elem_is_i64, .. } => {
                if elem_is_i64 {
                    DetectedSimdElem::I64
                } else {
                    DetectedSimdElem::I32
                }
            }
        }
    }

    pub(crate) fn write_hash(self, h: &mut Hasher) {
        match self {
            Self::DotProduct { elem, lhs, rhs } => {
                h.write_bytes(&[1, elem.tag()]);
                h.write_u32(lhs.0);
                h.write_u32(rhs.0);
            }
            Self::ReduceSumFast { elem, src } => {
                h.write_bytes(&[2, elem.tag()]);
                h.write_u32(src.0);
            }
            Self::ReduceXorInt { elem_is_i64, src } => {
                h.write_bytes(&[3, u8::from(elem_is_i64)]);
                h.write_u32(src.0);
            }
            Self::MapAffine {
                elem,
                src,
                scale_bits,
                bias_bits,
            } => {
                h.write_bytes(&[4, elem.tag()]);
                h.write_u32(src.0);
                h.write_u64(scale_bits);
                h.write_u64(bias_bits);
            }
            Self::Axpy { elem, alpha, x, y } => {
                h.write_bytes(&[5, elem.tag()]);
                h.write_u32(alpha.0);
                h.write_u32(x.0);
                h.write_u32(y.0);
            }
        }
    }
}

/// Fail-closed reason why a candidate `Theta` loop was not promoted to SIMD.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SimdRejectReason {
    /// Floating-point SIMD is forbidden inside `@cryptosafe` functions.
    CryptosafeFloatForbidden,
    /// Loop writes to an array that aliases an input array unsafely.
    AliasingWriteForbidden,
    /// Array read or write uses a non-contiguous index expression.
    NonContiguousIndex,
    /// Loop lacks a unit-stride (`i' = i + 1`) induction variable.
    NonUnitStride,
    /// Loop body contains calls, nested loops, or non-pure operations.
    SideEffectOrCall,
    /// Element carrier is not a supported native SIMD scalar type.
    UnsupportedElemType,
    /// Loop accumulator update does not match a recognized SIMD pattern.
    UnsupportedPattern,
}

/// Certified vectorizable `Theta` loop ready to validate into `SimdKernelPlan`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DetectedSimdLoop {
    /// Enclosing function containing `theta`.
    pub func: FuncId,
    /// Recognized `Theta` node ID.
    pub theta: NodeId,
    /// `Theta` body region ID.
    pub body: RegionId,
    /// Unit-stride induction parameter (`i' = i + 1`).
    pub induction: ValueId,
    /// Recognized SIMD kernel pattern.
    pub pattern: DetectedSimdPattern,
    /// Whether the enclosing function is marked `@cryptosafe`.
    pub is_cryptosafe: bool,
    /// Guaranteed `true` for contiguous unit-stride array layouts.
    pub is_affine_layout: bool,
    /// Deterministic BLAKE3 certificate digest.
    pub digest: [u8; 32],
}

/// Record of a `Theta` loop rejected fail-closed by [`detect_simd_theta_loops`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RejectedSimdLoop {
    /// Enclosing function, if resolved.
    pub func: Option<FuncId>,
    /// Rejected `Theta` node ID.
    pub theta: NodeId,
    /// Deterministic fail-closed rejection reason.
    pub reason: SimdRejectReason,
}

/// Output of [`detect_simd_theta_loops`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThetaVecDetectReport {
    /// Certified SIMD loops in ascending `NodeId` order.
    pub loops: Vec<DetectedSimdLoop>,
    /// Rejected `Theta` loops in ascending `NodeId` order.
    pub rejected: Vec<RejectedSimdLoop>,
    /// Deterministic combined BLAKE3 digest over all detected loops.
    pub digest: [u8; 32],
}

/// Analyzes every `Theta` loop in `module` in `O(V + E)` time, returning
/// certified [`DetectedSimdLoop`] plans and fail-closed rejection records.
///
/// # Errors
/// Returns [`OptError::InvalidZir`] when `module` fails ZIR validation.
pub fn detect_simd_theta_loops(module: &ZirModule) -> Result<ThetaVecDetectReport, OptError> {
    validate_module(module)?;
    Ok(analyze::run_detection(module))
}
