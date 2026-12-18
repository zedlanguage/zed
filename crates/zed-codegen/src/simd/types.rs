//! Exhaustive target-gated descriptors, exact Euclidean `FastDivParams`,
//! `TargetBlocker` validation, and inspection summaries for native Cranelift
//! SIMD and transform lowering (`R7-02b/simd-vec`, `design/05-03 §6.4`,
//! `design/05-04 §5`).

#![forbid(unsafe_code)]

use thiserror::Error;

use crate::CodegenError;
use crate::strategy::TargetKind;

/// Canonical BLAKE3 domain tag for [`super::plan::SimdKernelPlan::plan_digest`].
pub const SIMD_KERNEL_PLAN_DOMAIN: &str = "zed.codegen.simd_kernel_plan.v1";

/// Native SIMD scalar element type lowered to Cranelift 128-bit SIMD vectors
/// (`F64X2`, `F32X4`, `I64X2`, `I32X4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SimdElem {
    /// IEEE 754 binary64 float (`types::F64` / `types::F64X2`, 2 lanes per 128b reg).
    F64,
    /// IEEE 754 binary32 float (`types::F32` / `types::F32X4`, 4 lanes per 128b reg).
    F32,
    /// Signed 64-bit integer (`types::I64` / `types::I64X2`, 2 lanes per 128b reg).
    I64,
    /// Signed 32-bit integer (`types::I32` / `types::I32X4`, 4 lanes per 128b reg).
    I32,
}

impl SimdElem {
    /// Width of one scalar element in bits (`32` or `64`).
    #[inline]
    #[must_use]
    pub const fn bit_width(self) -> u16 {
        match self {
            Self::F64 | Self::I64 => 64,
            Self::F32 | Self::I32 => 32,
        }
    }

    /// Width of one scalar element in bytes (`4` or `8`).
    #[inline]
    #[must_use]
    pub const fn byte_size(self) -> i64 {
        (self.bit_width() / 8) as i64
    }

    /// Number of lanes per 128-bit Cranelift SIMD register (`2` or `4`).
    #[inline]
    #[must_use]
    pub const fn lanes_128(self) -> i64 {
        match self {
            Self::F64 | Self::I64 => 2,
            Self::F32 | Self::I32 => 4,
        }
    }

    /// Returns `true` for IEEE floating-point element carriers (`F64`, `F32`).
    #[inline]
    #[must_use]
    pub const fn is_float(self) -> bool {
        matches!(self, Self::F64 | Self::F32)
    }

    /// Canonical byte discriminant for BLAKE3 plan digests.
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
}

/// Tail-handling strategy encoded on a [`SimdKernelOp`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SimdTailMode {
    /// Effective Vector Length (EVL) lane-predicated vector tail (requires `has_evl_predication`).
    EvlPredicated,
    /// Lane-masked vector tail (`icmp` + `bitselect`).
    MaskedLoop,
    /// Scalar remainder epilogue (`len % lanes < lanes`).
    ScalarEpilogue,
}

impl SimdTailMode {
    /// Canonical byte discriminant for BLAKE3 plan digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::EvlPredicated => 1,
            Self::MaskedLoop => 2,
            Self::ScalarEpilogue => 3,
        }
    }
}

/// Binary elementwise vector operation for straight-line SLP packed kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SimdVecBinOp {
    /// Elementwise addition (`fadd` / `iadd`).
    Add,
    /// Elementwise subtraction (`fsub` / `isub`).
    Sub,
    /// Elementwise multiplication (`fmul` / `imul`).
    Mul,
}

impl SimdVecBinOp {
    /// Canonical byte discriminant for BLAKE3 plan digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Add => 1,
            Self::Sub => 2,
            Self::Mul => 3,
        }
    }
}

/// Exact hoisted Euclidean `FastDiv` multiply-shift parameters for any proved
/// positive signed 64-bit divisor `1 <= divisor <= i64::MAX` (`design/05-03 §6.4(3)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FastDivParams {
    /// Proved positive divisor (`>= 1`).
    pub divisor: i64,
    /// `true` iff `divisor == 1 << pow2_shift`.
    pub is_power_of_two: bool,
    /// Exact shift (`0..=62`) when `is_power_of_two == true`, else `0`.
    pub pow2_shift: u8,
    /// Granlund–Montgomery unsigned `u64` ceiling multiplier (`m_full - 2^64`).
    pub magic_mul: u64,
    /// Post-multiply right shift (`l - 1` in `1..=62`).
    pub post_shift: u8,
    /// Precomputed unsigned bias quotient `floor(2^63 / divisor)`.
    pub bias_quot: u64,
    /// Precomputed unsigned bias remainder `2^63 mod divisor`.
    pub bias_rem: u64,
}

impl FastDivParams {
    /// Computes exact zero-allocation Euclidean multiply-shift parameters for `divisor >= 1`.
    pub const fn compute(divisor: i64) -> Result<Self, SimdLowerError> {
        if divisor <= 0 {
            return Err(SimdLowerError::NonPositiveFastDivisor { divisor });
        }
        let d = divisor as u64;
        let d128 = d as u128;
        let bias = 1u128 << 63;
        let bias_quot = (bias / d128) as u64;
        let bias_rem = (bias % d128) as u64;
        if d.is_power_of_two() {
            return Ok(Self {
                divisor,
                is_power_of_two: true,
                pow2_shift: d.trailing_zeros() as u8,
                magic_mul: 0,
                post_shift: 0,
                bias_quot,
                bias_rem,
            });
        }
        let l = 64 - (d - 1).leading_zeros();
        let m_full = (1u128 << (64 + l)) / d128 + 1;
        let magic_mul = (m_full - (1u128 << 64)) as u64;
        let post_shift = (l - 1) as u8;
        Ok(Self {
            divisor,
            is_power_of_two: false,
            pow2_shift: 0,
            magic_mul,
            post_shift,
            bias_quot,
            bias_rem,
        })
    }

    /// Re-verifies that all fields match `Self::compute(self.divisor)` fail-closed.
    pub fn validate(&self) -> Result<(), SimdLowerError> {
        match Self::compute(self.divisor) {
            Ok(expected) => {
                if self.is_power_of_two == expected.is_power_of_two
                    && self.pow2_shift == expected.pow2_shift
                    && self.magic_mul == expected.magic_mul
                    && self.post_shift == expected.post_shift
                    && self.bias_quot == expected.bias_quot
                    && self.bias_rem == expected.bias_rem
                {
                    Ok(())
                } else {
                    Err(SimdLowerError::InvalidFastDivParams {
                        divisor: self.divisor,
                    })
                }
            }
            Err(err) => Err(err),
        }
    }

    /// Reference zero-division evaluator bit-identical to `(a.div_euclid(d), a.rem_euclid(d))`.
    #[inline]
    #[must_use]
    pub const fn eval_ref(self, dividend: i64) -> (i64, i64) {
        if self.is_power_of_two {
            return (dividend >> self.pow2_shift, dividend & (self.divisor - 1));
        }
        let d = self.divisor as u64;
        let u = (dividend as u64) ^ (1u64 << 63);
        let t = (((u as u128) * (self.magic_mul as u128)) >> 64) as u64;
        let q_u = (((u - t) >> 1) + t) >> self.post_shift;
        let r_u = u.wrapping_sub(q_u.wrapping_mul(d));
        let borrow = if r_u < self.bias_rem { 1u64 } else { 0u64 };
        let q = q_u.wrapping_sub(self.bias_quot).wrapping_sub(borrow) as i64;
        let r = if r_u < self.bias_rem {
            r_u.wrapping_sub(self.bias_rem).wrapping_add(d)
        } else {
            r_u.wrapping_sub(self.bias_rem)
        } as i64;
        (q, r)
    }
}

/// Exhaustive set of native Cranelift SIMD and transform kernels lowered by `zed-codegen::simd`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SimdKernelOp {
    /// Vectorized affine map `dst[i] = scale * src[i] + bias`.
    MapAffine {
        /// Scalar element carrier.
        elem: SimdElem,
        /// Exact raw bit pattern of `scale`.
        scale_bits: u64,
        /// Exact raw bit pattern of `bias`.
        bias_bits: u64,
        /// Vector tail policy.
        tail: SimdTailMode,
    },
    /// Vectorized AXPY `out[i] = a * x[i] + y[i]`.
    Axpy {
        /// Scalar element carrier.
        elem: SimdElem,
        /// Vector tail policy.
        tail: SimdTailMode,
    },
    /// 3-region boundary-unswitched 3-point 1D stencil (branchless SIMD interior).
    Stencil1D3Pt {
        /// Scalar element carrier.
        elem: SimdElem,
        /// Left neighbor weight bits.
        w_left_bits: u64,
        /// Center element weight bits.
        w_center_bits: u64,
        /// Right neighbor weight bits.
        w_right_bits: u64,
        /// Vector tail policy.
        tail: SimdTailMode,
    },
    /// Strict canonical binary-tree SIMD reduction sum (bit-identical for strict IEEE floats).
    CanonicalTreeReduceSum {
        /// Scalar element carrier.
        elem: SimdElem,
    },
    /// Straight-line SLP packed binary vector op (`lanes` in `{2, 4, 8}`).
    SlpPackedBinOp {
        /// Scalar element carrier.
        elem: SimdElem,
        /// Elementwise binary op.
        op: SimdVecBinOp,
        /// Total packed lane count (`2`, `4`, or `8`).
        lanes: u8,
    },
    /// Vectorized main loop + lane-masked (`icmp` + `bitselect`) EVL/predicated tail scaling copy.
    MaskedEvlCopyScale {
        /// Scalar element carrier.
        elem: SimdElem,
        /// Exact raw bit pattern of scale multiplier.
        scale_bits: u64,
    },
    /// Loop-invariant hoisted Euclidean `FastDiv` loop (zero hardware `sdiv`/`udiv`/`srem`).
    FastDivLoop {
        /// Exact multiply-shift parameters for positive divisor `d >= 1`.
        params: FastDivParams,
    },
    /// Single-branch unsigned bounds-checked scalar read (`UInt(idx) < UInt(len)` -> value | `#outOfBounds`).
    UnsignedBoundsRead {
        /// `true` for 64-bit `i64` elements, `false` for 32-bit `i32` elements.
        elem_is_i64: bool,
    },
    /// 256-bit dual-128b SIMD contiguous dot product `sum_i (x[i] * y[i])` with
    /// single final NaN canonicalization.
    DotProduct {
        /// Scalar element carrier.
        elem: SimdElem,
    },
    /// 256-bit dual-128b SIMD contiguous horizontal sum with single final NaN canonicalization.
    ReduceSumFast {
        /// Scalar element carrier.
        elem: SimdElem,
    },
    /// 256-bit dual-128b SIMD contiguous horizontal bitwise XOR reduction on `[i64]` or `[i32]`.
    ReduceXorInt {
        /// `true` for 64-bit `i64` elements, `false` for 32-bit `i32` elements.
        elem_is_i64: bool,
    },
}

impl SimdKernelOp {
    /// Returns the element carrier when this op operates on a typed SIMD lane carrier.
    #[must_use]
    pub const fn simd_elem(self) -> Option<SimdElem> {
        match self {
            Self::MapAffine { elem, .. }
            | Self::Axpy { elem, .. }
            | Self::Stencil1D3Pt { elem, .. }
            | Self::CanonicalTreeReduceSum { elem }
            | Self::DotProduct { elem }
            | Self::ReduceSumFast { elem }
            | Self::SlpPackedBinOp { elem, .. }
            | Self::MaskedEvlCopyScale { elem, .. } => Some(elem),
            Self::ReduceXorInt { elem_is_i64 } => Some(if elem_is_i64 {
                SimdElem::I64
            } else {
                SimdElem::I32
            }),
            Self::FastDivLoop { .. } | Self::UnsignedBoundsRead { .. } => None,
        }
    }

    /// Returns the requested [`SimdTailMode`] if applicable.
    #[must_use]
    pub const fn tail_mode(self) -> Option<SimdTailMode> {
        match self {
            Self::MapAffine { tail, .. }
            | Self::Axpy { tail, .. }
            | Self::Stencil1D3Pt { tail, .. } => Some(tail),
            Self::MaskedEvlCopyScale { .. } => Some(SimdTailMode::MaskedLoop),
            Self::CanonicalTreeReduceSum { .. }
            | Self::DotProduct { .. }
            | Self::ReduceSumFast { .. }
            | Self::ReduceXorInt { .. }
            | Self::SlpPackedBinOp { .. }
            | Self::FastDivLoop { .. }
            | Self::UnsignedBoundsRead { .. } => None,
        }
    }

    /// Returns `true` when this op requires native SIMD vector registers.
    #[must_use]
    pub const fn requires_native_simd(self) -> bool {
        self.simd_elem().is_some()
    }
}

/// Fail-closed lowering, validation, target-blocker, or runtime bounds error.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum SimdLowerError {
    /// Exported symbol name was empty or contained invalid characters.
    #[error("invalid SIMD kernel symbol: {reason}")]
    InvalidSymbol {
        /// Exact rejection reason.
        reason: &'static str,
    },
    /// Requested hardware capability is unavailable on `target` (`design/05-04 §5`).
    #[error("TargetBlocker on {target:?} for feature `{feature}`: {reason}")]
    TargetBlocker {
        /// Target rejecting the requested capability.
        target: TargetKind,
        /// Unsupported hardware feature name.
        feature: &'static str,
        /// Static explanation.
        reason: &'static str,
    },
    /// Non-affine Entry-10 XOR swizzle layout (`is_affine == false`) forbids contiguous SIMD loads.
    #[error("non-affine swizzle layout (is_affine=false) blocks contiguous SIMD lowering")]
    NonAffineSwizzleBlocked,
    /// `@cryptosafe` regions forbid floating-point SIMD kernels.
    #[error("@cryptosafe forbids floating-point SIMD element {elem:?}")]
    CryptosafeFloatForbidden {
        /// Rejected floating-point element.
        elem: SimdElem,
    },
    /// `FastDivParams` rejected a non-positive divisor (`<= 0`).
    #[error("FastDiv requires positive divisor >= 1, got {divisor}")]
    NonPositiveFastDivisor {
        /// Rejected divisor.
        divisor: i64,
    },
    /// Supplied `FastDivParams` failed consistency re-validation.
    #[error("inconsistent FastDivParams for divisor {divisor}")]
    InvalidFastDivParams {
        /// Offending divisor.
        divisor: i64,
    },
    /// Invalid SLP packed lane count (must be `2`, `4`, or `8` and multiple of 128b lanes).
    #[error("invalid SLP lane count {lanes} for element {elem:?}")]
    InvalidSlpLanes {
        /// Element carrier.
        elem: SimdElem,
        /// Rejected lane count.
        lanes: u8,
    },
    /// Runtime caller invoked a kernel with mismatched op variant or mismatched slice lengths.
    #[error("SIMD kernel execution argument mismatch: {reason}")]
    ExecutionMismatch {
        /// Exact mismatch description.
        reason: &'static str,
    },
    /// Single-branch unsigned bounds check caught an out-of-bounds or negative index (`#outOfBounds`).
    #[error("#outOfBounds: index {idx} outside 0..{len}")]
    OutOfBounds {
        /// Requested signed index (negative or `>= len`).
        idx: i64,
        /// Collection length.
        len: usize,
    },
    /// Underlying Cranelift backend error.
    #[error("cranelift SIMD codegen error: {0}")]
    Codegen(#[from] CodegenError),
}
