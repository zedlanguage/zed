//! BLAS-compatible strided matrix/vector descriptors, tile configurations,
//! kernel operation plans, and `O(1)` zero-allocation validation
//! (`R6-02a/linalg-lower`, `design/04-05 §8.4`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::types;
use thiserror::Error;
use zed_zir::layout::LayoutError;

use crate::CodegenError;

/// Scalar element carrier supported by native Cranelift linalg kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ScalarElemType {
    /// Strict IEEE 754 binary64 (`8` bytes).
    F64,
    /// Strict IEEE 754 binary32 (`4` bytes).
    F32,
    /// Signed 64-bit integer (`8` bytes).
    I64,
}

impl ScalarElemType {
    /// Element storage width in bytes.
    #[must_use]
    pub const fn byte_size(self) -> usize {
        match self {
            Self::F64 | Self::I64 => 8,
            Self::F32 => 4,
        }
    }

    /// Base-2 logarithm of [`Self::byte_size`] for shift-based byte scaling.
    #[must_use]
    pub const fn log2_bytes(self) -> i64 {
        match self {
            Self::F64 | Self::I64 => 3,
            Self::F32 => 2,
        }
    }

    /// Matching Cranelift SSA scalar type.
    #[must_use]
    pub const fn clif_type(self) -> cranelift_codegen::ir::Type {
        match self {
            Self::F64 => types::F64,
            Self::F32 => types::F32,
            Self::I64 => types::I64,
        }
    }

    /// Canonical Zed carrier name.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::F64 => "f64",
            Self::F32 => "f32",
            Self::I64 => "i64",
        }
    }
}

/// Deterministic errors emitted during linalg descriptor validation, layout
/// swizzle certification, or Cranelift lowering.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum LinalgLowerError {
    /// Negative stride supplied on a BLAS-style descriptor.
    #[error("{context}: negative stride `{stride}` is forbidden")]
    NegativeStride {
        /// Offending descriptor context.
        context: &'static str,
        /// Negative stride value.
        stride: isize,
    },
    /// Dimension, stride, or byte-span arithmetic overflowed signed 64-bit bounds.
    #[error("{context}: dimension or byte-span overflow")]
    DimensionOverflow {
        /// Offending descriptor context.
        context: &'static str,
    },
    /// Broadcast or overlapping strides violate injectivity across matrix/vector coordinates.
    #[error("{context}: non-injective strides ({detail})")]
    NonInjectiveStride {
        /// Offending descriptor context.
        context: &'static str,
        /// Concrete witness of the overlap or zero stride.
        detail: String,
    },
    /// Output buffer overlaps an input buffer in memory.
    #[error("output buffer aliases input buffer {input_index}")]
    OutputAliasing {
        /// Index of the colliding input buffer.
        input_index: usize,
    },
    /// Operands carry mismatched scalar element types.
    #[error("{op}: mismatched scalar carriers `{lhs}` vs `{rhs}`")]
    CarrierMismatch {
        /// Operation name.
        op: &'static str,
        /// First carrier.
        lhs: &'static str,
        /// Conflicting carrier.
        rhs: &'static str,
    },
    /// Contraction or output dimensions disagree.
    #[error("{op}: dimension mismatch ({detail})")]
    DimensionMismatch {
        /// Operation name.
        op: &'static str,
        /// Exact mismatch description.
        detail: String,
    },
    /// Zero or overflowing tile blocking factors.
    #[error("invalid tile configuration ({bm}, {bn}, {bk}): {reason}")]
    InvalidTileConfig {
        /// Row block size.
        bm: usize,
        /// Column block size.
        bn: usize,
        /// Reduction block size.
        bk: usize,
        /// Reason for rejection.
        reason: &'static str,
    },
    /// Normative guard rejecting linear stride-stepping on a non-affine GF(2) XOR swizzle.
    #[error(
        "linear stride-stepping forbidden on non-affine GF(2) XOR swizzle layout \
         (width={width_bits} bits); use `SwizzleAddrMode::ExactAffineXor`"
    )]
    NonAffineSwizzleStrideStep {
        /// Width in bits of the offending swizzle.
        width_bits: u8,
    },
    /// Underlying [`zed_zir::layout::ZirLayout`] validation or certification error.
    #[error("layout error: {0}")]
    Layout(#[from] LayoutError),
    /// Invalid layout shape/mode rank for 2D matrix lowering.
    #[error("unsupported matrix layout for lowering: {reason}")]
    UnsupportedLayout {
        /// Reason for rejection.
        reason: String,
    },
    /// Empty or duplicate symbol name in kernel bundle.
    #[error("invalid kernel symbol: {reason}")]
    InvalidSymbol {
        /// Reason for rejection.
        reason: String,
    },
    /// Underlying Cranelift backend error.
    #[error("cranelift linalg lowering error: {0}")]
    Codegen(#[from] CodegenError),
}

/// BLAS-compatible strided 2D dense matrix descriptor (`A[r, c] = base[r*row_stride + c*col_stride]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DenseMatDesc {
    /// Number of rows `M`.
    pub rows: usize,
    /// Number of columns `N`.
    pub cols: usize,
    /// Stride in elements between consecutive rows (`>= 0`).
    pub row_stride: isize,
    /// Stride in elements between consecutive columns (`>= 0`).
    pub col_stride: isize,
    /// Scalar element carrier.
    pub elem: ScalarElemType,
}

impl DenseMatDesc {
    /// Contiguous row-major (`C`-order) matrix descriptor (`row_stride = cols`, `col_stride = 1`).
    #[must_use]
    pub const fn row_major(rows: usize, cols: usize, elem: ScalarElemType) -> Self {
        Self {
            rows,
            cols,
            row_stride: cols as isize,
            col_stride: 1,
            elem,
        }
    }

    /// Contiguous column-major (`Fortran`/BLAS-order) matrix descriptor
    /// (`row_stride = 1`, `col_stride = rows`).
    #[must_use]
    pub const fn col_major(rows: usize, cols: usize, elem: ScalarElemType) -> Self {
        Self {
            rows,
            cols,
            row_stride: 1,
            col_stride: rows as isize,
            elem,
        }
    }

    /// General strided 2D matrix descriptor.
    #[must_use]
    pub const fn strided(
        rows: usize,
        cols: usize,
        row_stride: isize,
        col_stride: isize,
        elem: ScalarElemType,
    ) -> Self {
        Self {
            rows,
            cols,
            row_stride,
            col_stride,
            elem,
        }
    }

    /// `O(1)` zero-allocation validation of non-negative strides, non-overflowing
    /// byte spans, and exact radix-span injectivity.
    pub fn validate(&self) -> Result<(), LinalgLowerError> {
        let (rs, cs) = validate_nonneg_strides("DenseMatDesc", self.row_stride, self.col_stride)?;
        let _ = i64::try_from(self.rows).map_err(|_| LinalgLowerError::DimensionOverflow {
            context: "DenseMatDesc::rows",
        })?;
        let _ = i64::try_from(self.cols).map_err(|_| LinalgLowerError::DimensionOverflow {
            context: "DenseMatDesc::cols",
        })?;
        validate_2d_injectivity("DenseMatDesc", self.rows, self.cols, rs, cs)?;
        let _ = self.required_bytes()?;
        Ok(())
    }

    /// Minimum element buffer length covering all valid `(r, c)` coordinates (`0` if empty).
    pub fn required_elems(&self) -> Result<usize, LinalgLowerError> {
        let (rs, cs) = validate_nonneg_strides("DenseMatDesc", self.row_stride, self.col_stride)?;
        if self.rows == 0 || self.cols == 0 {
            return Ok(0);
        }
        let r_span =
            (self.rows - 1)
                .checked_mul(rs)
                .ok_or(LinalgLowerError::DimensionOverflow {
                    context: "DenseMatDesc::row_span",
                })?;
        let c_span =
            (self.cols - 1)
                .checked_mul(cs)
                .ok_or(LinalgLowerError::DimensionOverflow {
                    context: "DenseMatDesc::col_span",
                })?;
        r_span
            .checked_add(c_span)
            .and_then(|v| v.checked_add(1))
            .ok_or(LinalgLowerError::DimensionOverflow {
                context: "DenseMatDesc::required_elems",
            })
    }

    /// Minimum buffer length in bytes (`<= i64::MAX`).
    pub fn required_bytes(&self) -> Result<usize, LinalgLowerError> {
        let elems = self.required_elems()?;
        let bytes = elems.checked_mul(self.elem.byte_size()).ok_or(
            LinalgLowerError::DimensionOverflow {
                context: "DenseMatDesc::required_bytes",
            },
        )?;
        let _ = i64::try_from(bytes).map_err(|_| LinalgLowerError::DimensionOverflow {
            context: "DenseMatDesc::required_bytes",
        })?;
        Ok(bytes)
    }
}

/// Batched 3D matrix descriptor `[B, M, N]` with explicit batch stride in elements.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BatchedMatDesc {
    /// Batch count `B`.
    pub batch: usize,
    /// Stride in elements between consecutive batch slices (`>= 0`).
    pub batch_stride: isize,
    /// Per-slice 2D matrix descriptor.
    pub mat: DenseMatDesc,
}

impl BatchedMatDesc {
    /// Contiguous batched descriptor (`batch_stride = mat.required_elems()`).
    pub fn contiguous(batch: usize, mat: DenseMatDesc) -> Result<Self, LinalgLowerError> {
        mat.validate()?;
        let slice_elems = mat.required_elems()?;
        let bs = isize::try_from(slice_elems).map_err(|_| LinalgLowerError::DimensionOverflow {
            context: "BatchedMatDesc::batch_stride",
        })?;
        let desc = Self {
            batch,
            batch_stride: bs,
            mat,
        };
        desc.validate()?;
        Ok(desc)
    }

    /// Validates per-slice matrix, non-negative batch stride, injectivity, and byte span.
    pub fn validate(&self) -> Result<(), LinalgLowerError> {
        self.mat.validate()?;
        if self.batch_stride < 0 {
            return Err(LinalgLowerError::NegativeStride {
                context: "BatchedMatDesc::batch_stride",
                stride: self.batch_stride,
            });
        }
        let _ = i64::try_from(self.batch).map_err(|_| LinalgLowerError::DimensionOverflow {
            context: "BatchedMatDesc::batch",
        })?;
        let slice_elems = self.mat.required_elems()?;
        if self.batch == 0 || slice_elems == 0 {
            return Ok(());
        }
        let bs = self.batch_stride as usize;
        if self.batch > 1 && bs < slice_elems {
            return Err(LinalgLowerError::NonInjectiveStride {
                context: "BatchedMatDesc",
                detail: format!("batch_stride {bs} < slice span {slice_elems}"),
            });
        }
        let total_elems = (self.batch - 1)
            .checked_mul(bs)
            .and_then(|v| v.checked_add(slice_elems))
            .ok_or(LinalgLowerError::DimensionOverflow {
                context: "BatchedMatDesc::total_elems",
            })?;
        let total_bytes = total_elems.checked_mul(self.mat.elem.byte_size()).ok_or(
            LinalgLowerError::DimensionOverflow {
                context: "BatchedMatDesc::total_bytes",
            },
        )?;
        let _ = i64::try_from(total_bytes).map_err(|_| LinalgLowerError::DimensionOverflow {
            context: "BatchedMatDesc::total_bytes",
        })?;
        Ok(())
    }
}

/// Strided 1D vector descriptor (`v[i] = base[i * stride]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VecDesc {
    /// Vector length `N`.
    pub len: usize,
    /// Stride in elements (`>= 0`).
    pub stride: isize,
    /// Scalar element carrier.
    pub elem: ScalarElemType,
}

impl VecDesc {
    /// Contiguous unit-stride vector descriptor.
    #[must_use]
    pub const fn contiguous(len: usize, elem: ScalarElemType) -> Self {
        Self {
            len,
            stride: 1,
            elem,
        }
    }

    /// Strided vector descriptor.
    #[must_use]
    pub const fn strided(len: usize, stride: isize, elem: ScalarElemType) -> Self {
        Self { len, stride, elem }
    }

    /// `O(1)` validation of non-negative stride, injectivity, and byte span.
    pub fn validate(&self) -> Result<(), LinalgLowerError> {
        if self.stride < 0 {
            return Err(LinalgLowerError::NegativeStride {
                context: "VecDesc::stride",
                stride: self.stride,
            });
        }
        let _ = i64::try_from(self.len).map_err(|_| LinalgLowerError::DimensionOverflow {
            context: "VecDesc::len",
        })?;
        if self.len == 0 {
            return Ok(());
        }
        if self.len > 1 && self.stride == 0 {
            return Err(LinalgLowerError::NonInjectiveStride {
                context: "VecDesc",
                detail: "len > 1 with zero stride".to_owned(),
            });
        }
        let _ = self.required_elems()?;
        Ok(())
    }

    /// Minimum element buffer length (`0` when empty).
    pub fn required_elems(&self) -> Result<usize, LinalgLowerError> {
        if self.stride < 0 {
            return Err(LinalgLowerError::NegativeStride {
                context: "VecDesc::stride",
                stride: self.stride,
            });
        }
        if self.len == 0 {
            return Ok(0);
        }
        let elems = (self.len - 1)
            .checked_mul(self.stride as usize)
            .and_then(|v| v.checked_add(1))
            .ok_or(LinalgLowerError::DimensionOverflow {
                context: "VecDesc::required_elems",
            })?;
        let bytes = elems.checked_mul(self.elem.byte_size()).ok_or(
            LinalgLowerError::DimensionOverflow {
                context: "VecDesc::required_bytes",
            },
        )?;
        let _ = i64::try_from(bytes).map_err(|_| LinalgLowerError::DimensionOverflow {
            context: "VecDesc::required_bytes",
        })?;
        Ok(elems)
    }
}

fn validate_nonneg_strides(
    context: &'static str,
    rs: isize,
    cs: isize,
) -> Result<(usize, usize), LinalgLowerError> {
    if rs < 0 {
        return Err(LinalgLowerError::NegativeStride {
            context,
            stride: rs,
        });
    }
    if cs < 0 {
        return Err(LinalgLowerError::NegativeStride {
            context,
            stride: cs,
        });
    }
    Ok((rs as usize, cs as usize))
}

pub(super) fn validate_2d_injectivity(
    context: &'static str,
    rows: usize,
    cols: usize,
    rs: usize,
    cs: usize,
) -> Result<(), LinalgLowerError> {
    if rows == 0 || cols == 0 {
        return Ok(());
    }
    if rows > 1 && rs == 0 {
        return Err(LinalgLowerError::NonInjectiveStride {
            context,
            detail: "rows > 1 with zero row_stride".to_owned(),
        });
    }
    if cols > 1 && cs == 0 {
        return Err(LinalgLowerError::NonInjectiveStride {
            context,
            detail: "cols > 1 with zero col_stride".to_owned(),
        });
    }
    if rows > 1 && cols > 1 {
        let (s_lo, d_lo, d_hi) = if rs <= cs {
            (rows, rs, cs)
        } else {
            (cols, cs, rs)
        };
        let span_lo = (s_lo - 1)
            .checked_mul(d_lo)
            .and_then(|v| v.checked_add(1))
            .ok_or(LinalgLowerError::DimensionOverflow { context })?;
        if d_hi < span_lo {
            return Err(LinalgLowerError::NonInjectiveStride {
                context,
                detail: format!("major stride {d_hi} overlaps minor span {span_lo}"),
            });
        }
    }
    Ok(())
}

pub(super) fn check_same_elem(
    op: &'static str,
    lhs: ScalarElemType,
    rhs: ScalarElemType,
) -> Result<(), LinalgLowerError> {
    if lhs == rhs {
        Ok(())
    } else {
        Err(LinalgLowerError::CarrierMismatch {
            op,
            lhs: lhs.as_str(),
            rhs: rhs.as_str(),
        })
    }
}
