//! Validated linear-algebra kernel operation plans (`LinalgKernelOp`,
//! `LinalgKernelPlan`) connecting BLAS strided descriptors and certified
//! [`LayoutAccessPlan`]s to Cranelift IR lowering (`R6-02a/linalg-lower`).

#![forbid(unsafe_code)]

use super::desc::{
    BatchedMatDesc, DenseMatDesc, LinalgLowerError, ScalarElemType, VecDesc, check_same_elem,
};
use super::tiling::LayoutAccessPlan;

/// Half-open byte span `[base_addr, base_addr + byte_len)` for aliasing validation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BufferSpan {
    /// Starting byte address.
    pub base_addr: usize,
    /// Span length in bytes.
    pub byte_len: usize,
}

impl BufferSpan {
    /// Constructs a [`BufferSpan`].
    #[must_use]
    pub const fn new(base_addr: usize, byte_len: usize) -> Self {
        Self {
            base_addr,
            byte_len,
        }
    }

    /// Returns `true` iff two non-empty byte ranges intersect.
    pub fn overlaps(self, other: Self) -> Result<bool, LinalgLowerError> {
        if self.byte_len == 0 || other.byte_len == 0 {
            return Ok(false);
        }
        let self_end = self.base_addr.checked_add(self.byte_len).ok_or(
            LinalgLowerError::DimensionOverflow {
                context: "BufferSpan::self",
            },
        )?;
        let other_end = other.base_addr.checked_add(other.byte_len).ok_or(
            LinalgLowerError::DimensionOverflow {
                context: "BufferSpan::other",
            },
        )?;
        Ok(self.base_addr < other_end && other.base_addr < self_end)
    }
}

/// Rejects any output buffer overlapping any input buffer (`O(inputs.len())`, `0` allocs).
pub fn check_non_aliasing_output(
    inputs: &[BufferSpan],
    out: BufferSpan,
) -> Result<(), LinalgLowerError> {
    for (idx, &inp) in inputs.iter().enumerate() {
        if inp.overlaps(out)? {
            return Err(LinalgLowerError::OutputAliasing { input_index: idx });
        }
    }
    Ok(())
}

/// Cache-blocking tile dimensions `(bm, bn, bk)` for 3-level tiled GEMM.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TileConfig {
    /// Row block height `BM >= 1`.
    pub bm: usize,
    /// Column block width `BN >= 1`.
    pub bn: usize,
    /// Contraction block depth `BK >= 1`.
    pub bk: usize,
}

impl TileConfig {
    /// Default balanced L1 cache tile (`32 x 32 x 32`).
    pub const DEFAULT: Self = Self {
        bm: 32,
        bn: 32,
        bk: 32,
    };

    /// Validates non-zero tile sizes fitting within signed 64-bit arithmetic.
    pub fn validate(self) -> Result<(), LinalgLowerError> {
        if self.bm == 0 || self.bn == 0 || self.bk == 0 {
            return Err(LinalgLowerError::InvalidTileConfig {
                bm: self.bm,
                bn: self.bn,
                bk: self.bk,
                reason: "tile dimensions bm, bn, bk must all be >= 1",
            });
        }
        for v in [self.bm, self.bn, self.bk] {
            if i64::try_from(v).is_err() {
                return Err(LinalgLowerError::InvalidTileConfig {
                    bm: self.bm,
                    bn: self.bn,
                    bk: self.bk,
                    reason: "tile dimension exceeds i64::MAX",
                });
            }
        }
        Ok(())
    }
}

/// Matrix structure specialized into dedicated Cranelift fast-path loops.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StructuredKind {
    /// Diagonal matrix (`A[i, k] == 0` for `i != k`; `O(m*n)` matmul / `O(n)` matvec).
    Diagonal,
    /// Upper-triangular matrix (`A[i, k] == 0` for `i > k`).
    UpperTriangular,
    /// Lower-triangular matrix (`A[i, k] == 0` for `i < k`).
    LowerTriangular,
    /// Real symmetric matrix reading only the upper triangle `A[min(i,k), max(i,k)]`.
    Symmetric,
}

/// Validated operands and tile parameters for a 3-level cache-blocked tiled `GEMM`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TiledGemmPlan {
    /// Left operand access plan `A[M, K]`.
    pub a: LayoutAccessPlan,
    /// Right operand access plan `B[K, N]`.
    pub b: LayoutAccessPlan,
    /// Output operand access plan `C[M, N]`.
    pub c: LayoutAccessPlan,
    /// Tile blocking dimensions `(bm, bn, bk)`.
    pub tile: TileConfig,
    /// Scalar element carrier.
    pub elem: ScalarElemType,
}

/// Lowerable native Cranelift linear-algebra kernel operation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LinalgKernelOp {
    /// Unblocked dense strided `GEMM`: `C[i, j] = sum_k A[i, k] * B[k, j]`.
    Gemm {
        /// Left operand `A[M, K]`.
        a: DenseMatDesc,
        /// Right operand `B[K, N]`.
        b: DenseMatDesc,
        /// Output matrix `C[M, N]`.
        c: DenseMatDesc,
    },
    /// 3-level cache-blocked tiled `GEMM` over certified [`LayoutAccessPlan`]s.
    TiledGemm(Box<TiledGemmPlan>),
    /// Batched 3D `GEMM`: `C[b, i, j] = sum_k A[b, i, k] * B[b, k, j]`.
    BatchedGemm {
        /// Batched left operand `[B, M, K]`.
        a: BatchedMatDesc,
        /// Batched right operand `[B, K, N]`.
        b: BatchedMatDesc,
        /// Batched output `[B, M, N]`.
        c: BatchedMatDesc,
    },
    /// Dense strided `GEMV`: `y[i] = sum_j A[i, j] * x[j]`.
    Gemv {
        /// Matrix `A[M, N]`.
        a: DenseMatDesc,
        /// Input vector `x[N]`.
        x: VecDesc,
        /// Output vector `y[M]`.
        y: VecDesc,
    },
    /// Strided inner product `dot(u, v) -> *out`.
    Dot {
        /// Left vector `u[N]`.
        u: VecDesc,
        /// Right vector `v[N]`.
        v: VecDesc,
    },
    /// Strided outer product `out[i, j] = u[i] * v[j]`.
    Outer {
        /// Left vector `u[M]`.
        u: VecDesc,
        /// Right vector `v[N]`.
        v: VecDesc,
        /// Output matrix `out[M, N]`.
        out: DenseMatDesc,
    },
    /// Structured matrix multiplication fast path (`A` square `[M, M]`, `B[M, N]`, `C[M, N]`).
    StructuredMatmul {
        /// Matrix structure kind.
        kind: StructuredKind,
        /// Square structured left operand `A[M, M]`.
        a: DenseMatDesc,
        /// Right dense operand `B[M, N]`.
        b: DenseMatDesc,
        /// Output dense matrix `C[M, N]`.
        c: DenseMatDesc,
    },
    /// Structured matrix-vector fast path (`A` square `[M, M]`, `x[M]`, `y[M]`).
    StructuredMatvec {
        /// Matrix structure kind.
        kind: StructuredKind,
        /// Square structured matrix `A[M, M]`.
        a: DenseMatDesc,
        /// Input vector `x[M]`.
        x: VecDesc,
        /// Output vector `y[M]`.
        y: VecDesc,
    },
    /// Standalone two-level affine + GF(2) XOR offset kernel `(r, c) -> offset`.
    SwizzleAddrEval {
        /// Certified layout access plan.
        layout: Box<LayoutAccessPlan>,
    },
    /// Dynamic-dimension cache-blocked tiled `f64` GEMM `(a, b, c, [m, k, n]) -> 0`.
    DynGemm,
    /// Dynamic-dimension batched 3D `f64` GEMM `(a, b, c, [batch, m, k, n]) -> 0`.
    DynBatchedGemm,
    /// Dynamic-dimension dense `f64` GEMV `(a, x, y, [m, k]) -> 0`.
    DynGemv,
    /// Dynamic-dimension `f64` dot product `(u, v, out, [k]) -> 0`.
    DynDot,
    /// Dynamic-dimension `f64` outer product `(u, v, out, [m, n]) -> 0`.
    DynOuter,
    /// Dynamic-dimension structured `f64` matmul `(a, b, c, [n, p]) -> 0`.
    DynStructuredMatmul {
        /// Matrix structure kind.
        kind: StructuredKind,
    },
    /// Dynamic-dimension structured `f64` matvec `(a, x, y, [n]) -> 0`.
    DynStructuredMatvec {
        /// Matrix structure kind.
        kind: StructuredKind,
    },
    /// Unrolled 3D cross product `(u, v, out, _) -> 0`.
    Cross3,
    /// Unrolled 7D octonionic cross product `(u, v, out, _) -> 0`.
    Cross7,
    /// Partial-pivoting Gaussian elimination + back-substitution `(aug, x, tol, [n]) -> status`.
    DynSolve,
}

/// Validated kernel lowering plan pairing an exported C-ABI symbol with its op.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinalgKernelPlan {
    /// Exported symbol name in Cranelift `JITModule` / `ObjectModule`.
    pub symbol: String,
    /// Lowerable operation specification.
    pub op: LinalgKernelOp,
}

impl LinalgKernelPlan {
    /// Constructs and validates a [`LinalgKernelPlan`].
    pub fn new(symbol: impl Into<String>, op: LinalgKernelOp) -> Result<Self, LinalgLowerError> {
        let plan = Self {
            symbol: symbol.into(),
            op,
        };
        plan.validate()?;
        Ok(plan)
    }

    /// Validates symbol name and every descriptor/dimension/tile/swizzle invariant.
    pub fn validate(&self) -> Result<(), LinalgLowerError> {
        if self.symbol.is_empty()
            || !self
                .symbol
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            return Err(LinalgLowerError::InvalidSymbol {
                reason: format!(
                    "symbol `{}` must be non-empty ASCII identifier",
                    self.symbol
                ),
            });
        }
        validate_kernel_op(&self.op)
    }
}

fn validate_gemm_dims(
    op: &'static str,
    a: DenseMatDesc,
    b: DenseMatDesc,
    c: DenseMatDesc,
) -> Result<(), LinalgLowerError> {
    for d in [a, b, c] {
        d.validate()?;
    }
    for rhs in [b.elem, c.elem] {
        check_same_elem(op, a.elem, rhs)?;
    }
    if a.cols != b.rows || c.rows != a.rows || c.cols != b.cols {
        return Err(LinalgLowerError::DimensionMismatch {
            op,
            detail: format!(
                "A={}x{}, B={}x{}, C={}x{}",
                a.rows, a.cols, b.rows, b.cols, c.rows, c.cols
            ),
        });
    }
    Ok(())
}

fn validate_tiled_gemm(
    a: &LayoutAccessPlan,
    b: &LayoutAccessPlan,
    c: &LayoutAccessPlan,
    tile: TileConfig,
) -> Result<(), LinalgLowerError> {
    for lp in [a, b, c] {
        lp.validate_for_lowering()?;
    }
    tile.validate()?;
    if a.cols != b.rows || c.rows != a.rows || c.cols != b.cols {
        return Err(LinalgLowerError::DimensionMismatch {
            op: "tiled_gemm",
            detail: format!(
                "A={}x{}, B={}x{}, C={}x{}",
                a.rows, a.cols, b.rows, b.cols, c.rows, c.cols
            ),
        });
    }
    for (dim, blk) in [(a.rows, tile.bm), (b.cols, tile.bn), (a.cols, tile.bk)] {
        let _ = dim
            .checked_add(blk)
            .and_then(|b| i64::try_from(b).ok())
            .ok_or(LinalgLowerError::DimensionOverflow {
                context: "tiled_gemm::tile_bound",
            })?;
    }
    Ok(())
}

fn validate_gemv_dims(
    op: &'static str,
    a: DenseMatDesc,
    x: VecDesc,
    y: VecDesc,
) -> Result<(), LinalgLowerError> {
    a.validate()?;
    for v in [x, y] {
        v.validate()?;
        check_same_elem(op, a.elem, v.elem)?;
    }
    if a.cols != x.len || a.rows != y.len {
        return Err(LinalgLowerError::DimensionMismatch {
            op,
            detail: format!("A={}x{}, x={}, y={}", a.rows, a.cols, x.len, y.len),
        });
    }
    Ok(())
}

fn validate_kernel_op(op: &LinalgKernelOp) -> Result<(), LinalgLowerError> {
    match op {
        LinalgKernelOp::Gemm { a, b, c } => validate_gemm_dims("gemm", *a, *b, *c),
        LinalgKernelOp::TiledGemm(spec) => {
            validate_tiled_gemm(&spec.a, &spec.b, &spec.c, spec.tile)
        }
        LinalgKernelOp::BatchedGemm { a, b, c } => {
            for d in [a, b, c] {
                d.validate()?;
            }
            if a.batch != b.batch || a.batch != c.batch {
                return Err(LinalgLowerError::DimensionMismatch {
                    op: "batched_gemm",
                    detail: format!("batch mismatch A={}, B={}, C={}", a.batch, b.batch, c.batch),
                });
            }
            validate_gemm_dims("batched_gemm", a.mat, b.mat, c.mat)
        }
        LinalgKernelOp::Gemv { a, x, y } => validate_gemv_dims("gemv", *a, *x, *y),
        LinalgKernelOp::Dot { u, v } => validate_dot_dims(*u, *v),
        LinalgKernelOp::Outer { u, v, out } => validate_outer_dims(*u, *v, *out),
        LinalgKernelOp::StructuredMatmul { a, b, c, .. } => {
            if a.rows != a.cols {
                return Err(LinalgLowerError::DimensionMismatch {
                    op: "structured_matmul",
                    detail: format!(
                        "structured operand A must be square, found {}x{}",
                        a.rows, a.cols
                    ),
                });
            }
            validate_gemm_dims("structured_matmul", *a, *b, *c)
        }
        LinalgKernelOp::StructuredMatvec { a, x, y, .. } => {
            if a.rows != a.cols {
                return Err(LinalgLowerError::DimensionMismatch {
                    op: "structured_matvec",
                    detail: format!(
                        "structured operand A must be square, found {}x{}",
                        a.rows, a.cols
                    ),
                });
            }
            validate_gemv_dims("structured_matvec", *a, *x, *y)
        }
        LinalgKernelOp::SwizzleAddrEval { layout } => layout.validate_for_lowering(),
        LinalgKernelOp::DynGemm
        | LinalgKernelOp::DynBatchedGemm
        | LinalgKernelOp::DynGemv
        | LinalgKernelOp::DynDot
        | LinalgKernelOp::DynOuter
        | LinalgKernelOp::DynStructuredMatmul { .. }
        | LinalgKernelOp::DynStructuredMatvec { .. }
        | LinalgKernelOp::Cross3
        | LinalgKernelOp::Cross7
        | LinalgKernelOp::DynSolve => Ok(()),
    }
}

fn validate_dot_dims(u: VecDesc, v: VecDesc) -> Result<(), LinalgLowerError> {
    u.validate()?;
    v.validate()?;
    check_same_elem("dot", u.elem, v.elem)?;
    if u.len != v.len {
        return Err(LinalgLowerError::DimensionMismatch {
            op: "dot",
            detail: format!("u={}, v={}", u.len, v.len),
        });
    }
    Ok(())
}

fn validate_outer_dims(u: VecDesc, v: VecDesc, out: DenseMatDesc) -> Result<(), LinalgLowerError> {
    out.validate()?;
    for vec_d in [u, v] {
        vec_d.validate()?;
        check_same_elem("outer", out.elem, vec_d.elem)?;
    }
    if out.rows != u.len || out.cols != v.len {
        return Err(LinalgLowerError::DimensionMismatch {
            op: "outer",
            detail: format!("u={}, v={}, out={}x{}", u.len, v.len, out.rows, out.cols),
        });
    }
    Ok(())
}
