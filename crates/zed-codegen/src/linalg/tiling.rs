//! Cache-blocked tiling planner and normative `is_affine == false` GF(2) XOR
//! swizzle guard integrating [`zed_zir::layout`] (`R6-02a/linalg-lower`,
//! `design/04-05 §8.4`, `design/03-03 §3.2`).

#![forbid(unsafe_code)]

use zed_hash::Digest;
use zed_zir::layout::{
    LayoutDim, LayoutSwizzle, LayoutTransformKind, ZirLayout, blocked_product, certify_layout,
    flatten_leaves, tile as zir_tile,
};

use super::desc::{
    DenseMatDesc, LinalgLowerError, ScalarElemType, check_same_elem, validate_2d_injectivity,
};
use super::plan::{LinalgKernelOp, LinalgKernelPlan, TileConfig, TiledGemmPlan};

/// Addressing mode requested when lowering a 2D [`ZirLayout`] contraction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SwizzleAddrMode {
    /// Linear affine stride-stepping (`offset + r * row_stride + c * col_stride`).
    ///
    /// **Normative fail-closed guard:** MUST reject any layout with `is_affine() == false`!
    LinearStrideStep,
    /// Exact two-level affine offset + GF(2) bit-swizzle XOR computation in Cranelift SSA IR.
    ExactAffineXor,
}

/// Certified 2D matrix access plan derived from a [`ZirLayout`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayoutAccessPlan {
    /// Matrix row count `M`.
    pub rows: usize,
    /// Matrix column count `N`.
    pub cols: usize,
    /// Row stride in elements (`>= 0`).
    pub row_stride: usize,
    /// Column stride in elements (`>= 0`).
    pub col_stride: usize,
    /// Base element offset (`>= 0`).
    pub offset: usize,
    /// Certified affineness (`true` iff no non-diagonal GF(2) XOR swizzle is active).
    pub is_affine: bool,
    /// Selected lowering address mode.
    pub mode: SwizzleAddrMode,
    /// Verified GF(2) swizzle attached when `mode == ExactAffineXor` and present on the layout.
    pub swizzle: Option<LayoutSwizzle>,
    /// Witness Catalog certificate digest returned by [`certify_layout`].
    pub cert_digest: Digest,
}

impl LayoutAccessPlan {
    /// Re-validates affineness guard, swizzle integrity, 2D stride injectivity,
    /// and signed 64-bit bounds across every descriptor field and byte offset.
    pub fn validate_for_lowering(&self) -> Result<(), LinalgLowerError> {
        for (val, context) in [
            (self.rows, "LayoutAccessPlan::rows"),
            (self.cols, "LayoutAccessPlan::cols"),
            (self.row_stride, "LayoutAccessPlan::row_stride"),
            (self.col_stride, "LayoutAccessPlan::col_stride"),
            (self.offset, "LayoutAccessPlan::offset"),
        ] {
            if i64::try_from(val).is_err() {
                return Err(LinalgLowerError::DimensionOverflow { context });
            }
        }
        validate_2d_injectivity(
            "LayoutAccessPlan",
            self.rows,
            self.cols,
            self.row_stride,
            self.col_stride,
        )?;
        if let Some(ref sw) = self.swizzle {
            sw.validate()?;
            if self.is_affine != sw.is_affine() {
                return Err(LinalgLowerError::UnsupportedLayout {
                    reason: "LayoutAccessPlan `is_affine` disagrees with swizzle".to_owned(),
                });
            }
        } else if !self.is_affine {
            return Err(LinalgLowerError::UnsupportedLayout {
                reason: "non-affine LayoutAccessPlan missing swizzle descriptor".to_owned(),
            });
        }
        if !self.is_affine && self.mode == SwizzleAddrMode::LinearStrideStep {
            let width_bits = self.swizzle.as_ref().map_or(0, |sw| sw.width_bits);
            return Err(LinalgLowerError::NonAffineSwizzleStrideStep { width_bits });
        }
        let req = self.required_elems()?;
        let _ = req
            .checked_mul(8)
            .and_then(|b| i64::try_from(b).ok())
            .ok_or(LinalgLowerError::DimensionOverflow {
                context: "LayoutAccessPlan::byte_offset",
            })?;
        Ok(())
    }

    /// Maximum unswizzled linear element offset accessed (`0` if empty).
    pub fn max_raw_offset(&self) -> Result<usize, LinalgLowerError> {
        if self.rows == 0 || self.cols == 0 {
            return Ok(self.offset);
        }
        let r_span = (self.rows - 1).checked_mul(self.row_stride).ok_or(
            LinalgLowerError::DimensionOverflow {
                context: "LayoutAccessPlan::row_span",
            },
        )?;
        let c_span = (self.cols - 1).checked_mul(self.col_stride).ok_or(
            LinalgLowerError::DimensionOverflow {
                context: "LayoutAccessPlan::col_span",
            },
        )?;
        self.offset
            .checked_add(r_span)
            .and_then(|v| v.checked_add(c_span))
            .ok_or(LinalgLowerError::DimensionOverflow {
                context: "LayoutAccessPlan::max_raw_offset",
            })
    }

    /// Minimum element buffer length required for this layout (including swizzle bit-width span).
    pub fn required_elems(&self) -> Result<usize, LinalgLowerError> {
        if self.rows == 0 || self.cols == 0 {
            return Ok(0);
        }
        let max_raw = self.max_raw_offset()?;
        let base_elems = max_raw
            .checked_add(1)
            .ok_or(LinalgLowerError::DimensionOverflow {
                context: "LayoutAccessPlan::required_elems",
            })?;
        if let Some(ref sw) = self.swizzle
            && !sw.is_affine()
        {
            let sw_mask = zed_zir::layout::width_mask(sw.width_bits);
            let max_swizzled = (max_raw as u64) | sw_mask;
            let sw_elems = usize::try_from(max_swizzled)
                .ok()
                .and_then(|v| v.checked_add(1))
                .ok_or(LinalgLowerError::DimensionOverflow {
                    context: "LayoutAccessPlan::swizzled_elems",
                })?;
            return Ok(base_elems.max(sw_elems));
        }
        Ok(base_elems)
    }
}

/// Normative `O(1)` fail-closed guard checking whether `layout` admits linear stride-stepping.
pub fn validate_stride_step_eligible(layout: &ZirLayout) -> Result<(), LinalgLowerError> {
    if !layout.is_affine() {
        let width_bits = layout.swizzle.as_ref().map_or(0, |sw| sw.width_bits);
        return Err(LinalgLowerError::NonAffineSwizzleStrideStep { width_bits });
    }
    Ok(())
}

/// Strictly zero-allocation `O(1)` tile-plan and stride-eligibility verification
/// over pre-validated descriptors and affineness flag.
pub fn check_tile_and_stride_zero_alloc(
    a: &DenseMatDesc,
    b: &DenseMatDesc,
    c: &DenseMatDesc,
    tile: TileConfig,
    is_affine: bool,
) -> Result<(), LinalgLowerError> {
    if !is_affine {
        return Err(LinalgLowerError::NonAffineSwizzleStrideStep { width_bits: 0 });
    }
    for d in [a, b, c] {
        d.validate()?;
    }
    tile.validate()?;
    for rhs in [b.elem, c.elem] {
        check_same_elem("tiled_gemm", a.elem, rhs)?;
    }
    if a.cols != b.rows || c.rows != a.rows || c.cols != b.cols {
        return Err(LinalgLowerError::DimensionMismatch {
            op: "tiled_gemm",
            detail: "shape mismatch".to_owned(),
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

fn static_dim_usize(dim: &LayoutDim, what: &'static str) -> Result<usize, LinalgLowerError> {
    let v = dim
        .as_static()
        .ok_or_else(|| LinalgLowerError::UnsupportedLayout {
            reason: format!("{what} must be a concrete static dimension, found `{dim}`"),
        })?;
    v.to_i64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or(LinalgLowerError::DimensionOverflow { context: what })
}

/// Certifies a 2D [`ZirLayout`] via Witness Catalog [`certify_layout`] and
/// constructs a [`LayoutAccessPlan`], rejecting linear stride-stepping whenever
/// `layout.is_affine() == false`.
pub fn plan_layout_access(
    layout: &ZirLayout,
    requested_mode: SwizzleAddrMode,
) -> Result<LayoutAccessPlan, LinalgLowerError> {
    let cert = certify_layout(layout, LayoutTransformKind::StorageLayout)?;
    let is_affine = layout.is_affine();
    if requested_mode == SwizzleAddrMode::LinearStrideStep && !is_affine {
        let width_bits = layout.swizzle.as_ref().map_or(0, |sw| sw.width_bits);
        return Err(LinalgLowerError::NonAffineSwizzleStrideStep { width_bits });
    }
    let leaves = flatten_leaves(&layout.mode);
    if leaves.len() != 2 {
        return Err(LinalgLowerError::UnsupportedLayout {
            reason: format!(
                "2D matrix lowering requires exactly 2 layout leaf modes, found {}",
                leaves.len()
            ),
        });
    }
    let raw_dims = [
        (&leaves[0].shape, "layout::rows"),
        (&leaves[0].stride, "layout::row_stride"),
        (&leaves[1].shape, "layout::cols"),
        (&leaves[1].stride, "layout::col_stride"),
        (&layout.offset, "layout::offset"),
    ];
    let mut vals = [0usize; 5];
    for (dst, (dim, what)) in vals.iter_mut().zip(raw_dims) {
        *dst = static_dim_usize(dim, what)?;
    }
    let [rows, row_stride, cols, col_stride, offset] = vals;
    let plan = LayoutAccessPlan {
        rows,
        cols,
        row_stride,
        col_stride,
        offset,
        is_affine,
        mode: requested_mode,
        swizzle: layout.swizzle.clone(),
        cert_digest: cert.digest,
    };
    plan.validate_for_lowering()?;
    Ok(plan)
}

/// Plans a cache-blocked 3-level tiled `GEMM` kernel directly from [`ZirLayout`]s
/// for `A`, `B`, and `C`.
pub fn plan_tiled_matmul(
    symbol: impl Into<String>,
    a_layout: &ZirLayout,
    b_layout: &ZirLayout,
    c_layout: &ZirLayout,
    elem: ScalarElemType,
    tile: TileConfig,
    mode: SwizzleAddrMode,
) -> Result<LinalgKernelPlan, LinalgLowerError> {
    let a = plan_layout_access(a_layout, mode)?;
    let b = plan_layout_access(b_layout, mode)?;
    let c = plan_layout_access(c_layout, mode)?;
    LinalgKernelPlan::new(
        symbol,
        LinalgKernelOp::TiledGemm(Box::new(TiledGemmPlan {
            a,
            b,
            c,
            tile,
            elem,
        })),
    )
}

/// Plans a standalone Cranelift address-computation kernel `(r, c) -> offset`
/// for verifying exact GF(2) XOR swizzle lowering against `eval_layout_offset`.
pub fn plan_swizzle_addr_eval(
    symbol: impl Into<String>,
    layout: &ZirLayout,
    mode: SwizzleAddrMode,
) -> Result<LinalgKernelPlan, LinalgLowerError> {
    let plan = plan_layout_access(layout, mode)?;
    LinalgKernelPlan::new(
        symbol,
        LinalgKernelOp::SwizzleAddrEval {
            layout: Box::new(plan),
        },
    )
}

/// Partitions a 2D affine [`ZirLayout`] by `(tile_rows, tile_cols)` via
/// [`zed_zir::layout::tile`] and certifies the resulting hierarchical layout.
pub fn verify_tiled_layout_partition(
    layout: &ZirLayout,
    tile_rows: usize,
    tile_cols: usize,
) -> Result<ZirLayout, LinalgLowerError> {
    validate_stride_step_eligible(layout)?;
    let tiled = zir_tile(
        layout,
        &[
            LayoutDim::from_usize(tile_rows),
            LayoutDim::from_usize(tile_cols),
        ],
    )?;
    let _cert = certify_layout(&tiled, LayoutTransformKind::HierarchicalCombinator)?;
    Ok(tiled)
}

/// Builds and certifies a hierarchically blocked layout via
/// [`zed_zir::layout::blocked_product`] over `(tile_layout, grid_layout)`.
pub fn build_blocked_tiled_layout(
    tile_layout: &ZirLayout,
    grid_layout: &ZirLayout,
) -> Result<ZirLayout, LinalgLowerError> {
    let blocked = blocked_product(tile_layout, grid_layout)?;
    let _cert = certify_layout(&blocked, LayoutTransformKind::HierarchicalCombinator)?;
    Ok(blocked)
}
