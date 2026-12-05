//! Hierarchical mixed static/dynamic `(Shape, Stride)` layout descriptors,
//! bank-conflict-free GF(2) bit-swizzles, algebraic CuTe combinators, and
//! Witness Catalog certification (`R6-02a/layout-facet`, `design/04-05 §8.4`).

#![forbid(unsafe_code)]

pub mod combinators;
pub mod dim;
pub mod eval;
pub mod mode;
pub mod product;
pub mod swizzle;
pub mod witness;

use std::fmt;

use thiserror::Error;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::SymId;
use zed_num::Int;

use crate::hash_facts::hash_int;

pub use self::combinators::{coalesce, complement, compose, logical_divide, zipped_divide};
pub use self::dim::{LayoutDim, LayoutDimVar};
pub use self::eval::{
    FlatLeaf, eval_layout_linear_index, eval_layout_offset, flatten_leaves,
    verify_grid_bijection_equiv, verify_grid_injective,
};
pub use self::mode::LayoutMode;
pub use self::product::{blocked_product, distribute, remap_transpose, tile};
pub use self::swizzle::{
    LayoutGf2Solve, LayoutSwizzle, MAX_LAYOUT_SWIZZLE_BITS, SwizzleSpec, apply_gf2_masks,
    solve_layout_gf2_stack, width_mask,
};
pub use self::witness::{LayoutTransformKind, certify_layout};

const LAYOUT_HASH_DOMAIN_TAG: &str = "zed.zir.layout.v1";

/// Deterministic errors emitted by ZIR layout construction, combinators, and certification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum LayoutError {
    /// Negative static extent or stride.
    #[error("layout extent or stride must be non-negative, found `{value}`")]
    NegativeDimension {
        /// Offending negative value.
        value: Int,
    },
    /// Invalid or malformed hierarchical layout specification.
    #[error("invalid layout specification: {reason}")]
    InvalidSpec {
        /// Human-readable reason.
        reason: String,
    },
    /// Rank mismatch between layout and tiler/permutation/product operand.
    #[error("{context}: layout rank mismatch (expected `{expected}`, got `{actual}`)")]
    RankMismatch {
        /// Expected rank.
        expected: usize,
        /// Actual rank.
        actual: usize,
        /// Operation name.
        context: &'static str,
    },
    /// Invalid axis permutation (duplicate, missing, or out-of-range index).
    #[error("invalid axis permutation: {reason}")]
    InvalidPermutation {
        /// Reason for rejection.
        reason: String,
    },
    /// Overlapping or broadcast strides violating layout injectivity.
    #[error("non-injective layout strides: {detail}")]
    NonInjectiveStride {
        /// Concrete overlap or zero-stride witness.
        detail: String,
    },
    /// Invalid GF(2) bit-swizzle parameters.
    #[error("invalid GF(2) bit-swizzle: {reason}")]
    InvalidSwizzle {
        /// Reason for rejection.
        reason: String,
    },
    /// Rank-deficient GF(2) bit-swizzle with minimal collision kernel vector `f(0) == f(v)`.
    #[error(
        "rank-deficient GF(2) bit-swizzle: rank `{rank}` < width `{width_bits}` (collision kernel `0x{kernel_vec:x}`)"
    )]
    RankDeficientSwizzle {
        /// Declared width in bits.
        width_bits: u8,
        /// Observed GF(2) rank.
        rank: u8,
        /// Nonzero kernel collision vector `v` satisfying `M*v == 0`.
        kernel_vec: u64,
    },
    /// Incompatible hierarchical composition or division boundary.
    #[error("incompatible layout composition: {reason}")]
    IncompatibleComposition {
        /// Exact divisibility or boundary mismatch detail.
        reason: String,
    },
    /// Attempted affine composition over a non-affine XOR-swizzled inner layout.
    #[error("non-affine layout composition forbidden: {reason}")]
    NonAffineComposition {
        /// Reason for rejection.
        reason: String,
    },
    /// Coordinate arity mismatch during concrete evaluation.
    #[error("coordinate arity mismatch (expected `{expected}`, got `{actual}`)")]
    CoordinateArityMismatch {
        /// Expected leaf count.
        expected: usize,
        /// Supplied coordinate count.
        actual: usize,
    },
    /// Coordinate out of `[0, extent)` bounds during evaluation.
    #[error("coordinate `{coord}` out of bounds for axis {axis} extent `{extent}`")]
    CoordinateOutOfBounds {
        /// Failing axis index.
        axis: usize,
        /// Offending coordinate.
        coord: Int,
        /// Axis extent.
        extent: Int,
    },
    /// Dynamic size variable missing from concrete evaluation environment.
    #[error("unbound dynamic layout variable `{var}`")]
    UnboundDynamicVar {
        /// Missing variable.
        var: LayoutDimVar,
    },
}

/// Canonical ZIR hierarchical mixed static/dynamic layout descriptor optionally
/// composed with a verified GF(2) bit-swizzle (`design/04-05 §8.4`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZirLayout {
    /// Hierarchical `(Shape, Stride)` tree.
    pub mode: LayoutMode,
    /// Base linear address offset (`0` by default).
    pub offset: LayoutDim,
    /// Optional bank-conflict-free GF(2) bit-swizzle over the low `width_bits` address bits.
    pub swizzle: Option<LayoutSwizzle>,
}

impl ZirLayout {
    /// Constructs an unswizzled layout with base offset `0`.
    #[must_use]
    pub fn new(mode: LayoutMode) -> Self {
        Self {
            mode,
            offset: LayoutDim::zero(),
            swizzle: None,
        }
    }

    /// Attaches a verified GF(2) [`LayoutSwizzle`] to this layout.
    #[must_use]
    pub fn with_swizzle(mut self, swizzle: LayoutSwizzle) -> Self {
        self.swizzle = Some(swizzle);
        self
    }

    /// Sets the base linear address offset.
    #[must_use]
    pub fn with_offset(mut self, offset: LayoutDim) -> Self {
        self.offset = offset;
        self
    }

    /// Returns `true` iff this layout is purely integer-affine (no non-diagonal XOR swizzle).
    ///
    /// Downstream fusion, vectorization, and linear stride-stepping passes MUST reject
    /// linear stride assumptions whenever `is_affine() == false` (`design/03-03 §3.2`).
    #[must_use]
    pub fn is_affine(&self) -> bool {
        self.swizzle.as_ref().is_none_or(LayoutSwizzle::is_affine)
    }

    /// Number of top-level modes (`1` for a bare leaf, `children.len()` for a tuple).
    #[must_use]
    pub fn rank(&self) -> usize {
        match &self.mode {
            LayoutMode::Leaf { .. } => 1,
            LayoutMode::Tuple { children, .. } => children.len(),
        }
    }

    /// Total number of leaf `(shape, stride)` modes (strictly iterative).
    #[must_use]
    pub fn leaf_count(&self) -> usize {
        flatten_leaves(&self.mode).len()
    }

    /// Exact product of all leaf extents (`Π shape_i`).
    #[must_use]
    pub fn total_size(&self) -> LayoutDim {
        let leaves = flatten_leaves(&self.mode);
        let mut prod = LayoutDim::one();
        for leaf in leaves {
            prod = prod.mul(&leaf.shape);
        }
        prod
    }

    /// Codomain span `1 + Σ (shape_i - 1) * stride_i` (or `0` on empty domains).
    pub fn cosize(&self) -> Result<LayoutDim, LayoutError> {
        let leaves = flatten_leaves(&self.mode);
        product::compute_cosize_from_leaves(&leaves)
    }

    /// Constructs a row-major layout (`layout(r, c)` / NHWC `layout(n, h, w, c)`):
    /// rightmost axis is contiguous (`stride = 1`), outer axes stride by inner products.
    pub fn row_major(dims: &[LayoutDim], names: &[Option<SymId>]) -> Result<Self, LayoutError> {
        let order: Vec<usize> = (0..dims.len()).collect();
        Self::from_axis_order(dims, names, &order)
    }

    /// Constructs a column-major layout (`layout(c, r)`):
    /// leftmost axis is contiguous (`stride = 1`), inner axes stride by outer products.
    pub fn col_major(dims: &[LayoutDim], names: &[Option<SymId>]) -> Result<Self, LayoutError> {
        let order: Vec<usize> = (0..dims.len()).rev().collect();
        Self::from_axis_order(dims, names, &order)
    }

    /// Constructs a flat layout from a major-to-minor axis order permutation
    /// (e.g. NHWC `[0, 1, 2, 3]` or NCHW `[0, 3, 1, 2]` on axes `[n, h, w, c]`).
    pub fn from_axis_order(
        dims: &[LayoutDim],
        names: &[Option<SymId>],
        order_major_to_minor: &[usize],
    ) -> Result<Self, LayoutError> {
        let rank = dims.len();
        if rank == 0 {
            return Err(LayoutError::InvalidSpec {
                reason: "layout must have at least one axis".to_owned(),
            });
        }
        if names.len() != rank {
            return Err(LayoutError::RankMismatch {
                expected: rank,
                actual: names.len(),
                context: "from_axis_order(names)",
            });
        }
        if order_major_to_minor.len() != rank {
            return Err(LayoutError::InvalidPermutation {
                reason: format!(
                    "axis order length `{}` != shape rank `{rank}`",
                    order_major_to_minor.len()
                ),
            });
        }
        let mut seen = vec![false; rank];
        for &ax in order_major_to_minor {
            if ax >= rank || seen[ax] {
                return Err(LayoutError::InvalidPermutation {
                    reason: format!("axis index `{ax}` is out of bounds or duplicated"),
                });
            }
            seen[ax] = true;
        }
        let mut strides = vec![LayoutDim::one(); rank];
        let mut running = LayoutDim::one();
        for &ax in order_major_to_minor.iter().rev() {
            strides[ax] = running.clone();
            running = running.mul(&dims[ax]);
        }
        let mut leaves: Vec<LayoutMode> = (0..rank)
            .map(|i| LayoutMode::Leaf {
                name: names[i],
                shape: dims[i].clone(),
                stride: strides[i].clone(),
            })
            .collect();
        let mode = if leaves.len() == 1 {
            leaves.swap_remove(0)
        } else {
            LayoutMode::tuple(leaves)
        };
        Ok(Self::new(mode))
    }

    /// Validates non-negative dimensions, swizzle invertibility, and `O(k log k)` injectivity.
    pub fn validate(&self) -> Result<(), LayoutError> {
        let leaves = witness::validate_layout_structure(self)?;
        witness::verify_leaves_injective(&leaves)
    }

    /// Computes a canonical BLAKE3 digest of this layout descriptor (strictly iterative).
    #[must_use]
    pub fn digest(&self) -> Digest {
        let mut h = Hasher::new(Domain::Cert);
        h.write_str(LAYOUT_HASH_DOMAIN_TAG);
        hash_dim(&mut h, &self.offset);
        let mut stack = vec![&self.mode];
        while let Some(cur) = stack.pop() {
            match cur {
                LayoutMode::Leaf { shape, stride, .. } => {
                    h.write_tag(0);
                    hash_dim(&mut h, shape);
                    hash_dim(&mut h, stride);
                }
                LayoutMode::Tuple { children, .. } => {
                    h.write_tag(1);
                    h.write_u64(children.len() as u64);
                    for child in children.iter().rev() {
                        stack.push(child);
                    }
                }
            }
        }
        match &self.swizzle {
            None => h.write_tag(0),
            Some(sw) => {
                h.write_tag(1);
                h.write_tag(sw.width_bits);
                for &m in &sw.basis_masks {
                    h.write_u64(m);
                }
            }
        }
        h.finish()
    }
}

fn hash_dim(h: &mut Hasher, dim: &LayoutDim) {
    match dim {
        LayoutDim::Static(v) => {
            h.write_tag(0);
            hash_int(h, v);
        }
        LayoutDim::Symbolic { coeff, vars } => {
            h.write_tag(1);
            hash_int(h, coeff);
            h.write_u64(vars.len() as u64);
            for v in vars {
                h.write_u32(v.0);
            }
        }
    }
}

impl fmt::Display for ZirLayout {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let leaves = flatten_leaves(&self.mode);
        let shapes: Vec<String> = leaves.iter().map(|l| l.shape.to_string()).collect();
        let strides: Vec<String> = leaves.iter().map(|l| l.stride.to_string()).collect();
        let suffix = match &self.swizzle {
            None => String::new(),
            Some(sw) => match sw.spec {
                Some(sp) => format!(" ∘ {sp}"),
                None => format!(" ∘ gf2(w={})", sw.width_bits),
            },
        };
        write!(
            f,
            "({}):({}){suffix}",
            shapes.join(", "),
            strides.join(", ")
        )
    }
}
