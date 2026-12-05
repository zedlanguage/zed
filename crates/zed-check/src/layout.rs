//! `#hint layout(...)` facet validation, hierarchical mixed static/dynamic
//! `(Shape, Stride)` + GF(2) swizzle checking, Witness Catalog Entry 2/7/8/10
//! cross-verification with `zed-domains`, and strict semantic-invariance
//! enforcement (`R6-02a/layout-facet`, `design/04-05 §8.4`, `design/04-04`).

#![forbid(unsafe_code)]

pub mod ast_bridge;
mod ast_parse;
mod ast_walk;
pub mod facet_check;

pub use zed_zir::layout::{
    FlatLeaf, LayoutDim, LayoutDimVar, LayoutError, LayoutGf2Solve, LayoutMode, LayoutSwizzle,
    LayoutTransformKind, MAX_LAYOUT_SWIZZLE_BITS, SwizzleSpec, ZirLayout, apply_gf2_masks,
    blocked_product, certify_layout, coalesce, complement, compose, distribute,
    eval_layout_linear_index, eval_layout_offset, flatten_leaves, logical_divide, remap_transpose,
    solve_layout_gf2_stack, tile, verify_grid_bijection_equiv, verify_grid_injective, width_mask,
    zipped_divide,
};

pub use self::ast_bridge::{AstLayoutCheckReport, CheckedLayoutSite, check_ast_layouts};
pub use self::facet_check::{
    LayoutHintInfo, check_ffi_wire_layout_independent, check_flat_axis_layout,
    check_hierarchical_layout, check_layout_hint_registered, check_layout_without_rejected,
    check_linear_stride_pass_allowed, check_no_runtime_layout_branch,
    check_remap_transpose_zero_copy, check_standalone_layout, layout_error_to_diag,
    tensor_shape_to_layout_dims,
};

/// Permanent diagnostic code for unknown, duplicate, missing, or out-of-range axes in `layout(...)` (`§8.4`).
pub const E_LAYOUT_INVALID_AXIS: &str = "E_LAYOUT_INVALID_AXIS";
/// Permanent diagnostic code for malformed hierarchical `(Shape, Stride)` specs or incompatible combinators (`§8.4`).
pub const E_LAYOUT_INVALID_SPEC: &str = "E_LAYOUT_INVALID_SPEC";
/// Permanent diagnostic code for overlapping/broadcast strides or rank-deficient GF(2) swizzles (`§8.4`).
pub const E_LAYOUT_NON_INJECTIVE: &str = "E_LAYOUT_NON_INJECTIVE";
/// Permanent diagnostic code for invalid `swizzle(bits, base, shift)` parameters (`§8.4`).
pub const E_LAYOUT_INVALID_SWIZZLE: &str = "E_LAYOUT_INVALID_SWIZZLE";
/// Permanent diagnostic code for `#hint layout(...)` semantic-invariance violations (runtime branching, `::layout` read, `without layout`, or missing explicit FFI wire layout) (`§8.4`, `design/04-04`).
pub const E_LAYOUT_HINT_VIOLATION: &str = "E_LAYOUT_HINT_VIOLATION";
/// Permanent diagnostic code for linear stride-stepping passes invoked on non-affine swizzled layouts (`is_affine == false`) (`design/03-03 §3.2`).
pub const E_LAYOUT_NON_AFFINE_PASS: &str = "E_LAYOUT_NON_AFFINE_PASS";
