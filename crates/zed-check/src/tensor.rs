//! Dependent tensor shape checking (`[T; d1, ..., dk]`), affine size
//! unification, per-level compile-time-finite unit maps, and linear-algebra
//! operator shape/unit rules (`R6-02a/tensor-shape`, `design/04-05 §8.4`).

#![forbid(unsafe_code)]

pub mod ast_bridge;
mod ast_domain;
pub mod lower;
pub mod ops;
pub mod units;
mod units_entry;

pub use zed_domains::shapes::{
    AffineSize, NonLinearSize, ShapeAxis, ShapeError, ShapeProofObligation, ShapeSolution,
    ShapeUnifier, ShapeWitness, SizeExpr, SizeVarId, TensorShape, check_cross_shapes,
    check_dot_shapes, check_entrywise_shapes, check_inv_shape, check_matmul_shapes,
    check_norm_shape, check_solve_shapes, unify_exact_shapes,
};

pub use self::ast_bridge::{AstTensorCheckReport, check_ast_tensor_shapes};
pub use self::lower::{
    LoweredTensorType, SizeVarScope, lower_shape_dim_expr, lower_shape_dims,
    lower_sized_array_type, shape_to_morphism_type_id,
};
pub use self::ops::{
    EntrywiseOp, ScalarScaleOp, TensorCarrier, check_tensor_binary_mul_rejected,
    check_tensor_cross, check_tensor_dot, check_tensor_entrywise, check_tensor_inv,
    check_tensor_matmul, check_tensor_neg, check_tensor_norm, check_tensor_scalar_scale,
    check_tensor_solve, shape_error_to_diag,
};
pub use self::units::{LevelUnitMap, TensorType};

/// Permanent diagnostic code for negative, non-integer, or malformed tensor dimension expressions (`§8.4`).
pub const E_TENSOR_INVALID_DIM: &str = "E_TENSOR_INVALID_DIM";
/// Permanent diagnostic code for exact tensor rank or invariant dimension mismatches (`§8.4`).
pub const E_TENSOR_SHAPE_MISMATCH: &str = "E_TENSOR_SHAPE_MISMATCH";
/// Permanent diagnostic code for deterministic proof obligations on nonlinear/coupled sizes (`§8.4`).
pub const E_TENSOR_NONLINEAR_OBLIGATION: &str = "E_TENSOR_NONLINEAR_OBLIGATION";
/// Permanent diagnostic code for forbidden binary `*` between two tensors (`§8.4`).
pub const E_TENSOR_BINARY_MUL: &str = "E_TENSOR_BINARY_MUL";
/// Permanent diagnostic code for `cross` outside dimensions 3 or 7 (`§8.4`, Hurwitz's theorem).
pub const E_TENSOR_CROSS_DIM: &str = "E_TENSOR_CROSS_DIM";
/// Permanent diagnostic code for invalid per-level unit maps or mismatched contracted units (`§8.4`).
pub const E_TENSOR_LEVEL_UNIT_ERROR: &str = "E_TENSOR_LEVEL_UNIT_ERROR";
/// Permanent diagnostic code for invalid scalar carriers on `inv`/`solve` or tensor ops (`§8.4`).
pub const E_TENSOR_CARRIER_ERROR: &str = "E_TENSOR_CARRIER_ERROR";
