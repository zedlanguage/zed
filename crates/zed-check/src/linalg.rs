//! Static linear-algebra contraction checking (`matmul`, batched `matmul`,
//! `matvec`, `dot`, `outer`, `einsum`, Hurwitz `cross`), matrix operator typing
//! (`transpose`, `trace`, `det`, `cholesky`, `solve`, `inv`), structured matrix
//! algebraic closure & dispatch planning, and iterative AST auditing
//! (`R6-02a/linalg-ops`, `design/04-05 §8.4`).

#![forbid(unsafe_code)]

pub mod ast_check;
mod ast_dispatch;
mod ast_enter;
mod ast_eval;
mod ast_unify;
pub mod contraction;
pub mod dispatch;
pub mod einsum;
pub mod matrix_ops;
pub mod structure;

pub use self::ast_check::{AstLinalgCheckReport, AstLinalgType, check_ast_linalg};
pub use self::contraction::{
    CheckedLinalgResult, check_batched_matmul, check_dot_op, check_frobenius_norm_op,
    check_hurwitz_cross, check_hurwitz_cross_exact, check_matvec, check_norm2_op, check_outer,
};
pub use self::dispatch::{
    ComplexityClass, FailureAtomSet, LinalgAlgorithm, LinalgDispatchPlan, LinalgOpKind,
    plan_dispatch,
};
pub use self::einsum::{EinsumSpec, check_einsum};
pub use self::matrix_ops::{
    check_cholesky, check_det, check_inv_op, check_solve_op, check_trace, check_transpose,
};
pub use self::structure::{
    StructuredMatrixKind, closure_add, closure_inv, closure_matmul, closure_neg, closure_transpose,
};

/// Permanent diagnostic code for linear-algebra rank, shape, or squareness mismatches (`§8.4`).
pub const E_LINALG_SHAPE_MISMATCH: &str = "E_LINALG_SHAPE_MISMATCH";
/// Permanent diagnostic code for `cross` outside Hurwitz dimensions 3 and 7 (`§8.4`).
pub const E_LINALG_CROSS_DIM: &str = "E_LINALG_CROSS_DIM";
/// Permanent diagnostic code for incompatible or non-factorable physical units in linalg ops (`§8.4`).
pub const E_LINALG_UNIT_MISMATCH: &str = "E_LINALG_UNIT_MISMATCH";
/// Permanent diagnostic code for unsupported scalar carriers in linear-algebra ops (`§8.4`).
pub const E_LINALG_CARRIER_ERROR: &str = "E_LINALG_CARRIER_ERROR";
/// Permanent diagnostic code for malformed or inconsistent `einsum` contraction indices (`§8.4`).
pub const E_LINALG_CONTRACT_INDEX: &str = "E_LINALG_CONTRACT_INDEX";
/// Permanent diagnostic code for invalid structured-matrix descriptors (`§8.4`).
pub const E_LINALG_STRUCTURE_ERROR: &str = "E_LINALG_STRUCTURE_ERROR";
