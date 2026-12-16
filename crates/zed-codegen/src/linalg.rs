//! Native Cranelift SSA & BLAS-compatible lowering for dense contractions
//! (`GEMM`, batched `GEMM`, `GEMV`, `dot`, `outer`), structured matrix fast paths
//! (`Diagonal`, `UpperTriangular`, `LowerTriangular`, `Symmetric`), cache-blocked
//! affine tiling, and normative `is_affine == false` GF(2) XOR swizzle guards
//! (`R6-02a/linalg-lower`, `design/04-05 §8.4`, `design/05-03 §4`).

#![forbid(unsafe_code)]

pub mod desc;
pub mod emit;
mod ir_dense;
mod ir_dyn;
mod ir_dyn_solve;
mod ir_structured;
mod ir_tiled;
pub(crate) mod lower_bridge;
mod ml_bridge;
mod ml_ir;
mod ml_ir_attn;
mod ml_ir_dense;
mod ml_match;
mod ml_match_attn;
mod ml_match_dense;
mod ml_match_scalar;
mod ml_view_cg;
pub mod plan;
pub mod reference;
pub mod rt_syms;
pub mod swizzle_ir;
pub mod tiling;

pub use self::desc::{BatchedMatDesc, DenseMatDesc, LinalgLowerError, ScalarElemType, VecDesc};
pub use self::emit::{
    CompiledLinalgKernel, compile_linalg_kernel_jit, dump_linalg_kernel_clif,
    emit_linalg_bundle_object, emit_linalg_kernel_object, lower_linalg_plan_into_module,
};
pub use self::plan::{
    BufferSpan, LinalgKernelOp, LinalgKernelPlan, StructuredKind, TileConfig, TiledGemmPlan,
    check_non_aliasing_output,
};
pub use self::reference::{
    eval_batched_gemm_f64_ref, eval_dot_f64_ref, eval_gemm_f32_ref, eval_gemm_f64_ref,
    eval_gemm_i64_ref, eval_gemv_f64_ref, eval_layout_gemm_f64_ref, eval_outer_f64_ref,
    eval_structured_matmul_f64_ref, eval_structured_matvec_f64_ref,
};
pub use self::tiling::{
    LayoutAccessPlan, SwizzleAddrMode, build_blocked_tiled_layout,
    check_tile_and_stride_zero_alloc, plan_layout_access, plan_swizzle_addr_eval,
    plan_tiled_matmul, validate_stride_step_eligible, verify_tiled_layout_partition,
};
