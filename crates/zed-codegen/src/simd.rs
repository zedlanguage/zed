//! Native Cranelift SIMD (`F64X2`, `F32X4`, `I64X2`, `I32X4`), EVL/masked-tail,
//! 3-region boundary-unswitched stencil, hoisted Euclidean `FastDiv`, and
//! single-branch unsigned bounds-check lowering (`R7-02b/simd-vec`,
//! `design/05-03 §6.4`, `design/05-04 §5`, `100% #![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

/// Safe Cranelift JIT, AOT `.o`, and CLIF/`vcode` inspection drivers.
pub mod emit;
mod exec;
mod ir_fastdiv_bounds;
mod ir_reduce_evl;
pub(crate) mod ir_vec;
/// Content-addressed target-validated SIMD kernel plans and inspection reports.
pub mod plan;
/// Bit-exact scalar reference oracles for differential verification.
pub mod reference;
/// Exhaustive target-gated descriptors, `FastDivParams`, and `TargetBlocker` errors.
pub mod types;

pub use emit::{
    CompiledSimdKernel, compile_simd_kernel_jit, compile_simd_kernel_jit_with_isa,
    emit_simd_kernel_object, inspect_simd_kernel_codegen, inspect_simd_kernel_codegen_with_isa,
    lower_simd_plan_into_module,
};
pub use plan::{SimdCodegenInspection, SimdKernelPlan};
pub use reference::{
    eval_axpy_ref_f32, eval_axpy_ref_f64, eval_axpy_ref_i32, eval_axpy_ref_i64,
    eval_canonical_tree_reduce_ref_f32, eval_canonical_tree_reduce_ref_f64,
    eval_canonical_tree_reduce_ref_i32, eval_canonical_tree_reduce_ref_i64,
    eval_map_affine_ref_f32, eval_map_affine_ref_f64, eval_map_affine_ref_i32,
    eval_map_affine_ref_i64, eval_slp_ref_f32, eval_slp_ref_f64, eval_slp_ref_i32,
    eval_slp_ref_i64, eval_stencil_1d_ref_f32, eval_stencil_1d_ref_f64, eval_stencil_1d_ref_i32,
    eval_stencil_1d_ref_i64,
};
pub use types::{
    FastDivParams, SIMD_KERNEL_PLAN_DOMAIN, SimdElem, SimdKernelOp, SimdLowerError, SimdTailMode,
    SimdVecBinOp,
};
