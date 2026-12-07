//! Vectorized Remez minimax polynomial lowering, piecewise-linear (PWL) LUT
//! synthesis, Newton–Raphson `@approx` reciprocal / reciprocal-square-root /
//! square-root refinement, and exact/float bilinear native Cranelift kernels
//! (`R7-02b/approx-math`, `100% #![forbid(unsafe_code)]`).
//!
//! All Cranelift 128-bit SIMD slice loads and stores use unaligned non-trapping
//! memory flags (`MachMemFlags::new().with_notrap()`), ensuring alignment safety
//! on both AVX2/FMA hosts and baseline SSE2-only `x86_64` ISAs.

#![forbid(unsafe_code)]

mod coeffs;
mod emit;
mod exec;
mod ir_bilinear;
mod ir_common;
mod ir_pwl_newton;
mod ir_remez;
mod model;
mod plan;
mod plan_pwl;
mod reference;
mod types;

pub use emit::{
    CompiledApproxKernel, compile_approx_kernel_jit, compile_approx_kernel_jit_with_isa,
    emit_approx_kernel_object, inspect_approx_kernel_codegen,
    inspect_approx_kernel_codegen_with_isa, lower_approx_plan_into_module,
};
pub use exec::{
    exec_approx_f32_jit, exec_approx_f64_jit, exec_bilinear_f32_jit, exec_bilinear_f64_jit,
    exec_bilinear_i64_jit,
};
pub use model::{ApproxCodegenInspection, ApproxMathError, ApproxMathOp, ApproxMathPlan, PwlTable};
pub use plan::{plan_bilinear_kernel, select_newton_plan, select_remez_plan};
pub use plan_pwl::synthesize_pwl_lut;
pub use reference::{
    eval_approx_func_exact, eval_de_groote_quat_i64_ref, eval_gauss_complex_i64_ref,
    eval_karatsuba_2limb_i64_ref, eval_newton_func_exact, eval_strassen_2x2_f32_ref,
    eval_strassen_2x2_f64_ref, eval_strassen_2x2_i64_ref,
};
pub use types::{
    APPROX_MATH_PLAN_DOMAIN, ApproxBudget, ApproxDomain, ApproxFloatKind, BilinearKernelKind,
    NewtonFuncKind, NewtonStrategy, PolyEvalScheme, RemezFuncKind, RemezSpec,
};
