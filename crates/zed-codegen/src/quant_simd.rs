//! Native Cranelift 128-bit CPU SIMD lowering for quantized integer/sub-byte
//! kernels and exact `Fixed(m, n)` Q-format arithmetic (`R7-02b/quant-lut`,
//! `design/04-05 §§5, 6.1`, `100% #![forbid(unsafe_code)]`):
//! - `#i1` bit-packed binary XNOR + POPCNT dot product (`I8X16` `bxor`/`bnot`/`popcnt`).
//! - `#t1_58` BitNet ternary dot product (`TwoBit` 2.0-bit and `Base3FivePerByte` 1.6-bit)
//!   lowered via 16-entry `swizzle` (`PSHUFB`/`VPERMB`/`TBL`) LUTs.
//! - `#i2`/`#u2`/`#i4`/`#u4`/`#t1_58` 16-entry `swizzle` dynamic-LUT quantized 1D dot
//!   and T-MAC split-`i16` dynamic-LUT quantized matvec.
//! - `#i8`/`#u8` wide widening `i32` (chunked `i64`) dot product matching Cranelift's
//!   native AVX-VNNI `vpdpbusd` and AArch64 `sdot` ISLE lowering trees.
//! - `Fixed(m, n)` exact bit-identical zero-FPU SIMD add/sub/mul (`I16X8`/`I32X4`)
//!   with unbiased ties-to-even shift rounding.

#![forbid(unsafe_code)]

/// Safe Cranelift JIT, AOT `.o`, and CLIF/`vcode` inspection drivers.
pub mod emit;
mod exec;
mod ir_bits_i8;
mod ir_fixed;
mod ir_i1;
mod ir_lut;
mod ir_lut_base3;
mod ir_lut_matvec;
/// Content-addressed target-validated quantized SIMD kernel plans and inspection reports.
pub mod plan;
/// Bit-exact scalar reference oracles, packed weight encoders, and T-MAC LUT builders.
pub mod reference;
mod reference_pack;
/// Exhaustive quantized and `Fixed(m, n)` descriptors and fail-closed errors.
pub mod types;

pub use emit::{
    CompiledQuantKernel, compile_quant_kernel_jit, compile_quant_kernel_jit_with_isa,
    emit_quant_kernel_object, inspect_quant_kernel_codegen, inspect_quant_kernel_codegen_with_isa,
    lower_quant_plan_into_module,
};
pub use plan::{QuantCodegenInspection, QuantKernelPlan};
pub use reference::{
    build_lut_matvec_tables, eval_fixed_i16_ref, eval_fixed_i32_ref, eval_i1_xnor_dot_ref,
    eval_i8_dot_ss_ref, eval_i8_dot_su_ref, eval_i8_dot_uu_ref, eval_lut_matvec_ref,
    eval_lut_quant_dot_ref, eval_t1_58_dot_ref, fill_lut_matvec_tables, pack_i1_bits,
    pack_lut_matvec_weights, pack_lut_quant_1d, pack_t1_58_base3, pack_t1_58_two_bit,
    round_shift_ties_to_even_i32, round_shift_ties_to_even_i64,
};
pub use types::{
    FixedBinOp, FixedFormat, FixedOverflowMode, FixedStorage, Int8DotMode, LutQuantFormat,
    QUANT_KERNEL_PLAN_DOMAIN, QuantKernelOp, QuantLowerError, TernaryPack,
};
