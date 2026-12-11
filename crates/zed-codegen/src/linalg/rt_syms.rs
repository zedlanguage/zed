//! Runtime C-ABI symbol registration and Cranelift module declarations for
//! `zed_jit_linalg_*` shims (`R6-02a/linalg-lower`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{Type, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};

use crate::CodegenError;
use crate::abi_map::make_sig;
use crate::rt_linalg;

/// Declared Cranelift `FuncId` handles for `rt_linalg` C-ABI marshalers.
#[derive(Clone, Copy, Debug)]
pub struct LinalgRtSymbols {
    /// `zed_jit_linalg_dyn_f64(ctx, atoms, kfn, op, dim_atom, sing_atom, a_t, a_p, b_t, b_p) -> Word`
    pub dyn_f64: ClifFuncId,
    /// `zed_jit_linalg_tiled_gemm_f64(ctx, atoms, kfn, swfn, m, k, n, dim_atom, a_t, a_p, b_t, b_p) -> Word`
    pub tiled_gemm_f64: ClifFuncId,
}

const I64: Type = types::I64;
const I32: Type = types::I32;
const WORD: &[Type] = &[I64, I64];

/// Registers `zed_jit_linalg_*` symbols into a Cranelift [`JITBuilder`].
pub fn register_linalg_rt_symbols(builder: &mut JITBuilder) {
    builder.symbol(
        "zed_jit_linalg_dyn_f64",
        rt_linalg::zed_jit_linalg_dyn_f64 as *const u8,
    );
    builder.symbol(
        "zed_jit_linalg_tiled_gemm_f64",
        rt_linalg::zed_jit_linalg_tiled_gemm_f64 as *const u8,
    );
}

/// Declares `zed_jit_linalg_*` C-ABI imports inside `module`.
pub fn declare_linalg_rt_symbols<M: Module>(
    module: &mut M,
) -> Result<LinalgRtSymbols, CodegenError> {
    let dyn_sig = make_sig(
        module,
        &[I64, I64, I64, I32, I32, I32, I64, I64, I64, I64],
        WORD,
    );
    let dyn_f64 = module.declare_function("zed_jit_linalg_dyn_f64", Linkage::Import, &dyn_sig)?;
    let tiled_sig = make_sig(
        module,
        &[I64, I64, I64, I64, I64, I64, I64, I32, I64, I64, I64, I64],
        WORD,
    );
    let tiled_gemm_f64 =
        module.declare_function("zed_jit_linalg_tiled_gemm_f64", Linkage::Import, &tiled_sig)?;
    Ok(LinalgRtSymbols {
        dyn_f64,
        tiled_gemm_f64,
    })
}
