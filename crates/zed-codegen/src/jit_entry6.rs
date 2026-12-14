//! Uniform 6-register C-ABI JIT kernel invocation bridge shared by SIMD, quantized,
//! approximate-math, and loop-vectorization engines.

/// Finalized JIT kernel exposing a raw code pointer with the uniform 6-argument ABI.
pub(crate) trait JitEntry6 {
    fn entry_ptr(&self) -> *const u8;
}

impl JitEntry6 for crate::simd::CompiledSimdKernel {
    fn entry_ptr(&self) -> *const u8 {
        crate::simd::CompiledSimdKernel::entry_ptr(self)
    }
}

/// Invokes a finalized JIT kernel entrypoint under the uniform 6-register C-ABI signature.
pub(crate) fn invoke_simd_jit_6(
    kernel: &impl JitEntry6,
    in0: *const u8,
    in1: *const u8,
    out0: *mut u8,
    out1: *mut u8,
    arg0: i64,
    arg1: i64,
) -> i64 {
    #[expect(
        unsafe_code,
        reason = "Cranelift JIT returns a finalized function pointer"
    )]
    // SAFETY: `kernel` owns a live `JITModule` lowered via `init_simd_sig` / `init_quant_sig`
    // with validated op variant, slice lengths, and non-aliasing caller buffers.
    unsafe {
        let entry: extern "C" fn(*const u8, *const u8, *mut u8, *mut u8, i64, i64) -> i64 =
            std::mem::transmute(kernel.entry_ptr());
        entry(in0, in1, out0, out1, arg0, arg1)
    }
}
