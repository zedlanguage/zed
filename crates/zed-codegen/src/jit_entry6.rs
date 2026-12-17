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

#[cfg(test)]
mod tests {
    #[track_caller]
    fn ok<T, E: std::fmt::Display>(r: Result<T, E>) -> T {
        match r {
            Ok(v) => v,
            Err(e) => panic!("{e}"),
        }
    }
    use crate::OptLevel;
    use crate::simd::{
        SimdElem, SimdKernelOp, SimdKernelPlan, SimdTailMode, compile_simd_kernel_jit,
    };
    use crate::strategy::TargetKind;

    #[test]
    fn compiled_simd_kernel_impls_jit_entry6_and_executes() {
        let plan = ok(SimdKernelPlan::new(
            "jit_entry6_affine_f64",
            TargetKind::host(),
            SimdKernelOp::MapAffine {
                elem: SimdElem::F64,
                scale_bits: 2.0f64.to_bits(),
                bias_bits: 1.0f64.to_bits(),
                tail: SimdTailMode::ScalarEpilogue,
            },
            false,
            true,
        ));
        let k = ok(compile_simd_kernel_jit(&plan, OptLevel::Speed));
        let a = [1.0f64, 2.0, 3.0, 4.0];
        let mut out = [0.0f64; 4];
        ok(k.exec_unary_f64(&a, &mut out));
        assert_eq!(out, [3.0, 5.0, 7.0, 9.0]);
    }
}
