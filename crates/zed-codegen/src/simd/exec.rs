//! Bounds-checked, variant-checked, `100% #![forbid(unsafe_code)]` execution
//! methods on [`CompiledSimdKernel`] delegating the single finalized C-ABI call
//! to `crate::invoke_simd_jit_6` (`R7-02b/simd-vec`).

#![forbid(unsafe_code)]

use std::ptr;

use crate::invoke_simd_jit_6;

use super::emit::CompiledSimdKernel;
use super::types::{SimdElem, SimdKernelOp, SimdLowerError};

fn check_len_i64(len: usize) -> Result<i64, SimdLowerError> {
    i64::try_from(len).map_err(|_| SimdLowerError::ExecutionMismatch {
        reason: "slice length exceeds i64::MAX",
    })
}

fn check_eq_len(a: usize, b: usize, reason: &'static str) -> Result<i64, SimdLowerError> {
    if a != b {
        return Err(SimdLowerError::ExecutionMismatch { reason });
    }
    check_len_i64(a)
}

fn exec_unary_slice<T>(
    kernel: &CompiledSimdKernel,
    expected: SimdElem,
    src: &[T],
    dst: &mut [T],
) -> Result<(), SimdLowerError> {
    let ok = matches!(
        kernel.plan().op,
        SimdKernelOp::MapAffine { elem, .. }
            | SimdKernelOp::Stencil1D3Pt { elem, .. }
            | SimdKernelOp::MaskedEvlCopyScale { elem, .. }
            if elem == expected
    );
    if !ok {
        return Err(SimdLowerError::ExecutionMismatch {
            reason: "kernel op/element does not match unary SIMD executor",
        });
    }
    let len = check_eq_len(src.len(), dst.len(), "src/dst length mismatch")?;
    let _ = invoke_simd_jit_6(
        kernel,
        src.as_ptr().cast::<u8>(),
        ptr::null(),
        dst.as_mut_ptr().cast::<u8>(),
        ptr::null_mut(),
        len,
        0,
    );
    Ok(())
}

fn exec_axpy_slice<T>(
    kernel: &CompiledSimdKernel,
    expected: SimdElem,
    a_bits: i64,
    x: &[T],
    y: &[T],
    out: &mut [T],
) -> Result<(), SimdLowerError> {
    if !matches!(kernel.plan().op, SimdKernelOp::Axpy { elem, .. } if elem == expected) {
        return Err(SimdLowerError::ExecutionMismatch {
            reason: "kernel op/element does not match Axpy executor",
        });
    }
    let len = check_eq_len(x.len(), y.len(), "x/y length mismatch")?;
    let _ = check_eq_len(x.len(), out.len(), "x/out length mismatch")?;
    let _ = invoke_simd_jit_6(
        kernel,
        x.as_ptr().cast::<u8>(),
        y.as_ptr().cast::<u8>(),
        out.as_mut_ptr().cast::<u8>(),
        ptr::null_mut(),
        len,
        a_bits,
    );
    Ok(())
}

fn exec_reduce_slice<T>(
    kernel: &CompiledSimdKernel,
    expected: SimdElem,
    src: &[T],
) -> Result<i64, SimdLowerError> {
    let ok = matches!(
        kernel.plan().op,
        SimdKernelOp::CanonicalTreeReduceSum { elem } | SimdKernelOp::ReduceSumFast { elem }
            if elem == expected
    );
    if !ok {
        return Err(SimdLowerError::ExecutionMismatch {
            reason: "kernel op/element does not match sum reduction executor",
        });
    }
    let len = check_len_i64(src.len())?;
    Ok(invoke_simd_jit_6(
        kernel,
        src.as_ptr().cast::<u8>(),
        ptr::null(),
        ptr::null_mut(),
        ptr::null_mut(),
        len,
        0,
    ))
}

fn exec_slp_slice<T>(
    kernel: &CompiledSimdKernel,
    expected: SimdElem,
    lhs: &[T],
    rhs: &[T],
    out: &mut [T],
) -> Result<(), SimdLowerError> {
    let SimdKernelOp::SlpPackedBinOp { elem, lanes, .. } = kernel.plan().op else {
        return Err(SimdLowerError::ExecutionMismatch {
            reason: "kernel is not an SlpPackedBinOp kernel",
        });
    };
    if elem != expected {
        return Err(SimdLowerError::ExecutionMismatch {
            reason: "SLP kernel element mismatch",
        });
    }
    let need = usize::from(lanes);
    if lhs.len() != need || rhs.len() != need || out.len() != need {
        return Err(SimdLowerError::ExecutionMismatch {
            reason: "SLP slice length must equal planned lane count",
        });
    }
    let _ = invoke_simd_jit_6(
        kernel,
        lhs.as_ptr().cast::<u8>(),
        rhs.as_ptr().cast::<u8>(),
        out.as_mut_ptr().cast::<u8>(),
        ptr::null_mut(),
        0,
        0,
    );
    Ok(())
}

fn exec_dot_slice<T>(
    kernel: &CompiledSimdKernel,
    expected: SimdElem,
    x: &[T],
    y: &[T],
) -> Result<i64, SimdLowerError> {
    if kernel.plan().op != (SimdKernelOp::DotProduct { elem: expected }) {
        return Err(SimdLowerError::ExecutionMismatch {
            reason: "kernel op/element does not match DotProduct executor",
        });
    }
    let len = check_eq_len(x.len(), y.len(), "x/y length mismatch")?;
    Ok(invoke_simd_jit_6(
        kernel,
        x.as_ptr().cast::<u8>(),
        y.as_ptr().cast::<u8>(),
        ptr::null_mut(),
        ptr::null_mut(),
        len,
        0,
    ))
}

fn exec_xor_slice<T>(
    kernel: &CompiledSimdKernel,
    elem_is_i64: bool,
    src: &[T],
) -> Result<i64, SimdLowerError> {
    if kernel.plan().op != (SimdKernelOp::ReduceXorInt { elem_is_i64 }) {
        return Err(SimdLowerError::ExecutionMismatch {
            reason: "kernel op/element does not match ReduceXorInt executor",
        });
    }
    let len = check_len_i64(src.len())?;
    Ok(invoke_simd_jit_6(
        kernel,
        src.as_ptr().cast::<u8>(),
        ptr::null(),
        ptr::null_mut(),
        ptr::null_mut(),
        len,
        0,
    ))
}

impl CompiledSimdKernel {
    /// Executes a compiled `MapAffine`, `Stencil1D3Pt`, or `MaskedEvlCopyScale` `f64` kernel.
    pub fn exec_unary_f64(&self, src: &[f64], dst: &mut [f64]) -> Result<(), SimdLowerError> {
        exec_unary_slice(self, SimdElem::F64, src, dst)
    }

    /// Executes a compiled `MapAffine`, `Stencil1D3Pt`, or `MaskedEvlCopyScale` `f32` kernel.
    pub fn exec_unary_f32(&self, src: &[f32], dst: &mut [f32]) -> Result<(), SimdLowerError> {
        exec_unary_slice(self, SimdElem::F32, src, dst)
    }

    /// Executes a compiled `MapAffine`, `Stencil1D3Pt`, or `MaskedEvlCopyScale` `i64` kernel.
    pub fn exec_unary_i64(&self, src: &[i64], dst: &mut [i64]) -> Result<(), SimdLowerError> {
        exec_unary_slice(self, SimdElem::I64, src, dst)
    }

    /// Executes a compiled `MapAffine`, `Stencil1D3Pt`, or `MaskedEvlCopyScale` `i32` kernel.
    pub fn exec_unary_i32(&self, src: &[i32], dst: &mut [i32]) -> Result<(), SimdLowerError> {
        exec_unary_slice(self, SimdElem::I32, src, dst)
    }

    /// Executes a compiled `Axpy` `f64` kernel (`out[i] = a * x[i] + y[i]`).
    pub fn exec_axpy_f64(
        &self,
        a: f64,
        x: &[f64],
        y: &[f64],
        out: &mut [f64],
    ) -> Result<(), SimdLowerError> {
        exec_axpy_slice(self, SimdElem::F64, a.to_bits() as i64, x, y, out)
    }

    /// Executes a compiled `Axpy` `f32` kernel (`out[i] = a * x[i] + y[i]`).
    pub fn exec_axpy_f32(
        &self,
        a: f32,
        x: &[f32],
        y: &[f32],
        out: &mut [f32],
    ) -> Result<(), SimdLowerError> {
        exec_axpy_slice(self, SimdElem::F32, i64::from(a.to_bits()), x, y, out)
    }

    /// Executes a compiled `Axpy` `i64` kernel (`out[i] = a * x[i] + y[i]`).
    pub fn exec_axpy_i64(
        &self,
        a: i64,
        x: &[i64],
        y: &[i64],
        out: &mut [i64],
    ) -> Result<(), SimdLowerError> {
        exec_axpy_slice(self, SimdElem::I64, a, x, y, out)
    }

    /// Executes a compiled `Axpy` `i32` kernel (`out[i] = a * x[i] + y[i]`).
    pub fn exec_axpy_i32(
        &self,
        a: i32,
        x: &[i32],
        y: &[i32],
        out: &mut [i32],
    ) -> Result<(), SimdLowerError> {
        exec_axpy_slice(self, SimdElem::I32, i64::from(a), x, y, out)
    }

    /// Executes a compiled `CanonicalTreeReduceSum` `f64` kernel.
    pub fn exec_reduce_f64(&self, src: &[f64]) -> Result<f64, SimdLowerError> {
        Ok(f64::from_bits(
            exec_reduce_slice(self, SimdElem::F64, src)? as u64
        ))
    }

    /// Executes a compiled `CanonicalTreeReduceSum` `f32` kernel.
    pub fn exec_reduce_f32(&self, src: &[f32]) -> Result<f32, SimdLowerError> {
        Ok(f32::from_bits(
            exec_reduce_slice(self, SimdElem::F32, src)? as u32
        ))
    }

    /// Executes a compiled `CanonicalTreeReduceSum` `i64` kernel.
    pub fn exec_reduce_i64(&self, src: &[i64]) -> Result<i64, SimdLowerError> {
        exec_reduce_slice(self, SimdElem::I64, src)
    }

    /// Executes a compiled `CanonicalTreeReduceSum` `i32` kernel.
    pub fn exec_reduce_i32(&self, src: &[i32]) -> Result<i32, SimdLowerError> {
        Ok(exec_reduce_slice(self, SimdElem::I32, src)? as i32)
    }

    /// Executes a compiled straight-line `SlpPackedBinOp` `f64` kernel over exact `lanes`.
    pub fn exec_slp_f64(
        &self,
        lhs: &[f64],
        rhs: &[f64],
        out: &mut [f64],
    ) -> Result<(), SimdLowerError> {
        exec_slp_slice(self, SimdElem::F64, lhs, rhs, out)
    }

    /// Executes a compiled straight-line `SlpPackedBinOp` `f32` kernel over exact `lanes`.
    pub fn exec_slp_f32(
        &self,
        lhs: &[f32],
        rhs: &[f32],
        out: &mut [f32],
    ) -> Result<(), SimdLowerError> {
        exec_slp_slice(self, SimdElem::F32, lhs, rhs, out)
    }

    /// Executes a compiled straight-line `SlpPackedBinOp` `i64` kernel over exact `lanes`.
    pub fn exec_slp_i64(
        &self,
        lhs: &[i64],
        rhs: &[i64],
        out: &mut [i64],
    ) -> Result<(), SimdLowerError> {
        exec_slp_slice(self, SimdElem::I64, lhs, rhs, out)
    }

    /// Executes a compiled straight-line `SlpPackedBinOp` `i32` kernel over exact `lanes`.
    pub fn exec_slp_i32(
        &self,
        lhs: &[i32],
        rhs: &[i32],
        out: &mut [i32],
    ) -> Result<(), SimdLowerError> {
        exec_slp_slice(self, SimdElem::I32, lhs, rhs, out)
    }

    /// Executes a compiled hoisted Euclidean `FastDivLoop` kernel writing
    /// `(quo[i], rem[i]) = (src[i].div_euclid(d), src[i].rem_euclid(d))`.
    pub fn exec_fastdiv_i64(
        &self,
        src: &[i64],
        quo: &mut [i64],
        rem: &mut [i64],
    ) -> Result<(), SimdLowerError> {
        if !matches!(self.plan().op, SimdKernelOp::FastDivLoop { .. }) {
            return Err(SimdLowerError::ExecutionMismatch {
                reason: "kernel is not a FastDivLoop kernel",
            });
        }
        let len = check_eq_len(src.len(), quo.len(), "src/quo length mismatch")?;
        let _ = check_eq_len(src.len(), rem.len(), "src/rem length mismatch")?;
        let _ = invoke_simd_jit_6(
            self,
            src.as_ptr().cast::<u8>(),
            ptr::null(),
            quo.as_mut_ptr().cast::<u8>(),
            rem.as_mut_ptr().cast::<u8>(),
            len,
            0,
        );
        Ok(())
    }

    /// Executes a compiled single-branch unsigned bounds-checked `i64` read,
    /// returning [`SimdLowerError::OutOfBounds`] on any `idx < 0` or `idx >= buf.len()`.
    pub fn exec_unsigned_bounds_read_i64(
        &self,
        buf: &[i64],
        idx: i64,
    ) -> Result<i64, SimdLowerError> {
        if self.plan().op != (SimdKernelOp::UnsignedBoundsRead { elem_is_i64: true }) {
            return Err(SimdLowerError::ExecutionMismatch {
                reason: "kernel is not an i64 UnsignedBoundsRead kernel",
            });
        }
        let len = check_len_i64(buf.len())?;
        let mut status: u8 = 1;
        let val = invoke_simd_jit_6(
            self,
            buf.as_ptr().cast::<u8>(),
            ptr::null(),
            &raw mut status,
            ptr::null_mut(),
            len,
            idx,
        );
        if status != 0 {
            return Err(SimdLowerError::OutOfBounds {
                idx,
                len: buf.len(),
            });
        }
        Ok(val)
    }

    /// Executes a compiled single-branch unsigned bounds-checked `i32` read,
    /// returning [`SimdLowerError::OutOfBounds`] on any `idx < 0` or `idx >= buf.len()`.
    pub fn exec_unsigned_bounds_read_i32(
        &self,
        buf: &[i32],
        idx: i64,
    ) -> Result<i32, SimdLowerError> {
        if self.plan().op != (SimdKernelOp::UnsignedBoundsRead { elem_is_i64: false }) {
            return Err(SimdLowerError::ExecutionMismatch {
                reason: "kernel is not an i32 UnsignedBoundsRead kernel",
            });
        }
        let len = check_len_i64(buf.len())?;
        let mut status: u8 = 1;
        let val = invoke_simd_jit_6(
            self,
            buf.as_ptr().cast::<u8>(),
            ptr::null(),
            &raw mut status,
            ptr::null_mut(),
            len,
            idx,
        );
        if status != 0 {
            return Err(SimdLowerError::OutOfBounds {
                idx,
                len: buf.len(),
            });
        }
        Ok(val as i32)
    }

    /// Executes a compiled `DotProduct` `f64` kernel (`sum_i (x[i] * y[i])`).
    pub fn exec_dot_f64(&self, x: &[f64], y: &[f64]) -> Result<f64, SimdLowerError> {
        Ok(f64::from_bits(
            exec_dot_slice(self, SimdElem::F64, x, y)? as u64
        ))
    }

    /// Executes a compiled `DotProduct` `f32` kernel (`sum_i (x[i] * y[i])`).
    pub fn exec_dot_f32(&self, x: &[f32], y: &[f32]) -> Result<f32, SimdLowerError> {
        Ok(f32::from_bits(
            exec_dot_slice(self, SimdElem::F32, x, y)? as u32
        ))
    }

    /// Executes a compiled `DotProduct` `i64` kernel (`sum_i (x[i] * y[i])`).
    pub fn exec_dot_i64(&self, x: &[i64], y: &[i64]) -> Result<i64, SimdLowerError> {
        exec_dot_slice(self, SimdElem::I64, x, y)
    }

    /// Executes a compiled `DotProduct` `i32` kernel (`sum_i (x[i] * y[i])`).
    pub fn exec_dot_i32(&self, x: &[i32], y: &[i32]) -> Result<i32, SimdLowerError> {
        Ok(exec_dot_slice(self, SimdElem::I32, x, y)? as i32)
    }

    /// Executes a compiled `ReduceXorInt` `i64` kernel.
    pub fn exec_reduce_xor_i64(&self, src: &[i64]) -> Result<i64, SimdLowerError> {
        exec_xor_slice(self, true, src)
    }

    /// Executes a compiled `ReduceXorInt` `i32` kernel.
    pub fn exec_reduce_xor_i32(&self, src: &[i32]) -> Result<i32, SimdLowerError> {
        Ok(exec_xor_slice(self, false, src)? as i32)
    }
}
