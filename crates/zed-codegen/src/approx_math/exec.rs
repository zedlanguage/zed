//! Safe bounds-checked JIT execution wrappers for [`CompiledApproxKernel`]
//! (`R7-02b/approx-math`, `100% #![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use std::ptr;

use super::emit::CompiledApproxKernel;
use super::model::{ApproxMathError, ApproxMathOp};
use super::types::{ApproxFloatKind, BilinearKernelKind};

fn check_len(expected: usize, got: usize) -> Result<(), ApproxMathError> {
    if expected != got {
        return Err(ApproxMathError::SliceLengthMismatch { expected, got });
    }
    Ok(())
}

fn unary_aux_ptr(
    kernel: &CompiledApproxKernel,
    expected_float: ApproxFloatKind,
    expected_label: &'static str,
) -> Result<*const u8, ApproxMathError> {
    match &kernel.plan().op {
        ApproxMathOp::RemezPoly { float_kind, .. }
        | ApproxMathOp::NewtonRefine { float_kind, .. }
            if *float_kind == expected_float =>
        {
            Ok(ptr::null())
        }
        ApproxMathOp::PwlLut {
            float_kind, table, ..
        } if *float_kind == expected_float => Ok(match expected_float {
            ApproxFloatKind::F64 => table.entries_f64.as_ptr().cast::<u8>(),
            ApproxFloatKind::F32 => table.entries_f32.as_ptr().cast::<u8>(),
        }),
        _ => Err(ApproxMathError::KernelMismatch {
            symbol: kernel.symbol().to_owned(),
            expected: expected_label,
        }),
    }
}

/// Executes a compiled unary `f64` `@approx` math kernel (`RemezPoly`, `PwlLut`,
/// or `NewtonRefine`) over borrowed `input` into `out` with zero heap allocation.
pub fn exec_approx_f64_jit(
    kernel: &CompiledApproxKernel,
    input: &[f64],
    out: &mut [f64],
) -> Result<(), ApproxMathError> {
    let aux_ptr = unary_aux_ptr(kernel, ApproxFloatKind::F64, "unary f64 approx kernel")?;
    check_len(input.len(), out.len())?;
    let _ = crate::invoke_simd_jit_6(
        kernel,
        input.as_ptr().cast::<u8>(),
        aux_ptr,
        out.as_mut_ptr().cast::<u8>(),
        ptr::null_mut(),
        input.len() as i64,
        0,
    );
    Ok(())
}

/// Executes a compiled unary `f32` `@approx` math kernel (`RemezPoly`, `PwlLut`,
/// or `NewtonRefine`) over borrowed `input` into `out` with zero heap allocation.
pub fn exec_approx_f32_jit(
    kernel: &CompiledApproxKernel,
    input: &[f32],
    out: &mut [f32],
) -> Result<(), ApproxMathError> {
    let aux_ptr = unary_aux_ptr(kernel, ApproxFloatKind::F32, "unary f32 approx kernel")?;
    check_len(input.len(), out.len())?;
    let _ = crate::invoke_simd_jit_6(
        kernel,
        input.as_ptr().cast::<u8>(),
        aux_ptr,
        out.as_mut_ptr().cast::<u8>(),
        ptr::null_mut(),
        input.len() as i64,
        0,
    );
    Ok(())
}

fn check_bilinear_strides(
    kind: BilinearKernelKind,
    a_len: usize,
    b_len: usize,
    out_len: usize,
) -> Result<i64, ApproxMathError> {
    check_len(a_len, b_len)?;
    let in_s = kind.in_stride();
    if !a_len.is_multiple_of(in_s) {
        return Err(ApproxMathError::SliceLengthMismatch {
            expected: a_len.next_multiple_of(in_s),
            got: a_len,
        });
    }
    let count = a_len / in_s;
    let expected_out = count * kind.out_stride();
    check_len(expected_out, out_len)?;
    Ok(count as i64)
}

/// Executes a compiled exact `i64` bilinear batch kernel (`GaussComplexI64`,
/// `DeGrooteQuatI64`, `Karatsuba2LimbI64`, or `StrassenWinograd2x2I64`).
pub fn exec_bilinear_i64_jit(
    kernel: &CompiledApproxKernel,
    a: &[i64],
    b: &[i64],
    out: &mut [i64],
) -> Result<(), ApproxMathError> {
    let ApproxMathOp::Bilinear { kind, .. } = kernel.plan().op else {
        return Err(ApproxMathError::KernelMismatch {
            symbol: kernel.symbol().to_owned(),
            expected: "i64 bilinear kernel",
        });
    };
    if kind.float_kind().is_some() {
        return Err(ApproxMathError::KernelMismatch {
            symbol: kernel.symbol().to_owned(),
            expected: "i64 bilinear kernel",
        });
    }
    let count = check_bilinear_strides(kind, a.len(), b.len(), out.len())?;
    let _ = crate::invoke_simd_jit_6(
        kernel,
        a.as_ptr().cast::<u8>(),
        b.as_ptr().cast::<u8>(),
        out.as_mut_ptr().cast::<u8>(),
        ptr::null_mut(),
        count,
        0,
    );
    Ok(())
}

/// Executes a compiled `@approx` `f64` Strassen–Winograd 2x2 batch kernel.
pub fn exec_bilinear_f64_jit(
    kernel: &CompiledApproxKernel,
    a: &[f64],
    b: &[f64],
    out: &mut [f64],
) -> Result<(), ApproxMathError> {
    let ApproxMathOp::Bilinear {
        kind: kind @ BilinearKernelKind::StrassenWinograd2x2F64,
        ..
    } = kernel.plan().op
    else {
        return Err(ApproxMathError::KernelMismatch {
            symbol: kernel.symbol().to_owned(),
            expected: "StrassenWinograd2x2F64",
        });
    };
    let count = check_bilinear_strides(kind, a.len(), b.len(), out.len())?;
    let _ = crate::invoke_simd_jit_6(
        kernel,
        a.as_ptr().cast::<u8>(),
        b.as_ptr().cast::<u8>(),
        out.as_mut_ptr().cast::<u8>(),
        ptr::null_mut(),
        count,
        0,
    );
    Ok(())
}

/// Executes a compiled `@approx` `f32` Strassen–Winograd 2x2 batch kernel.
pub fn exec_bilinear_f32_jit(
    kernel: &CompiledApproxKernel,
    a: &[f32],
    b: &[f32],
    out: &mut [f32],
) -> Result<(), ApproxMathError> {
    let ApproxMathOp::Bilinear {
        kind: kind @ BilinearKernelKind::StrassenWinograd2x2F32,
        ..
    } = kernel.plan().op
    else {
        return Err(ApproxMathError::KernelMismatch {
            symbol: kernel.symbol().to_owned(),
            expected: "StrassenWinograd2x2F32",
        });
    };
    let count = check_bilinear_strides(kind, a.len(), b.len(), out.len())?;
    let _ = crate::invoke_simd_jit_6(
        kernel,
        a.as_ptr().cast::<u8>(),
        b.as_ptr().cast::<u8>(),
        out.as_mut_ptr().cast::<u8>(),
        ptr::null_mut(),
        count,
        0,
    );
    Ok(())
}
