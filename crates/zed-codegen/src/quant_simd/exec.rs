//! Bounds-checked, variant-checked, `100% #![forbid(unsafe_code)]` execution
//! methods on [`CompiledQuantKernel`] delegating the finalized C-ABI call to
//! `crate::invoke_simd_jit_6` (`R7-02b/quant-lut`).

#![forbid(unsafe_code)]

use std::ptr;

use crate::invoke_simd_jit_6;

use super::emit::CompiledQuantKernel;
use super::types::{FixedStorage, Int8DotMode, QuantKernelOp, QuantLowerError, TernaryPack};

fn check_eq_len(a: usize, b: usize, reason: &'static str) -> Result<i64, QuantLowerError> {
    if a != b {
        return Err(QuantLowerError::ExecutionMismatch { reason });
    }
    Ok(a as i64)
}

impl CompiledQuantKernel {
    /// Executes a compiled `#i1` bit-packed XNOR + POPCNT binary dot product over `n_bits`.
    pub fn exec_i1_xnor_dot(
        &self,
        a: &[u8],
        b: &[u8],
        n_bits: usize,
    ) -> Result<i64, QuantLowerError> {
        if self.plan().op != QuantKernelOp::BinaryI1XnorDot {
            return Err(QuantLowerError::ExecutionMismatch {
                reason: "kernel is not a BinaryI1XnorDot kernel",
            });
        }
        if n_bits > (i64::MAX as usize) {
            return Err(QuantLowerError::ExecutionMismatch {
                reason: "n_bits exceeds i64::MAX",
            });
        }
        let need_bytes = n_bits.div_ceil(8);
        if a.len() < need_bytes || b.len() < need_bytes {
            return Err(QuantLowerError::ExecutionMismatch {
                reason: "i1 bit-packed slice shorter than ceil(n_bits / 8)",
            });
        }
        let n_i64 = n_bits as i64;
        Ok(invoke_simd_jit_6(
            self,
            a.as_ptr(),
            b.as_ptr(),
            ptr::null_mut(),
            ptr::null_mut(),
            n_i64,
            0,
        ))
    }

    /// Executes a compiled `#t1_58` ternary dot product (`TwoBit` or `Base3FivePerByte`).
    pub fn exec_t1_58_dot(&self, weights: &[u8], acts: &[i8]) -> Result<i64, QuantLowerError> {
        let QuantKernelOp::TernaryT158LutDot { pack } = self.plan().op else {
            return Err(QuantLowerError::ExecutionMismatch {
                reason: "kernel is not a TernaryT158LutDot kernel",
            });
        };
        let need_bytes = acts.len().div_ceil(pack.elems_per_byte());
        if weights.len() < need_bytes {
            return Err(QuantLowerError::ExecutionMismatch {
                reason: "packed ternary weight slice shorter than required bytes",
            });
        }
        if pack == TernaryPack::Base3FivePerByte && weights[..need_bytes].iter().any(|&b| b >= 243)
        {
            return Err(QuantLowerError::InvalidPackData {
                reason: "base-3 packed byte must be strictly less than 243",
            });
        }
        let len = acts.len() as i64;
        Ok(invoke_simd_jit_6(
            self,
            weights.as_ptr(),
            acts.as_ptr().cast::<u8>(),
            ptr::null_mut(),
            ptr::null_mut(),
            len,
            0,
        ))
    }

    /// Executes a compiled 1D `QuantLutDot` kernel (`#t1_58`/`#i2`/`#u2`/`#i4`/`#u4`).
    pub fn exec_lut_quant_dot(&self, weights: &[u8], acts: &[i8]) -> Result<i64, QuantLowerError> {
        let QuantKernelOp::QuantLutDot { format } = self.plan().op else {
            return Err(QuantLowerError::ExecutionMismatch {
                reason: "kernel is not a QuantLutDot kernel",
            });
        };
        let need_bytes = acts.len().div_ceil(format.elems_per_byte());
        if weights.len() < need_bytes {
            return Err(QuantLowerError::ExecutionMismatch {
                reason: "packed LUT weight slice shorter than required bytes",
            });
        }
        let len = acts.len() as i64;
        Ok(invoke_simd_jit_6(
            self,
            weights.as_ptr(),
            acts.as_ptr().cast::<u8>(),
            ptr::null_mut(),
            ptr::null_mut(),
            len,
            0,
        ))
    }

    /// Executes a compiled T-MAC dynamic split-`i16` `swizzle` LUT quantized matvec kernel.
    pub fn exec_lut_matvec(
        &self,
        rows: usize,
        n_groups: usize,
        packed_w: &[u8],
        lut_bytes: &[u8],
        out: &mut [i32],
    ) -> Result<(), QuantLowerError> {
        if !matches!(self.plan().op, QuantKernelOp::QuantLutMatvec { .. }) {
            return Err(QuantLowerError::ExecutionMismatch {
                reason: "kernel is not a QuantLutMatvec kernel",
            });
        }
        if out.len() != rows {
            return Err(QuantLowerError::ExecutionMismatch {
                reason: "matvec output slice length must equal rows",
            });
        }
        let n_pairs = n_groups.div_ceil(2);
        let need_w = n_pairs
            .checked_mul(rows)
            .ok_or(QuantLowerError::ExecutionMismatch {
                reason: "matvec weight byte length overflowed usize",
            })?;
        let need_lut = n_groups
            .checked_mul(32)
            .ok_or(QuantLowerError::ExecutionMismatch {
                reason: "matvec LUT byte length overflowed usize",
            })?;
        if packed_w.len() < need_w {
            return Err(QuantLowerError::ExecutionMismatch {
                reason: "packed_w buffer shorter than ceil(n_groups / 2) * rows",
            });
        }
        if lut_bytes.len() < need_lut {
            return Err(QuantLowerError::ExecutionMismatch {
                reason: "lut_bytes buffer shorter than n_groups * 32",
            });
        }
        let rows_i64 = rows as i64;
        let groups_i64 = n_groups as i64;
        let _ = invoke_simd_jit_6(
            self,
            packed_w.as_ptr(),
            lut_bytes.as_ptr(),
            out.as_mut_ptr().cast::<u8>(),
            ptr::null_mut(),
            rows_i64,
            groups_i64,
        );
        Ok(())
    }

    /// Executes a compiled signed `i8` × signed `i8` wide widening dot product.
    pub fn exec_i8_dot_ss(&self, a: &[i8], b: &[i8]) -> Result<i64, QuantLowerError> {
        if !matches!(
            self.plan().op,
            QuantKernelOp::Int8WideDot {
                mode: Int8DotMode::SignedSigned,
                ..
            }
        ) {
            return Err(QuantLowerError::ExecutionMismatch {
                reason: "kernel is not a SignedSigned Int8WideDot kernel",
            });
        }
        let len = check_eq_len(a.len(), b.len(), "i8/i8 slice length mismatch")?;
        Ok(invoke_simd_jit_6(
            self,
            a.as_ptr().cast::<u8>(),
            b.as_ptr().cast::<u8>(),
            ptr::null_mut(),
            ptr::null_mut(),
            len,
            0,
        ))
    }

    /// Executes a compiled signed `i8` × unsigned `u8` wide widening dot product (`vpdpbusd` form).
    pub fn exec_i8_dot_su(&self, a: &[i8], b: &[u8]) -> Result<i64, QuantLowerError> {
        if !matches!(
            self.plan().op,
            QuantKernelOp::Int8WideDot {
                mode: Int8DotMode::SignedUnsigned,
                ..
            }
        ) {
            return Err(QuantLowerError::ExecutionMismatch {
                reason: "kernel is not a SignedUnsigned Int8WideDot kernel",
            });
        }
        let len = check_eq_len(a.len(), b.len(), "i8/u8 slice length mismatch")?;
        Ok(invoke_simd_jit_6(
            self,
            a.as_ptr().cast::<u8>(),
            b.as_ptr(),
            ptr::null_mut(),
            ptr::null_mut(),
            len,
            0,
        ))
    }

    /// Executes a compiled unsigned `u8` × unsigned `u8` wide widening dot product.
    pub fn exec_i8_dot_uu(&self, a: &[u8], b: &[u8]) -> Result<i64, QuantLowerError> {
        if !matches!(
            self.plan().op,
            QuantKernelOp::Int8WideDot {
                mode: Int8DotMode::UnsignedUnsigned,
                ..
            }
        ) {
            return Err(QuantLowerError::ExecutionMismatch {
                reason: "kernel is not an UnsignedUnsigned Int8WideDot kernel",
            });
        }
        let len = check_eq_len(a.len(), b.len(), "u8/u8 slice length mismatch")?;
        Ok(invoke_simd_jit_6(
            self,
            a.as_ptr(),
            b.as_ptr(),
            ptr::null_mut(),
            ptr::null_mut(),
            len,
            0,
        ))
    }

    /// Executes a compiled 16-bit `Fixed(m, n)` (`m + n == 16`) SIMD kernel (`I16X8`).
    pub fn exec_fixed_i16(
        &self,
        a: &[i16],
        b: &[i16],
        out: &mut [i16],
    ) -> Result<(), QuantLowerError> {
        let QuantKernelOp::FixedSimdBinOp { format, .. } = self.plan().op else {
            return Err(QuantLowerError::ExecutionMismatch {
                reason: "kernel is not a FixedSimdBinOp kernel",
            });
        };
        if format.storage() != FixedStorage::I16 {
            return Err(QuantLowerError::ExecutionMismatch {
                reason: "FixedSimdBinOp kernel storage is i32, not i16",
            });
        }
        let len = check_eq_len(a.len(), b.len(), "Fixed i16 a/b length mismatch")?;
        let _ = check_eq_len(a.len(), out.len(), "Fixed i16 a/out length mismatch")?;
        let _ = invoke_simd_jit_6(
            self,
            a.as_ptr().cast::<u8>(),
            b.as_ptr().cast::<u8>(),
            out.as_mut_ptr().cast::<u8>(),
            ptr::null_mut(),
            len,
            0,
        );
        Ok(())
    }

    /// Executes a compiled 32-bit `Fixed(m, n)` (`m + n == 32`) SIMD kernel (`I32X4`).
    pub fn exec_fixed_i32(
        &self,
        a: &[i32],
        b: &[i32],
        out: &mut [i32],
    ) -> Result<(), QuantLowerError> {
        let QuantKernelOp::FixedSimdBinOp { format, .. } = self.plan().op else {
            return Err(QuantLowerError::ExecutionMismatch {
                reason: "kernel is not a FixedSimdBinOp kernel",
            });
        };
        if format.storage() != FixedStorage::I32 {
            return Err(QuantLowerError::ExecutionMismatch {
                reason: "FixedSimdBinOp kernel storage is i16, not i32",
            });
        }
        let len = check_eq_len(a.len(), b.len(), "Fixed i32 a/b length mismatch")?;
        let _ = check_eq_len(a.len(), out.len(), "Fixed i32 a/out length mismatch")?;
        let _ = invoke_simd_jit_6(
            self,
            a.as_ptr().cast::<u8>(),
            b.as_ptr().cast::<u8>(),
            out.as_mut_ptr().cast::<u8>(),
            ptr::null_mut(),
            len,
            0,
        );
        Ok(())
    }
}
