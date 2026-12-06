//! Bit-exact scalar reference oracles for quantized integer/sub-byte and
//! `Fixed(m, n)` SIMD kernels (`R7-02b/quant-lut`, `design/04-05 §§5, 6.1`,
//! `100% #![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

pub use super::reference_pack::{
    build_lut_matvec_tables, fill_lut_matvec_tables, pack_i1_bits, pack_lut_matvec_weights,
    pack_lut_quant_1d, pack_t1_58_base3, pack_t1_58_two_bit,
};
use super::types::{
    FixedBinOp, FixedFormat, FixedOverflowMode, FixedStorage, LutQuantFormat, QuantLowerError,
    TernaryPack,
};

/// Bit-exact scalar reference oracle for `#i1` XNOR + POPCNT binary dot product.
pub fn eval_i1_xnor_dot_ref(a: &[u8], b: &[u8], n_bits: usize) -> Result<i64, QuantLowerError> {
    let need_bytes = n_bits.div_ceil(8);
    if a.len() < need_bytes || b.len() < need_bytes {
        return Err(QuantLowerError::ExecutionMismatch {
            reason: "i1 bit-packed input shorter than ceil(n_bits / 8)",
        });
    }
    let full_bytes = n_bits / 8;
    let rem_bits = n_bits % 8;
    let mut matches: i64 = 0;
    for i in 0..full_bytes {
        let xnor = !(a[i] ^ b[i]);
        matches += i64::from(xnor.count_ones());
    }
    if rem_bits > 0 {
        let mask = (1u8 << rem_bits) - 1;
        let xnor = !(a[full_bytes] ^ b[full_bytes]) & mask;
        matches += i64::from(xnor.count_ones());
    }
    Ok(2 * matches - (n_bits as i64))
}

/// Decodes one base-3 packed byte (`0..243`) into 5 signed trits in `{-1, 0, +1}`.
#[inline]
#[must_use]
pub(crate) const fn decode_base3_byte(mut byte: u8) -> [i8; 5] {
    let mut out = [0i8; 5];
    let mut k = 0;
    while k < 5 {
        let q = (((byte as u16) * 171) >> 9) as u8;
        let r = byte - 3 * q;
        out[k] = (r as i8) - 1;
        byte = q;
        k += 1;
    }
    out
}

/// Bit-exact scalar reference oracle for `#t1_58` ternary dot product (`TwoBit` or `Base3FivePerByte`).
pub fn eval_t1_58_dot_ref(
    pack: TernaryPack,
    weights: &[u8],
    acts: &[i8],
) -> Result<i64, QuantLowerError> {
    let epb = pack.elems_per_byte();
    let need_bytes = acts.len().div_ceil(epb);
    if weights.len() < need_bytes {
        return Err(QuantLowerError::ExecutionMismatch {
            reason: "packed ternary weight slice shorter than required bytes",
        });
    }
    if pack == TernaryPack::Base3FivePerByte && weights[..need_bytes].iter().any(|&b| b >= 243) {
        return Err(QuantLowerError::InvalidPackData {
            reason: "base-3 packed byte must be strictly less than 243",
        });
    }
    let mut sum: i64 = 0;
    match pack {
        TernaryPack::TwoBit => {
            for (idx, &act) in acts.iter().enumerate() {
                let code = (weights[idx / 4] >> ((idx % 4) * 2)) & 0x03;
                let w = LutQuantFormat::T158Pair.decode_two_bit(code);
                sum += i64::from(w) * i64::from(act);
            }
        }
        TernaryPack::Base3FivePerByte => {
            for (b_idx, &byte) in weights[..need_bytes].iter().enumerate() {
                let trits = decode_base3_byte(byte);
                for (lane, &w) in trits.iter().enumerate() {
                    let elem_idx = b_idx * 5 + lane;
                    if elem_idx < acts.len() {
                        sum += i64::from(w) * i64::from(acts[elem_idx]);
                    }
                }
            }
        }
    }
    Ok(sum)
}

/// Bit-exact scalar reference oracle for 1D `QuantLutDot`.
pub fn eval_lut_quant_dot_ref(
    format: LutQuantFormat,
    weights: &[u8],
    acts: &[i8],
) -> Result<i64, QuantLowerError> {
    let epb = format.elems_per_byte();
    let need_bytes = acts.len().div_ceil(epb);
    if weights.len() < need_bytes {
        return Err(QuantLowerError::ExecutionMismatch {
            reason: "packed LUT weight slice shorter than required bytes",
        });
    }
    let mut sum: i64 = 0;
    let bits = 8 / epb;
    let mask = (1u8 << bits) - 1;
    for (idx, &act) in acts.iter().enumerate() {
        let code = (weights[idx / epb] >> ((idx % epb) * bits)) & mask;
        let w = if epb == 4 {
            format.decode_two_bit(code)
        } else {
            format.decode_nibble_scalar(code)
        };
        sum += i64::from(w) * i64::from(act);
    }
    Ok(sum)
}

/// Bit-exact scalar reference oracle for `QuantLutMatvec` directly from packed weights and `acts`.
pub fn eval_lut_matvec_ref(
    format: LutQuantFormat,
    rows: usize,
    cols: usize,
    packed_w: &[u8],
    acts: &[i8],
    out: &mut [i32],
) -> Result<(), QuantLowerError> {
    if acts.len() != cols || out.len() != rows {
        return Err(QuantLowerError::ExecutionMismatch {
            reason: "matvec acts/out slice length mismatch",
        });
    }
    let epn = format.elems_per_nibble();
    let n_groups = cols.div_ceil(epn);
    let n_pairs = n_groups.div_ceil(2);
    if packed_w.len() < n_pairs.saturating_mul(rows) {
        return Err(QuantLowerError::ExecutionMismatch {
            reason: "packed_w buffer shorter than ceil(n_groups / 2) * rows",
        });
    }
    for (r, slot) in out.iter_mut().enumerate() {
        let mut acc: i32 = 0;
        for g in 0..n_groups {
            let byte = packed_w[(g / 2) * rows + r];
            let nib = if g % 2 == 0 { byte & 0x0F } else { byte >> 4 };
            let (w0, w1) = format.decode_nibble_weights(nib);
            let c0 = g * epn;
            if c0 < cols {
                acc = acc.wrapping_add(i32::from(w0) * i32::from(acts[c0]));
            }
            if epn == 2 && c0 + 1 < cols {
                acc = acc.wrapping_add(i32::from(w1) * i32::from(acts[c0 + 1]));
            }
        }
        *slot = acc;
    }
    Ok(())
}

/// Bit-exact scalar reference oracle for signed `i8` × signed `i8` wide dot product.
pub fn eval_i8_dot_ss_ref(a: &[i8], b: &[i8]) -> Result<i64, QuantLowerError> {
    if a.len() != b.len() {
        return Err(QuantLowerError::ExecutionMismatch {
            reason: "i8 dot input length mismatch",
        });
    }
    let mut acc: i64 = 0;
    for (&x, &y) in a.iter().zip(b.iter()) {
        acc += i64::from(x) * i64::from(y);
    }
    Ok(acc)
}

/// Bit-exact scalar reference oracle for signed `i8` × unsigned `u8` wide dot product.
pub fn eval_i8_dot_su_ref(a: &[i8], b: &[u8]) -> Result<i64, QuantLowerError> {
    if a.len() != b.len() {
        return Err(QuantLowerError::ExecutionMismatch {
            reason: "i8/u8 dot input length mismatch",
        });
    }
    let mut acc: i64 = 0;
    for (&x, &y) in a.iter().zip(b.iter()) {
        acc += i64::from(x) * i64::from(y);
    }
    Ok(acc)
}

/// Bit-exact scalar reference oracle for unsigned `u8` × unsigned `u8` wide dot product.
pub fn eval_i8_dot_uu_ref(a: &[u8], b: &[u8]) -> Result<i64, QuantLowerError> {
    if a.len() != b.len() {
        return Err(QuantLowerError::ExecutionMismatch {
            reason: "u8/u8 dot input length mismatch",
        });
    }
    let mut acc: i64 = 0;
    for (&x, &y) in a.iter().zip(b.iter()) {
        acc += i64::from(x) * i64::from(y);
    }
    Ok(acc)
}

/// Exact unbiased ties-to-even arithmetic right shift for 32-bit widening products (`0 <= shift <= 15`).
#[inline]
#[must_use]
pub const fn round_shift_ties_to_even_i32(acc: i32, shift: u8) -> i32 {
    if shift == 0 {
        return acc;
    }
    let s = if shift >= 31 { 31 } else { shift };
    let wide = acc as i64;
    let bias = (1i64 << (s - 1)) - 1;
    let q_lsb = (wide >> s) & 1;
    ((wide + bias + q_lsb) >> s) as i32
}

/// Exact unbiased ties-to-even arithmetic right shift for 64-bit widening products (`0 <= shift <= 31`).
#[inline]
#[must_use]
pub const fn round_shift_ties_to_even_i64(acc: i64, shift: u8) -> i64 {
    if shift == 0 {
        return acc;
    }
    let s = if shift >= 63 { 63 } else { shift };
    let wide = acc as i128;
    let bias = (1i128 << (s - 1)) - 1;
    let q_lsb = (wide >> s) & 1;
    ((wide + bias + q_lsb) >> s) as i64
}

/// Bit-exact scalar reference oracle for 16-bit `Fixed(m, n)` (`m + n == 16`) add/sub/mul.
pub fn eval_fixed_i16_ref(
    format: FixedFormat,
    op: FixedBinOp,
    overflow: FixedOverflowMode,
    a: &[i16],
    b: &[i16],
    out: &mut [i16],
) -> Result<(), QuantLowerError> {
    format.validate()?;
    if format.storage() != FixedStorage::I16 {
        return Err(QuantLowerError::ExecutionMismatch {
            reason: "eval_fixed_i16_ref requires 16-bit FixedFormat",
        });
    }
    if a.len() != b.len() || a.len() != out.len() {
        return Err(QuantLowerError::ExecutionMismatch {
            reason: "Fixed i16 slice length mismatch",
        });
    }
    for i in 0..a.len() {
        let wide: i32 = match op {
            FixedBinOp::Add => i32::from(a[i]) + i32::from(b[i]),
            FixedBinOp::Sub => i32::from(a[i]) - i32::from(b[i]),
            FixedBinOp::Mul => {
                round_shift_ties_to_even_i32(i32::from(a[i]) * i32::from(b[i]), format.frac_bits)
            }
        };
        out[i] = match overflow {
            FixedOverflowMode::WrappingExact => wide as i16,
            FixedOverflowMode::Saturating => {
                wide.clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16
            }
        };
    }
    Ok(())
}

/// Bit-exact scalar reference oracle for 32-bit `Fixed(m, n)` (`m + n == 32`) add/sub/mul.
pub fn eval_fixed_i32_ref(
    format: FixedFormat,
    op: FixedBinOp,
    overflow: FixedOverflowMode,
    a: &[i32],
    b: &[i32],
    out: &mut [i32],
) -> Result<(), QuantLowerError> {
    format.validate()?;
    if format.storage() != FixedStorage::I32 {
        return Err(QuantLowerError::ExecutionMismatch {
            reason: "eval_fixed_i32_ref requires 32-bit FixedFormat",
        });
    }
    if a.len() != b.len() || a.len() != out.len() {
        return Err(QuantLowerError::ExecutionMismatch {
            reason: "Fixed i32 slice length mismatch",
        });
    }
    for i in 0..a.len() {
        let wide: i64 = match op {
            FixedBinOp::Add => i64::from(a[i]) + i64::from(b[i]),
            FixedBinOp::Sub => i64::from(a[i]) - i64::from(b[i]),
            FixedBinOp::Mul => {
                round_shift_ties_to_even_i64(i64::from(a[i]) * i64::from(b[i]), format.frac_bits)
            }
        };
        out[i] = match overflow {
            FixedOverflowMode::WrappingExact => wide as i32,
            FixedOverflowMode::Saturating => {
                wide.clamp(i64::from(i32::MIN), i64::from(i32::MAX)) as i32
            }
        };
    }
    Ok(())
}
