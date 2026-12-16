//! Exact packed-bit array codecs and sub-byte dot-product kernels for
//! `i1`/`u1` (XNOR-popcount), `t1_58` (2-bit & base-3), `i2..i8`/`u2..u8`,
//! INT4, FP4, and FP6.

#![forbid(unsafe_code)]

use crate::NumError;

/// Packs signed `bits`-bit integers (`1 <= bits <= 8`) densely LSB-first into bytes.
pub fn pack_sub_byte_signed(bits: u8, vals: &[i16]) -> Result<Vec<u8>, NumError> {
    if !(1..=8).contains(&bits) {
        return Err(NumError::InvalidBitWidth { bits });
    }
    let lo = -(1i16 << (bits - 1));
    let hi = (1i16 << (bits - 1)) - 1;
    let mask = (1u16 << bits) - 1;
    let total_bits = vals.len().saturating_mul(usize::from(bits));
    let mut out = vec![0u8; total_bits.div_ceil(8)];
    let mut bit_pos = 0usize;
    for &v in vals {
        if v < lo || v > hi {
            return Err(NumError::OutOfRange);
        }
        let code = (v as u16) & mask;
        write_bits_lsb(&mut out, bit_pos, u32::from(code), usize::from(bits));
        bit_pos += usize::from(bits);
    }
    Ok(out)
}

/// Unpacks `count` signed `bits`-bit integers (`1 <= bits <= 8`) packed LSB-first.
pub fn unpack_sub_byte_signed(bits: u8, packed: &[u8], count: usize) -> Result<Vec<i16>, NumError> {
    if !(1..=8).contains(&bits) {
        return Err(NumError::InvalidBitWidth { bits });
    }
    let need = count.saturating_mul(usize::from(bits)).div_ceil(8);
    if packed.len() < need {
        return Err(NumError::OutOfRange);
    }
    let sign_bit = 1u16 << (bits - 1);
    let wrap = 1i16 << bits;
    let mut out = Vec::with_capacity(count);
    let mut bit_pos = 0usize;
    for _ in 0..count {
        let raw = read_bits_lsb(packed, bit_pos, usize::from(bits)) as u16;
        let signed = if (raw & sign_bit) != 0 {
            (raw as i16) - wrap
        } else {
            raw as i16
        };
        out.push(signed);
        bit_pos += usize::from(bits);
    }
    Ok(out)
}

/// Packs unsigned `bits`-bit integers (`1 <= bits <= 8`) densely LSB-first into bytes.
pub fn pack_sub_byte_unsigned(bits: u8, vals: &[u16]) -> Result<Vec<u8>, NumError> {
    if !(1..=8).contains(&bits) {
        return Err(NumError::InvalidBitWidth { bits });
    }
    let max_val = (1u16 << bits) - 1;
    let total_bits = vals.len().saturating_mul(usize::from(bits));
    let mut out = vec![0u8; total_bits.div_ceil(8)];
    let mut bit_pos = 0usize;
    for &v in vals {
        if v > max_val {
            return Err(NumError::OutOfRange);
        }
        write_bits_lsb(&mut out, bit_pos, u32::from(v), usize::from(bits));
        bit_pos += usize::from(bits);
    }
    Ok(out)
}

/// Unpacks `count` unsigned `bits`-bit integers (`1 <= bits <= 8`) packed LSB-first.
pub fn unpack_sub_byte_unsigned(
    bits: u8,
    packed: &[u8],
    count: usize,
) -> Result<Vec<u16>, NumError> {
    if !(1..=8).contains(&bits) {
        return Err(NumError::InvalidBitWidth { bits });
    }
    let need = count.saturating_mul(usize::from(bits)).div_ceil(8);
    if packed.len() < need {
        return Err(NumError::OutOfRange);
    }
    let mut out = Vec::with_capacity(count);
    let mut bit_pos = 0usize;
    for _ in 0..count {
        out.push(read_bits_lsb(packed, bit_pos, usize::from(bits)) as u16);
        bit_pos += usize::from(bits);
    }
    Ok(out)
}

/// Packs signed INT4 (`-8..=7`) values into bytes (2 nibbles per byte, low nibble first).
pub fn pack_i4_slice(vals: &[i8]) -> Result<Vec<u8>, NumError> {
    let mut out = vec![0u8; vals.len().div_ceil(2)];
    for (idx, &v) in vals.iter().enumerate() {
        if !(-8..=7).contains(&v) {
            return Err(NumError::OutOfRange);
        }
        let nib = (v as u8) & 0x0f;
        if (idx & 1) == 0 {
            out[idx >> 1] = nib;
        } else {
            out[idx >> 1] |= nib << 4;
        }
    }
    Ok(out)
}

/// Unpacks `count` signed INT4 (`-8..=7`) values from nibble-packed bytes.
pub fn unpack_i4_slice(packed: &[u8], count: usize) -> Result<Vec<i8>, NumError> {
    if packed.len() < count.div_ceil(2) {
        return Err(NumError::OutOfRange);
    }
    let mut out = Vec::with_capacity(count);
    for idx in 0..count {
        let byte = packed[idx >> 1];
        let nib = if (idx & 1) == 0 {
            byte & 0x0f
        } else {
            byte >> 4
        };
        out.push(if nib >= 8 {
            (nib as i8) - 16
        } else {
            nib as i8
        });
    }
    Ok(out)
}

/// Packs bipolar 1-bit weights (`{-1, +1}`, where `-1 => 0, +1 => 1`) into bytes.
pub fn pack_i1_bipolar(vals: &[i8]) -> Result<Vec<u8>, NumError> {
    let mut out = vec![0u8; vals.len().div_ceil(8)];
    for (idx, &v) in vals.iter().enumerate() {
        match v {
            -1 => {}
            1 => out[idx >> 3] |= 1u8 << (idx & 7),
            _ => return Err(NumError::OutOfRange),
        }
    }
    Ok(out)
}

/// Unpacks `count` bipolar 1-bit weights (`0 => -1, 1 => +1`).
pub fn unpack_i1_bipolar(packed: &[u8], count: usize) -> Result<Vec<i8>, NumError> {
    if packed.len() < count.div_ceil(8) {
        return Err(NumError::OutOfRange);
    }
    let mut out = Vec::with_capacity(count);
    for idx in 0..count {
        let bit = (packed[idx >> 3] >> (idx & 7)) & 1;
        out.push(if bit == 1 { 1 } else { -1 });
    }
    Ok(out)
}

/// Computes exact 1-bit XNOR-popcount bipolar dot product over `count` elements:
/// `sum_{i=0..count} a_i * b_i = 2 * popcnt(XNOR(a, b)) - count`.
pub fn xnor_popcount_dot_i1(a: &[u8], b: &[u8], count: usize) -> Result<i64, NumError> {
    let need = count.div_ceil(8);
    if a.len() < need || b.len() < need {
        return Err(NumError::OutOfRange);
    }
    let full_bytes = count / 8;
    let rem_bits = count % 8;
    let mut agree: u64 = 0;
    for i in 0..full_bytes {
        agree += u64::from((!(a[i] ^ b[i])).count_ones());
    }
    if rem_bits > 0 {
        let mask = (1u8 << rem_bits) - 1;
        agree += u64::from(((!(a[full_bytes] ^ b[full_bytes])) & mask).count_ones());
    }
    Ok((agree as i64) * 2 - (count as i64))
}

/// Packs balanced-ternary `t1_58` weights (`{-1, 0, +1}`) into 2-bit codes
/// (4 trits/byte: `0b00 => 0, 0b01 => +1, 0b10 => -1`).
pub fn pack_t1_58_2bit(trits: &[i8]) -> Result<Vec<u8>, NumError> {
    let mut out = vec![0u8; trits.len().div_ceil(4)];
    for (idx, &t) in trits.iter().enumerate() {
        let code = match t {
            0 => 0u8,
            1 => 1u8,
            -1 => 2u8,
            _ => return Err(NumError::OutOfRange),
        };
        out[idx >> 2] |= code << ((idx & 3) * 2);
    }
    Ok(out)
}

/// Unpacks `count` balanced-ternary `t1_58` weights from 2-bit packed bytes.
pub fn unpack_t1_58_2bit(packed: &[u8], count: usize) -> Result<Vec<i8>, NumError> {
    if packed.len() < count.div_ceil(4) {
        return Err(NumError::OutOfRange);
    }
    let mut out = Vec::with_capacity(count);
    for idx in 0..count {
        let code = (packed[idx >> 2] >> ((idx & 3) * 2)) & 0x03;
        let trit = match code {
            0 => 0,
            1 => 1,
            2 => -1,
            _ => return Err(NumError::OutOfRange),
        };
        out.push(trit);
    }
    Ok(out)
}

/// Multiplier-free balanced-ternary (`t1_58`) dot product against `i32` activations.
///
/// Rejects reserved 2-bit code `0b11` and `i64` accumulator overflow with `Err(NumError::OutOfRange)`.
pub fn dot_t1_58_2bit(packed_w: &[u8], act: &[i32]) -> Result<i64, NumError> {
    if packed_w.len() < act.len().div_ceil(4) {
        return Err(NumError::OutOfRange);
    }
    let mut acc: i128 = 0;
    for (idx, &x) in act.iter().enumerate() {
        let code = (packed_w[idx >> 2] >> ((idx & 3) * 2)) & 0x03;
        match code {
            0 => {}
            1 => acc += i128::from(x),
            2 => acc -= i128::from(x),
            _ => return Err(NumError::OutOfRange),
        }
    }
    i64::try_from(acc).map_err(|_| NumError::OutOfRange)
}

/// Packs balanced-ternary `t1_58` weights in base-3 (5 trits/byte = 1.6 bits/elem,
/// digit `0 => -1, 1 => 0, 2 => +1`, value in `0..243`).
pub fn pack_t1_58_base3(trits: &[i8]) -> Result<Vec<u8>, NumError> {
    let mut out = Vec::with_capacity(trits.len().div_ceil(5));
    for chunk in trits.chunks(5) {
        let mut byte: u8 = 0;
        let mut mul: u8 = 1;
        for i in 0..5 {
            let t = chunk.get(i).copied().unwrap_or(0);
            let digit = match t {
                -1 => 0u8,
                0 => 1u8,
                1 => 2u8,
                _ => return Err(NumError::OutOfRange),
            };
            byte += digit * mul;
            if i < 4 {
                mul *= 3;
            }
        }
        out.push(byte);
    }
    Ok(out)
}

/// Unpacks `count` balanced-ternary `t1_58` weights from base-3 packed bytes.
pub fn unpack_t1_58_base3(packed: &[u8], count: usize) -> Result<Vec<i8>, NumError> {
    if packed.len() < count.div_ceil(5) {
        return Err(NumError::OutOfRange);
    }
    let mut out = Vec::with_capacity(count);
    for (b_idx, &raw) in packed.iter().take(count.div_ceil(5)).enumerate() {
        if raw >= 243 {
            return Err(NumError::OutOfRange);
        }
        let mut cur = raw;
        let take = (count - b_idx * 5).min(5);
        for _ in 0..take {
            let d = cur % 3;
            cur /= 3;
            out.push((d as i8) - 1);
        }
    }
    Ok(out)
}

/// Packs 4-bit FP4 (`f4e2m1`) codes densely (2 values per byte, low nibble first).
pub fn pack_fp4_slice(codes: &[u8]) -> Result<Vec<u8>, NumError> {
    let mut out = vec![0u8; codes.len().div_ceil(2)];
    for (idx, &c) in codes.iter().enumerate() {
        if c > 0x0f {
            return Err(NumError::OutOfRange);
        }
        if (idx & 1) == 0 {
            out[idx >> 1] = c;
        } else {
            out[idx >> 1] |= c << 4;
        }
    }
    Ok(out)
}

/// Unpacks `count` 4-bit FP4 (`f4e2m1`) codes from nibble-packed bytes.
pub fn unpack_fp4_slice(packed: &[u8], count: usize) -> Result<Vec<u8>, NumError> {
    if packed.len() < count.div_ceil(2) {
        return Err(NumError::OutOfRange);
    }
    let mut out = Vec::with_capacity(count);
    for idx in 0..count {
        let byte = packed[idx >> 1];
        out.push(if (idx & 1) == 0 {
            byte & 0x0f
        } else {
            byte >> 4
        });
    }
    Ok(out)
}

/// Packs 6-bit FP6 (`f6e2m3` / `f6e3m2`) codes densely (4 values per 3 bytes, LSB-first).
pub fn pack_fp6_slice(codes: &[u8]) -> Result<Vec<u8>, NumError> {
    let mut out = vec![0u8; codes.len().saturating_mul(6).div_ceil(8)];
    for (idx, &c) in codes.iter().enumerate() {
        if c > 0x3f {
            return Err(NumError::OutOfRange);
        }
        write_bits_lsb(&mut out, idx * 6, u32::from(c), 6);
    }
    Ok(out)
}

/// Unpacks `count` 6-bit FP6 codes from densely packed bytes.
pub fn unpack_fp6_slice(packed: &[u8], count: usize) -> Result<Vec<u8>, NumError> {
    if packed.len() < count.saturating_mul(6).div_ceil(8) {
        return Err(NumError::OutOfRange);
    }
    let mut out = Vec::with_capacity(count);
    for idx in 0..count {
        out.push(read_bits_lsb(packed, idx * 6, 6) as u8);
    }
    Ok(out)
}

fn write_bits_lsb(buf: &mut [u8], bit_pos: usize, val: u32, width: usize) {
    let byte_idx = bit_pos >> 3;
    let bit_off = bit_pos & 7;
    let shifted = val << bit_off;
    buf[byte_idx] |= (shifted & 0xff) as u8;
    if bit_off + width > 8 {
        buf[byte_idx + 1] |= ((shifted >> 8) & 0xff) as u8;
    }
}

fn read_bits_lsb(buf: &[u8], bit_pos: usize, width: usize) -> u32 {
    let byte_idx = bit_pos >> 3;
    let bit_off = bit_pos & 7;
    let mut word = u32::from(buf[byte_idx]) >> bit_off;
    if bit_off + width > 8 {
        word |= u32::from(buf[byte_idx + 1]) << (8 - bit_off);
    }
    word & ((1u32 << width) - 1)
}
