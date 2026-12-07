//! Bit-exact `BitReader` and `BitWriter` supporting explicit multi-byte
//! `endian(#big | #little)` and sub-byte `bitorder(#msb | #lsb)` wire layouts
//! (`design/06-01 §1.7.2`) with canonicalized NaN floats.

#![forbid(unsafe_code)]

use super::ir::{BitOrder, Endianness, ScalarType};
use super::value::{ScalarValue, canonicalize_f32_bits, canonicalize_f64_bits};

/// Zero-allocation bit-level reader over a byte slice.
pub(super) struct BitReader<'a> {
    bytes: &'a [u8],
    bit_pos: u64,
    total_bits: u64,
}

impl<'a> BitReader<'a> {
    #[inline]
    pub(super) fn new(bytes: &'a [u8]) -> Self {
        Self {
            bytes,
            bit_pos: 0,
            total_bits: (bytes.len() as u64).saturating_mul(8),
        }
    }

    #[inline]
    pub(super) const fn bit_pos(&self) -> u64 {
        self.bit_pos
    }

    #[inline]
    pub(super) const fn byte_pos(&self) -> usize {
        (self.bit_pos / 8) as usize
    }

    #[inline]
    pub(super) const fn remaining_bits(&self) -> u64 {
        self.total_bits.saturating_sub(self.bit_pos)
    }

    /// Advances the bit position by `bits` in `O(1)` when sufficient bits remain.
    #[inline]
    pub(super) fn skip_bits(&mut self, bits: u64) -> bool {
        if bits > self.remaining_bits() {
            return false;
        }
        self.bit_pos += bits;
        true
    }

    /// Reads exact byte slice when byte-aligned.
    pub(super) fn read_exact_bytes(&mut self, len: usize) -> Option<&'a [u8]> {
        if !self.bit_pos.is_multiple_of(8) {
            return None;
        }
        let start = self.byte_pos();
        let end = start.checked_add(len)?;
        let slice = self.bytes.get(start..end)?;
        self.bit_pos += (len as u64).saturating_mul(8);
        Some(slice)
    }

    /// Reads `bits` (`1..=64`) using `bitorder` for sub-byte reads and `endian` for multi-byte.
    pub(super) fn read_bits(
        &mut self,
        bits: u16,
        endian: Endianness,
        bitorder: BitOrder,
    ) -> Option<u64> {
        let count = u64::from(bits);
        if count == 0 || count > 64 || self.remaining_bits() < count {
            return None;
        }
        if self.bit_pos.is_multiple_of(8) && bits.is_multiple_of(8) {
            let nbytes = usize::from(bits / 8);
            let slice = self.read_exact_bytes(nbytes)?;
            return Some(decode_aligned_bytes(slice, endian));
        }
        let mut acc = 0u64;
        for i in 0..bits {
            let byte_idx = (self.bit_pos / 8) as usize;
            let bit_in_byte = (self.bit_pos % 8) as u8;
            let byte = *self.bytes.get(byte_idx)?;
            let bit = match bitorder {
                BitOrder::Msb => (byte >> (7 - bit_in_byte)) & 1,
                BitOrder::Lsb => (byte >> bit_in_byte) & 1,
            };
            match bitorder {
                BitOrder::Msb => acc = (acc << 1) | u64::from(bit),
                BitOrder::Lsb => acc |= u64::from(bit) << i,
            }
            self.bit_pos += 1;
        }
        Some(acc)
    }

    /// Reads a typed binary scalar value.
    pub(super) fn read_scalar(
        &mut self,
        scalar: ScalarType,
        bits: u16,
        endian: Endianness,
        bitorder: BitOrder,
    ) -> Option<ScalarValue> {
        let raw = self.read_bits(bits, endian, bitorder)?;
        Some(decode_scalar_value(scalar, bits, raw))
    }

    /// Reads bytes until `sentinel` (consuming `sentinel`, returning prefix bytes).
    pub(super) fn read_terminated(&mut self, sentinel: u8) -> Option<&'a [u8]> {
        if !self.bit_pos.is_multiple_of(8) {
            return None;
        }
        let start = self.byte_pos();
        let rest = self.bytes.get(start..)?;
        let rel = rest.iter().position(|&b| b == sentinel)?;
        self.bit_pos += ((rel + 1) as u64).saturating_mul(8);
        Some(&rest[..rel])
    }
}

/// Bit-exact encoder mirroring [`BitReader`].
pub(super) struct BitWriter {
    pub(super) bytes: Vec<u8>,
    bit_pos: u64,
}

impl BitWriter {
    pub(super) fn new() -> Self {
        Self {
            bytes: Vec::new(),
            bit_pos: 0,
        }
    }

    #[inline]
    pub(super) const fn bit_pos(&self) -> u64 {
        self.bit_pos
    }

    pub(super) fn write_bytes(&mut self, data: &[u8]) -> bool {
        if !self.bit_pos.is_multiple_of(8) {
            return false;
        }
        self.bytes.extend_from_slice(data);
        self.bit_pos += (data.len() as u64).saturating_mul(8);
        true
    }

    pub(super) fn write_bits(
        &mut self,
        value: u64,
        bits: u16,
        endian: Endianness,
        bitorder: BitOrder,
    ) {
        if bits == 0 || bits > 64 {
            return;
        }
        if self.bit_pos.is_multiple_of(8) && bits.is_multiple_of(8) {
            let nbytes = usize::from(bits / 8);
            let mut buf = [0u8; 8];
            encode_aligned_bytes(value, nbytes, endian, &mut buf);
            self.bytes.extend_from_slice(&buf[..nbytes]);
            self.bit_pos += u64::from(bits);
            return;
        }
        for i in 0..bits {
            let byte_idx = (self.bit_pos / 8) as usize;
            let bit_in_byte = (self.bit_pos % 8) as u8;
            if byte_idx >= self.bytes.len() {
                self.bytes.push(0);
            }
            let bit = match bitorder {
                BitOrder::Msb => ((value >> (bits - 1 - i)) & 1) as u8,
                BitOrder::Lsb => ((value >> i) & 1) as u8,
            };
            let shift = match bitorder {
                BitOrder::Msb => 7 - bit_in_byte,
                BitOrder::Lsb => bit_in_byte,
            };
            self.bytes[byte_idx] |= bit << shift;
            self.bit_pos += 1;
        }
    }

    pub(super) fn write_scalar(
        &mut self,
        sv: ScalarValue,
        scalar: ScalarType,
        bits: u16,
        endian: Endianness,
        bitorder: BitOrder,
    ) -> bool {
        let Some(raw) = encode_scalar_value(sv, scalar, bits) else {
            return false;
        };
        self.write_bits(raw, bits, endian, bitorder);
        true
    }
}

fn decode_aligned_bytes(slice: &[u8], endian: Endianness) -> u64 {
    let mut acc = 0u64;
    match endian {
        Endianness::Big => {
            for &b in slice {
                acc = (acc << 8) | u64::from(b);
            }
        }
        Endianness::Little => {
            for (i, &b) in slice.iter().enumerate() {
                acc |= u64::from(b) << (i * 8);
            }
        }
    }
    acc
}

fn encode_aligned_bytes(value: u64, nbytes: usize, endian: Endianness, out: &mut [u8; 8]) {
    match endian {
        Endianness::Big => {
            for (i, slot) in out.iter_mut().take(nbytes).enumerate() {
                *slot = ((value >> ((nbytes - 1 - i) * 8)) & 0xff) as u8;
            }
        }
        Endianness::Little => {
            for (i, slot) in out.iter_mut().take(nbytes).enumerate() {
                *slot = ((value >> (i * 8)) & 0xff) as u8;
            }
        }
    }
}

fn decode_scalar_value(scalar: ScalarType, bits: u16, raw: u64) -> ScalarValue {
    match scalar {
        ScalarType::Bool => ScalarValue::Bool(raw != 0),
        ScalarType::U8 | ScalarType::U16 | ScalarType::U32 | ScalarType::U64 => {
            ScalarValue::UInt(raw)
        }
        ScalarType::I8 | ScalarType::I16 | ScalarType::I32 | ScalarType::I64 | ScalarType::Int => {
            if bits == 64 {
                ScalarValue::Int(raw as i64)
            } else {
                let sign_bit = 1u64 << (bits - 1);
                if (raw & sign_bit) != 0 {
                    let mask = !0u64 << bits;
                    ScalarValue::Int((raw | mask) as i64)
                } else {
                    ScalarValue::Int(raw as i64)
                }
            }
        }
        ScalarType::F32 => ScalarValue::F32Bits(canonicalize_f32_bits(f32::from_bits(raw as u32))),
        ScalarType::F64 => ScalarValue::F64Bits(canonicalize_f64_bits(f64::from_bits(raw))),
    }
}

fn encode_scalar_value(sv: ScalarValue, scalar: ScalarType, bits: u16) -> Option<u64> {
    if bits == 0 || bits > 64 {
        return None;
    }
    match (scalar, sv) {
        (ScalarType::Bool, ScalarValue::Bool(b)) => Some(u64::from(b)),
        (
            ScalarType::U8 | ScalarType::U16 | ScalarType::U32 | ScalarType::U64,
            ScalarValue::UInt(v),
        ) => encode_unsigned_bits(v, bits),
        (
            ScalarType::U8 | ScalarType::U16 | ScalarType::U32 | ScalarType::U64,
            ScalarValue::Int(v),
        ) => encode_unsigned_bits(u64::try_from(v).ok()?, bits),
        (
            ScalarType::I8 | ScalarType::I16 | ScalarType::I32 | ScalarType::I64 | ScalarType::Int,
            ScalarValue::Int(v),
        ) => encode_signed_bits(v, bits),
        (
            ScalarType::I8 | ScalarType::I16 | ScalarType::I32 | ScalarType::I64 | ScalarType::Int,
            ScalarValue::UInt(v),
        ) => encode_signed_bits(i64::try_from(v).ok()?, bits),
        (ScalarType::F32, ScalarValue::F32Bits(b)) => {
            Some(u64::from(canonicalize_f32_bits(f32::from_bits(b))))
        }
        (ScalarType::F64, ScalarValue::F64Bits(b)) => {
            Some(canonicalize_f64_bits(f64::from_bits(b)))
        }
        _ => None,
    }
}

fn encode_unsigned_bits(v: u64, bits: u16) -> Option<u64> {
    if bits == 64 {
        return Some(v);
    }
    let max = (1u64 << bits) - 1;
    (v <= max).then_some(v)
}

fn encode_signed_bits(v: i64, bits: u16) -> Option<u64> {
    if bits == 64 {
        return Some(v as u64);
    }
    let min = -(1i64 << (bits - 1));
    let max = (1i64 << (bits - 1)) - 1;
    if v < min || v > max {
        return None;
    }
    let mask = (1u64 << bits) - 1;
    Some((v as u64) & mask)
}
