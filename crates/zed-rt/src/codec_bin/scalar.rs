//! Endian-pinned fixed-width integer (`u8`..`u64`, `i8`..`i64`) and IEEE-754
//! float (`f32`/`f64`) binary codecs (`R5-01b/bin-codecs`, `design/03-03 §3.8`).

#![forbid(unsafe_code)]

use crate::codec_bin::{BinCodecError, BinCursor, Endian};
use crate::word::{CANON_NAN_BITS, Word};

/// Canonical quiet NaN bit pattern for IEEE-754 `f32`.
pub const CANON_F32_NAN_BITS: u32 = 0x7fc0_0000;

/// Canonicalizes any `f32` NaN to [`CANON_F32_NAN_BITS`], preserving `-0.0` / `+0.0` / `±Inf`.
#[must_use]
pub const fn canonicalize_f32(value: f32) -> f32 {
    if value.is_nan() {
        f32::from_bits(CANON_F32_NAN_BITS)
    } else {
        value
    }
}

/// Canonicalizes any `f64` NaN to [`CANON_NAN_BITS`], preserving `-0.0` / `+0.0` / `±Inf`.
#[must_use]
pub const fn canonicalize_f64(value: f64) -> f64 {
    if value.is_nan() {
        f64::from_bits(CANON_NAN_BITS)
    } else {
        value
    }
}

/// Encodes one `u8` byte into `out`.
#[inline(always)]
pub fn encode_u8(value: u8, out: &mut Vec<u8>) {
    out.push(value);
}

/// Decodes one `u8` byte from `cursor`.
#[inline(always)]
pub fn decode_u8(cursor: &mut BinCursor<'_>) -> Result<u8, BinCodecError> {
    cursor.read_u8("u8")
}

/// Encodes one `i8` byte into `out`.
#[inline(always)]
pub fn encode_i8(value: i8, out: &mut Vec<u8>) {
    out.push(value as u8);
}

/// Decodes one `i8` byte from `cursor`.
#[inline(always)]
pub fn decode_i8(cursor: &mut BinCursor<'_>) -> Result<i8, BinCodecError> {
    Ok(cursor.read_u8("i8")? as i8)
}

/// Encodes a `u16` in explicit `endian` byte order into `out`.
#[inline(always)]
pub fn encode_u16(value: u16, endian: Endian, out: &mut Vec<u8>) {
    let bytes = match endian {
        Endian::Big => value.to_be_bytes(),
        Endian::Little => value.to_le_bytes(),
    };
    out.extend_from_slice(&bytes);
}

/// Decodes a `u16` in explicit `endian` byte order from `cursor`.
#[inline(always)]
pub fn decode_u16(cursor: &mut BinCursor<'_>, endian: Endian) -> Result<u16, BinCodecError> {
    let arr = cursor.read_array::<2>("u16")?;
    Ok(match endian {
        Endian::Big => u16::from_be_bytes(arr),
        Endian::Little => u16::from_le_bytes(arr),
    })
}

/// Encodes an `i16` in explicit `endian` byte order into `out`.
#[inline(always)]
pub fn encode_i16(value: i16, endian: Endian, out: &mut Vec<u8>) {
    let bytes = match endian {
        Endian::Big => value.to_be_bytes(),
        Endian::Little => value.to_le_bytes(),
    };
    out.extend_from_slice(&bytes);
}

/// Decodes an `i16` in explicit `endian` byte order from `cursor`.
#[inline(always)]
pub fn decode_i16(cursor: &mut BinCursor<'_>, endian: Endian) -> Result<i16, BinCodecError> {
    let arr = cursor.read_array::<2>("i16")?;
    Ok(match endian {
        Endian::Big => i16::from_be_bytes(arr),
        Endian::Little => i16::from_le_bytes(arr),
    })
}

/// Encodes a `u32` in explicit `endian` byte order into `out`.
#[inline(always)]
pub fn encode_u32(value: u32, endian: Endian, out: &mut Vec<u8>) {
    let bytes = match endian {
        Endian::Big => value.to_be_bytes(),
        Endian::Little => value.to_le_bytes(),
    };
    out.extend_from_slice(&bytes);
}

/// Decodes a `u32` in explicit `endian` byte order from `cursor`.
#[inline(always)]
pub fn decode_u32(cursor: &mut BinCursor<'_>, endian: Endian) -> Result<u32, BinCodecError> {
    let arr = cursor.read_array::<4>("u32")?;
    Ok(match endian {
        Endian::Big => u32::from_be_bytes(arr),
        Endian::Little => u32::from_le_bytes(arr),
    })
}

/// Encodes an `i32` in explicit `endian` byte order into `out`.
#[inline(always)]
pub fn encode_i32(value: i32, endian: Endian, out: &mut Vec<u8>) {
    let bytes = match endian {
        Endian::Big => value.to_be_bytes(),
        Endian::Little => value.to_le_bytes(),
    };
    out.extend_from_slice(&bytes);
}

/// Decodes an `i32` in explicit `endian` byte order from `cursor`.
#[inline(always)]
pub fn decode_i32(cursor: &mut BinCursor<'_>, endian: Endian) -> Result<i32, BinCodecError> {
    let arr = cursor.read_array::<4>("i32")?;
    Ok(match endian {
        Endian::Big => i32::from_be_bytes(arr),
        Endian::Little => i32::from_le_bytes(arr),
    })
}

/// Encodes a `u64` in explicit `endian` byte order into `out`.
#[inline(always)]
pub fn encode_u64(value: u64, endian: Endian, out: &mut Vec<u8>) {
    let bytes = match endian {
        Endian::Big => value.to_be_bytes(),
        Endian::Little => value.to_le_bytes(),
    };
    out.extend_from_slice(&bytes);
}

/// Decodes a `u64` in explicit `endian` byte order from `cursor`.
#[inline(always)]
pub fn decode_u64(cursor: &mut BinCursor<'_>, endian: Endian) -> Result<u64, BinCodecError> {
    let arr = cursor.read_array::<8>("u64")?;
    Ok(match endian {
        Endian::Big => u64::from_be_bytes(arr),
        Endian::Little => u64::from_le_bytes(arr),
    })
}

/// Encodes an `i64` in explicit `endian` byte order into `out`.
#[inline(always)]
pub fn encode_i64(value: i64, endian: Endian, out: &mut Vec<u8>) {
    let bytes = match endian {
        Endian::Big => value.to_be_bytes(),
        Endian::Little => value.to_le_bytes(),
    };
    out.extend_from_slice(&bytes);
}

/// Decodes an `i64` in explicit `endian` byte order from `cursor`.
#[inline(always)]
pub fn decode_i64(cursor: &mut BinCursor<'_>, endian: Endian) -> Result<i64, BinCodecError> {
    let arr = cursor.read_array::<8>("i64")?;
    Ok(match endian {
        Endian::Big => i64::from_be_bytes(arr),
        Endian::Little => i64::from_le_bytes(arr),
    })
}

/// Encodes an IEEE-754 `f32` (canonicalizing any NaN to [`CANON_F32_NAN_BITS`]) in `endian` order.
#[inline(always)]
pub fn encode_f32(value: f32, endian: Endian, out: &mut Vec<u8>) {
    let bits = canonicalize_f32(value).to_bits();
    encode_u32(bits, endian, out);
}

/// Decodes an IEEE-754 `f32` in `endian` order, canonicalizing any NaN to [`CANON_F32_NAN_BITS`]
/// while preserving `-0.0` vs `+0.0` bit-identically.
#[inline(always)]
pub fn decode_f32(cursor: &mut BinCursor<'_>, endian: Endian) -> Result<f32, BinCodecError> {
    let arr = cursor.read_array::<4>("f32")?;
    let bits = match endian {
        Endian::Big => u32::from_be_bytes(arr),
        Endian::Little => u32::from_le_bytes(arr),
    };
    Ok(canonicalize_f32(f32::from_bits(bits)))
}

/// Strictly canonical `f32` decoder rejecting non-canonical NaN bit patterns at exact `at`.
pub fn decode_f32_canonical(
    cursor: &mut BinCursor<'_>,
    endian: Endian,
) -> Result<f32, BinCodecError> {
    let at = cursor.base_pos();
    let b = cursor.read_exact(4, "f32")?;
    let arr = [b[0], b[1], b[2], b[3]];
    let bits = match endian {
        Endian::Big => u32::from_be_bytes(arr),
        Endian::Little => u32::from_le_bytes(arr),
    };
    let val = f32::from_bits(bits);
    if val.is_nan() && bits != CANON_F32_NAN_BITS {
        return Err(BinCodecError::BadEncoding {
            at,
            layer: "f32",
            why: "non-canonical NaN bit pattern",
        });
    }
    Ok(val)
}

/// Encodes an IEEE-754 `f64` (canonicalizing any NaN to [`CANON_NAN_BITS`]) in `endian` order.
#[inline(always)]
pub fn encode_f64(value: f64, endian: Endian, out: &mut Vec<u8>) {
    let bits = canonicalize_f64(value).to_bits();
    encode_u64(bits, endian, out);
}

/// Decodes an IEEE-754 `f64` in `endian` order, canonicalizing any NaN to [`CANON_NAN_BITS`]
/// while preserving `-0.0` vs `+0.0` bit-identically.
#[inline(always)]
pub fn decode_f64(cursor: &mut BinCursor<'_>, endian: Endian) -> Result<f64, BinCodecError> {
    let arr = cursor.read_array::<8>("f64")?;
    let bits = match endian {
        Endian::Big => u64::from_be_bytes(arr),
        Endian::Little => u64::from_le_bytes(arr),
    };
    Ok(canonicalize_f64(f64::from_bits(bits)))
}

/// Strictly canonical `f64` decoder rejecting non-canonical NaN bit patterns at exact `at`.
pub fn decode_f64_canonical(
    cursor: &mut BinCursor<'_>,
    endian: Endian,
) -> Result<f64, BinCodecError> {
    let at = cursor.base_pos();
    let b = cursor.read_exact(8, "f64")?;
    let arr = [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]];
    let bits = match endian {
        Endian::Big => u64::from_be_bytes(arr),
        Endian::Little => u64::from_le_bytes(arr),
    };
    let val = f64::from_bits(bits);
    if val.is_nan() && bits != CANON_NAN_BITS {
        return Err(BinCodecError::BadEncoding {
            at,
            layer: "f64",
            why: "non-canonical NaN bit pattern",
        });
    }
    Ok(val)
}

/// Decodes an IEEE-754 `f64` directly into a canonical runtime [`Word::f64`].
pub fn decode_f64_word(cursor: &mut BinCursor<'_>, endian: Endian) -> Result<Word, BinCodecError> {
    Ok(Word::f64(decode_f64(cursor, endian)?))
}
