//! Canonical minimal-length unsigned (`uleb128`) and zigzag-signed (`sleb128`)
//! varints with exact base-byte failure offsets and chunk-invariant streaming
//! decoding (`R5-01b/bin-codecs`, `design/03-03 §3.8`).

#![forbid(unsafe_code)]

use crate::codec_bin::{BinCodecError, BinCursor};

/// Maximum encoded byte length of a canonical 64-bit LEB128 varint (`ceil(64 / 7) = 10`).
pub const MAX_VARINT_BYTES: usize = 10;

/// Bijective zigzag mapping `i64 -> u64` (`0 -> 0`, `-1 -> 1`, `1 -> 2`, `i64::MIN -> u64::MAX`).
#[must_use]
pub const fn zigzag_encode(value: i64) -> u64 {
    ((value << 1) ^ (value >> 63)) as u64
}

/// Exact inverse zigzag mapping `u64 -> i64`.
#[must_use]
pub const fn zigzag_decode(encoded: u64) -> i64 {
    ((encoded >> 1) as i64) ^ -((encoded & 1) as i64)
}

/// Encodes `value` in minimal canonical LEB128 into fixed stack buffer `buf`, returning byte count.
#[must_use]
#[inline(always)]
pub fn encode_uleb128_buf(value: u64, buf: &mut [u8; MAX_VARINT_BYTES]) -> usize {
    if value < 0x80 {
        buf[0] = value as u8;
        return 1;
    }
    encode_uleb128_buf_slow(value, buf)
}

#[cold]
#[inline(never)]
fn encode_uleb128_buf_slow(mut value: u64, buf: &mut [u8; MAX_VARINT_BYTES]) -> usize {
    let mut idx = 0usize;
    loop {
        let mut byte = (value & 0x7f) as u8;
        value >>= 7;
        if value != 0 {
            byte |= 0x80;
        }
        buf[idx] = byte;
        idx += 1;
        if value == 0 {
            return idx;
        }
    }
}

/// Encodes `value` in minimal canonical LEB128 onto `out`, returning written byte count.
#[inline(always)]
pub fn encode_uleb128(value: u64, out: &mut Vec<u8>) -> usize {
    if value < 0x80 {
        out.push(value as u8);
        return 1;
    }
    encode_uleb128_slow(value, out)
}

#[cold]
#[inline(never)]
fn encode_uleb128_slow(value: u64, out: &mut Vec<u8>) -> usize {
    let mut buf = [0u8; MAX_VARINT_BYTES];
    let n = encode_uleb128_buf_slow(value, &mut buf);
    out.extend_from_slice(&buf[..n]);
    n
}

/// Decodes a canonical minimal-length unsigned LEB128 `u64`, rejecting overlong,
/// truncated, and `> 64`-bit overflowing encodings at exact base byte offset `at`.
#[inline(always)]
pub fn decode_uleb128(cursor: &mut BinCursor<'_>) -> Result<u64, BinCodecError> {
    decode_uleb128_layer(cursor, "uleb128")
}

/// Encodes `value` via bijective zigzag + canonical minimal-length LEB128 onto `out`.
#[inline(always)]
pub fn encode_sleb128(value: i64, out: &mut Vec<u8>) -> usize {
    encode_uleb128(zigzag_encode(value), out)
}

/// Decodes a canonical minimal-length zigzag-signed `i64` varint, rejecting overlong,
/// truncated, and overflowing encodings at exact base byte offset `at`.
#[inline(always)]
pub fn decode_sleb128(cursor: &mut BinCursor<'_>) -> Result<i64, BinCodecError> {
    Ok(zigzag_decode(decode_uleb128_layer(cursor, "sleb128")?))
}

#[inline(always)]
fn decode_uleb128_layer(
    cursor: &mut BinCursor<'_>,
    layer: &'static str,
) -> Result<u64, BinCodecError> {
    let first = cursor.read_u8(layer)?;
    if first < 0x80 {
        return Ok(u64::from(first));
    }
    decode_uleb128_slow(cursor, layer, first)
}

#[cold]
#[inline(never)]
fn decode_uleb128_slow(
    cursor: &mut BinCursor<'_>,
    layer: &'static str,
    first: u8,
) -> Result<u64, BinCodecError> {
    let mut acc = u64::from(first & 0x7f);
    let mut idx = 1usize;
    loop {
        let byte_at = cursor.base_pos();
        let byte = cursor.read_u8(layer)?;
        if idx == MAX_VARINT_BYTES - 1 && byte > 1 {
            return Err(BinCodecError::BadEncoding {
                at: byte_at,
                layer,
                why: "varint exceeds 64-bit range",
            });
        }
        if byte == 0 {
            return Err(BinCodecError::BadEncoding {
                at: byte_at,
                layer,
                why: "non-canonical overlong varint",
            });
        }
        acc |= u64::from(byte & 0x7f) << (idx * 7);
        if byte < 0x80 {
            return Ok(acc);
        }
        idx += 1;
    }
}

/// Chunk-invariant incremental canonical `uleb128` streaming decoder.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VarintDecoder {
    acc: u64,
    byte_idx: usize,
    start: u64,
    consumed: u64,
    failed: bool,
}

impl VarintDecoder {
    /// Creates a streaming varint decoder starting at base byte offset `0`.
    #[must_use]
    pub const fn new() -> Self {
        Self::with_base_offset(0)
    }

    /// Creates a streaming varint decoder starting at `base_offset` in `B`.
    #[must_use]
    pub const fn with_base_offset(base_offset: u64) -> Self {
        Self {
            acc: 0,
            byte_idx: 0,
            consumed: base_offset,
            start: base_offset,
            failed: false,
        }
    }

    /// Feeds one arbitrary byte chunk, pushing decoded `(base_start, value)` pairs into `out`.
    pub fn push_chunk(
        &mut self,
        chunk: &[u8],
        out: &mut Vec<(u64, u64)>,
    ) -> Result<(), BinCodecError> {
        if self.failed {
            return Err(BinCodecError::BadEncoding {
                at: self.consumed,
                layer: "uleb128",
                why: "decoder latched after prior error",
            });
        }
        let mut i = 0usize;
        while i < chunk.len() {
            if self.byte_idx == 0 {
                let mut pos = self.consumed;
                while i < chunk.len() {
                    let b = chunk[i];
                    if b >= 0x80 {
                        break;
                    }
                    out.push((pos, u64::from(b)));
                    pos = pos.saturating_add(1);
                    i += 1;
                }
                self.consumed = pos;
                if i >= chunk.len() {
                    break;
                }
                self.start = pos;
                self.acc = u64::from(chunk[i] & 0x7f);
                self.byte_idx = 1;
                self.consumed = pos.saturating_add(1);
                i += 1;
                continue;
            }
            let byte = chunk[i];
            let byte_at = self.consumed;
            self.consumed = self.consumed.saturating_add(1);
            i += 1;
            if self.byte_idx == MAX_VARINT_BYTES - 1 && byte > 1 {
                self.failed = true;
                return Err(BinCodecError::BadEncoding {
                    at: byte_at,
                    layer: "uleb128",
                    why: "varint exceeds 64-bit range",
                });
            }
            if byte == 0 {
                self.failed = true;
                return Err(BinCodecError::BadEncoding {
                    at: byte_at,
                    layer: "uleb128",
                    why: "non-canonical overlong varint",
                });
            }
            self.acc |= u64::from(byte & 0x7f) << (self.byte_idx * 7);
            if byte < 0x80 {
                out.push((self.start, self.acc));
                self.acc = 0;
                self.byte_idx = 0;
            } else {
                self.byte_idx += 1;
            }
        }
        Ok(())
    }

    /// Finalizes the stream, failing closed if an incomplete varint remains buffered.
    pub fn finish(&mut self) -> Result<(), BinCodecError> {
        if self.failed {
            return Err(BinCodecError::BadEncoding {
                at: self.consumed,
                layer: "uleb128",
                why: "decoder latched after prior error",
            });
        }
        if self.byte_idx > 0 {
            self.failed = true;
            return Err(BinCodecError::Truncated {
                at: self.consumed,
                layer: "uleb128",
                need: 1,
                have: 0,
            });
        }
        Ok(())
    }
}

impl Default for VarintDecoder {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encode_uleb128_buf_fast_and_slow_paths() {
        let mut buf = [0u8; MAX_VARINT_BYTES];
        let n1 = encode_uleb128_buf(0x7F, &mut buf);
        assert_eq!(&buf[..n1], &[0x7F]);
        let n2 = encode_uleb128_buf(300, &mut buf);
        assert_eq!(&buf[..n2], &[0xAC, 0x02]);
        let n3 = encode_uleb128_buf(u64::MAX, &mut buf);
        assert_eq!(n3, MAX_VARINT_BYTES);
    }
}
