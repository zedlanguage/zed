//! Strict canonical lowercase `hex` and RFC-4648 standard `base64` codecs
//! (`R5-01b/bin-codecs`, `design/03-03 §3.8`).
//!
//! Enforces canonical lowercase hex (`0-9a-f` only), strict base64 padding,
//! zero unused trailing bits (RFC-4648 §3.5), exact base byte error offsets,
//! and chunk-invariant streaming decoding.

#![forbid(unsafe_code)]

use crate::codec_bin::{BinCodecError, check_and_reserve};
use crate::heap::RtHeap;

const HEX_LOWER: &[u8; 16] = b"0123456789abcdef";
const B64_ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

/// Encodes `input` into canonical lowercase hexadecimal ASCII onto `out`.
pub fn encode_hex(input: &[u8], out: &mut Vec<u8>) -> usize {
    out.reserve(input.len().saturating_mul(2));
    for &b in input {
        out.push(HEX_LOWER[(b >> 4) as usize]);
        out.push(HEX_LOWER[(b & 0x0f) as usize]);
    }
    input.len().saturating_mul(2)
}

/// Decodes strict canonical lowercase hex into pre-allocated `dst` with zero heap allocation.
pub fn decode_hex_into(
    input: &[u8],
    base_offset: u64,
    dst: &mut [u8],
) -> Result<usize, BinCodecError> {
    if !input.len().is_multiple_of(2) {
        return Err(BinCodecError::Truncated {
            at: base_offset.saturating_add((input.len() - 1) as u64),
            layer: "hex",
            need: 2,
            have: 1,
        });
    }
    let out_len = input.len() / 2;
    if dst.len() < out_len {
        return Err(BinCodecError::InvalidConfig {
            layer: "hex",
            why: "destination slice too small for decoded hex bytes",
        });
    }
    for (i, slot) in dst.iter_mut().take(out_len).enumerate() {
        let hi_idx = i * 2;
        let hi = decode_hex_nibble(input[hi_idx], base_offset.saturating_add(hi_idx as u64))?;
        let lo = decode_hex_nibble(
            input[hi_idx + 1],
            base_offset.saturating_add((hi_idx + 1) as u64),
        )?;
        *slot = (hi << 4) | lo;
    }
    Ok(out_len)
}

/// Decodes strict canonical lowercase hex into `out`, validating optional [`RtHeap`] budget first.
pub fn decode_hex(
    input: &[u8],
    base_offset: u64,
    heap: Option<&RtHeap>,
    out: &mut Vec<u8>,
) -> Result<usize, BinCodecError> {
    if !input.len().is_multiple_of(2) {
        return Err(BinCodecError::Truncated {
            at: base_offset.saturating_add((input.len() - 1) as u64),
            layer: "hex",
            need: 2,
            have: 1,
        });
    }
    let out_len = input.len() / 2;
    check_and_reserve(heap, out, out_len, base_offset, "hex")?;
    let start = out.len();
    out.resize(start + out_len, 0);
    if let Err(err) = decode_hex_into(input, base_offset, &mut out[start..]) {
        out.truncate(start);
        return Err(err);
    }
    Ok(out_len)
}

/// Encodes `input` into canonical RFC-4648 padded standard `base64` onto `out`.
pub fn encode_base64(input: &[u8], out: &mut Vec<u8>) -> usize {
    let quads = input.len().div_ceil(3);
    let written = quads.saturating_mul(4);
    out.reserve(written);
    let mut i = 0usize;
    while i + 3 <= input.len() {
        let n =
            (u32::from(input[i]) << 16) | (u32::from(input[i + 1]) << 8) | u32::from(input[i + 2]);
        out.push(B64_ALPHABET[((n >> 18) & 0x3f) as usize]);
        out.push(B64_ALPHABET[((n >> 12) & 0x3f) as usize]);
        out.push(B64_ALPHABET[((n >> 6) & 0x3f) as usize]);
        out.push(B64_ALPHABET[(n & 0x3f) as usize]);
        i += 3;
    }
    match input.len() - i {
        1 => {
            let n = u32::from(input[i]) << 16;
            out.push(B64_ALPHABET[((n >> 18) & 0x3f) as usize]);
            out.push(B64_ALPHABET[((n >> 12) & 0x3f) as usize]);
            out.push(b'=');
            out.push(b'=');
        }
        2 => {
            let n = (u32::from(input[i]) << 16) | (u32::from(input[i + 1]) << 8);
            out.push(B64_ALPHABET[((n >> 18) & 0x3f) as usize]);
            out.push(B64_ALPHABET[((n >> 12) & 0x3f) as usize]);
            out.push(B64_ALPHABET[((n >> 6) & 0x3f) as usize]);
            out.push(b'=');
        }
        _ => {}
    }
    written
}

/// Decodes strict canonical RFC-4648 `base64` into pre-allocated `dst` with zero heap allocation.
pub fn decode_base64_into(
    input: &[u8],
    base_offset: u64,
    dst: &mut [u8],
) -> Result<usize, BinCodecError> {
    if !input.len().is_multiple_of(4) {
        let tail = input.len() % 4;
        return Err(BinCodecError::Truncated {
            at: base_offset.saturating_add((input.len() - tail) as u64),
            layer: "base64",
            need: 4,
            have: tail,
        });
    }
    let mut written = 0usize;
    let mut saw_padding = false;
    let mut pos = 0usize;
    while pos < input.len() {
        let q_base = base_offset.saturating_add(pos as u64);
        if saw_padding {
            return Err(BinCodecError::BadEncoding {
                at: q_base,
                layer: "base64",
                why: "trailing data after base64 padding",
            });
        }
        let mut buf = [0u8; 3];
        let (n, padded) = decode_b64_quantum(
            [input[pos], input[pos + 1], input[pos + 2], input[pos + 3]],
            q_base,
            &mut buf,
        )?;
        if written + n > dst.len() {
            return Err(BinCodecError::InvalidConfig {
                layer: "base64",
                why: "destination slice too small for decoded base64 bytes",
            });
        }
        dst[written..written + n].copy_from_slice(&buf[..n]);
        written += n;
        saw_padding = padded;
        pos += 4;
    }
    Ok(written)
}

/// Decodes strict canonical RFC-4648 `base64` into `out`, validating optional [`RtHeap`] budget.
pub fn decode_base64(
    input: &[u8],
    base_offset: u64,
    heap: Option<&RtHeap>,
    out: &mut Vec<u8>,
) -> Result<usize, BinCodecError> {
    if !input.len().is_multiple_of(4) {
        let tail = input.len() % 4;
        return Err(BinCodecError::Truncated {
            at: base_offset.saturating_add((input.len() - tail) as u64),
            layer: "base64",
            need: 4,
            have: tail,
        });
    }
    let max_out = (input.len() / 4).saturating_mul(3);
    check_and_reserve(heap, out, max_out, base_offset, "base64")?;
    let start = out.len();
    out.resize(start + max_out, 0);
    match decode_base64_into(input, base_offset, &mut out[start..]) {
        Ok(written) => {
            out.truncate(start + written);
            Ok(written)
        }
        Err(err) => {
            out.truncate(start);
            Err(err)
        }
    }
}

/// Chunk-invariant streaming decoder for strict canonical lowercase `hex`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HexDecoder {
    pending: Option<(u8, u64)>,
    consumed: u64,
    failed: bool,
}

impl HexDecoder {
    /// Creates a streaming hex decoder starting at `base_offset`.
    #[must_use]
    pub const fn new(base_offset: u64) -> Self {
        Self {
            pending: None,
            consumed: base_offset,
            failed: false,
        }
    }

    /// Feeds one arbitrary byte chunk, appending decoded bytes into `out`.
    pub fn push_chunk(
        &mut self,
        chunk: &[u8],
        heap: Option<&RtHeap>,
        out: &mut Vec<u8>,
    ) -> Result<(), BinCodecError> {
        if self.failed {
            return Err(BinCodecError::BadEncoding {
                at: self.consumed,
                layer: "hex",
                why: "decoder latched after prior error",
            });
        }
        let max_bytes = (chunk.len() + usize::from(self.pending.is_some())) / 2;
        if let Err(err) = check_and_reserve(heap, out, max_bytes, self.consumed, "hex") {
            self.failed = true;
            return Err(err);
        }
        for &b in chunk {
            let at = self.consumed;
            self.consumed = self.consumed.saturating_add(1);
            let nib = match decode_hex_nibble(b, at) {
                Ok(v) => v,
                Err(err) => {
                    self.failed = true;
                    return Err(err);
                }
            };
            if let Some((hi, _)) = self.pending.take() {
                out.push((hi << 4) | nib);
            } else {
                self.pending = Some((nib, at));
            }
        }
        Ok(())
    }

    /// Finalizes the hex stream, failing closed on an odd trailing nibble.
    pub fn finish(&mut self) -> Result<(), BinCodecError> {
        if self.failed {
            return Err(BinCodecError::BadEncoding {
                at: self.consumed,
                layer: "hex",
                why: "decoder latched after prior error",
            });
        }
        if let Some((_, at)) = self.pending.take() {
            self.failed = true;
            return Err(BinCodecError::Truncated {
                at,
                layer: "hex",
                need: 2,
                have: 1,
            });
        }
        Ok(())
    }
}

/// Chunk-invariant streaming decoder for strict canonical RFC-4648 `base64`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Base64Decoder {
    quad: [u8; 4],
    quad_len: usize,
    quad_start: u64,
    consumed: u64,
    saw_padding: bool,
    failed: bool,
}

impl Base64Decoder {
    /// Creates a streaming base64 decoder starting at `base_offset`.
    #[must_use]
    pub const fn new(base_offset: u64) -> Self {
        Self {
            quad: [0u8; 4],
            quad_len: 0,
            quad_start: base_offset,
            consumed: base_offset,
            saw_padding: false,
            failed: false,
        }
    }

    /// Feeds one arbitrary byte chunk, appending decoded bytes into `out`.
    pub fn push_chunk(
        &mut self,
        chunk: &[u8],
        heap: Option<&RtHeap>,
        out: &mut Vec<u8>,
    ) -> Result<(), BinCodecError> {
        if self.failed {
            return Err(BinCodecError::BadEncoding {
                at: self.consumed,
                layer: "base64",
                why: "decoder latched after prior error",
            });
        }
        let max_bytes = ((self.quad_len + chunk.len()) / 4).saturating_mul(3);
        if let Err(err) = check_and_reserve(heap, out, max_bytes, self.consumed, "base64") {
            self.failed = true;
            return Err(err);
        }
        for &b in chunk {
            let at = self.consumed;
            if self.saw_padding {
                self.failed = true;
                return Err(BinCodecError::BadEncoding {
                    at,
                    layer: "base64",
                    why: "trailing data after base64 padding",
                });
            }
            if self.quad_len == 0 {
                self.quad_start = at;
            }
            self.quad[self.quad_len] = b;
            self.quad_len += 1;
            self.consumed = self.consumed.saturating_add(1);
            if self.quad_len == 4 {
                let mut tmp = [0u8; 3];
                match decode_b64_quantum(self.quad, self.quad_start, &mut tmp) {
                    Ok((n, padded)) => {
                        out.extend_from_slice(&tmp[..n]);
                        self.saw_padding = padded;
                        self.quad_len = 0;
                    }
                    Err(err) => {
                        self.failed = true;
                        return Err(err);
                    }
                }
            }
        }
        Ok(())
    }

    /// Finalizes the base64 stream, failing closed on trailing incomplete quantum bytes.
    pub fn finish(&mut self) -> Result<(), BinCodecError> {
        if self.failed {
            return Err(BinCodecError::BadEncoding {
                at: self.consumed,
                layer: "base64",
                why: "decoder latched after prior error",
            });
        }
        if self.quad_len > 0 {
            self.failed = true;
            return Err(BinCodecError::Truncated {
                at: self.quad_start,
                layer: "base64",
                need: 4,
                have: self.quad_len,
            });
        }
        Ok(())
    }
}

fn decode_hex_nibble(b: u8, at: u64) -> Result<u8, BinCodecError> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Err(BinCodecError::BadEncoding {
            at,
            layer: "hex",
            why: "non-canonical uppercase hex digit",
        }),
        _ => Err(BinCodecError::BadEncoding {
            at,
            layer: "hex",
            why: "invalid hexadecimal byte",
        }),
    }
}

fn decode_b64_val(b: u8, at: u64) -> Result<u8, BinCodecError> {
    match b {
        b'A'..=b'Z' => Ok(b - b'A'),
        b'a'..=b'z' => Ok(b - b'a' + 26),
        b'0'..=b'9' => Ok(b - b'0' + 52),
        b'+' => Ok(62),
        b'/' => Ok(63),
        _ => Err(BinCodecError::BadEncoding {
            at,
            layer: "base64",
            why: "invalid base64 alphabet byte",
        }),
    }
}

fn decode_b64_quantum(
    q: [u8; 4],
    q_base: u64,
    out: &mut [u8; 3],
) -> Result<(usize, bool), BinCodecError> {
    let v0 = decode_b64_val(q[0], q_base)?;
    let v1 = decode_b64_val(q[1], q_base.saturating_add(1))?;
    if q[2] == b'=' {
        if q[3] != b'=' {
            return Err(BinCodecError::BadEncoding {
                at: q_base.saturating_add(3),
                layer: "base64",
                why: "invalid base64 padding sequence",
            });
        }
        if (v1 & 0x0f) != 0 {
            return Err(BinCodecError::BadEncoding {
                at: q_base.saturating_add(1),
                layer: "base64",
                why: "non-canonical base64 trailing bits",
            });
        }
        out[0] = (v0 << 2) | (v1 >> 4);
        return Ok((1, true));
    }
    let v2 = decode_b64_val(q[2], q_base.saturating_add(2))?;
    if q[3] == b'=' {
        if (v2 & 0x03) != 0 {
            return Err(BinCodecError::BadEncoding {
                at: q_base.saturating_add(2),
                layer: "base64",
                why: "non-canonical base64 trailing bits",
            });
        }
        out[0] = (v0 << 2) | (v1 >> 4);
        out[1] = (v1 << 4) | (v2 >> 2);
        return Ok((2, true));
    }
    let v3 = decode_b64_val(q[3], q_base.saturating_add(3))?;
    out[0] = (v0 << 2) | (v1 >> 4);
    out[1] = (v1 << 4) | (v2 >> 2);
    out[2] = (v2 << 6) | v3;
    Ok((3, false))
}
