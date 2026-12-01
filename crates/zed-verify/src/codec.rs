//! Canonical deterministic binary primitives: minimal LEB128 varints, minimal
//! two's-complement exact integers, raw digests, and anti-OOM bounded counts.
//!
//! Every decoder accepts exactly one byte string per value (canonical form),
//! so `encode(decode(bytes)) == bytes` for every accepted input.

use num_bigint::BigInt;
use zed_hash::Digest;
use zed_num::Int;

use crate::cert_error::CertError;

/// Append-only canonical encoder.
#[derive(Debug, Default)]
pub(crate) struct Writer {
    buf: Vec<u8>,
}

impl Writer {
    pub(crate) fn into_bytes(self) -> Vec<u8> {
        self.buf
    }

    pub(crate) fn raw(&mut self, bytes: &[u8]) {
        self.buf.extend_from_slice(bytes);
    }

    pub(crate) fn tag(&mut self, tag: u8) {
        self.buf.push(tag);
    }

    pub(crate) fn uvarint(&mut self, mut value: u64) {
        loop {
            let low = (value & 0x7f) as u8;
            value >>= 7;
            if value == 0 {
                self.buf.push(low);
                return;
            }
            self.buf.push(low | 0x80);
        }
    }

    pub(crate) fn u32v(&mut self, value: u32) {
        self.uvarint(u64::from(value));
    }

    pub(crate) fn count(&mut self, len: usize) {
        self.uvarint(len as u64);
    }

    pub(crate) fn digest(&mut self, digest: &Digest) {
        self.buf.extend_from_slice(digest.as_bytes());
    }

    /// Writes `value` as a length-prefixed minimal little-endian two's
    /// complement byte string (zero is the empty string).
    pub(crate) fn int(&mut self, value: &Int) {
        let mut bytes = match value.as_small() {
            Some(small) => small.to_le_bytes().to_vec(),
            None => value.to_bigint().to_signed_bytes_le(),
        };
        while is_redundant_top(&bytes) {
            bytes.pop();
        }
        self.count(bytes.len());
        self.buf.extend_from_slice(&bytes);
    }
}

/// Returns `true` when the most significant byte of `bytes` only repeats the
/// sign bit of the byte below it (or encodes a lone zero).
fn is_redundant_top(bytes: &[u8]) -> bool {
    match bytes {
        [] => false,
        [only] => *only == 0,
        [.., below, top] => {
            let below_negative = below & 0x80 != 0;
            (*top == 0x00 && !below_negative) || (*top == 0xff && below_negative)
        }
    }
}

/// Bounds-checked canonical decoder over one input buffer.
#[derive(Debug)]
pub(crate) struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    pub(crate) const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    pub(crate) const fn offset(&self) -> usize {
        self.pos
    }

    const fn remaining(&self) -> usize {
        self.bytes.len() - self.pos
    }

    pub(crate) fn take(&mut self, len: usize) -> Result<&'a [u8], CertError> {
        let end = self
            .pos
            .checked_add(len)
            .filter(|&end| end <= self.bytes.len())
            .ok_or(CertError::Truncated { offset: self.pos })?;
        let out = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(out)
    }

    pub(crate) fn byte(&mut self) -> Result<u8, CertError> {
        Ok(self.take(1)?[0])
    }

    pub(crate) fn uvarint(&mut self) -> Result<u64, CertError> {
        let offset = self.pos;
        let mut value: u64 = 0;
        for shift in (0..64).step_by(7) {
            let byte = self.byte()?;
            let payload = u64::from(byte & 0x7f);
            if shift == 63 && payload > 1 {
                return Err(CertError::VarintOutOfRange { offset });
            }
            value |= payload << shift;
            if byte & 0x80 == 0 {
                if byte == 0 && shift > 0 {
                    return Err(CertError::NonCanonicalVarint { offset });
                }
                return Ok(value);
            }
        }
        Err(CertError::VarintOutOfRange { offset })
    }

    pub(crate) fn u32v(&mut self) -> Result<u32, CertError> {
        let offset = self.pos;
        u32::try_from(self.uvarint()?).map_err(|_| CertError::VarintOutOfRange { offset })
    }

    /// Reads an element count, rejecting any count whose minimum encoded size
    /// (`count * min_elem_bytes`) exceeds the remaining input so callers may
    /// safely pre-allocate `count` elements without OOM.
    pub(crate) fn count_min(&mut self, min_elem_bytes: usize) -> Result<usize, CertError> {
        let offset = self.pos;
        let declared = self.uvarint()?;
        let max_items = self.remaining() / min_elem_bytes.max(1);
        usize::try_from(declared)
            .ok()
            .filter(|&n| n <= max_items)
            .ok_or(CertError::LengthExceedsInput { offset, declared })
    }

    pub(crate) fn count(&mut self) -> Result<usize, CertError> {
        self.count_min(1)
    }

    pub(crate) fn digest(&mut self) -> Result<Digest, CertError> {
        let mut out = [0u8; 32];
        out.copy_from_slice(self.take(32)?);
        Ok(Digest::from_bytes(out))
    }

    pub(crate) fn int(&mut self) -> Result<Int, CertError> {
        let len = self.count()?;
        let offset = self.pos;
        let bytes = self.take(len)?;
        if is_redundant_top(bytes) {
            return Err(CertError::NonCanonicalInt { offset });
        }
        if bytes.len() <= 8 {
            let fill = if bytes.last().is_some_and(|b| b & 0x80 != 0) {
                0xff
            } else {
                0x00
            };
            let mut word = [fill; 8];
            word[..bytes.len()].copy_from_slice(bytes);
            return Ok(Int::from(i64::from_le_bytes(word)));
        }
        Ok(Int::from_bigint(BigInt::from_signed_bytes_le(bytes)))
    }

    pub(crate) fn finish(&self) -> Result<(), CertError> {
        if self.pos == self.bytes.len() {
            Ok(())
        } else {
            Err(CertError::TrailingBytes { offset: self.pos })
        }
    }
}
