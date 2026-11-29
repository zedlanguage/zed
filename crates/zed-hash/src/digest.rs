//! 256-bit cryptographic digest representation with hex formatting and parsing.

use std::fmt;
use std::str::FromStr;

use crate::error::DigestParseError;

/// 256-bit BLAKE3 content digest for sources, ASTs, types, values, ZIR, and certificates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Digest(pub [u8; 32]);

/// Backwards-compatible alias for [`Digest`] used in content-addressing APIs.
pub type ContentAddress = Digest;

const HEX_DIGITS: &[u8; 16] = b"0123456789abcdef";

impl Digest {
    /// Byte length of a digest (`32`).
    pub const LEN: usize = 32;

    /// Hexadecimal character length of a formatted digest (`64`).
    pub const HEX_LEN: usize = 64;

    /// All-zero sentinel digest.
    pub const ZERO: Self = Self([0u8; 32]);

    /// Constructs a digest directly from 32 raw bytes.
    #[must_use]
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// Returns a reference to the underlying 32 bytes.
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Consumes the digest and returns the underlying 32 bytes.
    #[must_use]
    pub const fn into_bytes(self) -> [u8; 32] {
        self.0
    }

    /// Formats the digest as a lowercase 64-character hexadecimal string.
    #[must_use]
    pub fn to_hex(&self) -> String {
        let mut out = String::with_capacity(Self::HEX_LEN);
        for &byte in &self.0 {
            out.push(HEX_DIGITS[usize::from(byte >> 4)] as char);
            out.push(HEX_DIGITS[usize::from(byte & 0x0f)] as char);
        }
        out
    }

    /// Formats the first 8 bytes as a lowercase 16-character hexadecimal prefix.
    #[must_use]
    pub fn to_short_hex(&self) -> String {
        let mut out = String::with_capacity(16);
        for &byte in &self.0[..8] {
            out.push(HEX_DIGITS[usize::from(byte >> 4)] as char);
            out.push(HEX_DIGITS[usize::from(byte & 0x0f)] as char);
        }
        out
    }

    /// Parses a 64-character ASCII hexadecimal string (lowercase or uppercase).
    pub fn from_hex(hex: &str) -> Result<Self, DigestParseError> {
        let raw = hex.as_bytes();
        if raw.len() != Self::HEX_LEN {
            return Err(DigestParseError::InvalidLength { actual: raw.len() });
        }
        let mut bytes = [0u8; 32];
        for (i, slot) in bytes.iter_mut().enumerate() {
            let hi_idx = i * 2;
            let lo_idx = hi_idx + 1;
            let hi = decode_nibble(raw[hi_idx], hi_idx)?;
            let lo = decode_nibble(raw[lo_idx], lo_idx)?;
            *slot = (hi << 4) | lo;
        }
        Ok(Self(bytes))
    }
}

fn decode_nibble(byte: u8, index: usize) -> Result<u8, DigestParseError> {
    match byte {
        b'0'..=b'9' => Ok(byte - b'0'),
        b'a'..=b'f' => Ok(byte - b'a' + 10),
        b'A'..=b'F' => Ok(byte - b'A' + 10),
        _ => Err(DigestParseError::InvalidHexByte { index, byte }),
    }
}

impl fmt::Display for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut buf = [0u8; Self::HEX_LEN];
        for (i, &byte) in self.0.iter().enumerate() {
            buf[i * 2] = HEX_DIGITS[usize::from(byte >> 4)];
            buf[i * 2 + 1] = HEX_DIGITS[usize::from(byte & 0x0f)];
        }
        let text = std::str::from_utf8(&buf).unwrap_or("");
        f.write_str(text)
    }
}

impl FromStr for Digest {
    type Err = DigestParseError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::from_hex(s)
    }
}

impl From<[u8; 32]> for Digest {
    fn from(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }
}

impl From<Digest> for [u8; 32] {
    fn from(digest: Digest) -> Self {
        digest.0
    }
}

impl AsRef<[u8]> for Digest {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hex_roundtrip_lowercase_and_uppercase() {
        let mut raw = [0u8; 32];
        for (i, slot) in raw.iter_mut().enumerate() {
            *slot = (i as u8).wrapping_mul(7).wrapping_add(0x0a);
        }
        let digest = Digest::from_bytes(raw);
        let hex = digest.to_hex();
        assert_eq!(hex.len(), Digest::HEX_LEN);
        assert_eq!(digest.to_string(), hex);
        assert_eq!(digest.to_short_hex(), &hex[..16]);
        assert_eq!(Digest::from_hex(&hex), Ok(digest));
        assert_eq!(Digest::from_hex(&hex.to_uppercase()), Ok(digest));
        assert_eq!(hex.parse::<Digest>(), Ok(digest));

        let roundtrip_bytes: [u8; 32] = digest.into();
        assert_eq!(roundtrip_bytes, raw);
        assert_eq!(Digest::from(raw), digest);
        assert_eq!(digest.as_bytes(), &raw);
        assert_eq!(digest.into_bytes(), raw);
        assert_eq!(digest.as_ref(), &raw[..]);
        assert_eq!(Digest::ZERO.to_hex(), "0".repeat(64));
    }

    #[test]
    fn from_hex_rejects_bad_length_and_bad_bytes() {
        assert_eq!(
            Digest::from_hex("abcd"),
            Err(DigestParseError::InvalidLength { actual: 4 })
        );
        assert_eq!(
            Digest::from_hex(&"0".repeat(65)),
            Err(DigestParseError::InvalidLength { actual: 65 })
        );

        let mut bad_hi = "a".repeat(64);
        bad_hi.replace_range(10..11, "z");
        assert_eq!(
            Digest::from_hex(&bad_hi),
            Err(DigestParseError::InvalidHexByte {
                index: 10,
                byte: b'z',
            })
        );

        let mut bad_lo = "F".repeat(64);
        bad_lo.replace_range(11..12, "/");
        assert_eq!(
            Digest::from_hex(&bad_lo),
            Err(DigestParseError::InvalidHexByte {
                index: 11,
                byte: b'/',
            })
        );
    }
}
