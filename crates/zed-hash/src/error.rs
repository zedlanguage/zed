//! Typed error definitions for `zed-hash`.

use thiserror::Error;

/// Error returned when parsing a hexadecimal [`Digest`](crate::Digest).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum DigestParseError {
    /// Input did not have the exact 64 ASCII hexadecimal bytes required for a 256-bit digest.
    #[error("invalid digest hex length: expected 64 bytes, got {actual}")]
    InvalidLength {
        /// Observed input byte length.
        actual: usize,
    },
    /// Input contained a non-hexadecimal byte at `index`.
    #[error("invalid hexadecimal byte 0x{byte:02x} at offset {index}")]
    InvalidHexByte {
        /// Zero-based byte offset of the invalid character.
        index: usize,
        /// Raw byte encountered at `index`.
        byte: u8,
    },
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn error_messages_are_clear() {
        let len_err = DigestParseError::InvalidLength { actual: 10 };
        assert!(len_err.to_string().contains("expected 64 bytes, got 10"));

        let byte_err = DigestParseError::InvalidHexByte {
            index: 3,
            byte: b'g',
        };
        assert!(byte_err.to_string().contains("0x67"));
        assert!(byte_err.to_string().contains("offset 3"));
    }
}
