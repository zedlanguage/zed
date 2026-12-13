//! Zero-allocation inline `SmallString` (`tag::SMALL_STR = 6`) and `SmallBytes`
//! (`tag::SMALL_BYTES = 7`) encoding inside Zed's 16-byte [`Word`].
//!
//! Layout (`0..=14` bytes):
//! - `Word::tag` byte 0: discriminant (`6` = `SMALL_STR`, `7` = `SMALL_BYTES`)
//! - `Word::tag` byte 1: active byte length (`0..=14`)
//! - `Word::tag` bytes 2..8: inline bytes `0..6` (zero-padded beyond `len`)
//! - `Word::payload` bytes 0..8: inline bytes `6..14` (zero-padded beyond `len`)

use crate::word::{SMALL_INLINE_CAP, Word, tag};

impl Word {
    /// Packs `0..=14` bytes with inline scalar tag byte `kind` (`tag::SMALL_STR` or `tag::SMALL_BYTES`).
    #[must_use]
    pub(crate) const fn pack_small_inline(kind: u64, bytes: &[u8]) -> Option<Self> {
        if bytes.len() > SMALL_INLINE_CAP {
            return None;
        }
        let mut tb = [0u8; 8];
        let mut pb = [0u8; 8];
        tb[0] = kind as u8;
        tb[1] = bytes.len() as u8;
        let mut i = 0usize;
        while i < bytes.len() {
            if i < 6 {
                tb[2 + i] = bytes[i];
            } else {
                pb[i - 6] = bytes[i];
            }
            i += 1;
        }
        Some(Self {
            tag: u64::from_le_bytes(tb),
            payload: u64::from_le_bytes(pb),
        })
    }

    /// Zero-masks unused trailing byte slots of an inline small-string / small-bytes word.
    #[must_use]
    pub(crate) const fn canonicalize_small_inline(
        raw_tag: u64,
        raw_payload: u64,
        len: usize,
    ) -> Self {
        let tb_in = raw_tag.to_le_bytes();
        let pb_in = raw_payload.to_le_bytes();
        let mut tb = [0u8; 8];
        let mut pb = [0u8; 8];
        tb[0] = tb_in[0];
        tb[1] = len as u8;
        let mut i = 0usize;
        while i < len {
            if i < 6 {
                tb[2 + i] = tb_in[2 + i];
            } else {
                pb[i - 6] = pb_in[i - 6];
            }
            i += 1;
        }
        Self {
            tag: u64::from_le_bytes(tb),
            payload: u64::from_le_bytes(pb),
        }
    }

    /// Constructs an inline `SmallString` [`Word`] when `text.len() <= SMALL_INLINE_CAP` (`14`).
    #[must_use]
    pub const fn small_str(text: &str) -> Option<Self> {
        Self::pack_small_inline(tag::SMALL_STR, text.as_bytes())
    }

    /// Constructs an inline `SmallString` [`Word`] from validated UTF-8 bytes (`len <= 14`).
    #[must_use]
    pub fn small_str_from_utf8(bytes: &[u8]) -> Option<Self> {
        let text = std::str::from_utf8(bytes).ok()?;
        Self::small_str(text)
    }

    /// Constructs an inline `SmallBytes` [`Word`] when `bytes.len() <= SMALL_INLINE_CAP` (`14`).
    #[must_use]
    pub const fn small_bytes(bytes: &[u8]) -> Option<Self> {
        Self::pack_small_inline(tag::SMALL_BYTES, bytes)
    }

    /// Returns `true` if this word is an inline `SmallString` (`0..=14` UTF-8 bytes).
    #[inline]
    #[must_use]
    pub const fn is_small_str(self) -> bool {
        (self.tag & 0xFF) == tag::SMALL_STR && ((self.tag >> 8) & 0xFF) <= SMALL_INLINE_CAP as u64
    }

    /// Returns `true` if this word is an inline `SmallBytes` (`0..=14` bytes).
    #[inline]
    #[must_use]
    pub const fn is_small_bytes(self) -> bool {
        (self.tag & 0xFF) == tag::SMALL_BYTES && ((self.tag >> 8) & 0xFF) <= SMALL_INLINE_CAP as u64
    }

    /// Returns `true` if this word is a valid non-heap immediate scalar
    /// (`Unit`, `Bool`, `Int`, `F64`, bare `Atom`, `SmallString`, or `SmallBytes`).
    #[inline]
    #[must_use]
    pub const fn is_valid_scalar(self) -> bool {
        matches!(
            self.tag,
            tag::UNIT | tag::BOOL | tag::INT | tag::F64 | tag::ATOM
        ) || self.is_small_str()
            || self.is_small_bytes()
    }

    /// Returns the inline byte length (`0..=14`) of a `SmallString` or `SmallBytes` word.
    #[inline]
    #[must_use]
    pub const fn small_len(self) -> usize {
        ((self.tag >> 8) & 0xFF) as usize
    }

    /// Returns the inline byte at `idx` for a `SmallString` or `SmallBytes` word.
    #[inline]
    #[must_use]
    pub const fn small_byte_at(self, idx: usize) -> Option<u8> {
        if !(self.is_small_str() || self.is_small_bytes()) {
            return None;
        }
        let len = self.small_len();
        if idx >= len {
            return None;
        }
        if idx < 6 {
            Some(((self.tag >> ((idx + 2) * 8)) & 0xFF) as u8)
        } else {
            Some(((self.payload >> ((idx - 6) * 8)) & 0xFF) as u8)
        }
    }

    /// Unpacks the inline byte buffer `[u8; 14]` and active byte length (`0..=14`)
    /// from a `SmallString` or `SmallBytes` word with zero heap allocation.
    #[inline]
    #[must_use]
    pub const fn unpack_small_bytes(self) -> ([u8; SMALL_INLINE_CAP], usize) {
        let tb = self.tag.to_le_bytes();
        let pb = self.payload.to_le_bytes();
        let len = if (tb[1] as usize) <= SMALL_INLINE_CAP {
            tb[1] as usize
        } else {
            0
        };
        (
            [
                tb[2], tb[3], tb[4], tb[5], tb[6], tb[7], pb[0], pb[1], pb[2], pb[3], pb[4], pb[5],
                pb[6], pb[7],
            ],
            len,
        )
    }
}
