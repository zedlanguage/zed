//! Safe-Rust lossless binary codecs (`R5-01b/bin-codecs`, `design/03-03 §§3.7-3.8`):
//! - Endian-pinned fixed-width integers (`u8`..`u64`, `i8`..`i64`) and IEEE-754
//!   floats (`f32`/`f64` with canonical quiet-NaN policy),
//! - Canonical minimal-length varints (`uleb128` and zigzag `sleb128`),
//! - Bounded zero-copy & chunk-invariant streaming framing codecs (`fixedSize`,
//!   `lengthPrefixed`, `delimited`),
//! - Strict canonical lowercase `hex` and RFC-4648 `base64` codecs.
//!
//! Every decode failure carries an exact `at: u64` base byte offset in `B`,
//! composable across layered `then` stacks via [`BinCodecError::rebase`].

#![forbid(unsafe_code)]

pub mod frame;
pub mod frame_stream;
pub mod scalar;
pub mod text_enc;
pub mod varint;

use std::fmt;

use crate::heap::RtHeap;
use crate::word::{Word, builtin_atom};

pub use frame::{
    FrameSlice, HeapFrameSlice, decode_delimited_slice, decode_fixed_size_heap,
    decode_fixed_size_slice, decode_length_prefixed_heap, decode_length_prefixed_slice,
    encode_delimited, encode_fixed_size, encode_length_prefixed,
};
pub use frame_stream::{DelimitedDecoder, FixedSizeDecoder, LengthPrefixedDecoder, OwnedFrame};
pub use scalar::{
    CANON_F32_NAN_BITS, canonicalize_f32, canonicalize_f64, decode_f32, decode_f32_canonical,
    decode_f64, decode_f64_canonical, decode_f64_word, decode_i8, decode_i16, decode_i32,
    decode_i64, decode_u8, decode_u16, decode_u32, decode_u64, encode_f32, encode_f64, encode_i8,
    encode_i16, encode_i32, encode_i64, encode_u8, encode_u16, encode_u32, encode_u64,
};
pub use text_enc::{
    Base64Decoder, HexDecoder, decode_base64, decode_base64_into, decode_hex, decode_hex_into,
    encode_base64, encode_hex,
};
pub use varint::{
    MAX_VARINT_BYTES, VarintDecoder, decode_sleb128, decode_uleb128, encode_sleb128,
    encode_uleb128, encode_uleb128_buf, zigzag_decode, zigzag_encode,
};

/// Mandatory explicit byte order for multi-byte binary codecs (`design/03-03 §3.8`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Endian {
    /// Big-endian (network byte order, most-significant byte first).
    Big,
    /// Little-endian (least-significant byte first).
    Little,
}

/// Supported byte widths for `lengthPrefixed(width:, endian:)` headers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LengthWidth {
    /// 1-byte unsigned length header (`0..=255`).
    W1 = 1,
    /// 2-byte unsigned length header (`0..=65_535`).
    W2 = 2,
    /// 4-byte unsigned length header (`0..=u32::MAX`).
    W4 = 4,
    /// 8-byte unsigned length header (`0..=u64::MAX`).
    W8 = 8,
}

impl LengthWidth {
    /// Header width in bytes (`1`, `2`, `4`, or `8`).
    #[must_use]
    pub const fn byte_len(self) -> usize {
        self as usize
    }

    /// Maximum payload length representable by this header width.
    #[must_use]
    pub const fn max_len(self) -> u64 {
        match self {
            Self::W1 => u8::MAX as u64,
            Self::W2 => u16::MAX as u64,
            Self::W4 => u32::MAX as u64,
            Self::W8 => u64::MAX,
        }
    }
}

/// Structured binary codec error carrying exact base byte offsets in `B`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinCodecError {
    /// Malformed or non-canonical byte sequence (`#badEncoding(at:, layer:, why:)`).
    BadEncoding {
        /// Exact offending byte offset in base byte stream `B`.
        at: u64,
        /// Codec layer emitting the failure.
        layer: &'static str,
        /// Human-readable canonical failure reason.
        why: &'static str,
    },
    /// Input ended before completing an item or frame (`#badEncoding`).
    Truncated {
        /// Exact byte offset in `B` where more bytes were required.
        at: u64,
        /// Codec layer emitting the failure.
        layer: &'static str,
        /// Minimum bytes required to complete the read.
        need: usize,
        /// Bytes actually available.
        have: usize,
    },
    /// Declared or accumulated frame length exceeded the configured maximum (`#badEncoding`).
    FrameTooLarge {
        /// Exact byte offset in `B` of the offending frame/header start.
        at: u64,
        /// Codec layer emitting the failure.
        layer: &'static str,
        /// Observed or declared payload length.
        len: u64,
        /// Maximum permitted payload length.
        max: u64,
    },
    /// Required allocation exceeded the runtime heap budget (`#allocFailed`).
    BudgetExceeded {
        /// Exact byte offset in `B` of the bounded allocation check.
        at: u64,
        /// Codec layer emitting the failure.
        layer: &'static str,
        /// Requested allocation size in bytes.
        requested: usize,
    },
    /// Invalid codec configuration (e.g. `fixedSize(0)` or payload width mismatch).
    InvalidConfig {
        /// Codec layer rejecting the configuration.
        layer: &'static str,
        /// Configuration error explanation.
        why: &'static str,
    },
}

impl BinCodecError {
    /// Returns the base byte offset `at` carried by this error (`0` for `InvalidConfig`).
    #[must_use]
    pub const fn base_offset(self) -> u64 {
        match self {
            Self::BadEncoding { at, .. }
            | Self::Truncated { at, .. }
            | Self::FrameTooLarge { at, .. }
            | Self::BudgetExceeded { at, .. } => at,
            Self::InvalidConfig { .. } => 0,
        }
    }

    /// Returns the codec layer name that emitted this error.
    #[must_use]
    pub const fn layer(self) -> &'static str {
        match self {
            Self::BadEncoding { layer, .. }
            | Self::Truncated { layer, .. }
            | Self::FrameTooLarge { layer, .. }
            | Self::BudgetExceeded { layer, .. }
            | Self::InvalidConfig { layer, .. } => layer,
        }
    }

    /// Rebases this error's offset by `outer_base` for stacked `then` composition.
    #[must_use]
    pub const fn rebase(self, outer_base: u64) -> Self {
        match self {
            Self::BadEncoding { at, layer, why } => Self::BadEncoding {
                at: outer_base.saturating_add(at),
                layer,
                why,
            },
            Self::Truncated {
                at,
                layer,
                need,
                have,
            } => Self::Truncated {
                at: outer_base.saturating_add(at),
                layer,
                need,
                have,
            },
            Self::FrameTooLarge {
                at,
                layer,
                len,
                max,
            } => Self::FrameTooLarge {
                at: outer_base.saturating_add(at),
                layer,
                len,
                max,
            },
            Self::BudgetExceeded {
                at,
                layer,
                requested,
            } => Self::BudgetExceeded {
                at: outer_base.saturating_add(at),
                layer,
                requested,
            },
            Self::InvalidConfig { layer, why } => Self::InvalidConfig { layer, why },
        }
    }

    /// Maps this error to its canonical runtime failure atom [`Word`].
    ///
    /// Callers supply the codec-specific malformed-input atom (`bad_encoding_atom`,
    /// e.g. `#badEncoding`) so wire/frame errors are never conflated with
    /// `builtin_atom::CONTRACT_MISMATCH`.
    #[must_use]
    pub const fn to_atom_word(self, bad_encoding_atom: u32) -> Word {
        match self {
            Self::BudgetExceeded { .. } => Word::atom(builtin_atom::ALLOC_FAILED),
            Self::InvalidConfig { .. } => Word::atom(builtin_atom::INVALID_LIMIT),
            Self::FrameTooLarge { .. } => Word::atom(builtin_atom::IO_TOO_LARGE),
            Self::BadEncoding { .. } | Self::Truncated { .. } => Word::atom(bad_encoding_atom),
        }
    }
}

impl fmt::Display for BinCodecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BadEncoding { at, layer, why } => {
                write!(f, "bad encoding at byte {at} in `{layer}`: {why}")
            }
            Self::Truncated {
                at,
                layer,
                need,
                have,
            } => write!(
                f,
                "truncated input at byte {at} in `{layer}`: need {need} bytes, have {have}"
            ),
            Self::FrameTooLarge {
                at,
                layer,
                len,
                max,
            } => write!(
                f,
                "frame too large at byte {at} in `{layer}`: len {len} exceeds max {max}"
            ),
            Self::BudgetExceeded {
                at,
                layer,
                requested,
            } => write!(
                f,
                "heap budget exceeded at byte {at} in `{layer}` requesting {requested} bytes"
            ),
            Self::InvalidConfig { layer, why } => {
                write!(f, "invalid config in `{layer}`: {why}")
            }
        }
    }
}

impl std::error::Error for BinCodecError {}

/// Zero-allocation byte-slice cursor preserving exact base byte offsets in `B`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BinCursor<'a> {
    buf: &'a [u8],
    pos: usize,
    base_offset: u64,
}

impl<'a> BinCursor<'a> {
    /// Creates a cursor starting at base offset `0`.
    #[must_use]
    pub const fn new(buf: &'a [u8]) -> Self {
        Self {
            buf,
            pos: 0,
            base_offset: 0,
        }
    }

    /// Creates a cursor starting at explicit `base_offset` inside outer byte stream `B`.
    #[must_use]
    pub const fn with_base_offset(buf: &'a [u8], base_offset: u64) -> Self {
        Self {
            buf,
            pos: 0,
            base_offset,
        }
    }

    /// Current absolute byte offset in the base byte stream `B`.
    #[must_use]
    pub const fn base_pos(&self) -> u64 {
        self.base_offset.saturating_add(self.pos as u64)
    }

    /// Remaining unread bytes in this cursor.
    #[must_use]
    pub fn remaining(&self) -> &'a [u8] {
        self.buf.get(self.pos..).unwrap_or(&[])
    }

    /// Returns `true` when zero unread bytes remain.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.pos >= self.buf.len()
    }

    #[cold]
    #[inline(never)]
    fn truncated_err(&self, layer: &'static str, need: usize) -> BinCodecError {
        BinCodecError::Truncated {
            at: self.base_pos(),
            layer,
            need,
            have: self.buf.len().saturating_sub(self.pos),
        }
    }

    /// Reads exactly `n` bytes as a zero-copy borrowed slice, advancing the cursor.
    #[inline(always)]
    pub fn read_exact(&mut self, n: usize, layer: &'static str) -> Result<&'a [u8], BinCodecError> {
        let Some(slice) = self.buf.get(self.pos..).and_then(|rest| rest.get(..n)) else {
            return Err(self.truncated_err(layer, n));
        };
        self.pos += n;
        Ok(slice)
    }

    /// Reads exactly `N` bytes as a fixed-size array with a single bounds check.
    #[inline(always)]
    pub(crate) fn read_array<const N: usize>(
        &mut self,
        layer: &'static str,
    ) -> Result<[u8; N], BinCodecError> {
        let Some((head, _)) = self
            .buf
            .get(self.pos..)
            .and_then(|rest| rest.split_first_chunk::<N>())
        else {
            return Err(self.truncated_err(layer, N));
        };
        self.pos += N;
        Ok(*head)
    }

    /// Reads one byte, advancing the cursor.
    #[inline(always)]
    pub fn read_u8(&mut self, layer: &'static str) -> Result<u8, BinCodecError> {
        let Some(&b) = self.buf.get(self.pos) else {
            return Err(self.truncated_err(layer, 1));
        };
        self.pos += 1;
        Ok(b)
    }

    /// Slices a child [`BinCursor`] of `len` bytes carrying its exact `base_offset` in `B`.
    pub fn sub_cursor(
        &mut self,
        len: usize,
        layer: &'static str,
    ) -> Result<BinCursor<'a>, BinCodecError> {
        let child_base = self.base_pos();
        let slice = self.read_exact(len, layer)?;
        Ok(BinCursor::with_base_offset(slice, child_base))
    }
}

/// Checks optional [`RtHeap`] memory budget and `Vec::try_reserve` before allocating.
pub(crate) fn check_and_reserve(
    heap: Option<&RtHeap>,
    out: &mut Vec<u8>,
    additional: usize,
    at: u64,
    layer: &'static str,
) -> Result<(), BinCodecError> {
    if let Some(h) = heap
        && h.check_budget(additional).is_err()
    {
        return Err(BinCodecError::BudgetExceeded {
            at,
            layer,
            requested: additional,
        });
    }
    if out.try_reserve(additional).is_err() {
        return Err(BinCodecError::BudgetExceeded {
            at,
            layer,
            requested: additional,
        });
    }
    Ok(())
}
