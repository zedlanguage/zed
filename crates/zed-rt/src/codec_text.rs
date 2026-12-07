//! Safe-Rust text codecs (`design/03-core-calculus-and-semantics/03-collections-and-remapping.md`
//! §§455–497, `R5-01b/text-codecs`): UTF-8/16/32 + `utf16Units`, zero-copy & non-blocking
//! streaming `lines`/`rawLines`/`textDelimited`, RFC-4180 `csv`, and canonical `escaped()`.
//!
//! All failures report exact base-byte offsets (`byte_offset: u64`), 1-based `line` and
//! scalar `col`, and layer tags in 100% safe Rust.

#![forbid(unsafe_code)]

use std::fmt;

use crate::heap::RtHeap;
use crate::owned::OwnedWord;
use crate::word::Word;

pub mod csv;
pub mod escape;
pub mod lines;
pub mod lines_stream;
pub mod tsv;
pub mod unicode;
pub mod unicode_stream;

pub use csv::{
    CsvConfig, CsvHeaderSchema, CsvRow, CsvStreamDecoder, decode_csv, decode_csv_with_headers,
    encode_csv, encode_csv_row, encode_csv_with_header,
};
pub use escape::{EscapedStreamDecoder, decode_escaped, encode_escaped, needs_escape};
pub use lines::{
    DelimitedTextSliceIter, LinesSliceIter, OwnedLine, RawLinesSliceIter, TextSlice,
    decode_lines_slice, decode_raw_lines_slice, decode_text_delimited_slice, encode_lines,
    encode_raw_lines, encode_text_delimited,
};
pub use lines_stream::{DelimitedTextDecoder, LinesStreamDecoder, RawLinesStreamDecoder};
pub use tsv::{
    TsvConfig, TsvMode, TsvRow, TsvStreamDecoder, decode_tsv, decode_tsv_heap,
    decode_tsv_strict_slice, decode_tsv_with_headers, encode_tsv, encode_tsv_row,
    encode_tsv_with_header, tsv_strict_fields,
};
pub use unicode::{
    decode_utf8, decode_utf16, decode_utf16_units, decode_utf32, encode_utf8, encode_utf16,
    encode_utf16_units, encode_utf32, utf8_resync_index,
};
pub use unicode_stream::{Utf8StreamDecoder, Utf16StreamDecoder, Utf32StreamDecoder};

/// Behavior when a Unicode codec encounters ill-formed code units.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InvalidMode {
    /// Reject any ill-formed sequence with [`TextCodecError::BadEncoding`] (`CanonicalCodec`).
    Strict,
    /// Replace each maximal ill-formed subpart with `U+FFFD` (`Codec`, WHATWG rule).
    Replace,
}

/// Line ending sequence emitted when encoding lines or CSV records.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NewlineMode {
    /// Unix line feed (`"\n"`).
    Lf,
    /// Carriage return + line feed (`"\r\n"`).
    Crlf,
}

impl NewlineMode {
    /// Returns the line-terminator string for this mode.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Lf => "\n",
            Self::Crlf => "\r\n",
        }
    }
}

/// Exact position in an input text/byte stream (`0`-based `byte_offset`, `1`-based `line`/`col`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TextPosition {
    /// Absolute byte offset in the base stream.
    pub byte_offset: u64,
    /// 1-based line number (incremented on `\n`, `\r\n`, and lone `\r`).
    pub line: u64,
    /// 1-based Unicode scalar column on `line`.
    pub col: u64,
}

impl TextPosition {
    /// Returns the starting position (`line = 1, col = 1`) at `base_offset`.
    #[must_use]
    pub const fn start(base_offset: u64) -> Self {
        Self {
            byte_offset: base_offset,
            line: 1,
            col: 1,
        }
    }

    /// Rebases `byte_offset` by adding `delta` (saturating on overflow).
    #[must_use]
    pub const fn rebase(self, delta: u64) -> Self {
        Self {
            byte_offset: self.byte_offset.saturating_add(delta),
            line: self.line,
            col: self.col,
        }
    }
}

/// Streaming-safe line/column/byte-offset tracker handling `\n`, `\r\n`, and lone `\r`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct PosTracker {
    byte_offset: u64,
    line: u64,
    col: u64,
    prev_cr: bool,
}

impl PosTracker {
    #[must_use]
    pub(crate) const fn new(base_offset: u64) -> Self {
        Self {
            byte_offset: base_offset,
            line: 1,
            col: 1,
            prev_cr: false,
        }
    }

    #[must_use]
    pub(crate) const fn current(&self) -> TextPosition {
        TextPosition {
            byte_offset: self.byte_offset,
            line: self.line,
            col: self.col,
        }
    }

    pub(crate) fn advance_char(&mut self, ch: char, raw_bytes: u64) {
        self.byte_offset = self.byte_offset.saturating_add(raw_bytes);
        if ch == '\r' {
            self.line = self.line.saturating_add(1);
            self.col = 1;
            self.prev_cr = true;
        } else if ch == '\n' {
            if self.prev_cr {
                self.prev_cr = false;
            } else {
                self.line = self.line.saturating_add(1);
                self.col = 1;
            }
        } else {
            self.col = self.col.saturating_add(1);
            self.prev_cr = false;
        }
    }
}

/// Failure produced by a text codec with exact base-byte offset, line, column, and layer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TextCodecError {
    /// Ill-formed Unicode byte/unit sequence or forbidden line terminator during encoding.
    BadEncoding {
        /// Exact offending stream position.
        pos: TextPosition,
        /// Codec layer name (e.g. `"utf8Text"`, `"utf16Text"`, `"lines"`).
        layer: &'static str,
        /// Static failure reason.
        why: &'static str,
    },
    /// Structural RFC-4180 CSV syntax or header-schema mismatch.
    MalformedCsv {
        /// Exact offending stream position.
        pos: TextPosition,
        /// Codec layer name (`"csv"`).
        layer: &'static str,
        /// Static failure reason.
        why: &'static str,
    },
    /// Non-canonical, unknown, or truncated escape sequence in `escaped()`.
    InvalidEscape {
        /// Exact offending stream position.
        pos: TextPosition,
        /// Codec layer name (`"escaped"`).
        layer: &'static str,
        /// Static failure reason.
        why: &'static str,
    },
    /// Allocation or line/record buffer limit exceeded before copying.
    BudgetExceeded {
        /// Position where the limit was reached.
        pos: TextPosition,
        /// Codec layer name.
        layer: &'static str,
        /// Requested byte count that exceeded the configured limit.
        requested: usize,
    },
    /// Invalid static codec configuration (e.g. equal CSV separator and quote).
    InvalidConfig {
        /// Codec layer name.
        layer: &'static str,
        /// Static failure reason.
        why: &'static str,
    },
}

impl TextCodecError {
    /// Returns the exact offending [`TextPosition`] when this error is positional.
    #[must_use]
    pub const fn pos(&self) -> Option<TextPosition> {
        match *self {
            Self::BadEncoding { pos, .. }
            | Self::MalformedCsv { pos, .. }
            | Self::InvalidEscape { pos, .. }
            | Self::BudgetExceeded { pos, .. } => Some(pos),
            Self::InvalidConfig { .. } => None,
        }
    }

    /// Returns the exact base-byte offset (`0` for non-positional config errors).
    #[must_use]
    pub const fn base_offset(&self) -> u64 {
        match self.pos() {
            Some(p) => p.byte_offset,
            None => 0,
        }
    }

    /// Returns the codec layer name that raised this failure.
    #[must_use]
    pub const fn layer(&self) -> &'static str {
        match *self {
            Self::BadEncoding { layer, .. }
            | Self::MalformedCsv { layer, .. }
            | Self::InvalidEscape { layer, .. }
            | Self::BudgetExceeded { layer, .. }
            | Self::InvalidConfig { layer, .. } => layer,
        }
    }

    /// Rebases any positional error offset by adding `delta` (for composed codec stacks).
    #[must_use]
    pub fn rebase(self, delta: u64) -> Self {
        match self {
            Self::BadEncoding { pos, layer, why } => Self::BadEncoding {
                pos: pos.rebase(delta),
                layer,
                why,
            },
            Self::MalformedCsv { pos, layer, why } => Self::MalformedCsv {
                pos: pos.rebase(delta),
                layer,
                why,
            },
            Self::InvalidEscape { pos, layer, why } => Self::InvalidEscape {
                pos: pos.rebase(delta),
                layer,
                why,
            },
            Self::BudgetExceeded {
                pos,
                layer,
                requested,
            } => Self::BudgetExceeded {
                pos: pos.rebase(delta),
                layer,
                requested,
            },
            Self::InvalidConfig { layer, why } => Self::InvalidConfig { layer, why },
        }
    }

    /// Encodes this error as a sticky runtime failure atom [`Word`] (`#badEncoding`).
    #[must_use]
    pub const fn to_atom_word(&self, bad_encoding_atom: u32) -> Word {
        Word::atom(bad_encoding_atom)
    }
}

impl fmt::Display for TextCodecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BadEncoding { pos, layer, why } => write!(
                f,
                "{layer} bad encoding at byte {} (line {}, col {}): {why}",
                pos.byte_offset, pos.line, pos.col
            ),
            Self::MalformedCsv { pos, layer, why } => write!(
                f,
                "{layer} malformed CSV at byte {} (line {}, col {}): {why}",
                pos.byte_offset, pos.line, pos.col
            ),
            Self::InvalidEscape { pos, layer, why } => write!(
                f,
                "{layer} invalid escape at byte {} (line {}, col {}): {why}",
                pos.byte_offset, pos.line, pos.col
            ),
            Self::BudgetExceeded {
                pos,
                layer,
                requested,
            } => write!(
                f,
                "{layer} budget exceeded at byte {} (line {}, col {}): requested {requested} B",
                pos.byte_offset, pos.line, pos.col
            ),
            Self::InvalidConfig { layer, why } => write!(f, "{layer} invalid config: {why}"),
        }
    }
}

impl std::error::Error for TextCodecError {}

/// Validates optional [`RtHeap`] memory budget for `additional` bytes before allocating.
pub(crate) fn check_text_budget(
    heap: Option<&RtHeap>,
    additional: usize,
    pos: TextPosition,
    layer: &'static str,
) -> Result<(), TextCodecError> {
    if let Some(h) = heap
        && h.check_budget(additional).is_err()
    {
        return Err(TextCodecError::BudgetExceeded {
            pos,
            layer,
            requested: additional,
        });
    }
    Ok(())
}

/// Checks optional [`RtHeap`] budget and reserves capacity in `out` without panicking.
pub(crate) fn check_text_reserve(
    heap: Option<&RtHeap>,
    out: &mut String,
    additional: usize,
    pos: TextPosition,
    layer: &'static str,
) -> Result<(), TextCodecError> {
    check_text_budget(heap, additional, pos, layer)?;
    if out.try_reserve(additional).is_err() {
        return Err(TextCodecError::BudgetExceeded {
            pos,
            layer,
            requested: additional,
        });
    }
    Ok(())
}

/// Reserves up to `hint` bytes in `out` capped to any remaining `heap` budget,
/// returning the effective cumulative `out.len()` byte ceiling.
pub(crate) fn reserve_text_bounded(
    heap: Option<&RtHeap>,
    out: &mut String,
    hint: usize,
    pos: TextPosition,
    layer: &'static str,
) -> Result<Option<usize>, TextCodecError> {
    let limit = heap.and_then(RtHeap::remaining_budget);
    let reserve = limit.map_or(hint, |lim| hint.min(lim.saturating_sub(out.len())));
    if reserve > 0 && out.try_reserve(reserve).is_err() {
        return Err(TextCodecError::BudgetExceeded {
            pos,
            layer,
            requested: out.len().saturating_add(reserve),
        });
    }
    Ok(limit)
}

/// Enforces `out.len() + ch.len_utf8() <= limit` before appending `ch` into `out`.
#[inline]
pub(crate) fn push_char_budgeted(
    out: &mut String,
    ch: char,
    limit: Option<usize>,
    pos: TextPosition,
    layer: &'static str,
) -> Result<(), TextCodecError> {
    let next_len = out.len().saturating_add(ch.len_utf8());
    if let Some(max_bytes) = limit
        && next_len > max_bytes
    {
        return Err(TextCodecError::BudgetExceeded {
            pos,
            layer,
            requested: next_len,
        });
    }
    out.push(ch);
    Ok(())
}

pub(crate) fn release_all_owned(heap: &mut RtHeap, mut items: Vec<OwnedWord>) {
    for item in items.drain(..) {
        let _ = heap.release(item);
    }
}

/// Decodes lines from `input` into a reference-counted [`RtHeap`] `Array` of `Rope` values,
/// releasing all intermediate allocations on any budget failure (`live_objects() == 0` safe).
pub fn decode_lines_heap(
    heap: &mut RtHeap,
    input: &str,
    base_offset: u64,
) -> Result<OwnedWord, TextCodecError> {
    let mut ropes = Vec::new();
    for slice in decode_lines_slice(input, base_offset) {
        match heap.alloc_rope_str_owned(slice.text) {
            Ok(w) => ropes.push(w),
            Err(_) => {
                release_all_owned(heap, ropes);
                return Err(TextCodecError::BudgetExceeded {
                    pos: TextPosition {
                        byte_offset: slice.base_offset,
                        line: slice.line,
                        col: 1,
                    },
                    layer: "lines",
                    requested: slice.text.len(),
                });
            }
        }
    }
    let refs: Vec<&OwnedWord> = ropes.iter().collect();
    let res = heap.alloc_array_owned(&refs);
    release_all_owned(heap, ropes);
    match res {
        Ok(arr) => Ok(arr),
        Err(_) => Err(TextCodecError::BudgetExceeded {
            pos: TextPosition::start(base_offset),
            layer: "lines",
            requested: input.len(),
        }),
    }
}

pub(crate) fn rows_to_heap(
    heap: &mut RtHeap,
    rows: &[CsvRow],
    base_offset: u64,
    layer: &'static str,
) -> Result<OwnedWord, TextCodecError> {
    let mut row_arrays = Vec::with_capacity(rows.len());
    for row in rows {
        let pos = TextPosition {
            byte_offset: row.base_offset,
            line: row.line,
            col: 1,
        };
        let mut fields = Vec::with_capacity(row.fields.len());
        for field in &row.fields {
            let Ok(w) = heap.alloc_rope_str_owned(field) else {
                release_all_owned(heap, fields);
                release_all_owned(heap, row_arrays);
                return Err(TextCodecError::BudgetExceeded {
                    pos,
                    layer,
                    requested: field.len(),
                });
            };
            fields.push(w);
        }
        let f_refs: Vec<&OwnedWord> = fields.iter().collect();
        let row_res = heap.alloc_array_owned(&f_refs);
        release_all_owned(heap, fields);
        let Ok(arr) = row_res else {
            release_all_owned(heap, row_arrays);
            return Err(TextCodecError::BudgetExceeded {
                pos,
                layer,
                requested: row.fields.len().saturating_mul(8),
            });
        };
        row_arrays.push(arr);
    }
    let r_refs: Vec<&OwnedWord> = row_arrays.iter().collect();
    let outer = heap.alloc_array_owned(&r_refs);
    release_all_owned(heap, row_arrays);
    outer.map_err(|_| TextCodecError::BudgetExceeded {
        pos: TextPosition::start(base_offset),
        layer,
        requested: rows.len().saturating_mul(8),
    })
}

/// Decodes RFC-4180 CSV rows from `input` into a reference-counted [`RtHeap`] `Array` of
/// `Array`s of `Rope` strings, releasing all intermediate allocations on any error.
pub fn decode_csv_heap(
    heap: &mut RtHeap,
    input: &str,
    cfg: &CsvConfig,
    base_offset: u64,
) -> Result<OwnedWord, TextCodecError> {
    let mut rows = Vec::new();
    decode_csv(input, cfg, base_offset, Some(heap), &mut rows)?;
    rows_to_heap(heap, &rows, base_offset, "csv")
}
