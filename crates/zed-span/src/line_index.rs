//! Line start table and `O(1)` worst-case UTF-8 scalar column index.
//!
//! Complexity:
//! - Naive line/column lookup scans from byte 0 on every query (`O(n)` per query,
//!   `O(n * q)` across `q` diagnostics or tokens).
//! - Pure binary search over `line_starts` runs in `O(log L)` per query, which
//!   grows with `log(n)` on large files (`~9.2x–9.4x` at `8n` for `n = 8,192`).
//! - [`LineIndex`] builds `line_starts`, sparse UTF-8 continuation offsets
//!   `cont_bytes`, and a 128-byte coarse block directory (`line_blocks`, plus
//!   `cont_blocks` only when non-ASCII bytes exist) in a single `O(n)` pass.
//!   Every [`LineIndex::line_col`] query searches a bounded slice of at most
//!   129 entries (`<= 8` comparisons), giving true worst-case `O(1)` lookup
//!   time independent of file size `n` and `~8.0x` scaling at `8n`.

use std::borrow::Cow;

use crate::{BytePos, LineCol, SpanError};

/// Maximum source byte length accepted by [`crate::SourceMap`] and [`LineIndex::try_new`]
/// (`u32::MAX - 1`), ensuring all 1-based EOF columns (`len + 1`) and 1-based line
/// numbers (`<= len + 1`) fit in `u32` without saturating or aliasing.
pub const MAX_SOURCE_LEN: usize = (u32::MAX - 1) as usize;

/// Snaps `source.len()` down to at most `max_len` without splitting a UTF-8
/// scalar or a `\r\n` line-ending pair.
#[inline]
pub(crate) fn clamp_source_len(source: &str, max_len: usize) -> usize {
    if source.len() <= max_len {
        return source.len();
    }
    let mut len = floor_char_boundary(source, max_len);
    let bytes = source.as_bytes();
    if len > 0 && bytes[len - 1] == b'\r' && bytes.get(len) == Some(&b'\n') {
        len -= 1;
    }
    len
}

/// Returns `true` when `len` fits within the non-aliasing `u32` source length contract.
#[inline]
pub(crate) const fn is_valid_source_len(len: usize) -> bool {
    len <= MAX_SOURCE_LEN
}

/// Log2 of the coarse block stride in bytes (`1 << 7 = 128` bytes per block).
const BLOCK_SHIFT: u32 = 7;

/// Normalizes `\r\n` and standalone `\r` line endings to `\n`.
///
/// Fast path: borrows `text` with zero allocation and zero copying whenever no
/// `\r` byte is present.
#[must_use]
pub fn normalize_newlines(text: &str) -> Cow<'_, str> {
    if !text.as_bytes().contains(&b'\r') {
        return Cow::Borrowed(text);
    }
    Cow::Owned(normalize_crlf_alloc(text))
}

fn normalize_crlf_alloc(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut seg_start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\r' {
            if let Some(chunk) = text.get(seg_start..i) {
                out.push_str(chunk);
            }
            out.push('\n');
            if bytes.get(i + 1) == Some(&b'\n') {
                i += 2;
            } else {
                i += 1;
            }
            seg_start = i;
        } else {
            i += 1;
        }
    }
    if let Some(tail) = text.get(seg_start..) {
        out.push_str(tail);
    }
    out
}

/// Clamps `idx` down to the nearest UTF-8 character boundary in `text` at or
/// before `idx.min(text.len())`. Never panics.
#[must_use]
pub fn floor_char_boundary(text: &str, idx: usize) -> usize {
    let mut pos = idx.min(text.len());
    while pos > 0 && !text.is_char_boundary(pos) {
        pos -= 1;
    }
    pos
}

/// Clamps `idx` up to the nearest UTF-8 character boundary in `text` at or
/// after `idx.min(text.len())`. Never panics.
#[must_use]
pub fn ceil_char_boundary(text: &str, idx: usize) -> usize {
    let mut pos = idx.min(text.len());
    while pos < text.len() && !text.is_char_boundary(pos) {
        pos += 1;
    }
    pos
}

/// Precomputed table of line start offsets, sparse UTF-8 continuation bytes,
/// and 128-byte coarse block indices for worst-case `O(1)` line and UTF-8
/// scalar column resolution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LineIndex {
    line_starts: Vec<u32>,
    /// For each 128-byte block `b`, `line_blocks[b] = max { i : line_starts[i] <= b * 128 }`.
    line_blocks: Vec<u32>,
    /// Sorted byte offsets of UTF-8 continuation bytes (`(b & 0xC0) == 0x80`).
    /// Empty for pure-ASCII files (zero heap allocation).
    cont_bytes: Vec<u32>,
    /// For each 128-byte block `b` when `!cont_bytes.is_empty()`,
    /// `cont_blocks[b] = |{ p in cont_bytes : p < b * 128 }|`.
    /// Empty for pure-ASCII files (zero heap allocation).
    cont_blocks: Vec<u32>,
    text_len: u32,
}

impl LineIndex {
    /// Builds a line index for `source` in a single `O(n)` byte scan,
    /// rejecting sources whose byte length exceeds `u32::MAX - 1` so 1-based
    /// line and column coordinates can never saturate or alias.
    pub fn try_new(source: &str) -> Result<Self, SpanError> {
        if !is_valid_source_len(source.len()) {
            return Err(SpanError::FileTooLarge {
                name: "<anonymous>".to_owned(),
                len: source.len(),
            });
        }
        Ok(Self::new(source))
    }

    /// Builds a line index for `source` in a single `O(n)` byte scan.
    ///
    /// Recognizes `\r\n`, bare `\r`, and `\n` each as a single line break while
    /// preserving original byte offsets verbatim. Prefer [`Self::try_new`] for
    /// untrusted input sizes exceeding `u32::MAX - 1` bytes.
    #[must_use]
    pub fn new(source: &str) -> Self {
        let clamped_len = clamp_source_len(source, MAX_SOURCE_LEN);
        let text_len = u32::try_from(clamped_len).unwrap_or(u32::MAX - 1);
        let num_blocks = ((text_len >> BLOCK_SHIFT) as usize) + 1;
        let est_lines = (clamped_len >> 5).max(16);
        let mut line_starts = Vec::with_capacity(est_lines);
        line_starts.push(0u32);
        let mut line_blocks = Vec::with_capacity(num_blocks);
        let mut cont_bytes = Vec::new();
        let bytes = &source.as_bytes()[..clamped_len];

        for (block_idx, chunk) in bytes.chunks(1 << BLOCK_SHIFT).enumerate() {
            let cur_line = u32::try_from(line_starts.len() - 1).unwrap_or(u32::MAX);
            line_blocks.push(cur_line);
            let base = block_idx << BLOCK_SHIFT;
            if chunk.is_ascii() {
                for (off, &byte) in chunk.iter().enumerate() {
                    if (byte == b'\n'
                        || (byte == b'\r' && bytes.get(base + off + 1) != Some(&b'\n')))
                        && let Ok(next) = u32::try_from(base + off + 1)
                    {
                        line_starts.push(next);
                    }
                }
            } else {
                for (off, &byte) in chunk.iter().enumerate() {
                    let idx = base + off;
                    if byte == b'\n' || (byte == b'\r' && bytes.get(idx + 1) != Some(&b'\n')) {
                        if let Ok(next) = u32::try_from(idx + 1) {
                            line_starts.push(next);
                        }
                    } else if (byte & 0xC0) == 0x80
                        && let Ok(pos) = u32::try_from(idx)
                    {
                        cont_bytes.push(pos);
                    }
                }
            }
        }
        // Cover empty files (`text_len == 0`) and files whose length is a multiple of 128.
        while line_blocks.len() < num_blocks {
            let cur_line = u32::try_from(line_starts.len() - 1).unwrap_or(u32::MAX);
            line_blocks.push(cur_line);
        }

        let cont_blocks = if cont_bytes.is_empty() {
            Vec::new()
        } else {
            let mut cb = Vec::with_capacity(num_blocks);
            let mut ci = 0usize;
            for b in 0..num_blocks {
                let start_off = u32::try_from(b << BLOCK_SHIFT).unwrap_or(u32::MAX);
                while ci < cont_bytes.len() && cont_bytes[ci] < start_off {
                    ci += 1;
                }
                cb.push(u32::try_from(ci).unwrap_or(u32::MAX));
            }
            cb
        };

        Self {
            line_starts,
            line_blocks,
            cont_bytes,
            cont_blocks,
            text_len,
        }
    }

    /// Returns the total number of indexed lines (at least 1, even for empty input).
    #[must_use]
    pub fn line_count(&self) -> usize {
        self.line_starts.len()
    }

    /// Returns the indexed byte length of the source text.
    #[must_use]
    pub const fn text_len(&self) -> u32 {
        self.text_len
    }

    /// Returns the starting byte offset of a one-based line number, or `None` if out of range.
    #[must_use]
    pub fn line_start(&self, line: u32) -> Option<BytePos> {
        let idx = usize::try_from(line.checked_sub(1)?).ok()?;
        self.line_starts.get(idx).copied().map(BytePos)
    }

    /// Resolves a byte offset into a one-based [`LineCol`] whose column counts
    /// Unicode scalar values, in worst-case `O(1)` time.
    ///
    /// Proof of exactness:
    /// 1. Every UTF-8 scalar consists of 1 lead byte (`(b & 0xC0) != 0x80`) and
    ///    `0..=3` continuation bytes (`(b & 0xC0) == 0x80`). Snapping `clamped`
    ///    backward while it lies in `cont_bytes` (at most 3 steps) lands on its
    ///    lead byte, and `scalars(line_start..clamped) = (clamped - line_start)
    ///    - count_cont_below(clamped) + count_cont_below(line_start)`.
    /// 2. Each 128-byte block holds at most 128 newlines and 128 continuation
    ///    bytes, so both block-bounded `partition_point` slices have length
    ///    `<= 129`, guaranteeing `<= 8` comparisons per lookup for any file size.
    #[must_use]
    #[inline]
    pub fn line_col(&self, offset: BytePos) -> LineCol {
        let mut clamped = offset.0.min(self.text_len);
        let cont_before_clamped = if self.cont_bytes.is_empty() {
            0u32
        } else {
            let idx = self.count_cont_below(clamped);
            if idx < self.cont_bytes.len() && self.cont_bytes[idx] == clamped {
                let mut k = idx;
                while self.cont_bytes[k] == clamped {
                    clamped = clamped.saturating_sub(1);
                    if k == 0 {
                        break;
                    }
                    k -= 1;
                }
                // `clamped` is now the lead byte of the scalar, strictly above
                // `cont_bytes[k - 1]` (or before `cont_bytes[0]`).
                let count = self.count_cont_below(clamped);
                u32::try_from(count).unwrap_or(u32::MAX)
            } else {
                u32::try_from(idx).unwrap_or(u32::MAX)
            }
        };

        let line_idx = self.line_index_of(clamped);
        let line_start = self.line_starts.get(line_idx).copied().unwrap_or(0);
        let line = u32::try_from(line_idx + 1).unwrap_or(u32::MAX);

        let cont_on_line = if self.cont_bytes.is_empty() {
            0u32
        } else {
            let cont_before_line =
                u32::try_from(self.count_cont_below(line_start)).unwrap_or(u32::MAX);
            cont_before_clamped.saturating_sub(cont_before_line)
        };

        let byte_col = clamped.saturating_sub(line_start);
        let scalar_col = byte_col.saturating_sub(cont_on_line).saturating_add(1);
        LineCol {
            line,
            col: scalar_col,
        }
    }

    /// Resolves a byte offset into a one-based line and raw byte column in worst-case `O(1)`.
    #[must_use]
    #[inline]
    pub fn line_col_byte(&self, offset: BytePos) -> LineCol {
        let clamped = offset.0.min(self.text_len);
        let line_idx = self.line_index_of(clamped);
        let line_start = self.line_starts.get(line_idx).copied().unwrap_or(0);
        let line = u32::try_from(line_idx + 1).unwrap_or(u32::MAX);
        let col = clamped.saturating_sub(line_start).saturating_add(1);
        LineCol { line, col }
    }

    /// Returns the 0-based line index containing `clamped` (`<= text_len`) in `O(1)`.
    #[inline]
    fn line_index_of(&self, clamped: u32) -> usize {
        let block = (clamped >> BLOCK_SHIFT) as usize;
        let lo = self.line_blocks.get(block).copied().unwrap_or(0) as usize;
        let hi = self
            .line_blocks
            .get(block + 1)
            .map_or(self.line_starts.len(), |&v| {
                (v as usize + 1).min(self.line_starts.len())
            });
        if hi <= lo + 1 {
            return lo;
        }
        let window = &self.line_starts[lo..hi];
        if window.len() <= 8 {
            let mut i = 1usize;
            while i < window.len() && window[i] <= clamped {
                i += 1;
            }
            return lo + i - 1;
        }
        lo + window
            .partition_point(|&start| start <= clamped)
            .saturating_sub(1)
    }

    /// Returns `|{ p in cont_bytes : p < pos }|` for `pos <= text_len` in `O(1)`.
    #[inline]
    fn count_cont_below(&self, pos: u32) -> usize {
        let block = (pos >> BLOCK_SHIFT) as usize;
        let lo = self.cont_blocks.get(block).copied().unwrap_or(0) as usize;
        let hi = self
            .cont_blocks
            .get(block + 1)
            .map_or(self.cont_bytes.len(), |&v| v as usize);
        let window = &self.cont_bytes[lo..hi];
        lo + window.partition_point(|&p| p < pos)
    }

    /// Returns the byte range `(start, end)` (excluding trailing `\n`, `\r\n`,
    /// or bare `\r`) for a one-based line number, or `None` if out of range.
    #[must_use]
    #[inline]
    pub fn line_byte_range(&self, source: &str, line: u32) -> Option<(usize, usize)> {
        let idx = usize::try_from(line.checked_sub(1)?).ok()?;
        let start = usize::try_from(*self.line_starts.get(idx)?).ok()?;
        let raw_end = self
            .line_starts
            .get(idx + 1)
            .and_then(|&n| usize::try_from(n).ok())
            .unwrap_or_else(|| (self.text_len as usize).min(source.len()));
        let slice = source.get(start..raw_end)?;
        let no_lf = slice.strip_suffix('\n').unwrap_or(slice);
        let trimmed = no_lf.strip_suffix('\r').unwrap_or(no_lf);
        Some((start, start + trimmed.len()))
    }
}
