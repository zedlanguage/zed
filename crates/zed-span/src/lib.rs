//! Source file identifiers, byte offsets, spans, and line/column indices.
//!
//! All identifier and span types are small `Copy` handles with zero heap
//! allocations and zero dependencies, forming the base of Layer 0.

use std::fmt;

/// Compact identifier for a loaded source file in a compilation session.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FileId(pub u32);

impl FileId {
    /// Sentinel identifier for synthetic or compiler-generated locations.
    pub const SYNTHETIC: Self = Self(u32::MAX);

    /// Returns the raw zero-based index for dense table indexing.
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Zero-based UTF-8 byte offset inside a source file.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BytePos(pub u32);

impl BytePos {
    /// Returns the byte offset as `usize`.
    #[must_use]
    pub const fn as_usize(self) -> usize {
        self.0 as usize
    }
}

/// Half-open byte span `[start, end)` within a single source file.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Span {
    /// Source file containing this span.
    pub file: FileId,
    /// Inclusive start byte offset.
    pub start: BytePos,
    /// Exclusive end byte offset.
    pub end: BytePos,
}

impl Span {
    /// Creates a span in `file` covering `[start, end)`.
    ///
    /// If `end < start`, the end is clamped to `start` so every span has a
    /// non-negative length.
    #[must_use]
    pub const fn new(file: FileId, start: BytePos, end: BytePos) -> Self {
        let clamped_end = if end.0 < start.0 { start } else { end };
        Self {
            file,
            start,
            end: clamped_end,
        }
    }

    /// Creates a synthetic empty span with no source file.
    #[must_use]
    pub const fn synthetic() -> Self {
        Self {
            file: FileId::SYNTHETIC,
            start: BytePos(0),
            end: BytePos(0),
        }
    }

    /// Returns the byte length of this span.
    #[must_use]
    pub const fn len(self) -> u32 {
        self.end.0.saturating_sub(self.start.0)
    }

    /// Returns `true` when the span covers zero bytes.
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.start.0 >= self.end.0
    }

    /// Returns the smallest span covering both `self` and `other` when they
    /// belong to the same file, or `self` if their files differ.
    #[must_use]
    pub const fn merge(self, other: Self) -> Self {
        if self.file.0 != other.file.0 {
            return self;
        }
        let start = if self.start.0 <= other.start.0 {
            self.start
        } else {
            other.start
        };
        let end = if self.end.0 >= other.end.0 {
            self.end
        } else {
            other.end
        };
        Self {
            file: self.file,
            start,
            end,
        }
    }
}

/// One-based line and UTF-8 byte-column position in a source file.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LineCol {
    /// One-based line number.
    pub line: u32,
    /// One-based column offset in bytes from the start of the line.
    pub col: u32,
}

impl fmt::Display for LineCol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

/// Precomputed table of line start offsets for `O(log lines)` lookups.
///
/// Complexity: `O(n)` to build in a single byte scan over the source text,
/// `O(log L)` per lookup for `L` lines.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LineIndex {
    line_starts: Vec<u32>,
    text_len: u32,
}

impl LineIndex {
    /// Builds a line index for `source`.
    #[must_use]
    pub fn new(source: &str) -> Self {
        let mut line_starts = vec![0u32];
        for (idx, byte) in source.bytes().enumerate() {
            if byte == b'\n'
                && let Ok(next) = u32::try_from(idx + 1)
            {
                line_starts.push(next);
            }
        }
        let text_len = u32::try_from(source.len()).unwrap_or(u32::MAX);
        Self {
            line_starts,
            text_len,
        }
    }

    /// Returns the total number of lines indexed.
    #[must_use]
    pub fn line_count(&self) -> usize {
        self.line_starts.len()
    }

    /// Resolves a byte offset into a one-based [`LineCol`].
    #[must_use]
    pub fn line_col(&self, offset: BytePos) -> LineCol {
        let clamped = offset.0.min(self.text_len);
        let line_idx = self
            .line_starts
            .partition_point(|&start| start <= clamped)
            .saturating_sub(1);
        let line_start = self.line_starts.get(line_idx).copied().unwrap_or(0);
        let line = u32::try_from(line_idx + 1).unwrap_or(u32::MAX);
        let col = clamped.saturating_sub(line_start).saturating_add(1);
        LineCol { line, col }
    }

    /// Returns the byte range `(start, end)` (excluding trailing `\n` / `\r\n`)
    /// for a one-based line number, or `None` if out of range.
    #[must_use]
    pub fn line_byte_range(&self, source: &str, line: u32) -> Option<(usize, usize)> {
        let idx = usize::try_from(line.checked_sub(1)?).ok()?;
        let start = usize::try_from(*self.line_starts.get(idx)?).ok()?;
        let raw_end = self
            .line_starts
            .get(idx + 1)
            .and_then(|&n| usize::try_from(n).ok())
            .unwrap_or(source.len());
        let slice = source.get(start..raw_end)?;
        let no_lf = slice.strip_suffix('\n').unwrap_or(slice);
        let trimmed = no_lf.strip_suffix('\r').unwrap_or(no_lf);
        Some((start, start + trimmed.len()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn span_basics_and_merge() {
        let a = Span::new(FileId(0), BytePos(2), BytePos(5));
        let b = Span::new(FileId(0), BytePos(4), BytePos(9));
        let merged = a.merge(b);
        assert_eq!(merged, Span::new(FileId(0), BytePos(2), BytePos(9)));
        assert_eq!(merged.len(), 7);
        assert!(!merged.is_empty());

        let clamped = Span::new(FileId(0), BytePos(10), BytePos(4));
        assert!(clamped.is_empty());
        assert_eq!(clamped.len(), 0);
        assert_eq!(FileId(2).index(), 2);
        assert_eq!(BytePos(5).as_usize(), 5);
        assert_eq!(a.merge(Span::new(FileId(1), BytePos(0), BytePos(3))), a);
        assert_eq!(b.merge(a), merged);
        assert_eq!(Span::synthetic().file, FileId::SYNTHETIC);
        assert_eq!(LineCol { line: 2, col: 4 }.to_string(), "2:4");
    }

    #[test]
    fn line_index_resolves_lines_and_columns() {
        let src = "alpha\nbeta\r\ngamma";
        let idx = LineIndex::new(src);
        assert_eq!(idx.line_count(), 3);
        assert_eq!(idx.line_col(BytePos(0)), LineCol { line: 1, col: 1 });
        assert_eq!(idx.line_col(BytePos(5)), LineCol { line: 1, col: 6 });
        assert_eq!(idx.line_col(BytePos(6)), LineCol { line: 2, col: 1 });
        assert_eq!(idx.line_col(BytePos(12)), LineCol { line: 3, col: 1 });
        assert_eq!(idx.line_byte_range(src, 2), Some((6, 10)));
        assert_eq!(idx.line_byte_range(src, 3), Some((12, 17)));
        assert_eq!(idx.line_byte_range(src, 4), None);
    }
}
