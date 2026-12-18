//! Source file identifiers, byte offsets, spans, line/column indices, and immutable source maps.
//!
//! All identifier and span types are compact `Copy` handles with zero heap
//! allocations and zero external runtime dependencies, forming the base of Layer 0.

mod line_index;
mod source;

#[cfg(test)]
mod tests;

use std::fmt;

pub use line_index::{
    LineIndex, MAX_SOURCE_LEN, ceil_char_boundary, floor_char_boundary, normalize_newlines,
};
pub use source::{SourceFile, SourceMap};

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

    /// Returns `true` when this identifier represents a synthetic location.
    #[must_use]
    pub const fn is_synthetic(self) -> bool {
        self.0 == Self::SYNTHETIC.0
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
    #[inline]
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

    /// Returns `true` when this span belongs to [`FileId::SYNTHETIC`].
    #[must_use]
    pub const fn is_synthetic(self) -> bool {
        self.file.is_synthetic()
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
    #[inline]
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

/// One-based line and UTF-8 scalar column position in a source file.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LineCol {
    /// One-based line number.
    pub line: u32,
    /// One-based column offset in Unicode scalar values from the start of the line.
    pub col: u32,
}

impl fmt::Display for LineCol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

/// Typed errors returned by [`SourceMap`] registration operations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpanError {
    /// A source file exceeds the `u32::MAX - 1` byte addressing limit of [`BytePos`].
    FileTooLarge {
        /// Logical file name.
        name: String,
        /// Byte length of the rejected file.
        len: usize,
    },
    /// The source map reached the maximum addressable file count (`u32::MAX`).
    TooManyFiles,
}

impl fmt::Display for SpanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::FileTooLarge { name, len } => {
                write!(
                    f,
                    "source file `{name}` is {len} bytes, exceeding the {} byte span limit",
                    line_index::MAX_SOURCE_LEN
                )
            }
            Self::TooManyFiles => {
                write!(
                    f,
                    "source map cannot hold more than {} files",
                    FileId::SYNTHETIC.0
                )
            }
        }
    }
}

impl std::error::Error for SpanError {}
