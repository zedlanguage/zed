//! Immutable source file storage and arena-indexed [`SourceMap`].

use crate::line_index::{LineIndex, ceil_char_boundary, floor_char_boundary, is_valid_source_len};
use crate::{BytePos, FileId, LineCol, Span, SpanError};

/// Single immutable source file owned by a [`SourceMap`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceFile {
    id: FileId,
    name: String,
    text: String,
    lines: LineIndex,
}

impl SourceFile {
    /// Returns this file's dense identifier.
    #[must_use]
    pub const fn id(&self) -> FileId {
        self.id
    }

    /// Returns the logical display name or path of this file.
    #[must_use]
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the full immutable UTF-8 text of this file.
    #[must_use]
    pub fn text(&self) -> &str {
        &self.text
    }

    /// Returns the byte length of the source text.
    #[must_use]
    pub const fn len(&self) -> u32 {
        self.lines.text_len()
    }

    /// Returns `true` when the source text is empty.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.lines.text_len() == 0
    }

    /// Returns the precomputed [`LineIndex`] for this file.
    #[must_use]
    pub const fn line_index(&self) -> &LineIndex {
        &self.lines
    }

    /// Returns the number of lines in this file.
    #[must_use]
    pub fn line_count(&self) -> usize {
        self.lines.line_count()
    }

    /// Resolves a byte offset in this file to a one-based UTF-8 scalar [`LineCol`].
    #[must_use]
    #[inline]
    pub fn line_col(&self, pos: BytePos) -> LineCol {
        self.lines.line_col(pos)
    }

    /// Returns the text of a one-based line number (excluding trailing `\r`/`\n`),
    /// or `None` if out of range. `O(1)` lookup.
    #[must_use]
    #[inline]
    pub fn line_text(&self, line: u32) -> Option<&str> {
        let (start, end) = self.lines.line_byte_range(&self.text, line)?;
        self.text.get(start..end)
    }

    /// Extracts the exact UTF-8 slice for `span` in `O(1)`, returning `None` if
    /// `span` belongs to another file, exceeds file bounds, or splits a UTF-8
    /// scalar. Never panics.
    #[must_use]
    #[inline]
    pub fn slice(&self, span: Span) -> Option<&str> {
        if span.file != self.id {
            return None;
        }
        self.text.get(span.start.as_usize()..span.end.as_usize())
    }

    /// Extracts a UTF-8-safe slice for `span` in `O(1)` by clamping out-of-bounds
    /// offsets and snapping mid-character offsets to character boundaries.
    /// Returns `""` when `span.file != self.id`. Never panics.
    #[must_use]
    pub fn slice_clamped(&self, span: Span) -> &str {
        if span.file != self.id {
            return "";
        }
        let start = floor_char_boundary(&self.text, span.start.as_usize());
        let end = ceil_char_boundary(&self.text, span.end.as_usize()).max(start);
        self.text.get(start..end).unwrap_or("")
    }

    /// Resolves both endpoints of `span` into one-based UTF-8 scalar [`LineCol`]s,
    /// returning `None` if `span.file != self.id`.
    #[must_use]
    pub fn span_lines(&self, span: Span) -> Option<(LineCol, LineCol)> {
        if span.file != self.id {
            return None;
        }
        Some((self.line_col(span.start), self.line_col(span.end)))
    }
}

/// Flat owning arena of immutable source files addressed by [`FileId`].
///
/// Lookup by [`FileId`] is `O(1)` slice indexing with zero hashing, zero `Arc`,
/// and zero interior mutability.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SourceMap {
    files: Vec<SourceFile>,
}

impl SourceMap {
    /// Creates an empty source map.
    #[must_use]
    pub const fn new() -> Self {
        Self { files: Vec::new() }
    }

    /// Adds a source file preserving its exact raw UTF-8 bytes so diagnostic
    /// spans always remain exact byte offsets into the original file.
    ///
    /// Line indexing treats `\r\n`, bare `\r`, and `\n` each as a single line
    /// break without copying or rewriting the stored source text.
    pub fn add_file(
        &mut self,
        name: impl Into<String>,
        source: impl Into<String>,
    ) -> Result<FileId, SpanError> {
        self.push_checked(name.into(), source.into())
    }

    /// Adds a source file preserving its exact raw bytes (identical to [`Self::add_file`]).
    pub fn add_file_raw(
        &mut self,
        name: impl Into<String>,
        source: impl Into<String>,
    ) -> Result<FileId, SpanError> {
        self.push_checked(name.into(), source.into())
    }

    fn push_checked(&mut self, name: String, text: String) -> Result<FileId, SpanError> {
        if !is_valid_source_len(text.len()) {
            return Err(SpanError::FileTooLarge {
                name,
                len: text.len(),
            });
        }
        let raw_id = u32::try_from(self.files.len()).map_err(|_| SpanError::TooManyFiles)?;
        if raw_id == FileId::SYNTHETIC.0 {
            return Err(SpanError::TooManyFiles);
        }
        let id = FileId(raw_id);
        let lines = LineIndex::new(&text);
        self.files.push(SourceFile {
            id,
            name,
            text,
            lines,
        });
        Ok(id)
    }

    /// Returns the number of registered source files.
    #[must_use]
    pub fn len(&self) -> usize {
        self.files.len()
    }

    /// Returns `true` when no files have been registered.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }

    /// Returns all registered files in `FileId` order.
    #[must_use]
    pub fn files(&self) -> &[SourceFile] {
        &self.files
    }

    /// Looks up a file by [`FileId`] in `O(1)`. Returns `None` for
    /// [`FileId::SYNTHETIC`] or unknown identifiers.
    #[must_use]
    #[inline]
    pub fn get(&self, id: FileId) -> Option<&SourceFile> {
        if id.is_synthetic() {
            return None;
        }
        self.files.get(id.index())
    }

    /// Returns the display name of `id`, if registered.
    #[must_use]
    pub fn file_name(&self, id: FileId) -> Option<&str> {
        self.get(id).map(SourceFile::name)
    }

    /// Extracts the exact UTF-8 slice for `span` in `O(1)`. Never panics.
    #[must_use]
    pub fn slice(&self, span: Span) -> Option<&str> {
        self.get(span.file)?.slice(span)
    }

    /// Extracts a UTF-8-safe clamped slice for `span` in `O(1)`. Never panics.
    #[must_use]
    pub fn slice_clamped(&self, span: Span) -> &str {
        self.get(span.file).map_or("", |f| f.slice_clamped(span))
    }

    /// Resolves `(file, pos)` to a one-based UTF-8 scalar [`LineCol`] in `O(1)`.
    #[must_use]
    #[inline]
    pub fn line_col(&self, file: FileId, pos: BytePos) -> Option<LineCol> {
        Some(self.get(file)?.line_col(pos))
    }

    /// Returns the text of one-based `line` in `file` in `O(1)`.
    #[must_use]
    pub fn line_text(&self, file: FileId, line: u32) -> Option<&str> {
        self.get(file)?.line_text(line)
    }
}
