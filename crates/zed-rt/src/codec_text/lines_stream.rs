//! Non-blocking, chunk-invariant, bounded-memory streaming decoders for `lines`,
//! `rawLines`, and `textDelimited` (`design/03-03 §§472-473, 484-487`).

#![forbid(unsafe_code)]

use crate::codec_text::lines::OwnedLine;
use crate::codec_text::{TextCodecError, TextPosition, check_text_budget};
use crate::heap::RtHeap;

/// Non-blocking, chunk-invariant streaming decoder for `lines()`.
///
/// Emits each line immediately on `\r` without waiting for a following chunk; an immediately
/// following `\n` is swallowed so `\r\n` yields one line break while `\r\r` yields two.
#[derive(Clone, Debug)]
pub struct LinesStreamDecoder {
    buf: String,
    cur_offset: u64,
    line_start_offset: u64,
    line_no: u64,
    swallow_lf: bool,
    max_line_bytes: usize,
    failed: bool,
}

impl LinesStreamDecoder {
    /// Creates a streaming line decoder starting at `base_offset` with bounded `max_line_bytes`.
    #[must_use]
    pub const fn new(base_offset: u64, max_line_bytes: usize) -> Self {
        Self {
            buf: String::new(),
            cur_offset: base_offset,
            line_start_offset: base_offset,
            line_no: 1,
            swallow_lf: false,
            max_line_bytes,
            failed: false,
        }
    }

    /// Feeds one UTF-8 chunk, immediately emitting complete lines (including immediately on `\r`).
    pub fn push_chunk(
        &mut self,
        chunk: &str,
        heap: Option<&RtHeap>,
        out: &mut Vec<OwnedLine>,
    ) -> Result<usize, TextCodecError> {
        if self.failed {
            return Err(self.budget_err(0, "lines"));
        }
        let emitted_before = out.len();
        for ch in chunk.chars() {
            let ch_len = ch.len_utf8();
            if self.swallow_lf {
                self.swallow_lf = false;
                if ch == '\n' {
                    self.cur_offset = self.cur_offset.saturating_add(1);
                    self.line_start_offset = self.cur_offset;
                    continue;
                }
            }
            if ch == '\r' || ch == '\n' {
                let text = std::mem::take(&mut self.buf);
                out.push(OwnedLine {
                    base_offset: self.line_start_offset,
                    line: self.line_no,
                    text,
                });
                self.line_no = self.line_no.saturating_add(1);
                self.cur_offset = self.cur_offset.saturating_add(1);
                self.line_start_offset = self.cur_offset;
                self.swallow_lf = ch == '\r';
            } else {
                let next_len = self.buf.len().saturating_add(ch_len);
                if next_len > self.max_line_bytes {
                    self.failed = true;
                    return Err(self.budget_err(next_len, "lines"));
                }
                if let Err(err) = check_text_budget(heap, next_len, self.cur_pos(), "lines") {
                    self.failed = true;
                    return Err(err);
                }
                self.buf.push(ch);
                self.cur_offset = self.cur_offset.saturating_add(ch_len as u64);
            }
        }
        Ok(out.len() - emitted_before)
    }

    /// Flushes any trailing unterminated non-empty line at EOF (empty input yields 0 lines).
    pub fn finish(&mut self, out: &mut Vec<OwnedLine>) -> Result<usize, TextCodecError> {
        if self.failed {
            return Err(self.budget_err(0, "lines"));
        }
        if self.buf.is_empty() {
            return Ok(0);
        }
        let text = std::mem::take(&mut self.buf);
        out.push(OwnedLine {
            base_offset: self.line_start_offset,
            line: self.line_no,
            text,
        });
        self.line_no = self.line_no.saturating_add(1);
        Ok(1)
    }

    const fn cur_pos(&self) -> TextPosition {
        TextPosition {
            byte_offset: self.cur_offset,
            line: self.line_no,
            col: 1,
        }
    }

    const fn budget_err(&self, requested: usize, layer: &'static str) -> TextCodecError {
        TextCodecError::BudgetExceeded {
            pos: self.cur_pos(),
            layer,
            requested,
        }
    }
}

/// Chunk-invariant streaming decoder for `rawLines()` (splits strictly on `\n`, keeps `\r`).
#[derive(Clone, Debug)]
pub struct RawLinesStreamDecoder {
    inner: DelimitedTextDecoder,
}

impl RawLinesStreamDecoder {
    /// Creates a `rawLines()` streaming decoder starting at `base_offset`.
    #[must_use]
    pub const fn new(base_offset: u64, max_line_bytes: usize) -> Self {
        Self {
            inner: DelimitedTextDecoder::with_layer('\n', base_offset, max_line_bytes, "rawLines"),
        }
    }

    /// Feeds one UTF-8 chunk, emitting lines terminated by `\n`.
    pub fn push_chunk(
        &mut self,
        chunk: &str,
        heap: Option<&RtHeap>,
        out: &mut Vec<OwnedLine>,
    ) -> Result<usize, TextCodecError> {
        self.inner.push_chunk(chunk, heap, out)
    }

    /// Flushes any trailing unterminated non-empty raw line at EOF.
    pub fn finish(&mut self, out: &mut Vec<OwnedLine>) -> Result<usize, TextCodecError> {
        self.inner.finish(out)
    }
}

/// Chunk-invariant streaming decoder splitting text on an arbitrary Unicode scalar delimiter.
#[derive(Clone, Debug)]
pub struct DelimitedTextDecoder {
    delim: char,
    layer: &'static str,
    buf: String,
    cur_offset: u64,
    item_start_offset: u64,
    item_no: u64,
    max_item_bytes: usize,
    failed: bool,
}

impl DelimitedTextDecoder {
    /// Creates a `textDelimited(delim)` streaming decoder starting at `base_offset`.
    #[must_use]
    pub const fn new(delim: char, base_offset: u64, max_item_bytes: usize) -> Self {
        Self::with_layer(delim, base_offset, max_item_bytes, "textDelimited")
    }

    const fn with_layer(
        delim: char,
        base_offset: u64,
        max_item_bytes: usize,
        layer: &'static str,
    ) -> Self {
        Self {
            delim,
            layer,
            buf: String::new(),
            cur_offset: base_offset,
            item_start_offset: base_offset,
            item_no: 1,
            max_item_bytes,
            failed: false,
        }
    }

    /// Feeds one UTF-8 chunk, appending complete delimited items to `out`.
    pub fn push_chunk(
        &mut self,
        chunk: &str,
        heap: Option<&RtHeap>,
        out: &mut Vec<OwnedLine>,
    ) -> Result<usize, TextCodecError> {
        if self.failed {
            return Err(self.budget_err(0));
        }
        let before = out.len();
        for ch in chunk.chars() {
            let ch_len = ch.len_utf8();
            if ch == self.delim {
                let text = std::mem::take(&mut self.buf);
                out.push(OwnedLine {
                    base_offset: self.item_start_offset,
                    line: self.item_no,
                    text,
                });
                self.item_no = self.item_no.saturating_add(1);
                self.cur_offset = self.cur_offset.saturating_add(ch_len as u64);
                self.item_start_offset = self.cur_offset;
            } else {
                let next_len = self.buf.len().saturating_add(ch_len);
                if next_len > self.max_item_bytes {
                    self.failed = true;
                    return Err(self.budget_err(next_len));
                }
                if let Err(err) = check_text_budget(heap, next_len, self.cur_pos(), self.layer) {
                    self.failed = true;
                    return Err(err);
                }
                self.buf.push(ch);
                self.cur_offset = self.cur_offset.saturating_add(ch_len as u64);
            }
        }
        Ok(out.len() - before)
    }

    /// Flushes any trailing unterminated non-empty item at EOF (empty input yields 0 items).
    pub fn finish(&mut self, out: &mut Vec<OwnedLine>) -> Result<usize, TextCodecError> {
        if self.failed {
            return Err(self.budget_err(0));
        }
        if self.buf.is_empty() {
            return Ok(0);
        }
        let text = std::mem::take(&mut self.buf);
        out.push(OwnedLine {
            base_offset: self.item_start_offset,
            line: self.item_no,
            text,
        });
        self.item_no = self.item_no.saturating_add(1);
        Ok(1)
    }

    const fn cur_pos(&self) -> TextPosition {
        TextPosition {
            byte_offset: self.cur_offset,
            line: self.item_no,
            col: 1,
        }
    }

    const fn budget_err(&self, requested: usize) -> TextCodecError {
        TextCodecError::BudgetExceeded {
            pos: self.cur_pos(),
            layer: self.layer,
            requested,
        }
    }
}
