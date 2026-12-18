//! Lossless RFC-4180 CSV encoder, schema header validator, and chunk-invariant bounded
//! streaming decoder (`design/03-03 §475`, `R5-01b/text-codecs`).

#![forbid(unsafe_code)]

pub use crate::codec_text::csv_encode::{
    decode_csv_with_headers, encode_csv, encode_csv_row, encode_csv_with_header,
};
use crate::codec_text::swar::{ascii_span_excluding3, ascii_span_excluding4};
use crate::codec_text::{NewlineMode, PosTracker, TextCodecError, TextPosition, check_text_budget};
use crate::heap::RtHeap;

/// Static configuration for RFC-4180 CSV encoding and bounded streaming decoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CsvConfig {
    /// Field separator character (default `','`).
    pub separator: char,
    /// Quote character (default `'"'`).
    pub quote: char,
    /// Record terminator emitted on encode (default [`NewlineMode::Crlf`]).
    pub newline: NewlineMode,
    /// Hard anti-OOM ceiling on buffered bytes in one record.
    pub max_record_bytes: usize,
    /// Hard anti-OOM ceiling on field count per record.
    pub max_fields: usize,
}

impl CsvConfig {
    /// Returns the standard RFC-4180 configuration (`,`, `"`, CRLF, 16 MiB / 65,536 fields).
    #[must_use]
    pub const fn rfc4180() -> Self {
        Self {
            separator: ',',
            quote: '"',
            newline: NewlineMode::Crlf,
            max_record_bytes: 16 * 1024 * 1024,
            max_fields: 65_536,
        }
    }

    /// Validates that `separator`, `quote`, and line terminators are pairwise distinct and
    /// limits are non-zero.
    pub fn validate(&self) -> Result<(), TextCodecError> {
        if self.separator == self.quote {
            return Err(TextCodecError::InvalidConfig {
                layer: "csv",
                why: "CSV separator and quote characters must be distinct",
            });
        }
        if matches!(self.separator, '\n' | '\r') || matches!(self.quote, '\n' | '\r') {
            return Err(TextCodecError::InvalidConfig {
                layer: "csv",
                why: "CSV separator and quote cannot be CR or LF",
            });
        }
        if self.max_record_bytes == 0 || self.max_fields == 0 {
            return Err(TextCodecError::InvalidConfig {
                layer: "csv",
                why: "CSV max_record_bytes and max_fields must be positive",
            });
        }
        Ok(())
    }
}

impl Default for CsvConfig {
    fn default() -> Self {
        Self::rfc4180()
    }
}

/// Expected CSV header column names (`T::names`, `design/03-03 §475`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CsvHeaderSchema<'a> {
    /// Ordered expected column header names.
    pub expected_names: &'a [&'a str],
}

/// Decoded CSV record with exact starting base-byte offset and 1-based line number.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CsvRow {
    /// Base-byte offset of the first byte of this record.
    pub base_offset: u64,
    /// 1-based line number where this record started.
    pub line: u64,
    /// Decoded field values for this record.
    pub fields: Vec<String>,
}

/// Decodes whole-buffer RFC-4180 CSV text via [`CsvStreamDecoder`].
pub fn decode_csv(
    input: &str,
    cfg: &CsvConfig,
    base_offset: u64,
    heap: Option<&RtHeap>,
    out: &mut Vec<CsvRow>,
) -> Result<usize, TextCodecError> {
    let start = out.len();
    let mut dec = CsvStreamDecoder::new(*cfg, base_offset)?;
    if let Err(err) = dec.push_chunk(input, heap, out) {
        out.truncate(start);
        return Err(err);
    }
    if let Err(err) = dec.finish(out) {
        out.truncate(start);
        return Err(err);
    }
    Ok(out.len() - start)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CsvState {
    RecordStart,
    FieldStart,
    InUnquoted,
    InQuoted { open_pos: TextPosition },
    AfterQuote { open_pos: TextPosition },
}

/// Chunk-invariant, bounded-memory RFC-4180 streaming CSV decoder with exact
/// `(byte_offset, line, col)` errors.
#[derive(Clone, Debug)]
pub struct CsvStreamDecoder {
    cfg: CsvConfig,
    pos: PosTracker,
    state: CsvState,
    swallow_lf: bool,
    row_start: TextPosition,
    cur_field: String,
    cur_fields: Vec<String>,
    record_bytes: usize,
    last_cols: usize,
    failed: bool,
}

impl CsvStreamDecoder {
    /// Creates a validated streaming CSV decoder starting at `base_offset`.
    pub fn new(cfg: CsvConfig, base_offset: u64) -> Result<Self, TextCodecError> {
        cfg.validate()?;
        Ok(Self {
            cfg,
            pos: PosTracker::new(base_offset),
            state: CsvState::RecordStart,
            swallow_lf: false,
            row_start: TextPosition::start(base_offset),
            cur_field: String::new(),
            cur_fields: Vec::new(),
            record_bytes: 0,
            last_cols: 0,
            failed: false,
        })
    }

    /// Feeds one UTF-8 chunk, emitting complete [`CsvRow`] records to `out`.
    pub fn push_chunk(
        &mut self,
        chunk: &str,
        heap: Option<&RtHeap>,
        out: &mut Vec<CsvRow>,
    ) -> Result<usize, TextCodecError> {
        if self.failed {
            return Err(TextCodecError::MalformedCsv {
                pos: self.pos.current(),
                layer: "csv",
                why: "CSV decoder already latched an error",
            });
        }
        let before = out.len();
        if self.cfg.separator.is_ascii() && self.cfg.quote.is_ascii() {
            self.push_chunk_ascii_fast(chunk, heap, out)?;
        } else {
            for ch in chunk.chars() {
                self.step_char(ch, heap, out)?;
            }
        }
        Ok(out.len() - before)
    }

    /// Finalizes the CSV stream, rejecting unterminated quoted fields at their opening quote position.
    pub fn finish(&mut self, out: &mut Vec<CsvRow>) -> Result<usize, TextCodecError> {
        if self.failed {
            return Err(TextCodecError::MalformedCsv {
                pos: self.pos.current(),
                layer: "csv",
                why: "CSV decoder already latched an error",
            });
        }
        match self.state {
            CsvState::RecordStart => Ok(0),
            CsvState::FieldStart | CsvState::InUnquoted | CsvState::AfterQuote { .. } => {
                self.finish_field()?;
                self.emit_row(out);
                Ok(1)
            }
            CsvState::InQuoted { open_pos } => {
                self.failed = true;
                Err(TextCodecError::MalformedCsv {
                    pos: open_pos,
                    layer: "csv",
                    why: "unterminated quoted CSV field at end of input",
                })
            }
        }
    }

    fn step_char(
        &mut self,
        ch: char,
        heap: Option<&RtHeap>,
        out: &mut Vec<CsvRow>,
    ) -> Result<(), TextCodecError> {
        let ch_pos = self.pos.current();
        let ch_bytes = ch.len_utf8();
        if self.state == CsvState::RecordStart && self.swallow_lf {
            self.swallow_lf = false;
            if ch == '\n' {
                self.pos.advance_char('\n', 1);
                return Ok(());
            }
        }
        match self.state {
            CsvState::RecordStart => {
                self.row_start = ch_pos;
                self.step_field_start(ch, ch_pos, ch_bytes, heap, out)?;
            }
            CsvState::FieldStart => self.step_field_start(ch, ch_pos, ch_bytes, heap, out)?,
            CsvState::InUnquoted => {
                if ch == self.cfg.quote {
                    self.failed = true;
                    return Err(TextCodecError::MalformedCsv {
                        pos: ch_pos,
                        layer: "csv",
                        why: "unescaped quote inside unquoted CSV field",
                    });
                }
                self.step_unquoted_or_term(ch, ch_pos, ch_bytes, heap, out)?;
            }
            CsvState::InQuoted { open_pos } => {
                if ch == self.cfg.quote {
                    self.state = CsvState::AfterQuote { open_pos };
                } else {
                    self.push_field_char(ch, ch_pos, ch_bytes, heap)?;
                }
            }
            CsvState::AfterQuote { open_pos } => {
                if ch == self.cfg.quote {
                    self.push_field_char(self.cfg.quote, ch_pos, ch_bytes, heap)?;
                    self.state = CsvState::InQuoted { open_pos };
                } else if ch == self.cfg.separator || ch == '\r' || ch == '\n' {
                    self.step_unquoted_or_term(ch, ch_pos, ch_bytes, heap, out)?;
                } else {
                    self.failed = true;
                    return Err(TextCodecError::MalformedCsv {
                        pos: ch_pos,
                        layer: "csv",
                        why: "unexpected character after closing CSV quote",
                    });
                }
            }
        }
        self.pos.advance_char(ch, ch_bytes as u64);
        Ok(())
    }

    fn step_field_start(
        &mut self,
        ch: char,
        ch_pos: TextPosition,
        ch_bytes: usize,
        heap: Option<&RtHeap>,
        out: &mut Vec<CsvRow>,
    ) -> Result<(), TextCodecError> {
        if ch == self.cfg.quote {
            self.state = CsvState::InQuoted { open_pos: ch_pos };
        } else if ch == self.cfg.separator {
            self.finish_field()?;
            self.state = CsvState::FieldStart;
        } else if ch == '\r' || ch == '\n' {
            self.finish_field()?;
            self.emit_row(out);
            self.swallow_lf = ch == '\r';
        } else {
            self.push_field_char(ch, ch_pos, ch_bytes, heap)?;
            self.state = CsvState::InUnquoted;
        }
        Ok(())
    }

    fn step_unquoted_or_term(
        &mut self,
        ch: char,
        ch_pos: TextPosition,
        ch_bytes: usize,
        heap: Option<&RtHeap>,
        out: &mut Vec<CsvRow>,
    ) -> Result<(), TextCodecError> {
        if ch == self.cfg.separator {
            self.finish_field()?;
            self.state = CsvState::FieldStart;
        } else if ch == '\r' || ch == '\n' {
            self.finish_field()?;
            self.emit_row(out);
            self.swallow_lf = ch == '\r';
        } else {
            self.push_field_char(ch, ch_pos, ch_bytes, heap)?;
        }
        Ok(())
    }

    fn push_field_char(
        &mut self,
        ch: char,
        pos: TextPosition,
        ch_bytes: usize,
        heap: Option<&RtHeap>,
    ) -> Result<(), TextCodecError> {
        let next = self.record_bytes.saturating_add(ch_bytes);
        if next > self.cfg.max_record_bytes {
            self.failed = true;
            return Err(TextCodecError::BudgetExceeded {
                pos,
                layer: "csv",
                requested: next,
            });
        }
        if let Err(err) = check_text_budget(heap, next, pos, "csv") {
            self.failed = true;
            return Err(err);
        }
        self.record_bytes = next;
        self.cur_field.push(ch);
        Ok(())
    }

    fn push_chunk_ascii_fast(
        &mut self,
        mut rest: &str,
        heap: Option<&RtHeap>,
        out: &mut Vec<CsvRow>,
    ) -> Result<(), TextCodecError> {
        let (sep, quote) = (self.cfg.separator as u8, self.cfg.quote as u8);
        while !rest.is_empty() {
            if self.state == CsvState::RecordStart && self.swallow_lf {
                self.swallow_lf = false;
                if rest.as_bytes()[0] == b'\n' {
                    self.pos.advance_char('\n', 1);
                    rest = &rest[1..];
                    continue;
                }
            }
            match self.state {
                CsvState::RecordStart | CsvState::FieldStart | CsvState::InUnquoted => {
                    let span = ascii_span_excluding4(rest.as_bytes(), sep, quote, b'\r', b'\n');
                    if span > 0 && self.try_add_bytes(span, heap) {
                        if self.state == CsvState::RecordStart {
                            self.row_start = self.pos.current();
                            if self.last_cols > 0 {
                                self.cur_fields.reserve(self.last_cols);
                            }
                        }
                        self.pos.advance_ascii_plain(span);
                        if self.cur_field.is_empty() && span < rest.len() {
                            let nb = rest.as_bytes()[span];
                            if nb == sep {
                                self.push_owned_field(rest[..span].to_owned())?;
                                self.pos.advance_ascii_plain(1);
                                self.state = CsvState::FieldStart;
                                rest = &rest[span + 1..];
                                continue;
                            }
                            if nb == b'\n' || nb == b'\r' {
                                self.push_owned_field(rest[..span].to_owned())?;
                                self.emit_row(out);
                                rest = self.consume_newline(rest, span);
                                continue;
                            }
                        }
                        self.cur_field.push_str(&rest[..span]);
                        self.state = CsvState::InUnquoted;
                        rest = &rest[span..];
                        continue;
                    }
                }
                CsvState::InQuoted { .. } => {
                    let span = ascii_span_excluding3(rest.as_bytes(), quote, b'\r', b'\n');
                    if span > 0 && self.try_add_bytes(span, heap) {
                        self.cur_field.push_str(&rest[..span]);
                        self.pos.advance_ascii_plain(span);
                        rest = &rest[span..];
                        continue;
                    }
                }
                CsvState::AfterQuote { .. } => {}
            }
            let mut chars = rest.chars();
            if let Some(ch) = chars.next() {
                self.step_char(ch, heap, out)?;
                rest = chars.as_str();
            }
        }
        Ok(())
    }

    #[inline]
    fn try_add_bytes(&mut self, span: usize, heap: Option<&RtHeap>) -> bool {
        let next = self.record_bytes.saturating_add(span);
        if next > self.cfg.max_record_bytes || heap.is_some_and(|h| h.check_budget(next).is_err()) {
            return false;
        }
        self.record_bytes = next;
        true
    }

    #[inline]
    fn consume_newline<'a>(&mut self, rest: &'a str, span: usize) -> &'a str {
        if rest.as_bytes()[span] == b'\r' {
            self.pos.advance_char('\r', 1);
            if rest.as_bytes().get(span + 1) == Some(&b'\n') {
                self.pos.advance_char('\n', 1);
                &rest[span + 2..]
            } else {
                self.swallow_lf = true;
                &rest[span + 1..]
            }
        } else {
            self.pos.advance_char('\n', 1);
            &rest[span + 1..]
        }
    }

    fn push_owned_field(&mut self, field: String) -> Result<(), TextCodecError> {
        if self.cur_fields.len() >= self.cfg.max_fields {
            self.failed = true;
            return Err(TextCodecError::BudgetExceeded {
                pos: self.pos.current(),
                layer: "csv",
                requested: self.cur_fields.len().saturating_add(1),
            });
        }
        self.cur_fields.push(field);
        Ok(())
    }

    fn finish_field(&mut self) -> Result<(), TextCodecError> {
        let field = std::mem::take(&mut self.cur_field);
        self.push_owned_field(field)
    }

    fn emit_row(&mut self, out: &mut Vec<CsvRow>) {
        self.last_cols = self.cur_fields.len();
        out.push(CsvRow {
            base_offset: self.row_start.byte_offset,
            line: self.row_start.line,
            fields: std::mem::take(&mut self.cur_fields),
        });
        self.record_bytes = 0;
        self.state = CsvState::RecordStart;
    }
}
