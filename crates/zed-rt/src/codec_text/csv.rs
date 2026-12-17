//! Lossless RFC-4180 CSV encoder, schema header validator, and chunk-invariant bounded
//! streaming decoder (`design/03-03 §475`, `R5-01b/text-codecs`).

#![forbid(unsafe_code)]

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

fn field_needs_quoting(field: &str, cfg: &CsvConfig) -> bool {
    field
        .chars()
        .any(|c| c == cfg.separator || c == cfg.quote || c == '\n' || c == '\r')
}

/// Encodes one RFC-4180 CSV record (`fields.len() >= 1`) into `out`.
pub fn encode_csv_row(
    fields: &[&str],
    cfg: &CsvConfig,
    out: &mut String,
) -> Result<(), TextCodecError> {
    cfg.validate()?;
    if fields.is_empty() {
        return Err(TextCodecError::InvalidConfig {
            layer: "csv",
            why: "CSV record must contain at least one field",
        });
    }
    let single_empty = fields.len() == 1 && fields[0].is_empty();
    for (idx, &field) in fields.iter().enumerate() {
        if idx > 0 {
            out.push(cfg.separator);
        }
        if single_empty || field_needs_quoting(field, cfg) {
            out.push(cfg.quote);
            for ch in field.chars() {
                if ch == cfg.quote {
                    out.push(cfg.quote);
                }
                out.push(ch);
            }
            out.push(cfg.quote);
        } else {
            out.push_str(field);
        }
    }
    out.push_str(cfg.newline.as_str());
    Ok(())
}

/// Encodes a slice of CSV records losslessly under `cfg`.
pub fn encode_csv(
    rows: &[&[&str]],
    cfg: &CsvConfig,
    out: &mut String,
) -> Result<(), TextCodecError> {
    cfg.validate()?;
    for row in rows {
        encode_csv_row(row, cfg, out)?;
    }
    Ok(())
}

/// Encodes a header row followed by data rows, validating every row matches header arity.
pub fn encode_csv_with_header(
    schema: &CsvHeaderSchema<'_>,
    rows: &[&[&str]],
    cfg: &CsvConfig,
    out: &mut String,
) -> Result<(), TextCodecError> {
    cfg.validate()?;
    encode_csv_row(schema.expected_names, cfg, out)?;
    for row in rows {
        if row.len() != schema.expected_names.len() {
            return Err(TextCodecError::InvalidConfig {
                layer: "csv",
                why: "CSV data row field count does not match header schema",
            });
        }
        encode_csv_row(row, cfg, out)?;
    }
    Ok(())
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

/// Decodes RFC-4180 CSV with strict header schema validation (`T::names`), returning data rows.
pub fn decode_csv_with_headers(
    input: &str,
    schema: &CsvHeaderSchema<'_>,
    cfg: &CsvConfig,
    base_offset: u64,
    heap: Option<&RtHeap>,
    out: &mut Vec<CsvRow>,
) -> Result<usize, TextCodecError> {
    if schema.expected_names.is_empty() {
        return Err(TextCodecError::InvalidConfig {
            layer: "csv",
            why: "CSV header schema must declare at least one column",
        });
    }
    let mut all = Vec::new();
    decode_csv(input, cfg, base_offset, heap, &mut all)?;
    let mut iter = all.into_iter();
    let Some(header) = iter.next() else {
        return Err(TextCodecError::MalformedCsv {
            pos: TextPosition::start(base_offset),
            layer: "csv",
            why: "missing required CSV header row",
        });
    };
    if header.fields.len() != schema.expected_names.len() {
        return Err(TextCodecError::MalformedCsv {
            pos: TextPosition {
                byte_offset: header.base_offset,
                line: header.line,
                col: 1,
            },
            layer: "csv",
            why: "CSV header column count does not match schema",
        });
    }
    for (got, &want) in header.fields.iter().zip(schema.expected_names.iter()) {
        if got != want {
            return Err(TextCodecError::MalformedCsv {
                pos: TextPosition {
                    byte_offset: header.base_offset,
                    line: header.line,
                    col: 1,
                },
                layer: "csv",
                why: "CSV header column name does not match schema",
            });
        }
    }
    let before = out.len();
    for row in iter {
        if row.fields.len() != schema.expected_names.len() {
            out.truncate(before);
            return Err(TextCodecError::MalformedCsv {
                pos: TextPosition {
                    byte_offset: row.base_offset,
                    line: row.line,
                    col: 1,
                },
                layer: "csv",
                why: "CSV data row field count does not match header schema",
            });
        }
        out.push(row);
    }
    Ok(out.len() - before)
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
        for ch in chunk.chars() {
            self.step_char(ch, heap, out)?;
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

    fn finish_field(&mut self) -> Result<(), TextCodecError> {
        if self.cur_fields.len() >= self.cfg.max_fields {
            self.failed = true;
            return Err(TextCodecError::BudgetExceeded {
                pos: self.pos.current(),
                layer: "csv",
                requested: self.cur_fields.len().saturating_add(1),
            });
        }
        self.cur_fields.push(std::mem::take(&mut self.cur_field));
        Ok(())
    }

    fn emit_row(&mut self, out: &mut Vec<CsvRow>) {
        out.push(CsvRow {
            base_offset: self.row_start.byte_offset,
            line: self.row_start.line,
            fields: std::mem::take(&mut self.cur_fields),
        });
        self.record_bytes = 0;
        self.state = CsvState::RecordStart;
    }
}
