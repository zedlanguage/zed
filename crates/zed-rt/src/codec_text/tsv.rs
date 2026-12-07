//! Out-of-the-box TSV encoder, header-schema validator, zero-copy strict slice
//! iterator, and chunk-invariant bounded streaming decoder (`R9-02c/data-formats`).

#![forbid(unsafe_code)]

use crate::codec_text::csv::{
    CsvConfig, CsvHeaderSchema, CsvRow, CsvStreamDecoder, encode_csv_row,
};
use crate::codec_text::lines::{LinesSliceIter, TextSlice, decode_lines_slice};
use crate::codec_text::{
    NewlineMode, PosTracker, TextCodecError, TextPosition, check_text_budget, rows_to_heap,
};
use crate::{heap::RtHeap, owned::OwnedWord};

/// Decoded TSV record (identical layout to [`CsvRow`]).
pub type TsvRow = CsvRow;

/// TSV dialect mode controlling quoting and backslash escaping.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TsvMode {
    /// Literal `\t` delimits fields, `"` is ordinary data, embedded `\t`/`\n`/`\r` rejected.
    IanaStrict,
    /// Bijective backslash-escaped TSV (`\t`, `\n`, `\r`, `\\`).
    IanaEscaped,
    /// RFC-4180 quoted TSV (`separator = '\t'`, `quote = '"'`, `newline = Lf`).
    QuotedRfc4180,
}

/// Static configuration for TSV encoding and bounded streaming decoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TsvConfig {
    /// Active TSV dialect mode.
    pub mode: TsvMode,
    /// Line terminator emitted on encode (default [`NewlineMode::Lf`]).
    pub newline: NewlineMode,
    /// Hard anti-OOM ceiling on buffered bytes in one record.
    pub max_record_bytes: usize,
    /// Hard anti-OOM ceiling on field count per record.
    pub max_fields: usize,
}

impl TsvConfig {
    /// IANA-strict TSV configuration (LF, 16 MiB / 65,536 fields).
    #[must_use]
    pub const fn iana_strict() -> Self {
        Self::with_mode(TsvMode::IanaStrict)
    }
    /// Bijective backslash-escaped TSV configuration.
    #[must_use]
    pub const fn iana_escaped() -> Self {
        Self::with_mode(TsvMode::IanaEscaped)
    }
    /// RFC-4180 quoted TSV configuration (`\t` separator, `"` quote, LF).
    #[must_use]
    pub const fn quoted_rfc4180() -> Self {
        Self::with_mode(TsvMode::QuotedRfc4180)
    }
    /// Default-sized configuration for `mode`.
    #[must_use]
    pub const fn with_mode(mode: TsvMode) -> Self {
        Self {
            mode,
            newline: NewlineMode::Lf,
            max_record_bytes: 16 * 1024 * 1024,
            max_fields: 65_536,
        }
    }
    /// Validates that record byte and field limits are positive.
    pub fn validate(&self) -> Result<(), TextCodecError> {
        if self.max_record_bytes == 0 || self.max_fields == 0 {
            return Err(cfg_err("TSV limits must be positive"));
        }
        Ok(())
    }
    const fn quoted_csv_cfg(&self) -> CsvConfig {
        CsvConfig {
            separator: '\t',
            quote: '"',
            newline: self.newline,
            max_record_bytes: self.max_record_bytes,
            max_fields: self.max_fields,
        }
    }
}

impl Default for TsvConfig {
    fn default() -> Self {
        Self::iana_strict()
    }
}

const fn cfg_err(why: &'static str) -> TextCodecError {
    TextCodecError::InvalidConfig { layer: "tsv", why }
}
const fn malformed(pos: TextPosition, why: &'static str) -> TextCodecError {
    TextCodecError::MalformedCsv {
        pos,
        layer: "tsv",
        why,
    }
}
const fn budget_err(pos: TextPosition, requested: usize) -> TextCodecError {
    TextCodecError::BudgetExceeded {
        pos,
        layer: "tsv",
        requested,
    }
}
const fn esc_err(pos: TextPosition, why: &'static str) -> TextCodecError {
    TextCodecError::InvalidEscape {
        pos,
        layer: "tsv",
        why,
    }
}
const fn row_pos(row: &TsvRow) -> TextPosition {
    TextPosition {
        byte_offset: row.base_offset,
        line: row.line,
        col: 1,
    }
}

fn remap_csv_err(err: TextCodecError) -> TextCodecError {
    match err {
        TextCodecError::MalformedCsv { pos, why, .. } => malformed(pos, why),
        TextCodecError::BudgetExceeded { pos, requested, .. } => budget_err(pos, requested),
        other => other,
    }
}

/// Encodes one TSV record (`f.len() >= 1`) into `out`.
pub fn encode_tsv_row(f: &[&str], cfg: &TsvConfig, out: &mut String) -> Result<(), TextCodecError> {
    cfg.validate()?;
    if f.is_empty() {
        return Err(cfg_err("TSV record must contain at least one field"));
    }
    if cfg.mode == TsvMode::QuotedRfc4180 {
        return encode_csv_row(f, &cfg.quoted_csv_cfg(), out).map_err(remap_csv_err);
    }
    if cfg.mode == TsvMode::IanaStrict {
        let mut off = 0u64;
        for (idx, &fld) in f.iter().enumerate() {
            for (col, ch) in fld.chars().enumerate() {
                if matches!(ch, '\t' | '\n' | '\r') {
                    let pos = TextPosition {
                        byte_offset: off,
                        line: idx as u64 + 1,
                        col: col as u64 + 1,
                    };
                    return Err(TextCodecError::BadEncoding {
                        pos,
                        layer: "tsv",
                        why: "TSV strict mode forbids tab, CR, or LF (#tsvForbiddenChar)",
                    });
                }
                off = off.saturating_add(ch.len_utf8() as u64);
            }
            off = off.saturating_add(1);
        }
    }
    for (idx, &field) in f.iter().enumerate() {
        if idx > 0 {
            out.push('\t');
        }
        if cfg.mode == TsvMode::IanaEscaped {
            for ch in field.chars() {
                match ch {
                    '\t' => out.push_str("\\t"),
                    '\n' => out.push_str("\\n"),
                    '\r' => out.push_str("\\r"),
                    '\\' => out.push_str("\\\\"),
                    _ => out.push(ch),
                }
            }
        } else {
            out.push_str(field);
        }
    }
    out.push_str(cfg.newline.as_str());
    Ok(())
}

/// Encodes a slice of TSV records under `cfg`.
pub fn encode_tsv(
    rows: &[&[&str]],
    cfg: &TsvConfig,
    out: &mut String,
) -> Result<(), TextCodecError> {
    cfg.validate()?;
    for row in rows {
        encode_tsv_row(row, cfg, out)?;
    }
    Ok(())
}

/// Encodes a header row followed by data rows, checking every row matches header arity.
pub fn encode_tsv_with_header(
    schema: &CsvHeaderSchema<'_>,
    rows: &[&[&str]],
    cfg: &TsvConfig,
    out: &mut String,
) -> Result<(), TextCodecError> {
    cfg.validate()?;
    encode_tsv_row(schema.expected_names, cfg, out)?;
    for row in rows {
        if row.len() != schema.expected_names.len() {
            return Err(cfg_err("TSV data row arity does not match header schema"));
        }
        encode_tsv_row(row, cfg, out)?;
    }
    Ok(())
}

/// Decodes whole-buffer TSV text via [`TsvStreamDecoder`].
pub fn decode_tsv(
    input: &str,
    cfg: &TsvConfig,
    base_offset: u64,
    heap: Option<&RtHeap>,
    out: &mut Vec<TsvRow>,
) -> Result<usize, TextCodecError> {
    let start = out.len();
    let mut dec = TsvStreamDecoder::new(*cfg, base_offset)?;
    if let Err(err) = dec
        .push_chunk(input, heap, out)
        .and_then(|_| dec.finish(out))
    {
        out.truncate(start);
        return Err(err);
    }
    Ok(out.len() - start)
}

/// Decodes TSV with strict header validation reusing [`CsvHeaderSchema`], returning data rows.
pub fn decode_tsv_with_headers(
    input: &str,
    schema: &CsvHeaderSchema<'_>,
    cfg: &TsvConfig,
    base_offset: u64,
    heap: Option<&RtHeap>,
    out: &mut Vec<TsvRow>,
) -> Result<usize, TextCodecError> {
    let want = schema.expected_names;
    if want.is_empty() {
        return Err(cfg_err("TSV header schema must be non-empty"));
    }
    let mut all = Vec::new();
    decode_tsv(input, cfg, base_offset, heap, &mut all)?;
    let mut iter = all.into_iter();
    let Some(hdr) = iter.next() else {
        return Err(malformed(
            TextPosition::start(base_offset),
            "missing TSV header row",
        ));
    };
    if hdr.fields.len() != want.len() {
        return Err(malformed(row_pos(&hdr), "TSV header column count mismatch"));
    }
    if hdr.fields.iter().zip(want).any(|(g, &w)| g != w) {
        return Err(malformed(row_pos(&hdr), "TSV header column name mismatch"));
    }
    let before = out.len();
    for row in iter {
        if row.fields.len() != want.len() {
            out.truncate(before);
            return Err(malformed(row_pos(&row), "TSV data row arity mismatch"));
        }
        out.push(row);
    }
    Ok(out.len() - before)
}

/// Returns a zero-allocation borrowed iterator over IANA-strict TSV row slices (`0 -> 0 B`).
#[must_use]
pub const fn decode_tsv_strict_slice(input: &str, base_offset: u64) -> LinesSliceIter<'_> {
    decode_lines_slice(input, base_offset)
}

/// Returns a zero-allocation iterator over tab-delimited fields in a strict TSV row slice.
#[must_use]
pub fn tsv_strict_fields(row: TextSlice<'_>) -> std::str::Split<'_, char> {
    row.text.split('\t')
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LinearState {
    RecordStart,
    InField,
    InEscape(TextPosition),
}

/// Chunk-invariant, bounded-memory streaming TSV decoder supporting all [`TsvMode`] dialects.
#[derive(Clone, Debug)]
pub struct TsvStreamDecoder {
    cfg: TsvConfig,
    pos: PosTracker,
    quoted: Option<CsvStreamDecoder>,
    state: LinearState,
    swallow_lf: bool,
    row_start: TextPosition,
    cur_field: String,
    cur_fields: Vec<String>,
    record_bytes: usize,
    at_stream_start: bool,
    failed: bool,
}

impl TsvStreamDecoder {
    /// Creates a validated streaming TSV decoder starting at `base_offset`.
    pub fn new(cfg: TsvConfig, base_offset: u64) -> Result<Self, TextCodecError> {
        cfg.validate()?;
        let quoted = if cfg.mode == TsvMode::QuotedRfc4180 {
            Some(CsvStreamDecoder::new(cfg.quoted_csv_cfg(), base_offset).map_err(remap_csv_err)?)
        } else {
            None
        };
        Ok(Self {
            cfg,
            pos: PosTracker::new(base_offset),
            quoted,
            state: LinearState::RecordStart,
            swallow_lf: false,
            row_start: TextPosition::start(base_offset),
            cur_field: String::new(),
            cur_fields: Vec::new(),
            record_bytes: 0,
            at_stream_start: true,
            failed: false,
        })
    }

    fn check_latched(&self) -> Result<(), TextCodecError> {
        if self.failed {
            return Err(malformed(self.pos.current(), "TSV decoder latched error"));
        }
        Ok(())
    }

    fn latch(&mut self, err: TextCodecError) -> TextCodecError {
        self.failed = true;
        err
    }

    fn strip_leading_bom<'a>(&mut self, chunk: &'a str) -> &'a str {
        if self.at_stream_start && !chunk.is_empty() {
            self.at_stream_start = false;
            if let Some(rest) = chunk.strip_prefix('\u{FEFF}') {
                let next_off = self.pos.current().byte_offset.saturating_add(3);
                self.pos = PosTracker::new(next_off);
                self.row_start = TextPosition::start(next_off);
                if self.quoted.is_some()
                    && let Ok(dec) = CsvStreamDecoder::new(self.cfg.quoted_csv_cfg(), next_off)
                {
                    self.quoted = Some(dec);
                }
                return rest;
            }
        }
        chunk
    }

    /// Feeds one UTF-8 chunk, emitting complete [`TsvRow`] records to `out`.
    pub fn push_chunk(
        &mut self,
        chunk: &str,
        heap: Option<&RtHeap>,
        out: &mut Vec<TsvRow>,
    ) -> Result<usize, TextCodecError> {
        self.check_latched()?;
        let chunk = self.strip_leading_bom(chunk);
        if let Some(csv) = &mut self.quoted {
            return csv
                .push_chunk(chunk, heap, out)
                .map_err(|e| self.latch(remap_csv_err(e)));
        }
        let before = out.len();
        for ch in chunk.chars() {
            self.step_linear(ch, heap, out).map_err(|e| self.latch(e))?;
        }
        Ok(out.len() - before)
    }

    /// Finalizes the TSV stream, rejecting dangling backslash escapes or unterminated quotes.
    pub fn finish(&mut self, out: &mut Vec<TsvRow>) -> Result<usize, TextCodecError> {
        self.check_latched()?;
        if let Some(csv) = &mut self.quoted {
            return csv.finish(out).map_err(|e| self.latch(remap_csv_err(e)));
        }
        match self.state {
            LinearState::RecordStart => Ok(0),
            LinearState::InField => {
                self.finish_field(self.pos.current())
                    .map_err(|e| self.latch(e))?;
                self.emit_row(out);
                Ok(1)
            }
            LinearState::InEscape(esc_pos) => {
                Err(self.latch(esc_err(esc_pos, "unterminated backslash escape at TSV EOF")))
            }
        }
    }

    fn step_linear(
        &mut self,
        ch: char,
        heap: Option<&RtHeap>,
        out: &mut Vec<TsvRow>,
    ) -> Result<(), TextCodecError> {
        let ch_pos = self.pos.current();
        if self.state == LinearState::RecordStart && self.swallow_lf {
            self.swallow_lf = false;
            if ch == '\n' {
                self.pos.advance_char('\n', 1);
                return Ok(());
            }
        }
        if let LinearState::InEscape(esc_pos) = self.state {
            let dec = match ch {
                't' => '\t',
                'n' => '\n',
                'r' => '\r',
                '\\' => '\\',
                _ => return Err(esc_err(esc_pos, "unknown TSV escape")),
            };
            self.push_ch(dec, ch_pos, heap)?;
            self.state = LinearState::InField;
        } else {
            if self.state == LinearState::RecordStart {
                self.row_start = ch_pos;
            }
            if self.cfg.mode == TsvMode::IanaEscaped && ch == '\\' {
                self.state = LinearState::InEscape(ch_pos);
            } else if ch == '\t' {
                self.finish_field(ch_pos)?;
                self.state = LinearState::InField;
            } else if ch == '\r' || ch == '\n' {
                self.finish_field(ch_pos)?;
                self.emit_row(out);
                self.swallow_lf = ch == '\r';
            } else {
                self.push_ch(ch, ch_pos, heap)?;
                self.state = LinearState::InField;
            }
        }
        self.pos.advance_char(ch, ch.len_utf8() as u64);
        Ok(())
    }

    fn push_ch(
        &mut self,
        ch: char,
        pos: TextPosition,
        heap: Option<&RtHeap>,
    ) -> Result<(), TextCodecError> {
        let next = self.record_bytes.saturating_add(ch.len_utf8());
        if next > self.cfg.max_record_bytes {
            return Err(budget_err(pos, next));
        }
        check_text_budget(heap, next, pos, "tsv")?;
        self.record_bytes = next;
        self.cur_field.push(ch);
        Ok(())
    }

    fn finish_field(&mut self, pos: TextPosition) -> Result<(), TextCodecError> {
        if self.cur_fields.len() >= self.cfg.max_fields {
            return Err(budget_err(pos, self.cur_fields.len().saturating_add(1)));
        }
        self.cur_fields.push(std::mem::take(&mut self.cur_field));
        Ok(())
    }

    fn emit_row(&mut self, out: &mut Vec<TsvRow>) {
        out.push(TsvRow {
            base_offset: self.row_start.byte_offset,
            line: self.row_start.line,
            fields: std::mem::take(&mut self.cur_fields),
        });
        self.record_bytes = 0;
        self.state = LinearState::RecordStart;
    }
}

/// Decodes TSV rows into an [`RtHeap`] `Array` of `Array`s of `Rope` strings (`live_objects() == 0` safe).
pub fn decode_tsv_heap(
    heap: &mut RtHeap,
    input: &str,
    cfg: &TsvConfig,
    base_offset: u64,
) -> Result<OwnedWord, TextCodecError> {
    let mut rows = Vec::new();
    decode_tsv(input, cfg, base_offset, Some(heap), &mut rows)?;
    rows_to_heap(heap, &rows, base_offset, "tsv")
}
