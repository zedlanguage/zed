//! Out-of-the-box TSV encoder, header-schema validator, zero-copy strict slice
//! iterator, and chunk-invariant bounded streaming decoder (`R9-02c/data-formats`).

#![forbid(unsafe_code)]

mod encode;

use crate::codec_text::csv::{CsvConfig, CsvHeaderSchema, CsvRow, CsvStreamDecoder};
use crate::codec_text::lines::{LinesSliceIter, TextSlice, decode_lines_slice};
use crate::codec_text::{NewlineMode, PosTracker, TextCodecError, TextPosition, rows_to_heap};
use crate::{heap::RtHeap, owned::OwnedWord};

use self::encode::{DecodeBudget, FIELD_OVERHEAD};
pub use self::encode::{encode_tsv, encode_tsv_row, encode_tsv_with_header};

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
    pub(super) const fn quoted_csv_cfg(&self) -> CsvConfig {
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

pub(super) const fn cfg_err(why: &'static str) -> TextCodecError {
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

pub(super) fn remap_csv_err(err: TextCodecError) -> TextCodecError {
    match err {
        TextCodecError::MalformedCsv { pos, why, .. } => malformed(pos, why),
        TextCodecError::BudgetExceeded { pos, requested, .. } => budget_err(pos, requested),
        other => other,
    }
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
pub fn decode_tsv_strict_slice(input: &str, base_offset: u64) -> LinesSliceIter<'_> {
    match input.strip_prefix('\u{FEFF}') {
        Some(rest) => decode_lines_slice(rest, base_offset.saturating_add(3)),
        None => decode_lines_slice(input, base_offset),
    }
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
    budget: DecodeBudget,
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
            budget: DecodeBudget::default(),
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
        if self.quoted.is_some() {
            return self.push_quoted_chunked(chunk, heap, out);
        }
        let before = out.len();
        for ch in chunk.chars() {
            self.step_linear(ch, heap, out).map_err(|e| self.latch(e))?;
        }
        Ok(out.len() - before)
    }

    fn push_quoted_chunked(
        &mut self,
        chunk: &str,
        heap: Option<&RtHeap>,
        out: &mut Vec<TsvRow>,
    ) -> Result<usize, TextCodecError> {
        let before = out.len();
        let mut rest = chunk;
        while !rest.is_empty() {
            let split = utf8_chunk_split(rest, 4096);
            let (part, tail) = rest.split_at(split);
            let row_start = out.len();
            if let Some(csv) = &mut self.quoted {
                csv.push_chunk(part, heap, out)
                    .map_err(|e| self.latch(remap_csv_err(e)))?;
            }
            for row in &out[row_start..] {
                let bytes: usize = row
                    .fields
                    .iter()
                    .map(|f| f.len().saturating_add(FIELD_OVERHEAD))
                    .sum();
                if let Err(err) = self.budget.charge(heap, bytes, row_pos(row), "tsv") {
                    out.truncate(before);
                    return Err(self.latch(err));
                }
            }
            rest = tail;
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
                self.finish_field(self.pos.current(), None)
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
                self.finish_field(ch_pos, heap)?;
                self.state = LinearState::InField;
            } else if ch == '\r' || ch == '\n' {
                self.finish_field(ch_pos, heap)?;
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
        self.budget.charge(heap, ch.len_utf8(), pos, "tsv")?;
        self.record_bytes = next;
        self.cur_field.push(ch);
        Ok(())
    }

    fn finish_field(
        &mut self,
        pos: TextPosition,
        heap: Option<&RtHeap>,
    ) -> Result<(), TextCodecError> {
        if self.cur_fields.len() >= self.cfg.max_fields {
            return Err(budget_err(pos, self.cur_fields.len().saturating_add(1)));
        }
        self.budget.charge(heap, FIELD_OVERHEAD, pos, "tsv")?;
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

fn utf8_chunk_split(s: &str, max_bytes: usize) -> usize {
    if s.len() <= max_bytes {
        return s.len();
    }
    let mut idx = max_bytes;
    while idx > 0 && !s.is_char_boundary(idx) {
        idx -= 1;
    }
    idx
}
