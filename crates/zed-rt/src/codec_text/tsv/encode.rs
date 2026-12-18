//! TSV encoders, helpers, and cumulative heap-budget accounting for `zed_rt::codec_text::tsv`.

#![forbid(unsafe_code)]

use crate::codec_text::csv::{CsvHeaderSchema, encode_csv_row};
use crate::codec_text::lines::{LinesSliceIter, TextSlice, decode_lines_slice};
use crate::codec_text::swar::{find_byte3, find_byte4};
use crate::codec_text::{TextCodecError, TextPosition, check_text_budget, rows_to_heap};
use crate::heap::RtHeap;
use crate::owned::OwnedWord;

use super::{TsvConfig, TsvMode, TsvRow, cfg_err, decode_tsv, remap_csv_err};

pub(super) const FIELD_OVERHEAD: usize = core::mem::size_of::<String>();

/// Tracks cumulative decoded payload and per-field overhead bytes against `RtHeap`.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct DecodeBudget {
    live: usize,
}

impl DecodeBudget {
    pub(super) fn charge(
        &mut self,
        heap: Option<&RtHeap>,
        bytes: usize,
        pos: TextPosition,
        layer: &'static str,
    ) -> Result<(), TextCodecError> {
        let next = self.live.saturating_add(bytes);
        check_text_budget(heap, next, pos, layer)?;
        self.live = next;
        Ok(())
    }
}

pub(super) const fn budget_err(pos: TextPosition, requested: usize) -> TextCodecError {
    TextCodecError::BudgetExceeded {
        pos,
        layer: "tsv",
        requested,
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
            let b = fld.as_bytes();
            if let Some(hit) = find_byte3(b, b'\t', b'\n', b'\r') {
                let col = fld[..hit].chars().count() as u64 + 1;
                let pos = TextPosition {
                    byte_offset: off.saturating_add(hit as u64),
                    line: idx as u64 + 1,
                    col,
                };
                return Err(TextCodecError::BadEncoding {
                    pos,
                    layer: "tsv",
                    why: "TSV strict mode forbids tab, CR, or LF (#tsvForbiddenChar)",
                });
            }
            off = off.saturating_add(b.len() as u64 + 1);
        }
    }
    let est: usize = f.iter().map(|s| s.len() + 1).sum::<usize>() + 1;
    out.reserve(est);
    for (idx, &field) in f.iter().enumerate() {
        if idx > 0 {
            out.push('\t');
        }
        if cfg.mode == TsvMode::IanaEscaped {
            let mut rest = field;
            while !rest.is_empty() {
                match find_byte4(rest.as_bytes(), b'\t', b'\n', b'\r', b'\\') {
                    None => {
                        out.push_str(rest);
                        break;
                    }
                    Some(hit) => {
                        if hit > 0 {
                            out.push_str(&rest[..hit]);
                        }
                        let esc = match rest.as_bytes()[hit] {
                            b'\t' => "\\t",
                            b'\n' => "\\n",
                            b'\r' => "\\r",
                            _ => "\\\\",
                        };
                        out.push_str(esc);
                        rest = &rest[hit + 1..];
                    }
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

/// Decodes TSV with a required header row validated against `schema`, appending data rows to `out`.
pub fn decode_tsv_with_headers(
    input: &str,
    schema: &CsvHeaderSchema<'_>,
    cfg: &TsvConfig,
    base_offset: u64,
    heap: Option<&RtHeap>,
    out: &mut Vec<TsvRow>,
) -> Result<usize, TextCodecError> {
    if schema.expected_names.is_empty() {
        return Err(cfg_err(
            "TSV header schema must contain at least one column",
        ));
    }
    let mut all = Vec::new();
    decode_tsv(input, cfg, base_offset, heap, &mut all)?;
    let Some(header) = all.first() else {
        return Err(super::malformed(
            TextPosition::start(base_offset),
            "TSV input with header schema is empty",
        ));
    };
    let names_match = header.fields.len() == schema.expected_names.len()
        && header
            .fields
            .iter()
            .zip(schema.expected_names.iter())
            .all(|(a, b)| a == b);
    if !names_match {
        return Err(super::malformed(
            super::row_pos(header),
            "TSV header names do not match expected schema",
        ));
    }
    let mut emitted = 0usize;
    for row in all.into_iter().skip(1) {
        if row.fields.len() != schema.expected_names.len() {
            return Err(super::malformed(
                super::row_pos(&row),
                "TSV data row arity does not match header schema",
            ));
        }
        out.push(row);
        emitted += 1;
    }
    Ok(emitted)
}

/// Returns a zero-allocation iterator over lines of a strict TSV slice (stripping leading UTF-8 BOM).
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

pub(super) fn utf8_chunk_split(s: &str, max_bytes: usize) -> usize {
    if s.len() <= max_bytes {
        return s.len();
    }
    let mut idx = max_bytes;
    while idx > 0 && !s.is_char_boundary(idx) {
        idx -= 1;
    }
    idx
}
