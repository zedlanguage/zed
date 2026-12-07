//! TSV encoders and cumulative heap-budget accounting for `zed_rt::codec_text::tsv`.

#![forbid(unsafe_code)]

use crate::codec_text::csv::{CsvHeaderSchema, encode_csv_row};
use crate::codec_text::{TextCodecError, TextPosition, check_text_budget};
use crate::heap::RtHeap;

use super::{TsvConfig, TsvMode, cfg_err, remap_csv_err};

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
