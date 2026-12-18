//! RFC-4180 CSV encoders and header-schema validator (`zed_rt::codec_text::csv`).

#![forbid(unsafe_code)]

use crate::codec_text::csv::{CsvConfig, CsvHeaderSchema, CsvRow, decode_csv};
use crate::codec_text::swar::{find_byte, find_byte4};
use crate::codec_text::{TextCodecError, TextPosition};
use crate::heap::RtHeap;

fn field_needs_quoting(field: &str, cfg: &CsvConfig) -> bool {
    if cfg.separator.is_ascii() && cfg.quote.is_ascii() {
        find_byte4(
            field.as_bytes(),
            cfg.separator as u8,
            cfg.quote as u8,
            b'\n',
            b'\r',
        )
        .is_some()
    } else {
        field
            .chars()
            .any(|c| c == cfg.separator || c == cfg.quote || c == '\n' || c == '\r')
    }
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
    let est: usize = fields.iter().map(|f| f.len() + 1).sum::<usize>() + 2;
    out.reserve(est);
    let single_empty = fields.len() == 1 && fields[0].is_empty();
    for (idx, &field) in fields.iter().enumerate() {
        if idx > 0 {
            out.push(cfg.separator);
        }
        if single_empty || field_needs_quoting(field, cfg) {
            out.push(cfg.quote);
            if cfg.quote.is_ascii() {
                let qb = cfg.quote as u8;
                let mut rest = field;
                while let Some(pos) = find_byte(rest.as_bytes(), qb) {
                    out.push_str(&rest[..=pos]);
                    out.push(cfg.quote);
                    rest = &rest[pos + 1..];
                }
                out.push_str(rest);
            } else {
                for ch in field.chars() {
                    if ch == cfg.quote {
                        out.push(cfg.quote);
                    }
                    out.push(ch);
                }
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
    let hdr_pos = TextPosition {
        byte_offset: header.base_offset,
        line: header.line,
        col: 1,
    };
    if header.fields.len() != schema.expected_names.len() {
        return Err(TextCodecError::MalformedCsv {
            pos: hdr_pos,
            layer: "csv",
            why: "CSV header column count does not match schema",
        });
    }
    for (got, &want) in header.fields.iter().zip(schema.expected_names.iter()) {
        if got != want {
            return Err(TextCodecError::MalformedCsv {
                pos: hdr_pos,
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

/// Decodes RFC-4180 CSV rows from `input` into a reference-counted [`RtHeap`] `Array` of
/// `Array`s of `Rope` strings, releasing all intermediate allocations on any error.
pub fn decode_csv_heap(
    heap: &mut RtHeap,
    input: &str,
    cfg: &CsvConfig,
    base_offset: u64,
) -> Result<crate::owned::OwnedWord, TextCodecError> {
    let mut rows = Vec::new();
    decode_csv(input, cfg, base_offset, Some(heap), &mut rows)?;
    crate::codec_text::rows_to_heap(heap, &rows, base_offset, "csv")
}
