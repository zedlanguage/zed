//! Text layer values for the compiled codec protocol.
#![forbid(unsafe_code)]

use crate::codec_bin::Endian;
use crate::codec_text::*;
use crate::codec_value::{CodecFailure, CodecValue as V, Output};

pub(crate) fn apply(id: u64, encode: bool, param: i64, v: &V<'_>) -> Output {
    let endian = if param < 0 {
        Endian::Little
    } else {
        Endian::Big
    };
    let mode = if param.unsigned_abs() == 2 {
        InvalidMode::Replace
    } else {
        InvalidMode::Strict
    };
    let mut text = String::new();
    match id {
        18..=20 if encode => {
            let s = v.text()?;
            let cap = match id {
                18 => s.len(),
                19 => s.len().saturating_mul(2),
                _ => s.len().saturating_mul(4),
            };
            let mut bytes = Vec::with_capacity(cap);
            match id {
                18 => encode_utf8(s, &mut bytes),
                19 => encode_utf16(s, endian, &mut bytes),
                _ => encode_utf32(s, endian, &mut bytes),
            }
            return Ok(V::Bytes(bytes.into()));
        }
        18 => {
            decode_utf8(v.bytes()?, mode, 0, None, &mut text)?;
        }
        19 => {
            decode_utf16(v.bytes()?, endian, mode, 0, None, &mut text)?;
        }
        20 => {
            decode_utf32(v.bytes()?, endian, mode, 0, None, &mut text)?;
        }
        21 if encode => {
            let mut units = Vec::new();
            encode_utf16_units(v.text()?, &mut units);
            return Ok(V::List(
                units.into_iter().map(|n| V::Int(n.into())).collect(),
            ));
        }
        21 => {
            let units = v
                .items()?
                .iter()
                .map(|item| match item {
                    V::Int(i) => u16::try_from(*i).ok(),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()
                .ok_or_else(|| CodecFailure::invalid("utf16Units", "invalid code unit"))?;
            decode_utf16_units(&units, mode, 0, None, &mut text)?;
        }
        22..=25 => return lines(id, encode, param, v),
        26..=29 => return table(id, encode, param, v),
        _ if encode => encode_escaped(v.text()?, &mut text),
        _ => {
            decode_escaped(v.text()?, 0, None, &mut text)?;
        }
    }
    Ok(V::Text(text))
}

fn lines(id: u64, encode: bool, param: i64, value: &V<'_>) -> Output {
    let delim = || {
        u32::try_from(param)
            .ok()
            .and_then(char::from_u32)
            .ok_or_else(|| CodecFailure::invalid("textDelimited", "invalid delimiter scalar"))
    };
    if encode {
        let items = value
            .items()?
            .iter()
            .map(V::text)
            .collect::<Result<Vec<_>, _>>()?;
        let mut text = String::new();
        match id {
            22 => encode_lines(&items, NewlineMode::Lf, &mut text)?,
            23 => encode_lines(&items, NewlineMode::Crlf, &mut text)?,
            24 => encode_raw_lines(&items, &mut text)?,
            _ => encode_text_delimited(&items, delim()?, &mut text)?,
        }
        return Ok(V::Text(text));
    }
    let text = value.text()?;
    let item = |s: TextSlice<'_>| V::Text(s.text.into());
    let rows = match id {
        22 | 23 => decode_lines_slice(text, 0).map(item).collect(),
        24 => decode_raw_lines_slice(text, 0).map(item).collect(),
        _ => decode_text_delimited_slice(text, delim()?, 0)
            .map(item)
            .collect(),
    };
    Ok(V::List(rows))
}

fn table(id: u64, encode: bool, param: i64, value: &V<'_>) -> Output {
    let tsv = match id {
        27 => TsvConfig::iana_strict(),
        28 => TsvConfig::iana_escaped(),
        _ => TsvConfig::quoted_rfc4180(),
    };
    let csv = CsvConfig::rfc4180();
    if encode {
        let rows = value.items()?;
        let mut text = String::with_capacity(rows.len().saturating_mul(32));
        let mut fields = Vec::new();
        for row in rows {
            fields.clear();
            for item in row.items()? {
                fields.push(item.text()?);
            }
            if id == 26 {
                encode_csv_row(&fields, &csv, &mut text)?;
            } else {
                encode_tsv_row(&fields, &tsv, &mut text)?;
            }
        }
        return Ok(V::Text(text));
    }
    let mut rows = Vec::new();
    if id == 26 {
        let wire = value.text()?;
        decode_csv(wire, &csv, 0, None, &mut rows)?;
        if param == 1 {
            let mut canonical = String::with_capacity(wire.len());
            let mut fields = Vec::new();
            for row in &rows {
                fields.clear();
                fields.extend(row.fields.iter().map(String::as_str));
                encode_csv_row(&fields, &csv, &mut canonical)?;
            }
            if wire != canonical {
                let at = wire
                    .bytes()
                    .zip(canonical.bytes())
                    .take_while(|(a, b)| a == b)
                    .count();
                return Err(CodecFailure {
                    at: at as u64,
                    layer: "csv",
                    why: "non-canonical CSV representation".into(),
                });
            }
        }
    } else {
        decode_tsv(value.text()?, &tsv, 0, None, &mut rows)?;
    }
    Ok(V::List(
        rows.into_iter()
            .map(|r| V::List(r.fields.into_iter().map(V::Text).collect()))
            .collect(),
    ))
}
