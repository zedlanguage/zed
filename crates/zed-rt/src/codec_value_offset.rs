//! Map a failed child decoder's position through its successfully decoded parent.
#![forbid(unsafe_code)]

use crate::codec_bin::Endian;
use crate::codec_text::{InvalidMode, Utf8StreamDecoder, Utf16StreamDecoder, Utf32StreamDecoder};
use crate::codec_value::{CodecFailure, CodecValue as V, Output};

fn bad_offset<T>(_: T) -> CodecFailure {
    CodecFailure::invalid("codec", "invalid offset mapping")
}

pub(super) fn rebase(parent: i64, input: &V<'_>) -> Output {
    let V::Tuple(args) = input else {
        return Err(bad_offset(()));
    };
    let [V::Int(config), wire, decoded, V::Int(pos)] = args.as_slice() else {
        return Err(bad_offset(()));
    };
    let pos = usize::try_from(*pos).map_err(bad_offset)?;
    let mapped = match parent {
        14 => pos.saturating_add(usize::try_from(config.unsigned_abs()).map_err(bad_offset)?),
        16 => pos.saturating_mul(2),
        17 => {
            if pos >= decoded.bytes()?.len() {
                wire.bytes()?.len()
            } else {
                pos.saturating_mul(4) / 3
            }
        }
        18 if *config == 1 => pos,
        18..=20 => unicode(parent, *config, wire.bytes()?, pos)?,
        21 => decoded
            .text()?
            .char_indices()
            .take_while(|(i, _)| *i < pos)
            .map(|(_, c)| c.len_utf16())
            .sum(),
        30 => escaped(wire.text()?, decoded.text()?, pos),
        // Compression has member-level provenance. Attribute an inner format error
        // to the start of the compressed member that produced its input.
        31..=33 => 0,
        _ => pos,
    };
    Ok(V::Int(mapped as i128))
}

fn unicode(parent: i64, config: i128, wire: &[u8], pos: usize) -> Result<usize, CodecFailure> {
    let endian = if config < 0 {
        Endian::Little
    } else {
        Endian::Big
    };
    let mode = if config.unsigned_abs() == 2 {
        InvalidMode::Replace
    } else {
        InvalidMode::Strict
    };
    let mut utf8 = Utf8StreamDecoder::new(mode, 0);
    let mut utf16 = Utf16StreamDecoder::new(endian, mode, 0);
    let mut utf32 = Utf32StreamDecoder::new(endian, mode, 0);
    let unit = match parent {
        18 => 1,
        19 => 2,
        _ => 4,
    };
    let mut emitted = String::new();
    let mut output_pos = 0;
    let mut first = 0;
    for (index, chunk) in wire.chunks(unit).enumerate() {
        emitted.clear();
        match parent {
            18 => utf8.push_chunk(chunk, None, &mut emitted)?,
            19 => utf16.push_chunk(chunk, None, &mut emitted)?,
            _ => utf32.push_chunk(chunk, None, &mut emitted)?,
        };
        for (i, ch) in emitted.char_indices() {
            if pos < output_pos + ch.len_utf8() {
                return Ok(if i == 0 { first } else { index * unit });
            }
            output_pos += ch.len_utf8();
        }
        if !emitted.is_empty() {
            first = (index * unit + chunk.len()).min(wire.len());
        }
    }
    // Finishing a replacement-mode decoder can emit one final U+FFFD.
    Ok(if first < wire.len() && pos < output_pos + '�'.len_utf8() {
        first
    } else {
        wire.len()
    })
}

fn escaped(wire: &str, decoded: &str, pos: usize) -> usize {
    let mut cursor = 0;
    for (offset, ch) in decoded.char_indices() {
        if pos < offset + ch.len_utf8() || cursor >= wire.len() {
            break;
        }
        let rest = &wire[cursor..];
        let width = if rest.starts_with("\\u{") {
            rest.find('}').map_or(rest.len(), |end| end + 1)
        } else if let Some(after) = rest.strip_prefix('\\') {
            1 + after.chars().next().map_or(0, char::len_utf8)
        } else {
            rest.chars().next().map_or(0, char::len_utf8)
        };
        cursor = cursor.saturating_add(width).min(wire.len());
    }
    cursor
}
