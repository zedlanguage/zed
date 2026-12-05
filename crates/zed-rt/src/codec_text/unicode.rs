//! Whole-buffer UTF-8, UTF-16, UTF-32, and `utf16Units` text codecs delegating to the
//! exact streaming state machines in [`crate::codec_text::unicode_stream`] for guaranteed
//! chunk-boundary invariance (`design/03-03 §§465-470`).

#![forbid(unsafe_code)]

use crate::codec_bin::Endian;
use crate::codec_text::unicode_stream::{
    Utf8StreamDecoder, Utf16StreamDecoder, Utf32StreamDecoder,
};
use crate::codec_text::{
    InvalidMode, PosTracker, TextCodecError, TextPosition, push_char_budgeted, reserve_text_bounded,
};
use crate::heap::RtHeap;

/// Encodes `text` into UTF-8 bytes appended to `out`.
pub fn encode_utf8(text: &str, out: &mut Vec<u8>) {
    out.extend_from_slice(text.as_bytes());
}

/// Decodes UTF-8 bytes into `out` under `mode` (`Strict` or WHATWG maximal-subpart `Replace`),
/// reporting exact base-byte/line/col positions on failure and validating optional `heap` budget.
pub fn decode_utf8(
    input: &[u8],
    mode: InvalidMode,
    base_offset: u64,
    heap: Option<&RtHeap>,
    out: &mut String,
) -> Result<usize, TextCodecError> {
    let start = out.len();
    let mut dec = Utf8StreamDecoder::new(mode, base_offset);
    if let Err(err) = dec.push_chunk(input, heap, out) {
        out.truncate(start);
        return Err(err);
    }
    if let Err(err) = dec.finish(heap, out) {
        out.truncate(start);
        return Err(err);
    }
    Ok(out.len() - start)
}

/// Resynchronizes past an ill-formed UTF-8 byte at `start` to the next non-continuation byte
/// (`(b & 0xC0) != 0x80`), clamped to `bytes.len()`.
#[must_use]
pub fn utf8_resync_index(bytes: &[u8], start: usize) -> usize {
    if start >= bytes.len() {
        return bytes.len();
    }
    let mut i = start + 1;
    while i < bytes.len() && (bytes[i] & 0xC0) == 0x80 {
        i += 1;
    }
    i
}

/// Encodes `text` into endian-explicit UTF-16 bytes appended to `out`.
pub fn encode_utf16(text: &str, endian: Endian, out: &mut Vec<u8>) {
    let mut pair = [0u16; 2];
    for ch in text.chars() {
        let units = ch.encode_utf16(&mut pair);
        for &u in &*units {
            let bytes = match endian {
                Endian::Big => u.to_be_bytes(),
                Endian::Little => u.to_le_bytes(),
            };
            out.extend_from_slice(&bytes);
        }
    }
}

/// Decodes endian-explicit UTF-16 bytes into `out` under `mode`.
pub fn decode_utf16(
    input: &[u8],
    endian: Endian,
    mode: InvalidMode,
    base_offset: u64,
    heap: Option<&RtHeap>,
    out: &mut String,
) -> Result<usize, TextCodecError> {
    let start = out.len();
    let mut dec = Utf16StreamDecoder::new(endian, mode, base_offset);
    if let Err(err) = dec.push_chunk(input, heap, out) {
        out.truncate(start);
        return Err(err);
    }
    if let Err(err) = dec.finish(heap, out) {
        out.truncate(start);
        return Err(err);
    }
    Ok(out.len() - start)
}

/// Encodes `text` into endian-explicit UTF-32 bytes appended to `out`.
pub fn encode_utf32(text: &str, endian: Endian, out: &mut Vec<u8>) {
    for ch in text.chars() {
        let code = ch as u32;
        let bytes = match endian {
            Endian::Big => code.to_be_bytes(),
            Endian::Little => code.to_le_bytes(),
        };
        out.extend_from_slice(&bytes);
    }
}

/// Decodes endian-explicit UTF-32 bytes into `out` under `mode`.
pub fn decode_utf32(
    input: &[u8],
    endian: Endian,
    mode: InvalidMode,
    base_offset: u64,
    heap: Option<&RtHeap>,
    out: &mut String,
) -> Result<usize, TextCodecError> {
    let start = out.len();
    let mut dec = Utf32StreamDecoder::new(endian, mode, base_offset);
    if let Err(err) = dec.push_chunk(input, heap, out) {
        out.truncate(start);
        return Err(err);
    }
    if let Err(err) = dec.finish(heap, out) {
        out.truncate(start);
        return Err(err);
    }
    Ok(out.len() - start)
}

/// Encodes `text` into `char16` UTF-16 code units (`utf16Units()`).
pub fn encode_utf16_units(text: &str, out: &mut Vec<u16>) {
    out.extend(text.encode_utf16());
}

/// Decodes `char16` UTF-16 code units into `out` under `mode`, counting `byte_offset` in
/// `char16` code-unit indices from `base_offset` (`design/03-03 §447`).
pub fn decode_utf16_units(
    units: &[u16],
    mode: InvalidMode,
    base_offset: u64,
    heap: Option<&RtHeap>,
    out: &mut String,
) -> Result<usize, TextCodecError> {
    let start = out.len();
    let limit = reserve_text_bounded(
        heap,
        out,
        units.len(),
        TextPosition::start(base_offset),
        "utf16Units",
    )?;
    let mut pos = PosTracker::new(base_offset);
    let mut i = 0usize;
    let res: Result<(), TextCodecError> = (|| {
        while i < units.len() {
            let u = units[i];
            if (0xD800..=0xDBFF).contains(&u) {
                if let Some(&lo) = units.get(i + 1)
                    && (0xDC00..=0xDFFF).contains(&lo)
                {
                    let cp = 0x10000 + ((u32::from(u - 0xD800) << 10) | u32::from(lo - 0xDC00));
                    if let Some(ch) = char::from_u32(cp) {
                        push_char_budgeted(out, ch, limit, pos.current(), "utf16Units")?;
                        pos.advance_char(ch, 2);
                    }
                    i += 2;
                    continue;
                }
                if mode == InvalidMode::Strict {
                    return Err(TextCodecError::BadEncoding {
                        pos: pos.current(),
                        layer: "utf16Units",
                        why: "unpaired UTF-16 high surrogate",
                    });
                }
                push_char_budgeted(out, '\u{FFFD}', limit, pos.current(), "utf16Units")?;
                pos.advance_char('\u{FFFD}', 1);
                i += 1;
            } else if (0xDC00..=0xDFFF).contains(&u) {
                if mode == InvalidMode::Strict {
                    return Err(TextCodecError::BadEncoding {
                        pos: pos.current(),
                        layer: "utf16Units",
                        why: "unpaired UTF-16 low surrogate",
                    });
                }
                push_char_budgeted(out, '\u{FFFD}', limit, pos.current(), "utf16Units")?;
                pos.advance_char('\u{FFFD}', 1);
                i += 1;
            } else {
                if let Some(ch) = char::from_u32(u32::from(u)) {
                    push_char_budgeted(out, ch, limit, pos.current(), "utf16Units")?;
                    pos.advance_char(ch, 1);
                }
                i += 1;
            }
        }
        Ok(())
    })();
    if let Err(err) = res {
        out.truncate(start);
        return Err(err);
    }
    Ok(out.len() - start)
}
