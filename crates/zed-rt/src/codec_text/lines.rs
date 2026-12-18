//! Zero-copy whole-buffer iterators and strict encoders for `lines`, `lines(newline: #crlf)`,
//! `rawLines`, and `textDelimited` (`design/03-03 §§455-473`).

#![forbid(unsafe_code)]

use crate::codec_text::swar::{find_byte, find_byte2};
use crate::codec_text::{NewlineMode, PosTracker, TextCodecError};

/// Zero-copy borrowed text slice view produced by whole-buffer line/delimited decoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TextSlice<'a> {
    /// Absolute byte offset of `text` in the base stream.
    pub base_offset: u64,
    /// 1-based record/line number.
    pub line: u64,
    /// Borrowed slice pointing directly into the input `&str` (zero allocation).
    pub text: &'a str,
}

/// Owned line/item produced by chunk-invariant streaming text decoders.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OwnedLine {
    /// Absolute byte offset of the first byte of `text` in the base stream.
    pub base_offset: u64,
    /// 1-based record/line number.
    pub line: u64,
    /// Decoded line/item content without its terminator.
    pub text: String,
}

/// Zero-copy iterator splitting `&str` on `\n`, `\r\n`, and lone `\r` (`0 B` heap allocation).
#[derive(Clone, Debug)]
pub struct LinesSliceIter<'a> {
    input: &'a str,
    pos: usize,
    base_offset: u64,
    line: u64,
}

impl<'a> Iterator for LinesSliceIter<'a> {
    type Item = TextSlice<'a>;

    fn next(&mut self) -> Option<Self::Item> {
        let bytes = self.input.as_bytes();
        if self.pos >= bytes.len() {
            return None;
        }
        let start = self.pos;
        let i = find_byte2(&bytes[start..], b'\n', b'\r').map_or(bytes.len(), |r| start + r);
        let end = i;
        if i < bytes.len() {
            if bytes[i] == b'\r' && bytes.get(i + 1) == Some(&b'\n') {
                self.pos = i + 2;
            } else {
                self.pos = i + 1;
            }
        } else {
            self.pos = bytes.len();
        }
        let line_no = self.line;
        self.line = self.line.saturating_add(1);
        Some(TextSlice {
            base_offset: self.base_offset.saturating_add(start as u64),
            line: line_no,
            text: &self.input[start..end],
        })
    }
}

/// Returns a zero-copy iterator over lines split on `\n`, `\r\n`, and lone `\r`.
/// Empty input yields `0` lines.
#[must_use]
pub const fn decode_lines_slice(input: &str, base_offset: u64) -> LinesSliceIter<'_> {
    LinesSliceIter {
        input,
        pos: 0,
        base_offset,
        line: 1,
    }
}

/// Zero-copy iterator splitting `&str` strictly on `\n`, preserving `\r` verbatim (`0 B` alloc).
#[derive(Clone, Debug)]
pub struct RawLinesSliceIter<'a> {
    input: &'a str,
    pos: usize,
    base_offset: u64,
    line: u64,
}

impl<'a> Iterator for RawLinesSliceIter<'a> {
    type Item = TextSlice<'a>;

    fn next(&mut self) -> Option<Self::Item> {
        let bytes = self.input.as_bytes();
        if self.pos >= bytes.len() {
            return None;
        }
        let start = self.pos;
        let i = find_byte(&bytes[start..], b'\n').map_or(bytes.len(), |r| start + r);
        let end = i;
        self.pos = if i < bytes.len() { i + 1 } else { bytes.len() };
        let line_no = self.line;
        self.line = self.line.saturating_add(1);
        Some(TextSlice {
            base_offset: self.base_offset.saturating_add(start as u64),
            line: line_no,
            text: &self.input[start..end],
        })
    }
}

/// Returns a zero-copy iterator splitting strictly on `\n` and preserving `\r`.
/// Empty input yields `0` lines.
#[must_use]
pub const fn decode_raw_lines_slice(input: &str, base_offset: u64) -> RawLinesSliceIter<'_> {
    RawLinesSliceIter {
        input,
        pos: 0,
        base_offset,
        line: 1,
    }
}

/// Zero-copy iterator splitting `&str` on an arbitrary Unicode scalar delimiter (`0 B` alloc).
#[derive(Clone, Debug)]
pub struct DelimitedTextSliceIter<'a> {
    input: &'a str,
    pos: usize,
    delim: char,
    base_offset: u64,
    item: u64,
}

impl<'a> Iterator for DelimitedTextSliceIter<'a> {
    type Item = TextSlice<'a>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.pos >= self.input.len() {
            return None;
        }
        let start = self.pos;
        let rest = &self.input[start..];
        let end = match rest.find(self.delim) {
            Some(rel) => {
                self.pos = start + rel + self.delim.len_utf8();
                start + rel
            }
            None => {
                self.pos = self.input.len();
                self.input.len()
            }
        };
        let item_no = self.item;
        self.item = self.item.saturating_add(1);
        Some(TextSlice {
            base_offset: self.base_offset.saturating_add(start as u64),
            line: item_no,
            text: &self.input[start..end],
        })
    }
}

/// Returns a zero-copy iterator splitting `input` on Unicode scalar `delim`.
/// Empty input yields `0` items.
#[must_use]
pub const fn decode_text_delimited_slice(
    input: &str,
    delim: char,
    base_offset: u64,
) -> DelimitedTextSliceIter<'_> {
    DelimitedTextSliceIter {
        input,
        pos: 0,
        delim,
        base_offset,
        item: 1,
    }
}

/// Encodes strict `Line` items (`!contains('\n') && !contains('\r')`) using `mode`.
pub fn encode_lines(
    lines: &[&str],
    mode: NewlineMode,
    out: &mut String,
) -> Result<(), TextCodecError> {
    let term = mode.as_str();
    let total: usize = lines.iter().map(|l| l.len() + term.len()).sum();
    out.reserve(total);
    for (idx, &line) in lines.iter().enumerate() {
        if find_byte2(line.as_bytes(), b'\n', b'\r').is_some() {
            let mut pos = PosTracker::new(0);
            for &prev in &lines[..idx] {
                for ch in prev.chars().chain(term.chars()) {
                    pos.advance_char(ch, ch.len_utf8() as u64);
                }
            }
            for ch in line.chars() {
                if ch == '\n' || ch == '\r' {
                    return Err(TextCodecError::BadEncoding {
                        pos: pos.current(),
                        layer: "lines",
                        why: "strict Line value contains embedded line break",
                    });
                }
                pos.advance_char(ch, ch.len_utf8() as u64);
            }
        }
        out.push_str(line);
        out.push_str(term);
    }
    Ok(())
}

/// Encodes strict `RawLine` items (`!contains('\n')`, preserving `\r` verbatim) with `\n`.
pub fn encode_raw_lines(lines: &[&str], out: &mut String) -> Result<(), TextCodecError> {
    let total: usize = lines.iter().map(|l| l.len() + 1).sum();
    out.reserve(total);
    for (idx, &line) in lines.iter().enumerate() {
        if find_byte(line.as_bytes(), b'\n').is_some() {
            let mut pos = PosTracker::new(0);
            for &prev in &lines[..idx] {
                for ch in prev.chars() {
                    pos.advance_char(ch, ch.len_utf8() as u64);
                }
                pos.advance_char('\n', 1);
            }
            for ch in line.chars() {
                if ch == '\n' {
                    return Err(TextCodecError::BadEncoding {
                        pos: pos.current(),
                        layer: "rawLines",
                        why: "strict RawLine value contains embedded LF",
                    });
                }
                pos.advance_char(ch, ch.len_utf8() as u64);
            }
        }
        out.push_str(line);
        out.push('\n');
    }
    Ok(())
}

/// Encodes items delimited by Unicode scalar `delim`, rejecting items containing `delim`.
pub fn encode_text_delimited(
    items: &[&str],
    delim: char,
    out: &mut String,
) -> Result<(), TextCodecError> {
    let mut pos = PosTracker::new(0);
    for &item in items {
        for ch in item.chars() {
            if ch == delim {
                return Err(TextCodecError::BadEncoding {
                    pos: pos.current(),
                    layer: "textDelimited",
                    why: "delimited text item contains delimiter character",
                });
            }
            pos.advance_char(ch, ch.len_utf8() as u64);
        }
        out.push_str(item);
        out.push(delim);
        pos.advance_char(delim, delim.len_utf8() as u64);
    }
    Ok(())
}
