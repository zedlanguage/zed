//! Canonical bijective control-character escaping codec (`escaped()`, `design/03-03 §478`)
//! for structured `log` ports (`char32 <-> char32` `CanonicalCodec`).

#![forbid(unsafe_code)]

use std::fmt::Write;

use crate::codec_text::swar::printable_ascii_no_bs_span;
use crate::codec_text::{PosTracker, TextCodecError, TextPosition, check_text_reserve};
use crate::heap::RtHeap;

/// Returns `true` iff `ch` must be escaped by canonical `escaped()` (`\\`, C0/C1 controls,
/// DEL, Unicode line/paragraph separators `U+2028`/`U+2029`, Unicode bidi overrides/
/// embeddings/isolates, and Unicode noncharacters).
#[must_use]
pub const fn needs_escape(ch: char) -> bool {
    let u = ch as u32;
    u == b'\\' as u32
        || u < 0x20
        || u == 0x7F
        || (u >= 0x80 && u <= 0x9F)
        || (u >= 0x2028 && u <= 0x202E)
        || (u >= 0x2066 && u <= 0x2069)
        || (u >= 0xFDD0 && u <= 0xFDEF)
        || (u & 0xFFFF) >= 0xFFFE
}

const fn has_shorthand_escape(ch: char) -> bool {
    matches!(ch, '\\' | '\n' | '\r' | '\t' | '\0')
}

/// Encodes `input` into its unique canonical escaped representation appended to `out`.
pub fn encode_escaped(input: &str, out: &mut String) {
    out.reserve(input.len());
    let mut rest = input;
    while !rest.is_empty() {
        let span = printable_ascii_no_bs_span(rest.as_bytes());
        if span > 0 {
            out.push_str(&rest[..span]);
            rest = &rest[span..];
            if rest.is_empty() {
                break;
            }
        }
        let mut chars = rest.chars();
        if let Some(ch) = chars.next() {
            match ch {
                '\\' => out.push_str("\\\\"),
                '\n' => out.push_str("\\n"),
                '\r' => out.push_str("\\r"),
                '\t' => out.push_str("\\t"),
                '\0' => out.push_str("\\0"),
                c if needs_escape(c) => {
                    let u = c as u32;
                    if u <= 0xFFFF {
                        let _ = write!(out, "\\u{{{u:04x}}}");
                    } else {
                        let _ = write!(out, "\\u{{{u:x}}}");
                    }
                }
                c => out.push(c),
            }
            rest = chars.as_str();
        }
    }
}

/// Decodes strictly canonical `escaped()` text via [`EscapedStreamDecoder`], rejecting raw
/// unescaped controls/noncharacters, non-canonical `\u{...}` forms, unknown escapes, and
/// truncated escapes with exact `(byte_offset, line, col)`.
pub fn decode_escaped(
    input: &str,
    base_offset: u64,
    heap: Option<&RtHeap>,
    out: &mut String,
) -> Result<usize, TextCodecError> {
    let start = out.len();
    let mut dec = EscapedStreamDecoder::new(base_offset);
    if let Err(err) = dec.push_chunk(input, heap, out) {
        out.truncate(start);
        return Err(err);
    }
    if let Err(err) = dec.finish() {
        out.truncate(start);
        return Err(err);
    }
    Ok(out.len() - start)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EscState {
    Normal,
    AfterBackslash {
        esc_pos: TextPosition,
    },
    ExpectBrace {
        esc_pos: TextPosition,
    },
    InUnicodeHex {
        esc_pos: TextPosition,
        value: u32,
        digits: u8,
        first_digit: u8,
    },
}

/// Chunk-invariant streaming decoder for strictly canonical `escaped()` text.
#[derive(Clone, Debug)]
pub struct EscapedStreamDecoder {
    pos: PosTracker,
    state: EscState,
    failed: bool,
}

impl EscapedStreamDecoder {
    /// Creates a streaming `escaped()` decoder starting at `base_offset`.
    #[must_use]
    pub const fn new(base_offset: u64) -> Self {
        Self {
            pos: PosTracker::new(base_offset),
            state: EscState::Normal,
            failed: false,
        }
    }

    /// Feeds one UTF-8 chunk, appending decoded Unicode scalars to `out`.
    pub fn push_chunk(
        &mut self,
        chunk: &str,
        heap: Option<&RtHeap>,
        out: &mut String,
    ) -> Result<usize, TextCodecError> {
        if self.failed {
            return Err(TextCodecError::InvalidEscape {
                pos: self.pos.current(),
                layer: "escaped",
                why: "escaped decoder already latched an error",
            });
        }
        check_text_reserve(heap, out, chunk.len(), self.pos.current(), "escaped")?;
        let start = out.len();
        let mut rest = chunk;
        while !rest.is_empty() {
            if self.state == EscState::Normal {
                let span = printable_ascii_no_bs_span(rest.as_bytes());
                if span > 0 {
                    out.push_str(&rest[..span]);
                    self.pos.advance_ascii_plain(span);
                    rest = &rest[span..];
                    continue;
                }
            }
            let mut chars = rest.chars();
            if let Some(ch) = chars.next() {
                self.step_char(ch, out)?;
                rest = chars.as_str();
            }
        }
        Ok(out.len() - start)
    }

    /// Finalizes the stream, rejecting any incomplete trailing escape at its opening `\`.
    pub fn finish(&mut self) -> Result<(), TextCodecError> {
        if self.failed {
            return Err(TextCodecError::InvalidEscape {
                pos: self.pos.current(),
                layer: "escaped",
                why: "escaped decoder already latched an error",
            });
        }
        let esc_pos = match self.state {
            EscState::Normal => return Ok(()),
            EscState::AfterBackslash { esc_pos }
            | EscState::ExpectBrace { esc_pos }
            | EscState::InUnicodeHex { esc_pos, .. } => esc_pos,
        };
        self.failed = true;
        Err(TextCodecError::InvalidEscape {
            pos: esc_pos,
            layer: "escaped",
            why: "the input ended inside an incomplete escape sequence",
        })
    }

    fn step_char(&mut self, ch: char, out: &mut String) -> Result<(), TextCodecError> {
        let ch_pos = self.pos.current();
        match self.state {
            EscState::Normal => {
                if ch == '\\' {
                    self.state = EscState::AfterBackslash { esc_pos: ch_pos };
                } else if needs_escape(ch) {
                    self.failed = true;
                    return Err(TextCodecError::InvalidEscape {
                        pos: ch_pos,
                        layer: "escaped",
                        why: "unescaped control, bidi, or noncharacter scalar",
                    });
                } else {
                    out.push(ch);
                }
            }
            EscState::AfterBackslash { esc_pos } => {
                self.step_after_backslash(ch, esc_pos, out)?;
            }
            EscState::ExpectBrace { esc_pos } => {
                if ch == '\x7b' {
                    self.state = EscState::InUnicodeHex {
                        esc_pos,
                        value: 0,
                        digits: 0,
                        first_digit: 0,
                    };
                } else {
                    self.failed = true;
                    return Err(TextCodecError::InvalidEscape {
                        pos: esc_pos,
                        layer: "escaped",
                        why: "expected opening brace after \\u escape",
                    });
                }
            }
            EscState::InUnicodeHex {
                esc_pos,
                value,
                digits,
                first_digit,
            } => {
                self.step_unicode_hex(ch, esc_pos, value, digits, first_digit, out)?;
            }
        }
        self.pos.advance_char(ch, ch.len_utf8() as u64);
        Ok(())
    }

    fn step_after_backslash(
        &mut self,
        ch: char,
        esc_pos: TextPosition,
        out: &mut String,
    ) -> Result<(), TextCodecError> {
        let decoded = match ch {
            '\\' => Some('\\'),
            'n' => Some('\n'),
            'r' => Some('\r'),
            't' => Some('\t'),
            '0' => Some('\0'),
            'u' => {
                self.state = EscState::ExpectBrace { esc_pos };
                return Ok(());
            }
            _ => None,
        };
        match decoded {
            Some(c) => {
                out.push(c);
                self.state = EscState::Normal;
                Ok(())
            }
            None => {
                self.failed = true;
                Err(TextCodecError::InvalidEscape {
                    pos: esc_pos,
                    layer: "escaped",
                    why: "unknown escape sequence",
                })
            }
        }
    }

    fn step_unicode_hex(
        &mut self,
        ch: char,
        esc_pos: TextPosition,
        value: u32,
        digits: u8,
        first_digit: u8,
        out: &mut String,
    ) -> Result<(), TextCodecError> {
        if ch == '\x7d' {
            let decoded = validate_canonical_unicode_escape(esc_pos, value, digits, first_digit);
            match decoded {
                Ok(scalar) => {
                    out.push(scalar);
                    self.state = EscState::Normal;
                    return Ok(());
                }
                Err(err) => {
                    self.failed = true;
                    return Err(err);
                }
            }
        }
        let nibble = match ch {
            '0'..='9' => (ch as u32) - ('0' as u32),
            'a'..='f' => (ch as u32) - ('a' as u32) + 10,
            _ => {
                self.failed = true;
                return Err(TextCodecError::InvalidEscape {
                    pos: esc_pos,
                    layer: "escaped",
                    why: "invalid or non-canonical hex digit in \\u{...} escape",
                });
            }
        };
        if digits >= 6 {
            self.failed = true;
            return Err(TextCodecError::InvalidEscape {
                pos: esc_pos,
                layer: "escaped",
                why: "\\u{...} escape exceeds 6 hex digits",
            });
        }
        let first = if digits == 0 { ch as u8 } else { first_digit };
        self.state = EscState::InUnicodeHex {
            esc_pos,
            value: (value << 4) | nibble,
            digits: digits + 1,
            first_digit: first,
        };
        Ok(())
    }
}

fn validate_canonical_unicode_escape(
    esc_pos: TextPosition,
    value: u32,
    digits: u8,
    first_digit: u8,
) -> Result<char, TextCodecError> {
    if digits < 4 || (digits > 4 && first_digit == b'0') {
        return Err(TextCodecError::InvalidEscape {
            pos: esc_pos,
            layer: "escaped",
            why: "non-canonical digit width in \\u{...} escape",
        });
    }
    let Some(ch) = char::from_u32(value) else {
        return Err(TextCodecError::InvalidEscape {
            pos: esc_pos,
            layer: "escaped",
            why: "\\u{...} code point is a surrogate or exceeds U+10FFFF",
        });
    };
    if has_shorthand_escape(ch) || !needs_escape(ch) {
        return Err(TextCodecError::InvalidEscape {
            pos: esc_pos,
            layer: "escaped",
            why: "non-canonical \\u{...} escape for scalar with shorter or unescaped form",
        });
    }
    Ok(ch)
}
