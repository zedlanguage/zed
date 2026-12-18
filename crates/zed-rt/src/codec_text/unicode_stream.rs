//! Bounded-window (`<= 3` B) streaming UTF-8, UTF-16, and UTF-32 decoders with WHATWG
//! maximal-subpart `U+FFFD` replacement and cumulative `RtHeap` byte budgets.

#![forbid(unsafe_code)]

use crate::codec_bin::Endian;
use crate::codec_text::swar::ascii_span_excluding2;
use crate::codec_text::{
    InvalidMode, PosTracker, TextCodecError, TextPosition, push_char_budgeted, reserve_text_bounded,
};
use crate::heap::RtHeap;

const fn bad_enc(pos: TextPosition, layer: &'static str, why: &'static str) -> TextCodecError {
    TextCodecError::BadEncoding { pos, layer, why }
}

const fn check_latched(
    failed: bool,
    pos: TextPosition,
    layer: &'static str,
) -> Result<(), TextCodecError> {
    if failed {
        Err(bad_enc(
            pos,
            layer,
            "unicode decoder already latched an error",
        ))
    } else {
        Ok(())
    }
}

fn run_atomic<S: Clone>(
    state: &mut S,
    out: &mut String,
    f: impl FnOnce(&mut S, &mut String) -> Result<(), TextCodecError>,
) -> Result<usize, TextCodecError> {
    let (saved, start) = (state.clone(), out.len());
    if let Err(err) = f(state, out) {
        out.truncate(start);
        if matches!(err, TextCodecError::BudgetExceeded { .. }) {
            *state = saved;
        }
        return Err(err);
    }
    Ok(out.len() - start)
}

/// Bounded-window (`<= 3` unfinished bytes) streaming UTF-8 decoder.
#[derive(Clone, Debug)]
pub struct Utf8StreamDecoder {
    mode: InvalidMode,
    pos: PosTracker,
    lead_pos: TextPosition,
    lead_byte: u8,
    pending_cp: u32,
    needed: u8,
    seen: u8,
    lower: u8,
    upper: u8,
    failed: bool,
}

impl Utf8StreamDecoder {
    /// Creates a UTF-8 streaming decoder starting at `base_offset`.
    #[must_use]
    pub const fn new(mode: InvalidMode, base_offset: u64) -> Self {
        Self {
            mode,
            pos: PosTracker::new(base_offset),
            lead_pos: TextPosition::start(base_offset),
            lead_byte: 0,
            pending_cp: 0,
            needed: 0,
            seen: 0,
            lower: 0x80,
            upper: 0xBF,
            failed: false,
        }
    }

    /// Returns the number of buffered unfinished bytes (always `<= 3`).
    #[must_use]
    pub const fn pending_bytes(&self) -> usize {
        self.seen as usize
    }

    /// Feeds one byte chunk, appending decoded Unicode scalars to `out` within `heap` budget.
    pub fn push_chunk(
        &mut self,
        chunk: &[u8],
        heap: Option<&RtHeap>,
        out: &mut String,
    ) -> Result<usize, TextCodecError> {
        check_latched(self.failed, self.pos.current(), "utf8Text")?;
        let limit = reserve_text_bounded(heap, out, chunk.len(), self.pos.current(), "utf8Text")?;
        run_atomic(self, out, |dec, dst| {
            let mut idx = 0usize;
            while idx < chunk.len() {
                if dec.seen == 0 {
                    let span = ascii_span_excluding2(&chunk[idx..], b'\r', b'\n');
                    if span > 0 {
                        if let Some(max_b) = limit
                            && dst.len().saturating_add(span) > max_b
                        {
                            dec.pos.advance_ascii_plain(max_b.saturating_sub(dst.len()));
                            return Err(TextCodecError::BudgetExceeded {
                                pos: dec.pos.current(),
                                layer: "utf8Text",
                                requested: max_b + 1,
                            });
                        }
                        if let Ok(s) = std::str::from_utf8(&chunk[idx..idx + span]) {
                            dst.push_str(s);
                            dec.pos.advance_ascii_plain(span);
                            idx += span;
                            continue;
                        }
                    }
                    dec.step_lead(chunk[idx], limit, dst)?;
                    idx += 1;
                    continue;
                }
                let b = chunk[idx];
                if b >= dec.lower && b <= dec.upper {
                    (dec.pending_cp, dec.seen, dec.needed) = (
                        (dec.pending_cp << 6) | u32::from(b & 0x3F),
                        dec.seen + 1,
                        dec.needed - 1,
                    );
                    (dec.lower, dec.upper) = (0x80, 0xBF);
                    if dec.needed == 0 {
                        if let Some(ch) = char::from_u32(dec.pending_cp) {
                            push_char_budgeted(dst, ch, limit, dec.lead_pos, "utf8Text")?;
                            dec.pos.advance_char(ch, u64::from(dec.seen));
                        }
                        dec.seen = 0;
                    }
                    idx += 1;
                } else {
                    dec.handle_bad_continuation(b, limit, dst)?;
                }
            }
            Ok(())
        })
    }

    /// Finalizes the stream, rejecting or replacing any truncated trailing UTF-8 sequence.
    pub fn finish(
        &mut self,
        heap: Option<&RtHeap>,
        out: &mut String,
    ) -> Result<usize, TextCodecError> {
        check_latched(self.failed, self.pos.current(), "utf8Text")?;
        if self.seen == 0 {
            return Ok(0);
        }
        if self.mode == InvalidMode::Strict {
            self.failed = true;
            return Err(bad_enc(
                self.lead_pos,
                "utf8Text",
                "the input ended inside an incomplete UTF-8 sequence",
            ));
        }
        let limit = reserve_text_bounded(heap, out, 3, self.lead_pos, "utf8Text")?;
        run_atomic(self, out, |dec, dst| {
            push_char_budgeted(dst, '\u{FFFD}', limit, dec.lead_pos, "utf8Text")?;
            dec.pos.advance_char('\u{FFFD}', u64::from(dec.seen));
            (dec.seen, dec.needed) = (0, 0);
            Ok(())
        })
    }

    fn step_lead(
        &mut self,
        b: u8,
        limit: Option<usize>,
        out: &mut String,
    ) -> Result<(), TextCodecError> {
        if b < 0x80 {
            let ch = b as char;
            push_char_budgeted(out, ch, limit, self.pos.current(), "utf8Text")?;
            self.pos.advance_char(ch, 1);
            return Ok(());
        }
        let (needed, lower, upper, cp) = match b {
            0xC2..=0xDF => (1u8, 0x80u8, 0xBFu8, u32::from(b & 0x1F)),
            0xE0 => (2, 0xA0, 0xBF, u32::from(b & 0x0F)),
            0xE1..=0xEC | 0xEE..=0xEF => (2, 0x80, 0xBF, u32::from(b & 0x0F)),
            0xED => (2, 0x80, 0x9F, u32::from(b & 0x0F)),
            0xF0 => (3, 0x90, 0xBF, u32::from(b & 0x07)),
            0xF1..=0xF3 => (3, 0x80, 0xBF, u32::from(b & 0x07)),
            0xF4 => (3, 0x80, 0x8F, u32::from(b & 0x07)),
            _ => {
                if self.mode == InvalidMode::Strict {
                    self.failed = true;
                    let why = if b <= 0xBF {
                        "stray UTF-8 continuation byte"
                    } else if b <= 0xC1 {
                        "overlong UTF-8 2-byte sequence"
                    } else {
                        "UTF-8 lead byte out of range"
                    };
                    return Err(bad_enc(self.pos.current(), "utf8Text", why));
                }
                push_char_budgeted(out, '\u{FFFD}', limit, self.pos.current(), "utf8Text")?;
                self.pos.advance_char('\u{FFFD}', 1);
                return Ok(());
            }
        };
        self.lead_pos = self.pos.current();
        self.lead_byte = b;
        self.pending_cp = cp;
        self.needed = needed;
        self.seen = 1;
        (self.lower, self.upper) = (lower, upper);
        Ok(())
    }

    fn handle_bad_continuation(
        &mut self,
        b: u8,
        limit: Option<usize>,
        out: &mut String,
    ) -> Result<(), TextCodecError> {
        if self.mode == InvalidMode::Strict {
            self.failed = true;
            let why = classify_utf8_cont_error(self.lead_byte, self.seen, b);
            return Err(bad_enc(self.lead_pos, "utf8Text", why));
        }
        push_char_budgeted(out, '\u{FFFD}', limit, self.lead_pos, "utf8Text")?;
        self.pos.advance_char('\u{FFFD}', u64::from(self.seen));
        (self.seen, self.needed) = (0, 0);
        (self.lower, self.upper) = (0x80, 0xBF);
        Ok(())
    }
}

fn classify_utf8_cont_error(lead: u8, seen: u8, next: u8) -> &'static str {
    if seen == 1 && (0x80..=0xBF).contains(&next) {
        if lead == 0xE0 && next < 0xA0 {
            return "overlong UTF-8 3-byte sequence";
        }
        if lead == 0xED && next > 0x9F {
            return "UTF-8 surrogate code point";
        }
        if lead == 0xF0 && next < 0x90 {
            return "overlong UTF-8 4-byte sequence";
        }
        if lead == 0xF4 && next > 0x8F {
            return "UTF-8 code point out of range (> U+10FFFF)";
        }
    }
    "truncated or invalid UTF-8 continuation sequence"
}

/// Bounded-window (`<= 3` unfinished bytes) endian-explicit streaming UTF-16 decoder.
#[derive(Clone, Debug)]
pub struct Utf16StreamDecoder {
    endian: Endian,
    mode: InvalidMode,
    pos: PosTracker,
    half_byte: Option<u8>,
    pending_high: Option<(u16, TextPosition)>,
    failed: bool,
}

impl Utf16StreamDecoder {
    /// Creates an endian-explicit UTF-16 streaming decoder starting at `base_offset`.
    #[must_use]
    pub const fn new(endian: Endian, mode: InvalidMode, base_offset: u64) -> Self {
        Self {
            endian,
            mode,
            pos: PosTracker::new(base_offset),
            half_byte: None,
            pending_high: None,
            failed: false,
        }
    }

    /// Returns the number of buffered unfinished bytes (always `<= 3`).
    #[must_use]
    pub const fn pending_bytes(&self) -> usize {
        (if self.half_byte.is_some() { 1 } else { 0 })
            + (if self.pending_high.is_some() { 2 } else { 0 })
    }

    /// Feeds one byte chunk, appending decoded Unicode scalars to `out` within `heap` budget.
    pub fn push_chunk(
        &mut self,
        chunk: &[u8],
        heap: Option<&RtHeap>,
        out: &mut String,
    ) -> Result<usize, TextCodecError> {
        check_latched(self.failed, self.pos.current(), "utf16Text")?;
        let limit = reserve_text_bounded(heap, out, chunk.len(), self.pos.current(), "utf16Text")?;
        run_atomic(self, out, |dec, dst| {
            for &b in chunk {
                let Some(prev) = dec.half_byte.take() else {
                    dec.half_byte = Some(b);
                    continue;
                };
                let unit = match dec.endian {
                    Endian::Big => u16::from_be_bytes([prev, b]),
                    Endian::Little => u16::from_le_bytes([prev, b]),
                };
                dec.step_unit(unit, limit, dst)?;
            }
            Ok(())
        })
    }

    /// Finalizes the stream, rejecting or replacing any unpaired high surrogate or trailing odd byte.
    pub fn finish(
        &mut self,
        heap: Option<&RtHeap>,
        out: &mut String,
    ) -> Result<usize, TextCodecError> {
        check_latched(self.failed, self.pos.current(), "utf16Text")?;
        let limit = reserve_text_bounded(heap, out, 6, self.pos.current(), "utf16Text")?;
        run_atomic(self, out, |dec, dst| {
            if let Some((_, high_pos)) = dec.pending_high.take() {
                if dec.mode == InvalidMode::Strict {
                    dec.failed = true;
                    return Err(bad_enc(
                        high_pos,
                        "utf16Text",
                        "the input ended inside an incomplete UTF-16 surrogate pair",
                    ));
                }
                push_char_budgeted(dst, '\u{FFFD}', limit, high_pos, "utf16Text")?;
                dec.pos.advance_char('\u{FFFD}', 2);
            }
            if dec.half_byte.take().is_some() {
                if dec.mode == InvalidMode::Strict {
                    dec.failed = true;
                    return Err(bad_enc(
                        dec.pos.current(),
                        "utf16Text",
                        "the input ended inside an incomplete UTF-16 code unit",
                    ));
                }
                push_char_budgeted(dst, '\u{FFFD}', limit, dec.pos.current(), "utf16Text")?;
                dec.pos.advance_char('\u{FFFD}', 1);
            }
            Ok(())
        })
    }

    fn step_unit(
        &mut self,
        unit: u16,
        limit: Option<usize>,
        out: &mut String,
    ) -> Result<(), TextCodecError> {
        if let Some((hi, high_pos)) = self.pending_high.take() {
            if (0xDC00..=0xDFFF).contains(&unit) {
                let cp = 0x10000 + ((u32::from(hi - 0xD800) << 10) | u32::from(unit - 0xDC00));
                if let Some(ch) = char::from_u32(cp) {
                    push_char_budgeted(out, ch, limit, high_pos, "utf16Text")?;
                    self.pos.advance_char(ch, 4);
                }
                return Ok(());
            }
            if self.mode == InvalidMode::Strict {
                self.failed = true;
                return Err(bad_enc(
                    high_pos,
                    "utf16Text",
                    "unpaired UTF-16 high surrogate",
                ));
            }
            push_char_budgeted(out, '\u{FFFD}', limit, high_pos, "utf16Text")?;
            self.pos.advance_char('\u{FFFD}', 2);
        }
        if (0xD800..=0xDBFF).contains(&unit) {
            self.pending_high = Some((unit, self.pos.current()));
            Ok(())
        } else if (0xDC00..=0xDFFF).contains(&unit) {
            if self.mode == InvalidMode::Strict {
                self.failed = true;
                return Err(bad_enc(
                    self.pos.current(),
                    "utf16Text",
                    "unpaired UTF-16 low surrogate",
                ));
            }
            push_char_budgeted(out, '\u{FFFD}', limit, self.pos.current(), "utf16Text")?;
            self.pos.advance_char('\u{FFFD}', 2);
            Ok(())
        } else {
            if let Some(ch) = char::from_u32(u32::from(unit)) {
                push_char_budgeted(out, ch, limit, self.pos.current(), "utf16Text")?;
                self.pos.advance_char(ch, 2);
            }
            Ok(())
        }
    }
}

/// Bounded-window (`<= 3` unfinished bytes) endian-explicit streaming UTF-32 decoder.
#[derive(Clone, Debug)]
pub struct Utf32StreamDecoder {
    endian: Endian,
    mode: InvalidMode,
    pos: PosTracker,
    buf: [u8; 4],
    buf_len: u8,
    failed: bool,
}

impl Utf32StreamDecoder {
    /// Creates an endian-explicit UTF-32 streaming decoder starting at `base_offset`.
    #[must_use]
    pub const fn new(endian: Endian, mode: InvalidMode, base_offset: u64) -> Self {
        Self {
            endian,
            mode,
            pos: PosTracker::new(base_offset),
            buf: [0; 4],
            buf_len: 0,
            failed: false,
        }
    }

    /// Returns the number of buffered unfinished bytes (always `<= 3`).
    #[must_use]
    pub const fn pending_bytes(&self) -> usize {
        self.buf_len as usize
    }

    /// Feeds one byte chunk, appending decoded Unicode scalars to `out` within `heap` budget.
    pub fn push_chunk(
        &mut self,
        chunk: &[u8],
        heap: Option<&RtHeap>,
        out: &mut String,
    ) -> Result<usize, TextCodecError> {
        check_latched(self.failed, self.pos.current(), "utf32Text")?;
        let limit = reserve_text_bounded(heap, out, chunk.len(), self.pos.current(), "utf32Text")?;
        run_atomic(self, out, |dec, dst| {
            for &b in chunk {
                dec.buf[dec.buf_len as usize] = b;
                dec.buf_len += 1;
                if dec.buf_len == 4 {
                    dec.buf_len = 0;
                    let cp = match dec.endian {
                        Endian::Big => u32::from_be_bytes(dec.buf),
                        Endian::Little => u32::from_le_bytes(dec.buf),
                    };
                    if let Some(ch) = char::from_u32(cp) {
                        push_char_budgeted(dst, ch, limit, dec.pos.current(), "utf32Text")?;
                        dec.pos.advance_char(ch, 4);
                    } else if dec.mode == InvalidMode::Strict {
                        dec.failed = true;
                        let why = if (0xD800..=0xDFFF).contains(&cp) {
                            "UTF-32 surrogate code point"
                        } else {
                            "UTF-32 code point out of range (> U+10FFFF)"
                        };
                        return Err(bad_enc(dec.pos.current(), "utf32Text", why));
                    } else {
                        push_char_budgeted(dst, '\u{FFFD}', limit, dec.pos.current(), "utf32Text")?;
                        dec.pos.advance_char('\u{FFFD}', 4);
                    }
                }
            }
            Ok(())
        })
    }

    /// Finalizes the UTF-32 stream, handling any truncated `< 4` byte unit.
    pub fn finish(
        &mut self,
        heap: Option<&RtHeap>,
        out: &mut String,
    ) -> Result<usize, TextCodecError> {
        check_latched(self.failed, self.pos.current(), "utf32Text")?;
        if self.buf_len == 0 {
            return Ok(0);
        }
        if self.mode == InvalidMode::Strict {
            self.failed = true;
            return Err(bad_enc(
                self.pos.current(),
                "utf32Text",
                "incomplete UTF-32 code unit",
            ));
        }
        let limit = reserve_text_bounded(heap, out, 3, self.pos.current(), "utf32Text")?;
        run_atomic(self, out, |dec, dst| {
            push_char_budgeted(dst, '\u{FFFD}', limit, dec.pos.current(), "utf32Text")?;
            dec.pos
                .advance_char('\u{FFFD}', u64::from(std::mem::take(&mut dec.buf_len)));
            Ok(())
        })
    }
}
