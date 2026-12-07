//! Zero-copy streaming S-expression lexer and literal decoder for ZIR text format.

use num_bigint::BigInt;
use zed_num::{CanonF32, CanonF64, Int, Rat};

use crate::error::CodecError;

/// Maximum permitted decimal digit count for a text integer literal (`NEW-P1-1`).
///
/// Decimal-to-binary `BigInt` conversion is quadratic in digit count; larger integers
/// serialize and decode via linear-time `#x<hex>` / `-#x<hex>` literals.
pub(crate) const MAX_DECIMAL_DIGITS: usize = 4096;

/// Streaming S-expression lexer tracking one-based `(line, col)` coordinates.
pub(crate) struct TextLexer<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    line: usize,
    col: usize,
}

impl<'a> TextLexer<'a> {
    pub(crate) const fn new(src: &'a str) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            pos: 0,
            line: 1,
            col: 1,
        }
    }

    pub(crate) const fn pos(&self) -> usize {
        self.pos
    }

    pub(crate) fn err(&self, message: impl Into<String>) -> CodecError {
        CodecError::Text {
            line: self.line,
            col: self.col,
            message: message.into(),
        }
    }

    pub(crate) fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b';' {
                while self.pos < self.bytes.len() && self.bytes[self.pos] != b'\n' {
                    self.advance_byte();
                }
            } else if b.is_ascii_whitespace() {
                self.advance_byte();
            } else {
                break;
            }
        }
    }

    pub(crate) fn peek_byte(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }

    pub(crate) fn peek_lparen(&mut self) -> bool {
        self.peek_byte() == Some(b'(')
    }

    pub(crate) fn peek_rparen(&mut self) -> bool {
        self.peek_byte() == Some(b')')
    }

    pub(crate) fn expect_lparen(&mut self) -> Result<(), CodecError> {
        if self.peek_byte() == Some(b'(') {
            self.advance_byte();
            Ok(())
        } else {
            Err(self.err("expected '('"))
        }
    }

    pub(crate) fn expect_rparen(&mut self) -> Result<(), CodecError> {
        if self.peek_byte() == Some(b')') {
            self.advance_byte();
            Ok(())
        } else {
            Err(self.err("expected ')'"))
        }
    }

    pub(crate) fn ensure_eof(&mut self) -> Result<(), CodecError> {
        self.skip_ws();
        if self.pos == self.bytes.len() {
            Ok(())
        } else {
            Err(self.err("unexpected trailing tokens after zir-module"))
        }
    }

    pub(crate) fn next_atom(&mut self) -> Result<&'a str, CodecError> {
        self.skip_ws();
        let start = self.pos;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b.is_ascii_whitespace() || matches!(b, b'(' | b')' | b'"' | b';') {
                break;
            }
            self.advance_byte();
        }
        if self.pos == start {
            return Err(self.err("expected atom token"));
        }
        Ok(&self.src[start..self.pos])
    }

    pub(crate) fn expect_kw(&mut self, expected: &str) -> Result<(), CodecError> {
        let got = self.next_atom()?;
        if got == expected {
            Ok(())
        } else {
            Err(self.err(format!("expected keyword `{expected}`, got `{got}`")))
        }
    }

    pub(crate) fn parse_bool(&mut self) -> Result<bool, CodecError> {
        match self.next_atom()? {
            "true" => Ok(true),
            "false" => Ok(false),
            other => Err(self.err(format!("expected boolean, got `{other}`"))),
        }
    }

    pub(crate) fn parse_u32(&mut self) -> Result<u32, CodecError> {
        let tok = self.next_atom()?;
        tok.parse::<u32>()
            .map_err(|_| self.err(format!("invalid u32 literal `{tok}`")))
    }

    pub(crate) fn parse_u64(&mut self) -> Result<u64, CodecError> {
        let tok = self.next_atom()?;
        tok.parse::<u64>()
            .map_err(|_| self.err(format!("invalid u64 literal `{tok}`")))
    }

    pub(crate) fn parse_i64(&mut self) -> Result<i64, CodecError> {
        let tok = self.next_atom()?;
        tok.parse::<i64>()
            .map_err(|_| self.err(format!("invalid i64 literal `{tok}`")))
    }

    pub(crate) fn parse_prefixed_id(&mut self, prefix: char) -> Result<u32, CodecError> {
        let tok = self.next_atom()?;
        let rest = tok
            .strip_prefix(prefix)
            .ok_or_else(|| self.err(format!("expected `{prefix}<u32>` handle, got `{tok}`")))?;
        rest.parse::<u32>()
            .map_err(|_| self.err(format!("invalid handle index in `{tok}`")))
    }

    pub(crate) fn parse_int(&mut self) -> Result<Int, CodecError> {
        let tok = self.next_atom()?;
        parse_int_checked(self, tok)
    }

    pub(crate) fn parse_rat(&mut self) -> Result<Rat, CodecError> {
        let tok = self.next_atom()?;
        let trimmed = tok.strip_suffix('r').unwrap_or(tok);
        let (num_s, den_s) = match trimmed.split_once('/') {
            Some((n, d)) => (n.strip_suffix('r').unwrap_or(n), d),
            None => (trimmed, "1"),
        };
        let num = parse_int_checked(self, num_s)?;
        let den = parse_int_checked(self, den_s)?;
        Rat::new(num, den).map_err(|_| self.err(format!("zero denominator in rational `{tok}`")))
    }

    pub(crate) fn parse_f64(&mut self) -> Result<CanonF64, CodecError> {
        let tok = self.next_atom()?;
        match tok {
            "nanf64" | "nan" => Ok(CanonF64::new(f64::NAN)),
            "inff64" | "inf" | "+inff64" | "+inf" => Ok(CanonF64::new(f64::INFINITY)),
            "-inff64" | "-inf" => Ok(CanonF64::new(f64::NEG_INFINITY)),
            _ => tok
                .parse::<f64>()
                .map(CanonF64::new)
                .map_err(|_| self.err(format!("invalid f64 literal `{tok}`"))),
        }
    }

    pub(crate) fn parse_f32(&mut self) -> Result<CanonF32, CodecError> {
        let tok = self.next_atom()?;
        match tok {
            "nanf32" | "nan" => Ok(CanonF32::new(f32::NAN)),
            "inff32" | "inf" | "+inff32" | "+inf" => Ok(CanonF32::new(f32::INFINITY)),
            "-inff32" | "-inf" => Ok(CanonF32::new(f32::NEG_INFINITY)),
            _ => {
                let raw = tok.strip_suffix("f32").unwrap_or(tok);
                raw.parse::<f32>()
                    .map(CanonF32::new)
                    .map_err(|_| self.err(format!("invalid f32 literal `{tok}`")))
            }
        }
    }

    pub(crate) fn parse_hex_bytes(&mut self) -> Result<Vec<u8>, CodecError> {
        let tok = self.next_atom()?;
        let hex = tok
            .strip_prefix("#x")
            .ok_or_else(|| self.err(format!("expected `#x<hex>` bytes literal, got `{tok}`")))?;
        if !hex.len().is_multiple_of(2) {
            return Err(self.err(format!("odd hex digit count in `{tok}`")));
        }
        let raw = hex.as_bytes();
        let (pairs, _) = raw.as_chunks::<2>();
        let mut out = Vec::with_capacity(pairs.len());
        for &[hi_b, lo_b] in pairs {
            let hi = decode_nibble(hi_b).ok_or_else(|| self.err("invalid hex byte"))?;
            let lo = decode_nibble(lo_b).ok_or_else(|| self.err("invalid hex byte"))?;
            out.push((hi << 4) | lo);
        }
        Ok(out)
    }

    pub(crate) fn next_string(&mut self) -> Result<String, CodecError> {
        if self.peek_byte() != Some(b'"') {
            return Err(self.err("expected string literal"));
        }
        self.advance_byte();
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let ch = self.next_char()?;
            match ch {
                '"' => return Ok(out),
                '\\' => out.push(self.parse_escape()?),
                other => out.push(other),
            }
        }
        Err(self.err("unterminated string literal"))
    }

    fn parse_escape(&mut self) -> Result<char, CodecError> {
        let esc = self.next_char()?;
        match esc {
            '\\' => Ok('\\'),
            '"' => Ok('"'),
            'n' => Ok('\n'),
            'r' => Ok('\r'),
            't' => Ok('\t'),
            '0' => Ok('\0'),
            'u' => self.parse_unicode_escape(),
            other => Err(self.err(format!("unknown string escape `\\{other}`"))),
        }
    }

    fn parse_unicode_escape(&mut self) -> Result<char, CodecError> {
        if self.next_char()? != '{' {
            return Err(self.err("expected `{` after `\\u`"));
        }
        let mut value = 0u32;
        let mut digits = 0u32;
        loop {
            let ch = self.next_char()?;
            if ch == '}' {
                break;
            }
            let nib = u32::from(
                decode_nibble(u8::try_from(ch).unwrap_or(0))
                    .ok_or_else(|| self.err("invalid hex digit in `\\u{...}` escape"))?,
            );
            digits += 1;
            if digits > 6 {
                return Err(self.err("too many hex digits in `\\u{...}` escape"));
            }
            value = (value << 4) | nib;
        }
        if digits == 0 {
            return Err(self.err("empty `\\u{}` escape"));
        }
        char::from_u32(value)
            .ok_or_else(|| self.err(format!("invalid Unicode scalar value U+{value:04X}")))
    }

    fn next_char(&mut self) -> Result<char, CodecError> {
        let ch = self
            .src
            .get(self.pos..)
            .and_then(|s| s.chars().next())
            .ok_or_else(|| self.err("unexpected end of input"))?;
        self.pos += ch.len_utf8();
        if ch == '\n' {
            self.line += 1;
            self.col = 1;
        } else {
            self.col += 1;
        }
        Ok(ch)
    }

    fn advance_byte(&mut self) {
        if self.bytes[self.pos] == b'\n' {
            self.line += 1;
            self.col = 1;
        } else {
            self.col += 1;
        }
        self.pos += 1;
    }
}

pub(crate) fn parse_int_checked(lex: &TextLexer<'_>, tok: &str) -> Result<Int, CodecError> {
    let unsigned = tok
        .strip_prefix('-')
        .or_else(|| tok.strip_prefix('+'))
        .unwrap_or(tok);
    if !unsigned.starts_with("#x")
        && unsigned.len() > MAX_DECIMAL_DIGITS
        && unsigned.bytes().all(|b| b.is_ascii_digit())
    {
        return Err(lex.err(format!(
            "integer literal exceeds {MAX_DECIMAL_DIGITS} digits"
        )));
    }
    parse_int_str(tok).ok_or_else(|| lex.err(format!("invalid integer literal `{tok}`")))
}

pub(crate) fn parse_int_str(tok: &str) -> Option<Int> {
    if let Ok(small) = tok.parse::<i64>() {
        return Some(Int::from(small));
    }
    let (neg, rest) = if let Some(r) = tok.strip_prefix('-') {
        (true, r)
    } else if let Some(r) = tok.strip_prefix('+') {
        (false, r)
    } else {
        (false, tok)
    };
    if let Some(hex) = rest.strip_prefix("#x") {
        if hex.is_empty() || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return None;
        }
        let mag = BigInt::parse_bytes(hex.as_bytes(), 16)?;
        let signed = if neg { -mag } else { mag };
        return Some(Int::from_bigint(signed));
    }
    let digits = rest.as_bytes();
    if digits.is_empty()
        || digits.len() > MAX_DECIMAL_DIGITS
        || !digits.iter().all(u8::is_ascii_digit)
    {
        return None;
    }
    BigInt::parse_bytes(tok.as_bytes(), 10).map(Int::from_bigint)
}

fn decode_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}
